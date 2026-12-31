module
public import Mathlib.Tactic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-! Turning checks on tuples of generator coefficients into statements about
the order, involutions and lengths in an actual additive subgroup. -/
noncomputable section
namespace Periodic

variable {A ι : Type*} [AddCommGroup A] [Fintype ι]

theorem wrap (n : ℕ) [NeZero n] (g : A) (h : n • g = 0) (a b : Fin n) :
    (a+b).val • g = a.val • g + b.val • g := by
  rw [← add_smul, Fin.val_add]
  have h₀ := congrArg (fun z : ℕ => z • g) (Nat.mod_add_div (a.val + b.val) n)
  simpa only [add_smul, mul_smul, smul_zero, add_zero, mul_comm n, h] using h₀

def representation (n : ι → ℕ) [∀ i, NeZero (n i)] (g : ι → A)
    (h : ∀ i, n i • g i = 0) : (∀ i, Fin (n i)) →+ A where
  toFun a := ∑ i, (a i).val • g i
  map_zero' := by simp
  map_add' a b := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, wrap _ _ (h _)]

abbrev K (B : Type*) [AddCommGroup B] := {x : B // x+x=0}

theorem two_test {n : ℕ} [NeZero n] (x : Fin n) :
    x+x=0 ↔ x.val = 0 ∨ x.val+x.val=n := by
  rw [Fin.ext_iff, Fin.val_add_eq_ite, Fin.val_zero]
  split <;> omega

theorem two_fin (n : ℕ) [NeZero n] : Nat.card (K (Fin n)) = Nat.gcd n 2 := by
  have hn := NeZero.pos n
  rw [Nat.gcd_comm, Nat.gcd_rec]
  by_cases h : n % 2 = 0
  · rw [h, Nat.gcd_zero_left]
    let f : K (Fin n) ≃ Fin 2 := {
      toFun := fun x => ⟨if x.val.val = 0 then 0 else 1, by split <;> omega⟩
      invFun := fun j => ⟨⟨if j.val = 0 then 0 else n/2, by split <;> omega⟩,
        (two_test _).mpr (by simp only; split <;> omega)⟩
      left_inv := by
        intro x
        have hx := (two_test x.val).mp x.property
        apply Subtype.ext
        apply Fin.ext
        change (if (if x.val.val = 0 then (0 : ℕ) else 1) = 0 then 0 else n/2) = x.val.val
        rcases hx with hx | hx
        · simp only [hx, ite_true]
        · have hne : x.val.val ≠ 0 := by omega
          rw [ite_eq_right hne, ite_eq_right (by decide : ¬(1 : ℕ) = 0)]
          exact (by omega : n / 2 = x.val.val)
      right_inv := by
        intro i
        apply Fin.ext
        change (if (if i.val = 0 then (0 : ℕ) else n/2) = 0 then 0 else 1) = i.val
        split_ifs <;> omega
    }
    simpa using Nat.card_congr f
  · have h₁ : n%2 = 1 := by omega
    rw [h₁, Nat.gcd_one_left]
    let f : K (Fin n) ≃ Fin 1 := {
      toFun := fun _ => 0
      invFun := fun _ => ⟨0, by simp⟩
      left_inv := by
        intro x
        have hx := (two_test x.val).mp x.property
        apply Subtype.ext
        apply Fin.ext
        change (0:ℕ) = x.val.val
        omega
      right_inv := fun _ => Subsingleton.elim _ _
    }
    simpa using Nat.card_congr f

theorem two_prod (n : ι → ℕ) [∀ i, NeZero (n i)] :
    Nat.card (K (∀ i, Fin (n i))) = ∏ i, Nat.gcd (n i) 2 := by
  let e : K (∀ i, Fin (n i)) ≃ (∀ i, K (Fin (n i))) :=
    { toFun := fun x i => ⟨x.val i, congrFun x.property i⟩
      invFun := fun f => ⟨fun i => (f i).val, funext (fun i => (f i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [two_fin]

theorem two_range {B : Type*} [AddCommGroup B] (f : B →+ A) (hf : Function.Injective f) :
    Nat.card (K f.range) = Nat.card (K B) := by
  let e := AddMonoidHom.ofInjective hf
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e.symm.toEquiv
  intro x
  change x+x=0 ↔ e.symm x + e.symm x = 0
  rw [← map_add, map_eq_zero_iff e.symm e.symm.injective]

theorem realize (n : ι → ℕ) [∀ i, NeZero (n i)] (g : ι → A)
    (h : ∀ i, n i • g i = 0) (L : A → ℕ) (hL : L 0 = 0) (d : ℕ) (hd : 0 < d)
    (pass : ∀ a : ∀ i, Fin (n i), a ≠ 0 → d ≤ L (∑ i, (a i).val • g i)) :
    ∃ G : AddSubgroup A, Nat.card G = ∏ i, n i ∧
      Nat.card (K G) = ∏ i, Nat.gcd (n i) 2 ∧
      ∀ x ∈ G, x ≠ 0 → d ≤ L x := by
  let f := representation n g h
  have hf : Function.Injective f := by
    intro a b eq
    by_contra hne
    have he : f (a-b) = 0 := by rw [map_sub, eq, sub_self]
    have hx : d ≤ L (f (a-b)) := pass _ (sub_ne_zero.mpr hne)
    rw [he, hL] at hx
    exact hd.not_ge hx
  refine ⟨f.range, ?_, (two_range f hf).trans (two_prod n), ?_⟩
  · rw [← Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv, Nat.card_pi]
    simp
  rintro _ ⟨a,rfl⟩ hx
  apply pass a
  intro ha
  exact hx (ha ▸ f.map_zero)

end Periodic
end
