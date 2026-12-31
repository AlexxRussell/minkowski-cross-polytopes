module
public import Mathlib.Tactic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

/-! A Fourier bound with an auxiliary function evaluated after doubling,
plus the dual-restricted subspace variant for groups containing a subgroup C. -/
noncomputable section
namespace DoubleTest

variable {A I : Type*} [AddCommGroup A] [Fintype A]

theorem char_sum (χ : A → ℂ) (h : ∀ x y, χ (x+y) = χ x * χ y) :
    0 ≤ ∑ x, (χ x).re := by
  classical
  by_cases trivial : ∀ a, χ a = 1
  · simp [trivial]
  push Not at trivial
  obtain ⟨a,ha⟩ := trivial
  have p : χ a * (∑ x, χ x) = ∑ x, χ x := by
    simp only [Finset.mul_sum, ← h]
    exact Equiv.sum_comp (Equiv.addLeft a) χ
  have z : (χ a - 1) * (∑ x, χ x) = 0 := by rw [sub_mul, one_mul, p, sub_self]
  have t := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ha)
  rw [← Complex.re_sum, t]
  exact le_rfl

omit [AddCommGroup A] [Fintype A] in
theorem sum_fibres (f : A → ℝ) (g : A → I → ℝ)
    (h : ∀ x, HasSum (g x) (f x)) (s : Finset A) :
    HasSum (fun i => ∑ x ∈ s, g x i) (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

theorem spectral_floor (i₀ : I) (χ : I → A → ℂ) (c : I → ℝ) (f : A → ℝ)
    (hh : ∀ i x y, χ i (x+y) = χ i x * χ i y) (h0 : ∀ x, χ i₀ x = 1)
    (hc : ∀ i, 0 ≤ c i) (hs : ∀ x, HasSum (fun i => c i * (χ i x).re) (f x)) :
    c i₀ * Fintype.card A ≤ ∑ x, f x := by
  classical
  have ht := sum_fibres f (fun x i => c i * (χ i x).re) hs Finset.univ
  have hu : HasSum (fun i => if i = i₀ then c i₀ * (Fintype.card A : ℝ) else 0)
      (c i₀ * (Fintype.card A : ℝ)) := by
    simpa using (hasSum_ite_eq i₀ (c i₀ * (Fintype.card A : ℝ)))
  refine hasSum_le (fun i => ?_) hu ht
  rw [← Finset.mul_sum]
  split
  · next h => subst i; simp [h0]
  · exact mul_nonneg (hc i) (char_sum (χ i) (hh i))

/-- Dual-restricted spectral floor: if C is a subgroup of A, then any character
    non-trivial on C automatically sums to 0 over A, so c i only needs to be
    nonnegative on characters trivial on C (i.e., i in C^perp)! -/
theorem char_sum_eq_zero_of_ne_one (χ : A → ℂ) (h : ∀ x y, χ (x+y) = χ x * χ y)
    (a : A) (ha : χ a ≠ 1) : ∑ x, (χ x).re = 0 := by
  have p : χ a * (∑ x, χ x) = ∑ x, χ x := by
    simp only [Finset.mul_sum, ← h]
    exact Equiv.sum_comp (Equiv.addLeft a) χ
  have z : (χ a - 1) * (∑ x, χ x) = 0 := by rw [sub_mul, one_mul, p, sub_self]
  have t := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ha)
  rw [← Complex.re_sum, t]
  rfl

theorem spectral_floor_subspace (i₀ : I) (χ : I → A → ℂ) (c : I → ℝ) (f : A → ℝ)
    (C : Set A)
    (hh : ∀ i x y, χ i (x+y) = χ i x * χ i y) (h0 : ∀ x, χ i₀ x = 1)
    (hc : ∀ i, (∀ y ∈ C, χ i y = 1) → 0 ≤ c i)
    (hs : ∀ x, HasSum (fun i => c i * (χ i x).re) (f x)) :
    c i₀ * Fintype.card A ≤ ∑ x, f x := by
  classical
  have ht := sum_fibres f (fun x i => c i * (χ i x).re) hs Finset.univ
  have hu : HasSum (fun i => if i = i₀ then c i₀ * (Fintype.card A : ℝ) else 0)
      (c i₀ * (Fintype.card A : ℝ)) := by
    simpa using (hasSum_ite_eq i₀ (c i₀ * (Fintype.card A : ℝ)))
  refine hasSum_le (fun i => ?_) hu ht
  rw [← Finset.mul_sum]
  split
  · next h => subst i; simp [h0]
  · by_cases htriv : ∀ y ∈ C, χ i y = 1
    · exact mul_nonneg (hc i htriv) (char_sum (χ i) (hh i))
    · push Not at htriv
      obtain ⟨y, _, hy⟩ := htriv
      rw [char_sum_eq_zero_of_ne_one (χ i) (hh i) y hy, mul_zero]

def test (d : ℝ) (L G J H : A → ℝ) (x : A) :=
  (d-L x)*G x - J x + (d-L (x+x))*H (x+x)

theorem group_bound (i₀ : I) (χ : I → A → ℂ) (c : I → ℝ)
    (d : ℝ) (L G J H : A → ℝ)
    (hh : ∀ i x y, χ i (x+y) = χ i x * χ i y) (h0 : ∀ x, χ i₀ x = 1)
    (hc : ∀ i, 0 ≤ c i)
    (hs : ∀ x, HasSum (fun i => c i * (χ i x).re) (test d L G J H x))
    (hl : L 0 = 0) (hz : H 0 = 0) (hm : ∀ x, x ≠ 0 → d ≤ L x)
    (hg : ∀ x, 0 ≤ G x) (hj : ∀ x, 0 ≤ J x) (hp : ∀ x, 0 ≤ H x) :
    c i₀ * Fintype.card A ≤ d * G 0 - J 0 := by
  classical
  apply (spectral_floor i₀ χ c (test d L G J H) hh h0 hc hs).trans
  have upper : ∀ x, test d L G J H x ≤ if x = 0 then d*G 0 - J 0 else 0 := by
    intro x
    by_cases h : x = 0
    · simp [test, h, hl, hz]
    rw [ite_eq_right h, test]
    have t : (d-L (x+x))*H (x+x) ≤ 0 := by
      by_cases q : x+x = 0
      · simp [q, hz]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm _ q)) (hp _)
    exact add_nonpos (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hm _ h)) (hg x)).trans (hj x))) t
  calc
    _ ≤ ∑ x : A, if x = 0 then d*G 0 - J 0 else 0 :=
      Finset.sum_le_sum (fun x _ => upper x)
    _ = _ := by simp

theorem group_bound_subspace (i₀ : I) (χ : I → A → ℂ) (c : I → ℝ)
    (C : Set A)
    (d : ℝ) (L G J H : A → ℝ)
    (hh : ∀ i x y, χ i (x+y) = χ i x * χ i y) (h0 : ∀ x, χ i₀ x = 1)
    (hc : ∀ i, (∀ y ∈ C, χ i y = 1) → 0 ≤ c i)
    (hs : ∀ x, HasSum (fun i => c i * (χ i x).re) (test d L G J H x))
    (hl : L 0 = 0) (hz : H 0 = 0) (hm : ∀ x, x ≠ 0 → d ≤ L x)
    (hg : ∀ x, 0 ≤ G x) (hj : ∀ x, 0 ≤ J x) (hp : ∀ x, 0 ≤ H x) :
    c i₀ * Fintype.card A ≤ d * G 0 - J 0 := by
  classical
  apply (spectral_floor_subspace i₀ χ c (test d L G J H) C hh h0 hc hs).trans
  have upper : ∀ x, test d L G J H x ≤ if x = 0 then d*G 0 - J 0 else 0 := by
    intro x
    by_cases h : x = 0
    · simp [test, h, hl, hz]
    rw [ite_eq_right h, test]
    have t : (d-L (x+x))*H (x+x) ≤ 0 := by
      by_cases q : x+x = 0
      · simp [q, hz]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm _ q)) (hp _)
    exact add_nonpos (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hm _ h)) (hg x)).trans (hj x))) t
  calc
    _ ≤ ∑ x : A, if x = 0 then d*G 0 - J 0 else 0 :=
      Finset.sum_le_sum (fun x _ => upper x)
    _ = _ := by simp

theorem strict_grid {n s : ℕ} (hn : n ≤ 2924) (h : n < s) :
    (1+1/2924 : ℝ) * n ≤ s := by
  have h₁ : (n : ℝ) ≤ 2924 := by exact_mod_cast hn
  have h₂ : (n : ℝ)+1 ≤ s := by exact_mod_cast (show n+1 ≤ s from h)
  linarith

end DoubleTest
end
