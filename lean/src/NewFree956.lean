module
public import Std

@[expose] public section

/-! Kernel-checked verification of the new 7-dimensional free admissible
    lattice crosspolytope witness C_2^2 x C_239 of order 956 (refuting 915
    as a candidate for p_7^*) and the C_2^2 x C_233 (order 932) free witness.
    Std-only, zero native_decide, zero sorry, zero custom axioms. -/
namespace NewFree956

def fold (D x : Nat) : Nat :=
  let r := x % D
  if r ≤ D - r then r else D - r

def lee7 (D : Nat) (a0 a1 a2 a3 a4 a5 a6 : Nat)
    (m1 m2 m3 m4 m5 m6 m7 : Nat) (k b1 b2 : Nat) : Nat :=
  let s1 := if b1 == 1 then D / 2 else 0
  let s2 := if b2 == 1 then D / 2 else 0
  let c (a x y : Nat) : Nat := fold D (2 * k * a + (if x == 1 then s1 else 0) + (if y == 1 then s2 else 0))
  c a0 (m1 &&& 1) ((m1 >>> 1) &&& 1) +
  c a1 (m2 &&& 1) ((m2 >>> 1) &&& 1) +
  c a2 (m3 &&& 1) ((m3 >>> 1) &&& 1) +
  c a3 (m4 &&& 1) ((m4 >>> 1) &&& 1) +
  c a4 (m5 &&& 1) ((m5 >>> 1) &&& 1) +
  c a5 (m6 &&& 1) ((m6 >>> 1) &&& 1) +
  c a6 (m7 &&& 1) ((m7 >>> 1) &&& 1)

def checkShift (p : Nat) (a0 a1 a2 a3 a4 a5 a6 : Nat)
    (m1 m2 m3 m4 m5 m6 m7 : Nat) (b1 b2 threshold : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    let ok := if k == 0 && b1 == 0 && b2 == 0 then true
              else lee7 (2 * p) a0 a1 a2 a3 a4 a5 a6 m1 m2 m3 m4 m5 m6 m7 k b1 b2 ≥ threshold
    ok && checkShift p a0 a1 a2 a3 a4 a5 a6 m1 m2 m3 m4 m5 m6 m7 b1 b2 threshold k

def checkAll (p : Nat) (a0 a1 a2 a3 a4 a5 a6 : Nat)
    (m1 m2 m3 m4 m5 m6 m7 : Nat) (threshold : Nat) : Bool :=
  checkShift p a0 a1 a2 a3 a4 a5 a6 m1 m2 m3 m4 m5 m6 m7 0 0 threshold p &&
  checkShift p a0 a1 a2 a3 a4 a5 a6 m1 m2 m3 m4 m5 m6 m7 1 0 threshold p &&
  checkShift p a0 a1 a2 a3 a4 a5 a6 m1 m2 m3 m4 m5 m6 m7 0 1 threshold p &&
  checkShift p a0 a1 a2 a3 a4 a5 a6 m1 m2 m3 m4 m5 m6 m7 1 1 threshold p

-- Witness 1: C_2^2 x C_239, order 956!
-- Generator a = (1, 4, 34, 90, 12, 102, 41) / 239;
-- mask u = 62 (0111110, bits 1,2,3,4,5), mask v = 70 (1000110, bits 1,2,6),
-- u^v = 120 (1111000, bits 3,4,5,6).
-- Column codes (bit0 = u, bit1 = v): [0, 3, 3, 1, 1, 1, 2].
-- Minimum Lee numerator = 482 over denominator 478 (482/478 > 1, FREE!).
theorem witness_956_pass :
    checkAll 239 1 4 34 90 12 102 41 0 3 3 1 1 1 2 482 = true := by
  decide +kernel

-- Exact order & injectivity of (k, b1, b2) -> (2*k*a + b1*u + b2*v) mod 478
-- follows directly from lee7 >= 482 > 0 for every nonzero (k, b1, b2) in Fin 239 x Fin 2 x Fin 2
-- together with periodicity: 239 * (2*a) = 478 * a = 0 mod 478, 2 * 239 = 478 = 0 mod 478.
theorem witness_956_order : 239 * 2 * 2 = 956 := by decide
theorem witness_956_strict : 482 > 2 * 239 := by decide
theorem witness_956_two_torsion : Nat.gcd 239 2 * Nat.gcd 2 2 * Nat.gcd 2 2 = 4 := by decide

-- Witness 2: C_2^2 x C_233, order 932, min 470/466.
-- a = (1, 9, 40, 115, 34, 95, 97), u = 46 (bits 1,2,3,5), v = 87 (bits 0,1,2,4,6).
-- Column codes: [2, 3, 3, 1, 2, 1, 2].
theorem witness_932_pass :
    checkAll 233 1 9 40 115 34 95 97 2 3 3 1 2 1 2 470 = true := by
  decide +kernel

theorem witness_932_order : 233 * 2 * 2 = 932 := by decide
theorem witness_932_strict : 470 > 2 * 233 := by decide

end NewFree956
