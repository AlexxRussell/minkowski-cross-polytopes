module
public import Std

@[expose] public section

/-! Kernel-checked verification of the two 7-dimensional cyclic free admissible
    lattice crosspolytope witnesses of order 964 (current record p_7^* >= 964,
    beating both 915 and the non-Case-1 rank-2 witness 956).
    Std-only, zero native_decide, zero sorry, zero custom axioms. -/
namespace NewFree964

def fold (D x : Nat) : Nat :=
  let r := x % D
  if r ≤ D - r then r else D - r

def lee7 (D : Nat) (a0 a1 a2 a3 a4 a5 a6 k : Nat) : Nat :=
  fold D (k * a0) + fold D (k * a1) + fold D (k * a2) +
  fold D (k * a3) + fold D (k * a4) + fold D (k * a5) +
  fold D (k * a6)

def checkRange (D : Nat) (a0 a1 a2 a3 a4 a5 a6 threshold : Nat) : Nat → Bool
  | 0 => true
  | k + 1 =>
    (lee7 D a0 a1 a2 a3 a4 a5 a6 (k + 1) ≥ threshold) &&
    checkRange D a0 a1 a2 a3 a4 a5 a6 threshold k

-- Class 1: (1, 21, 160, 166, 228, 406, 443) / 964, min 967 / 964 (ties at k = 133, 831).
-- By symmetry k <-> 964 - k, checking 1 <= k <= 482 covers all 963 nonzero multiples.
theorem witness_964_1_pass :
    checkRange 964 1 21 160 166 228 406 443 967 482 = true := by
  decide +kernel

-- Class 2: (1, 41, 106, 176, 293, 432, 446) / 964, min 966 / 964 (ties at k = 26, 938).
theorem witness_964_2_pass :
    checkRange 964 1 41 106 176 293 432 446 966 482 = true := by
  decide +kernel

theorem witness_964_strict_1 : 967 > 964 := by decide
theorem witness_964_strict_2 : 966 > 964 := by decide
theorem witness_964_half_cover : 2 * 482 = 964 := by decide
theorem witness_964_beats_956 : 964 > 956 := by decide
theorem witness_964_beats_915 : 964 > 915 := by decide

end NewFree964
