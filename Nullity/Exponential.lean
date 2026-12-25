module

public import Nullity.Family

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Polynomial

private theorem size_bound (m : ℕ) (hm : 3 ≤ m) :
    21 * (4 * m + 1) * 2 ^ m ≤ 2 ^ (4 * m + 1) := by
  have h : 21 * (4 * m + 1) ≤ 2 ^ (3 * m + 1) := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ n _ ih =>
      rw [show 3 * (n + 1) + 1 = 3 * n + 1 + 3 by omega, pow_add, show 2 ^ 3 = 8 by rfl]
      omega
  calc
    _ ≤ 2 ^ (3 * m + 1) * 2 ^ m := Nat.mul_le_mul_right _ h
    _ = _ := by rw [← pow_add, show 3 * m + 1 + m = 4 * m + 1 by omega]

theorem family_exponential (m : ℕ) (hm : 3 ≤ m) (b : Fin m → Bool) :
    ∃ s : Finset (Fin (4 * m + 1) → Bool), 2 ^ m ≤ s.card ∧
      ∀ i ∈ s, ∀ j ∈ s, Iso (family m b i) (family m b j) → i = j := by
  obtain ⟨s, hs, hi⟩ := family_multiplicity m b
  exact ⟨s, Nat.le_of_mul_le_mul_left ((size_bound m hm).trans hs) (by omega), hi⟩

set_option maxHeartbeats 4000000 in

theorem shrub_examples :
    (law 2 (link tip (sch false))).1 = 467 + 449 * X + 108 * X^2 ∧
    (law 2 (link tip (sch true))).1 = 467 + 425 * X + 120 * X^2 + 12 * X^3 ∧
    (law 3 (link tip (sch false))).1 = 37168 + 19508 * X + 2373 * X^2 ∧
    (law 3 (link tip (sch true))).1 = 37168 + 19130 * X + 2625 * X^2 + 126 * X^3 := by
  simp only [law, sch, path, map_sub, map_one, map_ofNat]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end Nullity.Tree
