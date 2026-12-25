module

public import Nullity.Separation

@[expose] public section

noncomputable section

namespace Nullity.Tree

open scoped Classical

open Finset

variable (K : Type) [Field K] [DecidableEq K] [Fintype K]

theorem prob_bounds (a : Tree) (s : Set ℝ) : 0 ≤ prob K a s ∧ prob K a s ≤ 1 := by
  unfold prob
  refine ⟨by positivity, div_le_one_of_le₀ ?_ (by positivity)⟩
  exact_mod_cast card_le_univ _

theorem tv_bounds (a b : Tree) :
    tv K a b ≤ 1 ∧ ∀ x, tailProb K a x - tailProb K b x ≤ tv K a b := by
  have h : ∀ s, |prob K a s - prob K b s| ≤ 1 := by
    intro s
    obtain ⟨al, au⟩ := prob_bounds K a s
    obtain ⟨bl, bu⟩ := prob_bounds K b s
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨ciSup_le h, fun x => ?_⟩
  have hb := (le_ciSup (f := fun s => |prob K a s - prob K b s|)
    (show BddAbove (Set.range (fun s => |prob K a s - prob K b s|)) from
      ⟨1, by rintro _ ⟨s, rfl⟩; exact h s⟩) (Set.Ici x))
  exact (le_abs_self _).trans (by simpa [prob, tailProb, tv, Set.mem_Ici] using hb)

theorem tv_exponential (k : ℕ) (hk : 1 ≤ k)
    (h : 4 ≤ (k : ℝ) * gap (Fintype.card K)) :
    1 - 2 * Real.exp (-((k:ℝ) * gap (Fintype.card K)^2) / 352) ≤
      tv K (bouquet true k) (bouquet false k) := by
  let d := gap (Fintype.card K)
  have hp : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hm : 4 ≤ (k:ℝ)*d := h
  have hd : ((k:ℝ)*d / 2)^2 ≤ ((k:ℝ)*d-2)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hle : -(((k:ℝ)*d-2)^2) / (8*(10*(k:ℝ)+1)) ≤ -((k:ℝ)*d^2) / 352 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hd, mul_nonneg (sub_nonneg.mpr hp)
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg d))]
  apply le_trans _ ((separation K k (by linarith : 2 < (k:ℝ)*gap (Fintype.card K))).2.trans
    ((tv_bounds K _ _).2 _))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by norm_num)) _

end Nullity.Tree
