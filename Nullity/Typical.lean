module

public import Nullity.Band
public import Nullity.Plane

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Finset Filter

open scoped Classical

theorem scarce_bound (b : Bool) (n k : ℕ) :
    (scarce b n k).card * radius^(n+1) ≤ (2:ℝ)^k / 2 := by
  have hp : 0 < radius := by unfold radius; positivity
  have hsub : scarce b n k ⊆ pool (n+1) := by
    intro s hs
    exact in_pool s _ ((mem_plane _ _).mp (mem_filter.mp hs).1).le
  have h : (scarce b n k).card * (radius^(n+1) * (1/2:ℝ)^k) ≤ 1/2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (g := mass b) ?_).trans
      ((sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => (mass_pos _ s).le)).trans
        (total_bound b _))
    intro s hs
    obtain ⟨ht, hl⟩ := mem_filter.mp hs
    rw [mass, (mem_plane n s).mp ht]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl.le)
      (by positivity)
  rw [div_pow, one_pow, ← mul_assoc, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at h
  linarith only [h]

theorem missed_bound (n k : ℕ) :
    ((missed n k).card : ℝ) * radius^(n+1) ≤ 2^k := by
  have h : missed n k ⊆ scarce false n k ∪ scarce true n k := by
    intro s hs
    obtain ⟨hs,hb⟩ := mem_filter.mp hs
    by_cases u : copies false s < k
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,u⟩)
    by_cases d : copies true s < k
    · exact mem_union_right _ (mem_filter.mpr ⟨hs,d⟩)
    exact False.elim (hb (band_of_copies s k (by rintro (_|_) <;> omega)))
  have hc : ((missed n k).card : ℝ) ≤ (scarce false n k).card + ((scarce true n k).card : ℝ) := by
    exact_mod_cast (card_le_card h).trans (card_union_le _ _)
  have hp : 0 < radius := by unfold radius; positivity
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ radius^(n+1)),
    scarce_bound false n k, scarce_bound true n k]

private theorem cat_bound (n : ℕ) :
    (4:ℝ)^(n+1) ≤ 8 * ((n:ℝ)+1)^2 * (plane n).card := by
  have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  rw [← succ_mul_catalan_eq_centralBinom, ← card_plane] at h
  have h' : (4:ℝ)^n ≤ (2*(n:ℝ)+1) * (((n:ℝ)+1) * (plane n).card) := by exact_mod_cast h
  rw [pow_succ]
  linarith only [h', show (0:ℝ) ≤ ((n:ℝ)+1) * (plane n).card by positivity]

private theorem bern (n k : ℕ) (h : 4194304*k ≤ n+1) :
    (2:ℝ)^k ≤ (1+1/4194304:ℝ)^(n+1) := by
  have hh : (2:ℝ) ≤ (1+1/4194304:ℝ)^4194304 := by
    have t := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/4194304 by norm_num) 4194304
    convert t using 1
    norm_num
  exact (pow_le_pow_left₀ (by norm_num) hh k).trans (by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) h)

theorem typical_bound (n k : ℕ) (h : 4194304*k ≤ n+1) :
    ((missed n k).card : ℝ) / (plane n).card ≤
      8 * ((n:ℝ)+1)^2 * ratio^(n+1) := by
  have hp : 0 < radius := by unfold radius; positivity
  have hc : (0:ℝ) < (plane n).card := by
    by_contra! he
    exact (not_lt.mpr ((cat_bound n).trans (mul_nonpos_of_nonneg_of_nonpos
      (by positivity) he))) (by positivity)
  have hm := (missed_bound n k).trans (bern n k h)
  rw [div_le_iff₀ hc, ratio, div_pow, ← mul_div_assoc, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), mul_pow]
  calc
    _ = (4:ℝ)^(n+1) * ((missed n k).card * radius^(n+1)) := by ring
    _ ≤ (8 * ((n:ℝ)+1)^2 * (plane n).card) * ((1+1/4194304:ℝ)^(n+1)) :=
      mul_le_mul (cat_bound n) hm (by positivity) (by positivity)
    _ = _ := by ring

theorem typical_limit :
    Tendsto (fun n : ℕ => ((missed n ((n+1)/4194304)).card : ℝ) / (plane n).card)
      atTop (nhds 0) := by
  have hr : 0 ≤ ratio ∧ ratio < 1 := by norm_num [ratio, radius]
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 2 hr.1 hr.2
  have hu := (ht.comp (tendsto_add_atTop_nat 1)).const_mul 8
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun n => by positivity)
    (fun n => typical_bound n _ (Nat.mul_div_le _ _))
  simpa [Function.comp_def, mul_assoc] using hu

end Nullity.Tree
