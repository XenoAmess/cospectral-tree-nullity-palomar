module

public import Nullity.Mean

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Polynomial

theorem chain_size (b : Bool) (k : ℕ) : (chain b k).size = 10*(k+1) := by
  induction k with
  | zero => exact shrub_size b
  | succ k ih => rw [chain, size, shrub_size, ih]; ring

theorem chain_spec (k : ℕ) : (chain true k).spec = (chain false k).spec := by
  have hs : (shrub true).spec = (shrub false).spec := by simp only [shrub, spec, sch_spec]
  induction k with
  | zero => exact hs
  | succ k ih => simp only [chain, spec, hs, ih]

theorem activity_bounds (q : ℤ) (hq : 2 ≤ q) (a : Tree) :
    0 ≤ activity q a ∧ activity q a ≤ 1/2 := by
  obtain ⟨hl, hu⟩ := active_eval_bounds q hq a
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  unfold activity
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  have h : (2 : ℝ) * (((law q a).2.eval 1 : ℤ) : ℝ) ≤ (q : ℝ)^a.size := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hq hl).trans hu
  linarith only [h]

theorem activity_link (q : ℤ) (hq : 2 ≤ q) (a b : Tree) :
    activity q (link a b) = activity q a * (1 - activity q b) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  unfold activity
  simp only [law, eval_mul, eval_sub, eval_X, one_mul, law_eval_one, size, pow_add,
    Int.cast_mul, Int.cast_sub, Int.cast_pow]
  field_simp

theorem scale_activity (q : ℤ) (a : Tree) :
    correction q a = ((q : ℝ)+1) * activity q a := by
  simp only [correction, activity, mul_div_assoc]

theorem shrub_corr (q : ℤ) :
    correction q (shrub true) - correction q (shrub false) = gap q := by
  obtain ⟨_,h₂⟩ := sch_law q
  have hv : (law q (sch true)).2.eval 1 = -factor q + (law q (sch false)).2.eval 1 := by
    apply sub_eq_iff_eq_add.mp
    rw [← eval_sub, h₂]
    simp
  unfold correction gap
  rw [shrub_size, shrub_size, div_sub_div_same]
  simp only [shrub, law, eval_mul, eval_sub, eval_one, eval_X, law_eval_one, sch_size, hv]
  push_cast
  ring

private def D (q : ℤ) (k : ℕ) : ℝ :=
  correction q (chain true k) - correction q (chain false k)

private def M (q : ℤ) (k : ℕ) : ℝ :=
  mean q (chain true k) - mean q (chain false k)

private theorem D_step (q : ℤ) (hq : 2 ≤ q) (k : ℕ) :
    D q (k+1) = gap q * (1 - activity q (chain true k)) - activity q (shrub false) * D q k := by
  rw [← shrub_corr]
  simp only [D, chain, scale_activity, activity_link q hq]
  ring

private theorem M_step (q : ℤ) (hq : 2 ≤ q) (k : ℕ) :
    M q (k+1) = M q k + D q (k+1) := by
  simp only [M, D, chain]
  linarith only [corrected_mean_link q hq (shrub true) (chain true k),
    corrected_mean_link q hq (shrub false) (chain false k), shrub_mean_sub q, shrub_corr q]

private theorem D_bounds (q : ℤ) (hq : 2 ≤ q) (k : ℕ) : 0 ≤ D q k ∧ D q k ≤ gap q := by
  have hg := (gap_pos q hq).le
  induction k with
  | zero => simp only [D, chain, shrub_corr, hg, le_refl, and_self]
  | succ k ih =>
    obtain ⟨ha, ha'⟩ := activity_bounds q hq (chain true k)
    obtain ⟨hb, hb'⟩ := activity_bounds q hq (shrub false)
    rw [D_step q hq k]
    constructor
    · exact sub_nonneg.mpr ((mul_le_mul hb' ih.2 ih.1 (by norm_num)).trans
        (by nlinarith only [mul_nonneg hg (sub_nonneg.mpr ha')]))
    · exact (sub_le_self _ (mul_nonneg hb ih.1)).trans
        (by nlinarith only [mul_nonneg hg ha])

private theorem balance (q : ℤ) (hq : 2 ≤ q) (k : ℕ) :
    (1+activity q (shrub true)) *
      ((1+activity q (shrub false)) * M q k - activity q (shrub false) * D q k) =
        gap q * ((k:ℝ)+1+activity q (chain true k)) := by
  induction k with
  | zero =>
    simp only [M, D, chain, shrub_corr, shrub_mean_sub, Nat.cast_zero]
    ring
  | succ k ih =>
    rw [M_step q hq, D_step q hq, chain, activity_link q hq, Nat.cast_succ]
    linarith only [ih]

theorem chainIdentity (q : ℤ) (hq : 2 ≤ q) (k : ℕ) :
    (1+activity q (shrub true)) *
      ((1+activity q (shrub false)) * (mean q (chain true k) - mean q (chain false k)) -
        activity q (shrub false) * (correction q (chain true k) - correction q (chain false k))) =
        gap q * ((k:ℝ)+1+activity q (chain true k)) :=
  balance q hq k

theorem chain_gap_four_ninths (q : ℤ) (hq : 2 ≤ q) (k : ℕ) :
    4 * ((k:ℝ)+1) * gap q / 9 ≤ mean q (chain true k) - mean q (chain false k) := by
  obtain ⟨hl, hu⟩ := activity_bounds q hq (shrub true)
  obtain ⟨hl',hu'⟩ := activity_bounds q hq (shrub false)
  have hg := gap_pos q hq
  have hm : 0 ≤ M q k := by
    induction k with
    | zero => simp only [M, chain, shrub_mean_sub]; exact hg.le
    | succ k ih => rw [M_step q hq]; exact add_nonneg ih (D_bounds q hq _).1
  have h₁ : (1+activity q (shrub true))*(1+activity q (shrub false)) ≤ (3/2:ℝ)*(3/2) :=
    mul_le_mul (by linarith only [hu]) (by linarith only [hu']) (by positivity) (by norm_num)
  have h₂ := mul_nonneg (show 0 ≤ 1+activity q (shrub true) by positivity)
    (mul_nonneg hl' (D_bounds q hq k).1)
  have h₃ := mul_nonneg hg.le (activity_bounds q hq (chain true k)).1
  change _ ≤ M q k
  linarith only [balance q hq k, mul_le_mul_of_nonneg_right h₁ hm, h₂, h₃]

end Nullity.Tree
