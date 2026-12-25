module

public import Nullity.Limbs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Polynomial

theorem shrub_size (b : Bool) : (shrub b).size = 10 := by
  simp [shrub, size, sch_size]

theorem bouquet_size (b : Bool) (k : ℕ) : (bouquet b k).size = 10*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [bouquet, size, shrub_size, ih]; ring

theorem bouquet_spec (k : ℕ) : (bouquet true k).spec = (bouquet false k).spec := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [bouquet, shrub, spec, sch_spec, ih]

theorem gap_pos (q : ℤ) (hq : 2 ≤ q) : 0 < gap q := by
  have h₀ : 0 < q := by omega
  have h₁ : 0 < q - 1 := by omega
  have h₂ : 0 < q^2-q+1 := by nlinarith [sq_nonneg (q-1)]
  have hf : 0 < factor q := by unfold factor; positivity
  unfold gap
  positivity

theorem law_eval_one (q : ℤ) (a : Tree) : (law q a).1.eval 1 = q^a.size := by
  induction a with
  | tip => simp [law, size]
  | link a b ha hb => simp [law, size, ha, hb, pow_add]

theorem active_eval_bounds (q : ℤ) (hq : 2 ≤ q) (a : Tree) :
    0 ≤ (law q a).2.eval 1 ∧ q * (law q a).2.eval 1 ≤ q^a.size := by
  induction a with
  | tip => simp [law, size]
  | link a b ha hb =>
    obtain ⟨ha, ha'⟩ := ha
    obtain ⟨hb, hb'⟩ := hb
    have hq' : 0 < q := by omega
    have hu : 0 ≤ q^b.size - (law q b).2.eval 1 := by
      nlinarith only [hb', mul_nonneg (show 0 ≤ q - 1 by omega) hb]
    simp only [law, size, eval_mul, eval_sub, eval_X, one_mul, law_eval_one, pow_add]
    refine ⟨mul_nonneg ha hu, ?_⟩
    rw [← mul_assoc]
    exact mul_le_mul ha' (sub_le_self _ hb) hu (by positivity)

private theorem derivative_link_eval (q : ℤ) (a b : Tree) :
    (derivative (law q (link a b)).1).eval 1 =
      (derivative (law q a).1).eval 1 * q^b.size +
      q^a.size * (derivative (law q b).1).eval 1 -
      (q+1) * (law q a).2.eval 1 * (law q b).2.eval 1 := by
  simp only [law, derivative_add, derivative_mul, derivative_sub, derivative_X,
    derivative_one, derivative_C, eval_add, eval_mul, eval_sub, eval_one, eval_zero,
    eval_C, eval_X, law_eval_one]
  ring

theorem shrub_mean_sub (q : ℤ) : mean q (shrub true) - mean q (shrub false) = gap q := by
  obtain ⟨h₁,h₂⟩ := sch_law q
  have hv : (law q (sch true)).2.eval 1 = -factor q + (law q (sch false)).2.eval 1 := by
    apply sub_eq_iff_eq_add.mp
    rw [← eval_sub, h₂]
    simp
  unfold mean gap
  rw [shrub_size, shrub_size, div_sub_div_same]
  simp only [shrub, derivative_link_eval, h₁, hv, sch_size]
  simp [law]
  ring

theorem correction_bounds (q : ℤ) (hq : 2 ≤ q) (a : Tree) :
    0 ≤ correction q a ∧ correction q a ≤ 2 := by
  obtain ⟨ha, hu⟩ := active_eval_bounds q hq a
  have hq' : 0 < q := by omega
  unfold correction
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  have h : (q+1) * (law q a).2.eval 1 ≤ 2 * q^a.size := by
    nlinarith only [hu, mul_nonneg (show 0 ≤ q - 1 by omega) ha]
  exact_mod_cast h

theorem corrected_mean_link (q : ℤ) (hq : 2 ≤ q) (a b : Tree) :
    mean q (link a b) - correction q (link a b) = mean q a - correction q a + mean q b := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  unfold mean correction
  rw [derivative_link_eval]
  simp only [law, eval_mul, eval_sub, eval_X, one_mul, law_eval_one, size, pow_add,
    Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_pow]
  field_simp
  ring

theorem bouquet_mean (q : ℤ) (hq : 2 ≤ q) (b : Bool) (k : ℕ) :
    mean q (bouquet b k) = (k : ℝ) * mean q (shrub b) + correction q (bouquet b k) - 1 := by
  induction k with
  | zero =>
    have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    simp [bouquet, mean, correction, law, size]
    field_simp
    ring
  | succ k ih =>
    rw [bouquet, Nat.cast_succ]
    linarith only [corrected_mean_link q hq (bouquet b k) (shrub b), ih]

theorem bouquet_mean_gap (q : ℤ) (hq : 2 ≤ q) (k : ℕ) :
    (k : ℝ) * gap q - 2 ≤ mean q (bouquet true k) - mean q (bouquet false k) := by
  rw [bouquet_mean q hq true, bouquet_mean q hq false, ← shrub_mean_sub]
  linarith only [(correction_bounds q hq (bouquet true k)).1,
    (correction_bounds q hq (bouquet false k)).2]

end Nullity.Tree
