module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.Option
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Nullity.Definitions

@[expose] public section

namespace Nullity.Concentration

open scoped BigOperators Classical

open Finset Real

variable {ι κ K : Type}

private theorem one_step [Fintype K] [Nonempty K]
    (f : K → ℝ) (h : ∀ i j, |f i - f j| ≤ 1) (z : ℝ) :
    (𝔼 i, exp ((f i - 𝔼 j, f j) * z)) ≤ exp (z^2/2) := by
  have h₁ (i : K) : |f i - 𝔼 j, f j| ≤ 1 := by
    have he : f i - (𝔼 j, f j) = 𝔼 j, (f i - f j) := by
      rw [expect_sub_distrib, Fintype.expect_const]
    rw [he]
    exact (abs_expect_le _ _).trans <| expect_le univ_nonempty (fun j _ => h i j)
  calc
    _ ≤ (𝔼 i, (cosh z + (f i - (𝔼 j, f j)) * sinh z)) :=
      expect_le_expect fun i _ => exp_mul_le_cosh_add_mul_sinh (h₁ i) z
    _ = cosh z := by
      rw [expect_add_distrib, Fintype.expect_const, ← expect_mul, expect_sub_distrib,
        Fintype.expect_const, sub_self, zero_mul, add_zero]
    _ ≤ _ := cosh_le_exp_half_sq z

private theorem expect_split [Fintype ι] [DecidableEq ι] [Fintype K]
    (f : (Option ι → K) → ℝ) :
    (𝔼 x, f x) = 𝔼 a : K, 𝔼 y : ι → K, f (fun i => Option.casesOn i a y) := by
  let e : (Option ι → K) ≃ K × (ι → K) := Equiv.piOptionEquivProd
  calc
    _ = 𝔼 p : K × (ι → K), f (e.symm p) :=
      Fintype.expect_equiv e f _ (fun x => by simp)
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      rfl

private theorem iterated [Fintype ι] [Nonempty ι] [Fintype K] [Nonempty K]
    (g : K → ι → ℝ) (h : ∀ a b x, |g a x - g b x| ≤ 1)
    (z c : ℝ) (hmg : ∀ a, (𝔼 x, exp ((g a x - 𝔼 y, g a y) * z)) ≤ exp c) :
    (𝔼 a, 𝔼 x, exp ((g a x - 𝔼 b, 𝔼 y, g b y) * z)) ≤ exp (c + z^2/2) := by
  let m (a : K) := 𝔼 x, g a x
  have hm (a b : K) : |m a - m b| ≤ 1 := by
    unfold m
    rw [← expect_sub_distrib]
    exact (abs_expect_le _ _).trans <| expect_le univ_nonempty (fun x _ => h a b x)
  calc
    _ ≤ 𝔼 a, exp c * exp ((m a - 𝔼 b, m b) * z) := by
      refine expect_le_expect fun a _ => ?_
      calc
        _ = (𝔼 x, exp ((g a x - m a) * z)) * exp ((m a - 𝔼 b, m b) * z) := by
          rw [expect_mul]
          apply expect_congr rfl
          intro x _
          rw [← exp_add]
          congr 1
          change (g a x - (𝔼 b, m b)) * z = _
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hmg a) (exp_pos _).le
    _ ≤ _ := by
      rw [← mul_expect, exp_add]
      exact mul_le_mul_of_nonneg_left (one_step m hm z) (exp_pos _).le

variable [Fintype K] [Nonempty K]

theorem mgf [Fintype ι] [DecidableEq ι] {f : (ι → K) → ℝ} (hf : UnitDiff f) (z : ℝ) :
    (𝔼 x, exp ((f x - 𝔼 y, f y) * z)) ≤ exp (Fintype.card ι * (z^2/2)) := by
  let P : ∀ (α : Type) [Fintype α], Prop := fun α _ =>
    ∀ [DecidableEq α] (g : (α → K) → ℝ), UnitDiff g →
      (𝔼 x, exp ((g x - 𝔼 y, g y) * z)) ≤ exp (Fintype.card α * (z^2/2))
  suffices h : P ι from h f hf
  refine Fintype.induction_empty_option (P := P) ?_ ?_ ?_ ι
  · intro α β _ e ih dβ g hg
    let : Fintype α := Fintype.ofEquiv β e.symm
    let E : (α → K) ≃ (β → K) := e.arrowCongr (Equiv.refl _)
    have he : UnitDiff (fun x => g (E x)) := by
      intro i x y hxy
      apply hg (e i) _ _
      intro j hj
      exact hxy (e.symm j) (by intro hj2; apply hj; rw [← hj2, e.apply_symm_apply])
    have h₀ := ih (fun x => g (E x)) he
    rw [Fintype.card_congr e, Fintype.expect_equiv E _ g (fun _ => rfl)] at h₀
    exact (Fintype.expect_equiv E (fun x => exp ((g (E x) - 𝔼 y, g y) * z))
      (fun x => exp ((g x - 𝔼 y, g y) * z)) (fun _ => rfl)).symm.le.trans h₀
  · intro _ g _
    simp
  · intro α _ ih
    let d' : DecidableEq (Option α) := inferInstance
    intro d g hg
    obtain rfl := Subsingleton.elim d d'
    let G (a : K) (x : α → K) := g (fun i => Option.casesOn i a x)
    have hG (a : K) : UnitDiff (G a) := by
      intro i x y hxy
      apply hg (some i) _ _
      rintro (_|j) hj
      · rfl
      · exact hxy j (by simpa using hj)
    have hc (a b : K) (x : α → K) : |G a x - G b x| ≤ 1 := by
      apply hg none _ _
      rintro (_|j) hj
      · exact False.elim (hj rfl)
      · rfl
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        expect_split g, expect_split]
    exact iterated G hc z _ (fun a => ih (G a) (hG a))

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable {f : (ι → K) → ℝ} {t : ℝ}

theorem upper (hf : UnitDiff f) (ht : 0 < t) :
    (↑(univ.filter (fun x => (𝔼 y, f y) + t ≤ f x)).card : ℝ) / Fintype.card (ι → K) ≤
      exp (-(t^2) / (2 * Fintype.card ι)) := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let z := t / n
  have hz : 0 < z := div_pos ht hn
  let p (x : ι → K) := (𝔼 y, f y) + t ≤ f x
  have hp : (𝔼 x, if p x then (1 : ℝ) else 0) * exp (t*z) ≤
      𝔼 x, exp ((f x - 𝔼 y, f y) * z) := by
    rw [expect_mul]
    refine expect_le_expect fun x _ => ?_
    split_ifs with hx
    · rw [one_mul, exp_le_exp]
      apply mul_le_mul_of_nonneg_right _ hz.le
      exact le_sub_iff_add_le'.mpr hx
    · rw [zero_mul]
      exact (exp_pos _).le
  have h := (le_div_iff₀ (exp_pos (t*z))).mpr (hp.trans (mgf hf z))
  have he : n * (z ^ 2 / 2) - t*z = -(t^2) / (2*n) := by
    unfold z
    field_simp
    ring
  rw [Fintype.expect_eq_sum_div_card, sum_boole, ← exp_sub, he] at h
  exact h

theorem lower (hf : UnitDiff f) (ht : 0 < t) :
    (↑(univ.filter (fun x => f x ≤ (𝔼 y, f y) - t)).card : ℝ) / Fintype.card (ι → K) ≤
      exp (-(t^2) / (2 * Fintype.card ι)) := by
  have hg : UnitDiff (fun x => -f x) := by
    intro i x y hxy
    rw [neg_sub_neg, abs_sub_comm]
    exact hf i x y hxy
  have he := upper hg ht
  have hx (x : ι → K) :
      (𝔼 y, -f y) + t ≤ -f x ↔ f x ≤ (𝔼 y, f y) - t := by
    rw [expect_neg_distrib]
    constructor <;> intro h <;> linarith
  simpa only [hx] using he

end Nullity.Concentration
