module

public import Nullity.Spine
public import Nullity.Limbs
public import Nullity.Weights
public import Nullity.Bits

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Polynomial Nullity.Weights

theorem signal_size (m : ℕ) (b : Fin m → Bool) :
    (signal m b).size = 21 * (4*m+1) :=
  spine_size (fun x => cell x false) 21 (fun x => cell_size x false)
    (bits m b) (4*m+1) (Nat.succ_pos _)

theorem signal_spec (m : ℕ) (b : Fin m → Bool) :
    (signal m b).spec = (signal m (fun _ => false)).spec := by
  have h : (cell true false).spec = (cell false false).spec := by
    simp only [cell, spec, sch_spec]
  exact (spine_spec (fun x => cell x false) h (bits m b) _).trans
    (spine_spec (fun x => cell x false) h (bits m (fun _ => false)) _).symm

theorem law_zero_bounds (q : ℤ) (hq : 2 ≤ q) (a : Tree) :
    0 < (law q a).1.coeff 0 ∧ 0 < (law q a).2.coeff 0 ∧
    (q - 1) * (law q a).2.coeff 0 ≤ (law q a).1.coeff 0 := by
  induction a with
  | tip => simp [law]; omega
  | link a b ha hb =>
    obtain ⟨ha, hua, hla⟩ := ha
    obtain ⟨hb, hub, _⟩ := hb
    have hq' : 0 < q := by omega
    simp only [law, coeff_add, coeff_sub, mul_coeff_zero, coeff_C_zero, coeff_X_zero,
      coeff_one, ite_true, sub_zero, add_zero, zero_mul, one_mul]
    refine ⟨by positivity, by positivity, ?_⟩
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hla hb.le).trans (le_add_of_nonneg_right (by positivity))

private theorem cell_params (q : ℤ) :
    (∀ b, (law q (cell b false)).1.coeff 0 = (law q (cell false false)).1.coeff 0) ∧
    (∀ b, (law q (cell b false)).2.coeff 0 = (law q (cell false false)).2.coeff 0) ∧
    (law q (cell true false)).1.coeff 1 - (law q (cell false false)).1.coeff 1 =
      -q * factor q * (law q (twin false)).1.coeff 0 ∧
    (law q (cell true false)).2.coeff 1 = (law q (cell false false)).2.coeff 1 := by
  obtain ⟨he, hd⟩ := sch_law q
  have h0 : (law q (sch true)).2.coeff 0 = (law q (sch false)).2.coeff 0 := by
    apply sub_eq_zero.mp
    rw [← coeff_sub, hd, coeff_mul_X_zero]
  have h1 : (law q (sch true)).2.coeff 1 =
      -factor q + (law q (sch false)).2.coeff 1 := by
    apply sub_eq_iff_eq_add.mp
    rw [← coeff_sub, hd, coeff_mul_X, coeff_neg, coeff_C_zero]
  have he' (b : Bool) : (law q (sch b)).1 = (law q (sch false)).1 := by
    cases b <;> simp [he]
  have h0' (b : Bool) : (law q (sch b)).2.coeff 0 = (law q (sch false)).2.coeff 0 := by
    cases b <;> simp [h0]
  simp only [cell, law, he', coeff_add, coeff_sub, mul_coeff_one, mul_coeff_zero,
    coeff_X_zero, coeff_X_one, coeff_C_zero, coeff_one, ite_true, h0', h1,
    sub_zero, add_zero, zero_mul, one_mul, and_true, true_and, forall_const]
  ring

theorem deletion_bound (q s c : ℤ) (hq : 2 ≤ q) (hc : 0 < c)
    (hs : (q-1)*c ≤ s) : q*c^2 ≤ 2*s^2 := by
  have hu : q ≤ 2*(q-1)^2 := by nlinarith [sq_nonneg (q-2)]
  have hq' : 0 ≤ q - 1 := by omega
  calc
    _ ≤ (2*(q-1)^2) * c^2 := mul_le_mul_of_nonneg_right hu (sq_nonneg c)
    _ = 2*((q-1)*c)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs 2) (by omega)

theorem signal_injective (q : ℤ) (hq : 2 ≤ q) (m : ℕ) :
    Function.Injective (fun b => ((law q (signal m b)).1).coeff 1) := by
  let s := (law q (cell false false)).1.coeff 0
  let c := (law q (cell false false)).2.coeff 0
  let δ := -q * factor q * (law q (twin false)).1.coeff 0
  obtain ⟨hs, hc, hsc⟩ := law_zero_bounds q hq (cell false false)
  have hq' : 0 < q := by omega
  have ht : 0 < q * c^2 := mul_pos hq' (pow_pos hc _)
  have hδ : δ ≠ 0 := by
    have hq1 : 0 < q - 1 := by omega
    have hq2 : 0 < q^2-q+1 := by nlinarith [sq_nonneg (q-1)]
    have hf : 0 < factor q := by unfold factor; positivity
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hq'.ne') hf.ne')
      (law_zero_bounds q hq (twin false)).1.ne'
  obtain ⟨h₀, ha₀, h₁, ha₁⟩ := cell_params q
  have enc (b : Fin m → Bool) :
      (law q (signal m b)).1.coeff 1 -
        (law q (spine (fun x => cell x false) (fun _ => false) (4*m+1))).1.coeff 1 =
          δ * encode s (q*c^2) m b := by
    rw [signal, spine_coeff (fun x => cell x false) q s c (q*c^2) δ h₀ ha₀ h₁ ha₁
      rfl (bits m b) (4*m+1) (Nat.succ_pos _), bits_sum]
  intro b d h
  apply encode_injective hs ht (deletion_bound q s c hq hc hsc) m
  apply mul_left_cancel₀ hδ
  rw [← enc b, ← enc d]
  exact congrArg (· - _) h

end Nullity.Tree
