module

public import Nullity.Continuant
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Nullity.Weights

variable {s t : ℤ}

theorem F_pos (hs : 0 < s) (ht : 0 < t) (n : ℕ) : 0 < F s t n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa using hs
  | more n ih₀ ih₁ =>
    rw [F_step]
    exact add_pos (mul_pos hs ih₁) (mul_pos ht ih₀)

private theorem grow_two (hs : 0 < s) (ht : 0 < t) (n : ℕ) :
    (s^2 + t) * F s t n ≤ F s t (n + 2) := by
  have h : s * F s t n ≤ F s t (n + 1) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [F_step]
      exact le_add_of_nonneg_right (mul_pos ht (F_pos hs ht n)).le
  rw [F_step]
  linarith only [mul_le_mul_of_nonneg_left h hs.le]

theorem grow_four (hs : 0 < s) (ht : 0 < t) (h : t ≤ 2*s^2) (n : ℕ) :
    2 * t^2 * F s t n ≤ F s t (n + 4) := by
  have hh : 2 * t^2 ≤ (s^2 + t)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) ht.le, sq_nonneg (s^2)]
  calc
    _ ≤ (s^2 + t)^2 * F s t n := mul_le_mul_of_nonneg_right hh (F_pos hs ht n).le
    _ = (s^2 + t) * ((s^2 + t) * F s t n) := by ring
    _ ≤ (s^2 + t) * F s t (n + 2) :=
      mul_le_mul_of_nonneg_left (grow_two hs ht n) (by positivity)
    _ ≤ _ := grow_two hs ht (n + 2)

theorem W_sub (s t : ℤ) (L k : ℕ) (h : 2*k + 3 ≤ L) :
    W s t L k - W s t L (k+1) = (-t)^k * t * F s t (L - 2*k - 3) := by
  induction k generalizing L with
  | zero =>
    simp only [W, F_zero, F_one, pow_zero, one_mul, mul_zero, Nat.sub_zero, Nat.zero_add]
    rw [show L - 1 = L - 3 + 2 by omega, F_step,
      show L - 3 + 2 - 1 = L - 3 + 1 by omega]
    ring
  | succ k ih =>
    have shift : W s t L (k + 1) - W s t L (k + 1 + 1) =
        -t * (W s t (L - 2) k - W s t (L - 2) (k + 1)) := by
      unfold W
      rw [show L - 1 - (k+1) = L - 2 - 1 - (k+1) + 2 by omega,
        F_step s t (L - 2 - 1 - (k+1)), F_step s t k,
        show L - 1 - (k+1+1) = L - 2 - 1 - (k+1) + 1 by omega,
        show L - 2 - 1 - k = L - 2 - 1 - (k+1) + 1 by omega]
      ring
    rw [shift, ih (L - 2) (by omega), pow_succ,
        show L - 2 * (k + 1) - 3 = L - 2 - 2 * k - 3 by omega]
    ring

theorem W_gap (s t : ℤ) (L j : ℕ) (h : 4*j+3 ≤ L) :
    W s t L (2*j) - W s t L (2*j+1) = gap s t L j := by
  rw [W_sub s t L (2*j) (by omega), gap, pow_succ,
      show 2 * (2 * j) = 4 * j by omega, pow_mul, pow_mul, neg_sq]

theorem gap_pos (hs : 0 < s) (ht : 0 < t) (L j : ℕ) : 0 < gap s t L j :=
  mul_pos (pow_pos ht _) (F_pos hs ht _)

theorem gap_double (hs : 0 < s) (ht : 0 < t) (h : t ≤ 2*s^2)
    (L j : ℕ) (hl : 4*j+7 ≤ L) :
    2 * gap s t L (j+1) ≤ gap s t L j := by
  unfold gap
  rw [show 2*(j+1)+1 = (2*j+1)+2 by omega, pow_add,
      show L-4*j-3 = (L-4*(j+1)-3)+4 by omega]
  linarith only [mul_le_mul_of_nonneg_left (grow_four hs ht h (L-4*(j+1)-3))
                    (pow_pos ht (2*j+1)).le]

theorem split_part (s t : ℤ) (L j n : ℕ) (b : Fin (n+1) → Bool) :
    part s t L j (n+1) b =
      W s t L (2*j + (b 0).toNat) + part s t L (j+1) n (fun i => b i.succ) := by
  unfold part
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show j + (i.val + 1) = j + 1 + i.val by omega]

private theorem bit_bound (hs : 0 < s) (ht : 0 < t)
    (L j : ℕ) (hl : 4*j+3 ≤ L) (b c : Bool) :
    W s t L (2*j+b.toNat) - W s t L (2*j+c.toNat) ≤ gap s t L j := by
  have hg := W_gap s t L j hl
  have hp := gap_pos hs ht L j
  cases b <;> cases c <;> simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero] <;> linarith

theorem tail_lt (hs : 0 < s) (ht : 0 < t) (h : t ≤ 2*s^2)
    (L j n : ℕ) (hl : 4*(j+1+n) ≤ L) (b c : Fin n → Bool) :
    part s t L (j+1) n b - part s t L (j+1) n c < gap s t L j := by
  induction n generalizing j with
  | zero => simpa [part] using gap_pos hs ht L j
  | succ n ih =>
    rw [split_part, split_part s t L (j+1) n c]
    have hu := ih (j+1) (by omega) (fun i => b i.succ) (fun i => c i.succ)
    have hv := bit_bound hs ht L (j+1) (by omega) (b 0) (c 0)
    linarith only [hu, hv, gap_double hs ht h L j (by omega)]

private theorem part_injective (hs : 0 < s) (ht : 0 < t) (h : t ≤ 2*s^2)
    (L j n : ℕ) (hl : 4*(j+n) ≤ L) : Function.Injective (part s t L j n) := by
  induction n generalizing j with
  | zero =>
    intro b c _
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    intro b c he
    rw [split_part, split_part s t L j n c] at he
    have h₀ : b 0 = c 0 := by
      have hg := W_gap s t L j (by omega)
      have hu := tail_lt hs ht h L j n (by omega) (fun i => b i.succ) (fun i => c i.succ)
      have hv := tail_lt hs ht h L j n (by omega) (fun i => c i.succ) (fun i => b i.succ)
      cases hb : b 0 <;> cases hc : c 0 <;> try rfl
      all_goals
        simp only [hb, hc, Bool.toNat_true, Bool.toNat_false, Nat.add_zero] at he
        linarith only [he, hg, hu, hv]
    rw [h₀] at he
    have hr := ih (j+1) (by omega) (add_left_cancel he)
    funext i
    cases i using Fin.cases with
    | zero => exact h₀
    | succ k => exact congrFun hr k

theorem encode_injective (hs : 0 < s) (ht : 0 < t) (h : t ≤ 2*s^2) (m : ℕ) :
    Function.Injective (encode s t m) := by
  intro b c he
  apply part_injective hs ht h (4*m+1) 0 m (by omega)
  simpa only [part, encode, Nat.zero_add] using he

end Nullity.Weights
