module

public import Nullity.Unrooted
public import Nullity.Zero

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Finset

open scoped Classical

variable (K : Type) [Field K] [DecidableEq K] [Fintype K]

theorem tv_symmetric (a b : Tree) : tv K a b = tv K b a := by
  unfold tv
  congr 1
  exact funext fun _ => abs_sub_comm _ _

theorem tail_count (a : Tree) (n : ℕ) :
    tailProb K a (↑(n+1 : ℕ)) =
      1 - (cumulative (distribution K a) n : ℝ) / (Fintype.card K : ℝ)^a.size := by
  let p := fun d : a.V → K => Module.finrank K (LinearMap.ker
    (Matrix.toLin' (perturb a d))) ≤ n
  have he : (univ.filter (fun d => (↑(n+1 : ℕ) : ℝ) ≤ dim K a d)) =
      (univ.filter fun d => ¬p d) := by
    ext d
    simp only [mem_filter, mem_univ, true_and, dim, Nat.cast_le, p, not_le, Nat.succ_le_iff]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (a.V → K))) p
  rw [card_univ] at h
  have h' := congrArg (Nat.cast : ℕ → ℝ) h
  rw [Nat.cast_add] at h'
  rw [tailProb, he, cumulative_count, Int.cast_natCast, ← card_V a,
    ← Nat.cast_pow, ← Fintype.card_fun]
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, h', div_self (by positivity)]

theorem rising_tails (f : ℕ → Tree) (m : ℕ) (hf : ∀ i < m, Rise (f i) (f (i+1)))
    (i j : ℕ) (h : i < j) (hend : j ≤ m) :
    (∀ r : ℕ, tailProb K (f i) r ≤ tailProb K (f j) r) ∧
      tailProb K (f i) 2 < tailProb K (f j) 2 := by
  obtain ⟨hs,_,hc,_,_⟩ := rising_pair K f m hf i j h hend
  constructor
  · rintro (_|n)
    · have e (a : Tree) : tailProb K a 0 = 1 := by
        have h0 (d : a.V → K) : 0 ≤ dim K a d := by unfold dim; positivity
        simp [tailProb, h0, Fintype.card_ne_zero]
      simp [e]
    · rw [tail_count, tail_count, hs]
      exact sub_le_sub_left (div_le_div_of_nonneg_right
        (Int.cast_le.mpr (hc n)) (by positivity)) _
  · rw [show (2:ℝ) = ↑(1+1 : ℕ) by norm_num, tail_count, tail_count, hs]
    exact sub_lt_sub_left (div_lt_div_of_pos_right
      (Int.cast_lt.mpr (rising_strict K f m hf i j h hend).1) (by positivity)) _

theorem tail_ceil (a : Tree) (r : ℝ) :
    tailProb K a r = tailProb K a (⌈r⌉₊ : ℕ) := by
  unfold tailProb
  congr 2
  apply congrArg Finset.card
  apply filter_congr
  intro d _
  simp only [dim, Nat.cast_le, Nat.ceil_le]

theorem rising_real_tails (f : ℕ → Tree) (m : ℕ) (hf : ∀ i < m, Rise (f i) (f (i+1)))
    (i j : ℕ) (h : i < j) (hend : j ≤ m) (r : ℝ) :
    tailProb K (f i) r ≤ tailProb K (f j) r := by
  rw [tail_ceil K (f i), tail_ceil K (f j)]
  exact (rising_tails K f m hf i j h hend).1 _

theorem switch_tails (a : Tree) :
    let l := link a (sch false)
    let u := link a (sch true)
    (∀ r : ℝ, tailProb K l r ≤ tailProb K u r) ∧
    tailProb K l 1 = tailProb K u 1 ∧ tailProb K l 2 < tailProb K u 2 := by
  intro l u
  obtain ⟨hp,hs,hc,h1⟩ := stochastic_switch K a
  refine ⟨?_, ?_, ?_⟩
  · intro r
    rw [tail_ceil K l, tail_ceil K u]
    cases ⌈r⌉₊ with
    | zero =>
      have he (t : Tree) : tailProb K t 0 = 1 := by
        have h0 (d : t.V → K) : 0 ≤ dim K t d := by unfold dim; positivity
        simp [tailProb, h0, Fintype.card_ne_zero]
      simp [he]
    | succ n =>
      rw [tail_count, tail_count, hs]
      exact sub_le_sub_left (div_le_div_of_nonneg_right
        (Int.cast_le.mpr (hc n)) (by positivity)) _
  · rw [show (1:ℝ) = ↑(0+1 : ℕ) by norm_num, tail_count, tail_count, hs]
    simp only [l, u, cumulative, sum_range_succ, sum_range_zero, spectral_zero K hp]
  · rw [show (2:ℝ) = ↑(1+1 : ℕ) by norm_num, tail_count, tail_count, hs]
    exact sub_lt_sub_left (div_lt_div_of_pos_right
      (Int.cast_lt.mpr h1) (by positivity)) _

theorem uniform_extremes (m : ℕ) (hm : 0 < m) (b : Fin m → Bool) (d : Fin (4*m+1) → Bool) :
    let N := 22 * (4*(m:ℝ)+1)
    let v := 1 - 2 * Real.exp (-((gap (Fintype.card K)/440)^2/8) * N)
    v ≤ tv K (extreme m false) (splitTree m b d) ∧
      v ≤ tv K (splitTree m b d) (extreme m true) := by
  intro N v
  have h := rate_bound _ (field_size K) ((m:ℝ)/4) N 440 (by unfold N; positivity)
    (by norm_num) (by unfold N; linarith [(linear_scale 4194304 m le_rfl hm).2])
  rw [show (m:ℝ)/4*gap (Fintype.card K) = (m:ℝ)*gap (Fintype.card K)/4 by ring] at h
  obtain ⟨hl,hr⟩ := extreme_tv K m hm b d
  rw [tv_symmetric K (extreme m false), tv_symmetric K (splitTree m b d) (extreme m true)]
  have h' := sub_le_sub_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) 1
  exact ⟨h'.trans hl,h'.trans hr⟩

theorem uniform_ends (n : ℕ) (hn : 4194304 ≤ n) (f : ℕ → Tree)
    (hsize : ∀ i ≤ 2*(n/4194304), (f i).size = n)
    (hf : ∀ i < 2*(n/4194304), Rise (f i) (f (i+1))) :
    let k := n/4194304
    let v := 1 - 2 * Real.exp (-((gap (Fintype.card K)/16777216)^2/8) * n)
    v ≤ tv K (f 0) (f k) ∧ v ≤ tv K (f k) (f (2*k)) := by
  intro k v
  have hk : 0 < k := by unfold k; omega
  have h := rate_bound _ (field_size K) ((k:ℝ)/2) n 16777216
    (by exact_mod_cast (show 0 < n by omega)) (by norm_num)
    (by unfold k; linarith [(linear_scale n 1 hn (by decide)).1])
  rw [show (k:ℝ)/2*gap (Fintype.card K) = (k:ℝ)*gap (Fintype.card K)/2 by ring] at h
  have hl := rising_tv K f _ hf 0 k hk (by unfold k; omega)
  have hr := rising_tv K f _ hf k (2*k) (by omega) le_rfl
  rw [Nat.sub_zero, hsize 0 (by omega), tv_symmetric] at hl
  rw [show 2*k-k = k by omega, hsize k (by unfold k; omega), tv_symmetric] at hr
  have h' := sub_le_sub_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)) 1
  exact ⟨h'.trans hl,h'.trans hr⟩

end Nullity.Tree
