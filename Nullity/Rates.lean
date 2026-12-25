module

public import Nullity.Typical
public import Nullity.Endpoints

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Filter

open scoped Classical

theorem typical_middle (n : ℕ) (s : Tree) (hs : s.size = n+1)
    (h : s ∉ missed n ((n+1)/4194304)) :
    let k := (n+1)/4194304
    ∃ f : ℕ → Tree, f k = s ∧ (∀ i ≤ 2*k, (f i).size = n+1) ∧
      ∀ i < 2*k, Rise (f i) (f (i+1)) := by
  intro k
  have hb : band s k := by
    by_contra h'
    exact h (Finset.mem_filter.mpr ⟨(mem_plane n s).mpr hs, h'⟩)
  obtain ⟨f,hf,hh⟩ := hb
  have e (i : ℕ) (hi : i ≤ 2*k) : (f i).size = (f 0).size := by
    induction i with
    | zero => rfl
    | succ i ih => exact (rise_shape (hh i hi)).1.symm.trans (ih (by omega))
  exact ⟨f,hf,fun i hi => (e i hi).trans ((e k (by omega)).symm.trans (by rw [hf,hs])),hh⟩

theorem rate_bound (q : ℤ) (hq : 2 ≤ q) (d N r : ℝ) (hN : 0 < N) (hr : 0 < r)
    (hd : N ≤ r*d) :
    Real.exp (-((gap q/r)^2/8) * N) ≥
      Real.exp (-((d*gap q)^2) / (8*N)) := by
  have hp := gap_pos q hq
  have h : N/r ≤ d := (div_le_iff₀ hr).mpr (by rwa [mul_comm])
  have hv := pow_le_pow_left₀ (show 0 ≤ N/r * gap q by positivity)
    (mul_le_mul_of_nonneg_right h hp.le) 2
  apply Real.exp_le_exp.mpr
  rw [div_le_iff₀ (by positivity)]
  convert neg_le_neg hv using 1
  ring

theorem linear_scale (n m : ℕ) (hn : 4194304 ≤ n) (hm : 0 < m) :
    n ≤ 16777216 * ((n/4194304 : ℕ) : ℝ) / 2 ∧
    22*(4*(m:ℝ)+1) ≤ 440 * (m:ℝ) / 4 := by
  have h : (n:ℝ) ≤ 8388608 * ((n/4194304 : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ 8388608 * (n/4194304) by omega)
  constructor
  · linarith
  · linarith [show (1:ℝ) ≤ m by exact_mod_cast hm]

theorem exp_rate_limit (q : ℤ) (hq : 2 ≤ q) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => Real.exp (-((gap q/r)^2/8) * n)) atTop (nhds 0) := by
  have hp := gap_pos q hq
  have he : Real.exp (-((gap q/r)^2/8)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  simpa only [← Real.exp_natCast_mul, mul_comm] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le he)

end Nullity.Tree
