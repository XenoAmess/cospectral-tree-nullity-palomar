module

public import Nullity.Fringe

@[expose] public section

noncomputable section

namespace Nullity.Tree

theorem band_of_copies (s : Tree) (k : ℕ) (hn : ∀ b, k ≤ copies b s) :
    band s k := by
  obtain ⟨u, hu, up⟩ := walks false k s (hn _)
  obtain ⟨d, hd, down⟩ := walks true k s (hn _)
  refine ⟨fun i => if i < k then d (k-i) else u (i-k), by simp [hu], ?_⟩
  intro i hi
  by_cases h : i < k
  · have hh : Rise (d (k-(i+1)+1)) (d (k-(i+1))) := down _ (by omega)
    rw [show k-(i+1)+1 = k-i by omega] at hh
    by_cases z : i+1 < k
    · simpa only [ite_eq_left h, ite_eq_left z] using hh
    · have e : i+1 = k := by omega
      simpa [h, e, hd, hu] using hh
  · have hh : Rise (u (i-k)) (u (i-k+1)) := up _ (by omega)
    simp only [ite_eq_right h, ite_eq_right (show ¬i+1 < k by omega),
      show i+1-k = i-k+1 by omega]
    exact hh

variable (K : Type) [Field K] [DecidableEq K] [Fintype K]

theorem rising_pair (f : ℕ → Tree) (m : ℕ) (hf : ∀ i < m, Rise (f i) (f (i+1)))
    (i j : ℕ) (h : i < j) (hend : j ≤ m) :
    (f i).size = (f j).size ∧
    (f i).adjacency.charpoly = (f j).adjacency.charpoly ∧
    (∀ r, cumulative (distribution K (f j)) r ≤ cumulative (distribution K (f i)) r) ∧
    (distribution K (f j)).coeff 1 < (distribution K (f i)).coeff 1 ∧
    (↑(j-i) : ℝ) * gap (Fintype.card K) / 2 ≤
      mean (Fintype.card K) (f j) - mean (Fintype.card K) (f i) := by
  rw [adjacency_charpoly, adjacency_charpoly]
  induction j, h using Nat.le_induction with
  | base =>
    have hs := rise_shape (hf i hend)
    obtain ⟨ho,hl,hg⟩ := rise_order K (hf i hend)
    exact ⟨hs.1, congrArg Prod.fst hs.2.2, ho, hl, by simpa using hg⟩
  | succ j h ih =>
    obtain ⟨ha,hb,hc,hd,he⟩ := ih (by omega)
    have hs := rise_shape (hf j hend)
    obtain ⟨ho,hl,hg⟩ := rise_order K (hf j hend)
    refine ⟨ha.trans hs.1, hb.trans (congrArg Prod.fst hs.2.2),
      fun r => (ho r).trans (hc r), hl.trans hd, ?_⟩
    rw [show j+1-i = (j-i)+1 by omega, Nat.cast_add, Nat.cast_one]
    linarith only [he,hg]

theorem rising_tv (f : ℕ → Tree) (m : ℕ) (hf : ∀ i < m, Rise (f i) (f (i+1)))
    (i j : ℕ) (h : i < j) (hend : j ≤ m) :
    1 - 2 * Real.exp (-((↑(j-i) : ℝ) * gap (Fintype.card K) / 2)^2 /
      (8 * (f i).size)) ≤ tv K (f j) (f i) := by
  obtain ⟨hs, _, _, _, hg⟩ := rising_pair K f m hf i j h hend
  have hp := gap_pos _ (field_size K)
  have hj : 0 < j-i := by omega
  exact (tail_separation K (f i) (f j) (f i).size _
    (by rw [card_V]) (by rw [card_V, hs]) (by positivity) hg).trans ((tv_bounds K _ _).2 _)

end Nullity.Tree
