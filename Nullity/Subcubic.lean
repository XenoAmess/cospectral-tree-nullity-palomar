module

public import Nullity.Chain
public import Nullity.Variation

@[expose] public section

noncomputable section

namespace Nullity.Tree

variable (K : Type) [Field K] [DecidableEq K] [Fintype K]

theorem chain_tv (k : ℕ) :
    (chain true k).adjacency.charpoly = (chain false k).adjacency.charpoly ∧
    1 - 2 * Real.exp (-(((k:ℝ)+1) * gap (Fintype.card K)^2) / 405) ≤
      tv K (chain true k) (chain false k) := by
  constructor
  · rw [adjacency_charpoly, adjacency_charpoly, chain_spec]
  have hs (b : Bool) : (Fintype.card (chain b k).V : ℝ) = 10 * ((k:ℝ)+1) := by
    rw [card_V, chain_size]
    push_cast
    rfl
  let g := 4 * ((k:ℝ)+1) * gap (Fintype.card K) / 9
  have hd := gap_pos _ (field_size K)
  have hg : 0 < g := by unfold g; positivity
  have he : -(g^2) / (8*(10*((k:ℝ)+1))) = -(((k:ℝ)+1)*gap (Fintype.card K)^2)/405 := by
    unfold g
    field_simp
    ring
  rw [← he]
  exact (tail_separation K _ _ _ g (hs false) (hs true) hg
    (chain_gap_four_ninths _ (field_size K) k)).trans ((tv_bounds K _ _).2 _)

end Nullity.Tree
