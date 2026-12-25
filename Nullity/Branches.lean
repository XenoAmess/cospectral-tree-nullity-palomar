module

public import Nullity.Tree

@[expose] public section

namespace Nullity.Tree

theorem RootIso.symm {a b : Tree} (h : RootIso a b) : RootIso b a := by
  obtain ⟨e, hr, he⟩ := h
  exact ⟨e.symm, e.symm_apply_eq.mpr hr.symm, fun i j => by
    simpa using (he (e.symm i) (e.symm j)).symm⟩

theorem card_vertices (a : Tree) : Fintype.card a.V = a.size := by
  induction a with
  | tip => exact Fintype.card_unit
  | link a b ha hb =>
    change Fintype.card (a.V ⊕ b.V) = a.size + b.size
    rw [Fintype.card_sum, ha, hb]

theorem RootIso.size_eq {a b : Tree} (h : RootIso a b) : a.size = b.size := by
  obtain ⟨e, _⟩ := h
  rw [← card_vertices, ← card_vertices, Fintype.card_congr e]

end Nullity.Tree
