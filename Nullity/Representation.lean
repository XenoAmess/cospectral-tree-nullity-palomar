module

public import Nullity.Spectrum

@[expose] public section

noncomputable section

namespace Nullity.Tree

open SimpleGraph

open scoped Classical

private theorem componentTree {α : Type} {G H : SimpleGraph α} (h : G.IsTree) (hle : H ≤ G)
    (r : α) : (G.induce (H.connectedComponentMk r).supp).IsTree := by
  refine ⟨Connected.mono ?_ (H.connectedComponentMk r).connected_toSimpleGraph,
    h.isAcyclic.induce _⟩
  exact fun _ _ ha => hle ha

private theorem split_bridge {α : Type} {G : SimpleGraph α} (h : G.IsTree) {r t : α}
    (ht : G.Adj r t) :
    ∃ S : Set α, r ∈ S ∧ t ∉ S ∧ (G.induce S).IsTree ∧ (G.induce Sᶜ).IsTree ∧
      ∀ x ∈ S, ∀ y ∉ S, G.Adj x y ↔ x = r ∧ y = t := by
  let H := G.deleteEdges {s(r,t)}
  have hn : ¬H.Reachable r t :=
    isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h.isAcyclic ht)
  let S := (H.connectedComponentMk r).supp
  have mem (v x : α) : x ∈ (H.connectedComponentMk v).supp ↔ H.Reachable x v :=
    (ConnectedComponent.mem_supp_iff _ _).trans ConnectedComponent.eq
  have cover (x : α) : H.Reachable x r ∨ H.Reachable x t := by
    have path := (reachable_iff_reflTransGen r x).mp (h.connected.preconnected r x)
    induction path with
    | refl => exact Or.inl (Reachable.refl _)
    | @tail a b _ hab ih =>
      by_cases he : s(a,b) = s(r,t)
      · rcases Sym2.eq_iff.mp he with ⟨_,rfl⟩ | ⟨_,rfl⟩
        · exact Or.inr (Reachable.refl _)
        · exact Or.inl (Reachable.refl _)
      · have hb : H.Reachable b a := (deleteEdges_adj.mpr ⟨hab,he⟩).symm.reachable
        exact ih.imp hb.trans hb.trans
  have hc : Sᶜ = (H.connectedComponentMk t).supp := by
    ext x
    change x ∉ (H.connectedComponentMk r).supp ↔ _
    rw [mem,mem]
    exact ⟨fun n => (cover x).resolve_left n, fun ht' hr => hn (hr.symm.trans ht')⟩
  have hr : r ∈ S := (mem _ _).mpr (.refl _)
  have hnt : t ∉ S := fun x => hn ((mem _ _).mp x).symm
  have hle : H ≤ G := deleteEdges_le _
  refine ⟨S, hr, hnt, componentTree h hle r, hc.symm ▸ componentTree h hle t, ?_⟩
  intro x hx y hy
  constructor
  · intro hxy
    by_cases he : s(x,y) = s(r,t)
    · exact (Sym2.eq_iff.mp he).resolve_right (fun hs => hy (hs.2.symm ▸ hr))
    · have ha : H.Adj x y := deleteEdges_adj.mpr ⟨hxy,he⟩
      exact (hy ((mem _ _).mpr (ha.symm.reachable.trans ((mem _ _).mp hx)))).elim
  · rintro ⟨rfl,rfl⟩
    exact ht

private theorem smaller {α : Type} [Fintype α] (S : Set α) [Fintype S] (x : α)
    (hx : x ∉ S) : Fintype.card S < Fintype.card α := by
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro h
  obtain ⟨y, rfl⟩ := h x
  exact hx y.property

theorem represent {α : Type} [Fintype α] (G : SimpleGraph α) (h : G.IsTree) (r : α) :
    ∃ a : Tree, ∃ e : a.V ≃ α, e a.root = r ∧
      ∀ x y, a.edge x y ↔ G.Adj (e x) (e y) := by
  generalize hn : Fintype.card α = n
  induction n using Nat.strong_induction_on generalizing α with
  | ind n ih =>
    rcases subsingleton_or_nontrivial α with hα | hα
    · let _ : Unique α := ⟨⟨r⟩,fun _ => Subsingleton.elim _ _⟩
      refine ⟨tip, Equiv.ofUnique Unit α, Subsingleton.elim _ _, fun x y => ?_⟩
      exact iff_of_false id (fun e => e.ne (Subsingleton.elim _ _))
    obtain ⟨t,ht⟩ := h.connected.preconnected.exists_adj_of_nontrivial r
    obtain ⟨S,hr,hs,hA,hB,hcross⟩ := split_bridge h ht
    have hsc : r ∉ Sᶜ := fun e => e hr
    obtain ⟨a,e,er,ea⟩ := ih _ ((smaller S t hs).trans_eq hn) _ hA ⟨r,hr⟩ rfl
    obtain ⟨b,f,ft,fb⟩ := ih _ ((smaller Sᶜ r hsc).trans_eq hn) _ hB ⟨t,hs⟩ rfl
    let E : (link a b).V ≃ α :=
      (Equiv.sumCongr e f).trans (Equiv.Set.sumCompl S)
    refine ⟨link a b, E, ?_, ?_⟩
    · change (e a.root).val = r
      exact congrArg Subtype.val er
    have cross (x : a.V) (y : b.V) :
        x = a.root ∧ y = b.root ↔ G.Adj (e x) (f y) := by
      rw [hcross _ (e x).property _ (f y).property]
      have ex : (e x).val = r ↔ x = a.root :=
        (Subtype.val_injective.eq_iff (a := e x) (b := (⟨r,hr⟩ : S))).trans
          (by rw [← er, EmbeddingLike.apply_eq_iff_eq])
      have fy : (f y).val = t ↔ y = b.root :=
        (Subtype.val_injective.eq_iff (a := f y) (b := (⟨t,hs⟩ : ↥(Sᶜ)))).trans
          (by rw [← ft, EmbeddingLike.apply_eq_iff_eq])
      rw [ex,fy]
    intro x y
    change a.V ⊕ b.V at x y
    cases x <;> cases y
    · exact ea _ _
    · exact cross _ _
    · rw [SimpleGraph.adj_comm]
      exact cross _ _
    · exact fb _ _

end Nullity.Tree
