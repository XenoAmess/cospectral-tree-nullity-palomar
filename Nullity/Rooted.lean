module

public import Nullity.Branches

@[expose] public section

namespace Nullity.Tree

private structure Branch (a u : Tree) (f : u.V → a.V) : Prop where
  inj : Function.Injective f
  root_edge : a.edge a.root (f u.root)
  avoid : ∀ i, f i ≠ a.root
  edges : ∀ i j, u.edge i j ↔ a.edge (f i) (f j)
  closed : ∀ i w, a.edge (f i) w → w ≠ a.root → ∃ j, f j = w

private theorem last_branch (a b : Tree) :
    Branch (a.link b) b (fun j => .inr j) := by
  refine ⟨Sum.inr_injective, ⟨rfl, rfl⟩, fun i => Sum.inr_ne_inl, fun i j => Iff.rfl, ?_⟩
  intro i w
  change a.V ⊕ b.V at w
  cases w with
  | inl x =>
    intro h hx
    exact (hx (congrArg Sum.inl h.1)).elim
  | inr y =>
    intro _ _
    exact ⟨y, rfl⟩

private theorem Branch.lift {a u : Tree} {f : u.V → a.V} (h : Branch a u f) (b : Tree) :
    Branch (a.link b) u (fun j => .inl (f j)) := by
  refine ⟨fun _ _ hxy => h.inj (Sum.inl.inj hxy), h.root_edge,
    fun i hi => h.avoid i (Sum.inl.inj hi), h.edges, ?_⟩
  intro i w
  change a.V ⊕ b.V at w
  cases w with
  | inl x =>
    intro he hx
    obtain ⟨j, hj⟩ := h.closed i x he fun h' => hx (congrArg Sum.inl h')
    exact ⟨j, congrArg Sum.inl hj⟩
  | inr y =>
    intro he
    exact (h.avoid i he.1).elim

private theorem branch_of_child {a u : Tree} (hu : u ∈ a.children) :
    ∃ f, Branch a u f := by
  induction a with
  | tip => simp [children] at hu
  | link a b ha _ =>
    simp only [children, Multiset.mem_add, Multiset.mem_singleton] at hu
    rcases hu with hu | rfl
    · obtain ⟨f, hf⟩ := ha hu
      exact ⟨_, hf.lift b⟩
    · exact ⟨_, last_branch a u⟩

private theorem branch_of_edge (a : Tree) (x : a.V) (he : a.edge a.root x) :
    ∃ u ∈ a.children, ∃ f, Branch a u f ∧ f u.root = x := by
  induction a with
  | tip => simp [edge] at he
  | link a b ha _ =>
    change a.V ⊕ b.V at x
    cases x with
    | inl i =>
      obtain ⟨u, hu, f, hf, hr⟩ := ha i he
      exact ⟨u, by simp [children, hu], _, hf.lift b, congrArg Sum.inl hr⟩
    | inr j =>
      exact ⟨b, by simp [children], _, last_branch a b, congrArg Sum.inr he.2.symm⟩

private theorem from_root (a : Tree) (p : a.V → Prop) (base : p a.root)
    (step : ∀ i j, p i → a.edge i j → p j) : ∀ i, p i := by
  induction a with
  | tip => exact fun _ => base
  | link a b ha hb =>
    have h : ∀ i, p (.inl i) :=
      ha (fun i => p (.inl i)) base (fun i j => step (.inl i) (.inl j))
    intro i
    change a.V ⊕ b.V at i
    cases i with
    | inl j => exact h j
    | inr j =>
      have hr : p (.inr b.root) := step _ _ base ⟨rfl, rfl⟩
      exact hb (fun i => p (.inr i)) hr (fun i j => step (.inr i) (.inr j)) j

private theorem image_branch {a b u v : Tree} {f : u.V → a.V} {g : v.V → b.V}
    (e : a.V ≃ b.V) (hr : e a.root = b.root)
    (he : ∀ i j, a.edge i j ↔ b.edge (e i) (e j))
    (hf : Branch a u f) (hg : Branch b v g) (h : g v.root = e (f u.root)) :
    ∀ i, ∃ j, g j = e (f i) := by
  refine from_root u (fun i => ∃ j, g j = e (f i)) ⟨v.root, h⟩ ?_
  intro i j hi hij
  obtain ⟨k, hk⟩ := hi
  apply hg.closed k
  · rw [hk]
    exact (he _ _).mp ((hf.edges _ _).mp hij)
  · intro hj
    exact hf.avoid j (e.injective (hj.trans hr.symm))

private theorem iso_of_branch {a b u v : Tree} {f : u.V → a.V} {g : v.V → b.V}
    (e : a.V ≃ b.V) (hr : e a.root = b.root)
    (he : ∀ i j, a.edge i j ↔ b.edge (e i) (e j))
    (hf : Branch a u f) (hg : Branch b v g) (h : g v.root = e (f u.root)) :
    RootIso u v := by
  have hi := image_branch e hr he hf hg h
  have hi' := image_branch e.symm (e.symm_apply_eq.mpr hr.symm)
    (fun i j => by simpa using (he (e.symm i) (e.symm j)).symm) hg hf (e.eq_symm_apply.mpr h.symm)
  choose p hp using hi
  choose r hr' using hi'
  have h₁ : Function.LeftInverse r p := by
    intro i
    apply hf.inj
    rw [hr', hp, e.symm_apply_apply]
  have h₂ : Function.RightInverse r p := by
    intro j
    apply hg.inj
    rw [hp, hr', e.apply_symm_apply]
  refine ⟨⟨p, r, h₁, h₂⟩, hg.inj ((hp u.root).trans h.symm), ?_⟩
  intro i j
  change u.edge i j ↔ v.edge (p i) (p j)
  rw [hf.edges, hg.edges, hp, hp, he]

theorem RootIso.child {a b u : Tree} (h : RootIso a b) (hu : u ∈ a.children) :
    ∃ v ∈ b.children, RootIso u v := by
  obtain ⟨e, hr, he⟩ := h
  obtain ⟨f, hf⟩ := branch_of_child hu
  have hm : b.edge b.root (e (f u.root)) := hr ▸ (he _ _).mp hf.root_edge
  obtain ⟨v, hv, g, hg, h⟩ := branch_of_edge b _ hm
  exact ⟨v, hv, iso_of_branch e hr he hf hg h⟩

end Nullity.Tree
