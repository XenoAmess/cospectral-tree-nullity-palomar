module

public import Nullity.Multiplicity
public import Nullity.Limbs

@[expose] public section

noncomputable section

namespace Nullity.Tree

@[instance_reducible] private def decEdge : (a : Tree) → DecidableRel a.edge
  | tip => fun _ _ => isFalse id
  | link a b => fun x y => match (x : a.V ⊕ b.V), (y : a.V ⊕ b.V) with
    | .inl i, .inl j => decEdge a i j
    | .inr i, .inr j => decEdge b i j
    | .inl i, .inr j => inferInstanceAs (Decidable (i = a.root ∧ j = b.root))
    | .inr j, .inl i => inferInstanceAs (Decidable (i = a.root ∧ j = b.root))

attribute [local instance] decEdge

local instance : DecidableRel schFigure := by
  intro u v
  unfold schFigure extraEdge pathEdge
  infer_instance

local instance : DecidableRel twinFigure := by
  intro u v
  unfold twinFigure extraEdge pathEdge
  infer_instance

private def correct {a : Tree} {n : ℕ} (g : Fin n → Fin n → Prop) (f : a.V → Fin n) :=
  (∀ x y, f x = f y → x = y) ∧ (∀ x y, a.edge x y ↔ g (f x) (f y))

private local instance {a : Tree} {n : ℕ} (g : Fin n → Fin n → Prop) [DecidableRel g]
    (f : a.V → Fin n) : Decidable (correct (a := a) g f) := by
  unfold correct
  infer_instance

private def test {a : Tree} {n : ℕ} (g : Fin n → Fin n → Prop) [DecidableRel g]
    (f : a.V → Fin n) : Bool := decide (correct (a := a) g f)

private theorem labelling {a : Tree} {n i : ℕ} {g : Fin n → Fin n → Prop}
    [DecidableRel g] (f : a.V → Fin n) (hs : a.size = n) (hr : (f a.root).val + 1 = i)
    (ht : test (a := a) g f = true) :
    ∃ e : a.V ≃ Fin n, (e a.root).val + 1 = i ∧ ∀ x y, a.edge x y ↔ g (e x) (e y) :=
  let h : correct (a := a) g f := of_decide_eq_true ht
  ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun {x y} => h.1 x y, by rw [card_vertices, hs, Fintype.card_fin]⟩), hr, h.2⟩

set_option maxHeartbeats 3500000

theorem sch_figure (b : Bool) :
    ∃ e : (sch b).V ≃ Fin 9, (e (sch b).root).val + 1 = (if b then 4 else 7) ∧
    ∀ x y, (sch b).edge x y ↔ schFigure (e x) (e y) := by
  cases b
  · refine labelling ((Sum.elim (Sum.elim (fun _ : Unit => 6) (fun _ : Unit => 7)) (Sum.elim (Sum.elim (fun _ : Unit => 5) (fun _ : Unit => 8)) (Sum.elim (fun _ : Unit => 4) (Sum.elim (fun _ : Unit => 3) (Sum.elim (fun _ : Unit => 2) (Sum.elim (fun _ : Unit => 1) (fun _ : Unit => 0))))))) : _ → Fin 9) rfl rfl ?_
    · rfl
  · refine labelling ((Sum.elim (Sum.elim (fun _ : Unit => 3) (Sum.elim (fun _ : Unit => 2) (Sum.elim (fun _ : Unit => 1) (fun _ : Unit => 0)))) (Sum.elim (fun _ : Unit => 4) (Sum.elim (Sum.elim (fun _ : Unit => 5) (fun _ : Unit => 8)) (Sum.elim (fun _ : Unit => 6) (fun _ : Unit => 7))))) : _ → Fin 9) rfl rfl ?_
    · rfl

theorem twin_figure (b : Bool) :
    ∃ e : (twin b).V ≃ Fin 11, (e (twin b).root).val + 1 = (if b then 3 else 6) ∧
    ∀ x y, (twin b).edge x y ↔ twinFigure (e x) (e y) := by
  cases b
  · refine labelling ((Sum.elim (Sum.elim (fun _ : Unit => 5) (Sum.elim (fun _ : Unit => 6) (Sum.elim (fun _ : Unit => 7) (fun _ : Unit => 8)))) (Sum.elim (Sum.elim (fun _ : Unit => 4) (fun _ : Unit => 10)) (Sum.elim (fun _ : Unit => 3) (Sum.elim (fun _ : Unit => 2) (Sum.elim (Sum.elim (fun _ : Unit => 1) (fun _ : Unit => 0)) (fun _ : Unit => 9)))))) : _ → Fin 11) rfl rfl ?_
    · rfl
  · refine labelling ((Sum.elim (Sum.elim (fun _ : Unit => 2) (Sum.elim (Sum.elim (fun _ : Unit => 1) (fun _ : Unit => 0)) (fun _ : Unit => 9))) (Sum.elim (fun _ : Unit => 3) (Sum.elim (Sum.elim (fun _ : Unit => 4) (fun _ : Unit => 10)) (Sum.elim (fun _ : Unit => 5) (Sum.elim (fun _ : Unit => 6) (Sum.elim (fun _ : Unit => 7) (fun _ : Unit => 8))))))) : _ → Fin 11) rfl rfl ?_
    · rfl

theorem same_unrooted : Iso (sch false) (sch true) ∧ Iso (twin false) (twin true) := by
  constructor
  · obtain ⟨e,_,he⟩ := sch_figure false
    obtain ⟨f,_,hf⟩ := sch_figure true
    refine ⟨e.trans f.symm, fun x y => ?_⟩
    simp only [he, hf, Equiv.trans_apply, Equiv.apply_symm_apply]
  · obtain ⟨e,_,he⟩ := twin_figure false
    obtain ⟨f,_,hf⟩ := twin_figure true
    refine ⟨e.trans f.symm, fun x y => ?_⟩
    simp only [he, hf, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem sch_deletion_distinct : ¬deletedIso schFigure 6 3 := by
  rintro ⟨e,hr,he⟩
  have h0 : ∀ x : Fin 9, x ≠ 6 → ¬schFigure 7 x := by decide
  have h1 : ∀ x : Fin 9, x ≠ 3 → ∃ y, y ≠ 3 ∧ schFigure x y := by decide
  have hn : (7 : Fin 9) ≠ 6 := by decide
  obtain ⟨y,hy,hey⟩ := h1 (e 7) (hr ▸ e.injective.ne hn)
  obtain ⟨x,rfl⟩ := e.surjective y
  have hx : x ≠ 6 := fun h => hy ((congrArg e h).trans hr)
  exact h0 x hx ((he _ _ hn hx).mpr hey)

theorem twin_deletion_equivalent : deletedIso twinFigure 5 2 := by
  let p : Fin 11 → Fin 11 := fun i =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 5
    | 3 => 6
    | 4 => 7
    | 5 => 2
    | 6 => 0
    | 7 => 1
    | 8 => 9
    | 9 => 10
    | _ => 8
  have hin : ∀ i j, p i = p j → i = j := by unfold p; decide
  have hb := (Fintype.bijective_iff_injective_and_card p).mpr ⟨fun {i j} => hin i j, rfl⟩
  refine ⟨Equiv.ofBijective p hb, rfl, ?_⟩
  change ∀ x y, x ≠ 5 → y ≠ 5 → (twinFigure x y ↔ twinFigure (p x) (p y))
  unfold p
  decide

end Nullity.Tree
