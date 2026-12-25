module

public import Nullity.Branches
public import Nullity.Spectrum

@[expose] public section

namespace Nullity.Tree

theorem Iso.refl (a : Tree) : Iso a a :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

theorem Iso.symm {a b : Tree} (h : Iso a b) : Iso b a := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun i j => by simpa using (he (e.symm i) (e.symm j)).symm⟩

theorem Iso.trans {a b c : Tree} (h : Iso a b) (g : Iso b c) : Iso a c := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := g
  exact ⟨e.trans f, fun i j => (he i j).trans (hf (e i) (e j))⟩

private theorem common_root {ι : Type} (T : ι → Tree) {a b : Tree} {i j : ι}
    (e : a.V ≃ (T i).V) (f : b.V ≃ (T j).V)
    (he : ∀ x y, a.edge x y ↔ (T i).edge (e x) (e y))
    (hf : ∀ x y, b.edge x y ↔ (T j).edge (f x) (f y))
    (h : (⟨i, e a.root⟩ : Σ k, (T k).V) = ⟨j, f b.root⟩) : RootIso a b := by
  obtain ⟨rfl, hv⟩ := Sigma.mk.inj h
  refine ⟨e.trans f.symm, f.symm_apply_eq.mpr (eq_of_heq hv), ?_⟩
  intro x y
  simpa using (he x y).trans (by
    simpa using (hf (f.symm (e x)) (f.symm (e y))).symm :
      (T i).edge (e x) (e y) ↔ b.edge (f.symm (e x)) (f.symm (e y)))

theorem many_unrooted {ι : Type} [Fintype ι] (T : ι → Tree) (n : ℕ)
    (hsize : ∀ i, (T i).size = n)
    (hroot : ∀ i j, RootIso (T i) (T j) → i = j) :
    ∃ s : Finset ι, Fintype.card ι ≤ n * s.card ∧
      ∀ i ∈ s, ∀ j ∈ s, Iso (T i) (T j) → i = j := by
  classical
  let S : Setoid ι := ⟨fun i j => Iso (T i) (T j),
    ⟨fun i => Iso.refl (T i), fun h => Iso.symm h, fun h g => Iso.trans h g⟩⟩
  let repr := fun i => (Quotient.mk S i).out
  let s := Finset.univ.image repr
  have mem : ∀ i, repr i ∈ s := fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let r : ι → s := fun i => ⟨repr i, mem i⟩
  have hrepr : ∀ i, Iso (T i) (T (r i)) := fun i =>
    Iso.symm (Quotient.mk_out (s := S) i)
  unfold Iso at hrepr
  choose e he using hrepr
  let encode : ι → Σ k : s, (T k).V := fun i => ⟨r i, e i (T i).root⟩
  have hinj : Function.Injective encode := by
    intro i j h
    apply hroot
    exact common_root (fun k : s => T k) (e i) (e j) (he i) (he j) h
  refine ⟨s, ?_, ?_⟩
  · have h := Fintype.card_le_of_injective encode hinj
    rw [Fintype.card_sigma] at h
    simpa [card_V, hsize, mul_comm] using h
  · intro i hi j hj h
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj
    have hq : Quotient.mk S (repr x) = Quotient.mk S (repr y) := Quotient.sound h
    unfold repr at hq ⊢
    rw [Quotient.out_eq, Quotient.out_eq] at hq
    exact congrArg Quotient.out hq

end Nullity.Tree
