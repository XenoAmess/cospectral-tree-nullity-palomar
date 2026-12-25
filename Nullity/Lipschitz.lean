module

public import Nullity.Kernel
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section

namespace Nullity.Tree

variable (K : Type) [Field K] [DecidableEq K] [Fintype K]

private theorem dim_le (a : Tree) (i : a.V) (f g : a.V → K)
    (h : ∀ j, j ≠ i → f j = g j) : dim K a f ≤ dim K a g + 1 := by
  let U := LinearMap.ker (Matrix.toLin' (perturb a f))
  let V := LinearMap.ker (Matrix.toLin' (perturb a g))
  let p : (a.V → K) →ₗ[K] K := LinearMap.proj i

  have hinc : U ⊓ p.ker ≤ V := by
    intro x hx
    have hxi : x i = 0 := LinearMap.mem_ker.mp hx.2
    have hxU := LinearMap.mem_ker.mp hx.1
    apply LinearMap.mem_ker.mpr
    rw [← hxU]
    funext j
    simp only [perturb, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.add_mulVec,
      Pi.add_apply, Matrix.mulVec_diagonal]
    by_cases hj : j = i
    · simp [hj, hxi]
    · rw [h j hj]
  have hdim : Module.finrank K U ≤ Module.finrank K V + 1 := by
    have h₁ := Submodule.finrank_mono hinc
    have h₂ := (U ⊔ p.ker).finrank_le
    have h₃ := Submodule.finrank_sup_add_finrank_inf_eq U p.ker
    have h₄ := p.finrank_range_add_finrank_ker
    have h₅ := p.range.finrank_le
    rw [Module.finrank_self] at h₅
    omega
  unfold dim
  exact_mod_cast hdim

theorem dim_lipschitz (a : Tree) (i : a.V) (f g : a.V → K)
    (h : ∀ j, j ≠ i → f j = g j) : |dim K a f - dim K a g| ≤ 1 := by
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨dim_le K a i f g h, dim_le K a i g f (fun j hj => (h j hj).symm)⟩

end Nullity.Tree
