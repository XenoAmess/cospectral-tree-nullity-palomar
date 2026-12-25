module

public import Nullity.Tree

@[expose] public section

noncomputable section

namespace Nullity.Tree

open Polynomial

theorem sch_size (b : Bool) : (sch b).size = 9 := by cases b <;> rfl

theorem twin_size (b : Bool) : (twin b).size = 11 := by cases b <;> rfl

theorem cell_size (b d : Bool) : (cell b d).size = 21 := by cases b <;> cases d <;> rfl

set_option maxHeartbeats 4000000

theorem sch_spec : (sch true).spec = (sch false).spec := by
  simp only [sch, path, spec, Prod.mk.injEq]
  constructor <;> ring

theorem twin_spec : (twin true).spec = (twin false).spec := by
  simp only [twin, path, spec, Prod.mk.injEq]
  constructor <;> ring

theorem sch_law (q : ℤ) :
    (law q (sch true)).1 = (law q (sch false)).1 ∧
    (law q (sch true)).2 - (law q (sch false)).2 = -C (factor q) * X := by
  simp only [sch, path, law, factor, map_mul, map_pow, map_sub, map_add, map_one]
  constructor <;> ring

theorem twin_law (q : ℤ) : law q (twin true) = law q (twin false) := by
  simp only [twin, path, law, Prod.mk.injEq]
  constructor <;> ring

end Nullity.Tree
