import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The two curvature witnesses of the article. The linear maps are the
transposes of the displayed row conventions. The curvature variation formulas
are evaluated separately in the exact arithmetic companion. -/
namespace GravityAction.Witness

/-- Principal variations at the specified timelike covector, ordered by scalar.
    The input coordinates are (S11,S22,S33,S12,S13,S23). -/
noncomputable def ricciFourth (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![8 * x 0 - 8 * x 1 + 16 * x 3,
    8 * x 0 - 8 * x 1,
    -2 * x 0 - 2 * x 1 - 2 * x 2,
    -2 * x 0 - 6 * x 1 - 10 * x 2,
    -27 * x 0 - 75 * x 1 - 147 * x 2 + 6 * x 3 + 6 * x 4 + 6 * x 5,
    -48 * x 0 - 424 * x 1 - 1280 * x 2 + 48 * x 3 + 64 * x 4 + 80 * x 5]

/-- A right inverse over the real numbers. -/
theorem ricciFourth_onto : Function.Surjective ricciFourth := by
  intro y
  refine ⟨![1/24 * y 1 - 5/12 * y 2 + 1/12 * y 3,
    -1/12 * y 1 - 5/12 * y 2 + 1/12 * y 3,
    1/24 * y 1 + 1/3 * y 2 - 1/6 * y 3,
    1/16 * y 0 - 1/16 * y 1,
    -1/8 * y 0 - 7/24 * y 1 - 215/24 * y 2 - 59/24 * y 3 + 5/6 * y 4 - 1/16 * y 5,
    1/16 * y 0 + 25/48 * y 1 + 241/24 * y 2 - 5/24 * y 3 - 2/3 * y 4 + 1/16 * y 5], ?_⟩
  funext i
  fin_cases i <;> simp [ricciFourth] <;> ring

/-- Principal variations at the specified timelike covector, ordered by scalar.
    The input coordinates are (S11,S22,S33,S12,S13,S23). -/
noncomputable def weylThird (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![8 * x 0 - 8 * x 1 + 16 * x 3 + 16 * x 4,
    8 * x 0 - 8 * x 1,
    -2 * x 0 - 2 * x 1 - 2 * x 2,
    -2 * x 0 - 6 * x 1 - 10 * x 2,
    -27 * x 0 - 75 * x 1 - 147 * x 2 + 6 * x 3 + 6 * x 4 + 6 * x 5,
    -2 * x 0 + x 1 + x 2 - 6 * x 4 - 6 * x 5]

/-- A right inverse over the real numbers. -/
theorem weylThird_onto : Function.Surjective weylThird := by
  intro y
  refine ⟨![1/24 * y 1 - 5/12 * y 2 + 1/12 * y 3,
    -1/12 * y 1 - 5/12 * y 2 + 1/12 * y 3,
    1/24 * y 1 + 1/3 * y 2 - 1/6 * y 3,
    3/16 * y 1 + 23/24 * y 2 - 21/8 * y 3 + 1/6 * y 4 + 1/6 * y 5,
    1/16 * y 0 - 1/4 * y 1 - 23/24 * y 2 + 21/8 * y 3 - 1/6 * y 4 - 1/6 * y 5,
    -1/16 * y 0 + 11/48 * y 1 + 13/12 * y 2 - 8/3 * y 3 + 1/6 * y 4], ?_⟩
  funext i
  fin_cases i <;> simp [weylThird] <;> ring

end GravityAction.Witness
