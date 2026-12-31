import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
The real rotation calculation in the rest frame of Theorem 8.
A quarter turn, a cyclic permutation and one rational rotation suffice.
No irreducible-representation classification is assumed.
-/
noncomputable section
namespace GravityAction.Spatial
open Matrix
abbrev Axis := Fin 3
abbrev Mat := Matrix Axis Axis ℝ
abbrev Response := Mat →ₗ[ℝ] Mat

def axis (i : Axis) : Mat := Matrix.single i i 1
def edge (i j : Axis) : Mat := Matrix.single i j 1 + Matrix.single j i 1

def quarter : Mat := !![1,0,0; 0,0,-1; 0,1,0]
def cycle : Mat := !![0,0,1; 1,0,0; 0,1,0]
def tilt : Mat := !![3/5,-4/5,0; 4/5,3/5,0; 0,0,1]

def Proper (R : Mat) : Prop := Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧ R.det = 1

def act (R B : Mat) : Mat := R * B * Rᵀ

def Covariant (F : Response) : Prop :=
  ∀ R, Proper R → ∀ A : Mat, A.IsSymm → F (act R A) = act R (F A)

theorem rotations : Proper quarter ∧ Proper cycle ∧ Proper tilt := by
  have hh (R : Mat) (h : R = quarter ∨ R = cycle ∨ R = tilt) : Proper R := by
    rcases h with rfl|rfl|rfl <;> refine ⟨?_,?_,?_⟩
    all_goals first
      | (rw [Matrix.det_fin_three]; norm_num [quarter,cycle,tilt])
      | (ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [Matrix.mul_apply,Axis,Fin.sum_univ_succ,quarter,cycle,tilt,Matrix.one_apply])
  exact ⟨hh _ (.inl rfl),hh _ (.inr (.inl rfl)),hh _ (.inr (.inr rfl))⟩

theorem axis_sym (i : Axis) : (axis i).IsSymm := by
  simp [axis,Matrix.IsSymm]

theorem edge_sym (i j : Axis) : (edge i j).IsSymm := by
  simp [edge,Matrix.IsSymm,add_comm]

theorem quarter_fixed : act quarter (axis 0) = axis 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [act,quarter,axis,Matrix.mul_apply,Fin.sum_univ_succ,Axis,Matrix.single_apply,Matrix.vecMul,dotProduct]

theorem cycle_action : act cycle (axis 0) = axis 1 ∧ act cycle (axis 1) = axis 2 ∧
    act cycle (edge 0 1) = edge 1 2 ∧ act cycle (edge 1 2) = edge 2 0 := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [act,cycle,axis,edge,Matrix.mul_apply,Fin.sum_univ_succ,Axis,Matrix.single_apply,Matrix.vecMul,dotProduct]

theorem tilt_action :
    act tilt (axis 0) = (9/25:ℝ) • axis 0 + (16/25:ℝ) • axis 1 + (12/25:ℝ) • edge 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [act,tilt,axis,edge,Matrix.mul_apply,Fin.sum_univ_succ,Axis,Matrix.single_apply,Matrix.vecMul,dotProduct]

end GravityAction.Spatial
