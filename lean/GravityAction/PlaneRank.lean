import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import GravityAction.Rotations
import Mathlib.Tactic.FinCases
import GravityAction.Polarization
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.LinearAlgebra.Matrix.Block

/-!
Genericity in the last step of Section 5. The ten tests on four planes
give a triangular matrix at the displayed example. The Frames module combines
this determinant with the hyperplane conditions.
-/
noncomputable section
namespace GravityAction.PlaneRank
open Rotations Polarization

abbrev Test := Fin 10
abbrev Frames (R : Type) := Fin 8 → Coord → R

def samples {R : Type} [Add R] (p : Frames R) : Test → Coord → R :=
  ![p 0,p 1,p 2,p 3,p 0+p 1,p 2+p 3,p 4,p 5,p 6,p 7]

def pairs : Test → Coord × Coord :=
  ![(0,0),(1,1),(2,2),(3,3),(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]

def design {R : Type} [CommRing R] (p : Frames R) : Matrix Test Test R :=
  Matrix.of fun i j => samples p i (pairs j).1 * samples p i (pairs j).2

def exampleFrames : Frames ℝ :=
  ![e 0,e 1,e 2,e 3,e 0+e 2,e 1+e 3,e 0+e 3,e 1+e 2]

set_option maxHeartbeats 1300000 in
theorem example_det : (design exampleFrames).det = 1 := by
  have ht : (design exampleFrames).IsLowerTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | (exfalso; exact (by decide : ¬_) h) |
      simp (config := {decide := true}) [design,samples,pairs,exampleFrames,e]
  have hd (i : Test) : design exampleFrames i i = 1 := by
    fin_cases i <;> simp (config := {decide := true}) [design,samples,pairs,exampleFrames,e]
  rw [Matrix.det_of_isLowerTriangular _ ht]
  exact Finset.prod_eq_one fun i _ => hd i

def coeff (B : Pairing Vec) : Test → ℝ :=
  let b i j := B (e i) (e j)
  ![b 0 0,b 1 1,b 2 2,b 3 3,b 0 1+b 1 0,b 2 3+b 3 2,
    b 0 2+b 2 0,b 1 3+b 3 1,b 0 3+b 3 0,b 1 2+b 2 1]

theorem expand (B : Pairing Vec) (x : Vec) :
    (∑ j : Test, (x (pairs j).1 * x (pairs j).2) * coeff B j) = B x x := by
  have he : x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 + x 3 • e 3 := by
    funext j
    fin_cases j <;> simp [e]
  conv_rhs => rw [he]
  simp [Test,Fin.sum_univ_succ,pairs,coeff,map_add,map_smul]
  ring

theorem determine (p : Frames ℝ) (hp : (design p).det ≠ 0) (B : Pairing Vec)
    (hz : ∀ i, B (samples p i) (samples p i) = 0) (x : Vec) : B x x = 0 := by
  have h : (design p).mulVec (coeff B) = 0 := by
    funext i
    exact (expand B (samples p i)).trans (hz i)
  have hc := Matrix.eq_zero_of_mulVec_eq_zero hp h
  rw [← expand,hc]
  simp

end GravityAction.PlaneRank
