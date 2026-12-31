import GravityAction.Curvature

/-!
The six infinitesimal rotations of a diagonal, nondegenerate four-metric.
Their actions are computed on exterior squares and then on symmetric products.
-/
noncomputable section
namespace GravityAction.Rotations
open Axes Curvature Finset

abbrev Coord := Fin 4
abbrev Vec := Coord → ℝ

def ends (x : Face) : Coord × Coord :=
  if x.2 then ((x.1+1).succ,(x.1+2).succ) else (0,x.1.succ)

def e (j : Coord) : Vec := Pi.single j 1

def wedge (v u : Vec) : Biv :=
  fun x => v (ends x).1 * u (ends x).2 - v (ends x).2 * u (ends x).1

def ratio (g : Vec) : Weight :=
  fun i k => g (ends (i,k)).2 / g (ends (i,k)).1

def metric (g x y : Vec) : ℝ := ∑ j, g j * x j * y j

def Skew (g : Vec) (J : Vec →ₗ[ℝ] Vec) : Prop :=
  ∀ x y, metric g (J x) y + metric g x (J y) = 0

def rotate (w : Weight) (i : Axis) (k : Bool) : Vec →ₗ[ℝ] Vec :=
  let p := (ends (i,k)).1
  let q := (ends (i,k)).2
  (LinearMap.proj p).smulRight (e q) - w i k • (LinearMap.proj q).smulRight (e p)

theorem rotate_apply (w : Weight) (i : Axis) (k : Bool) (x : Vec) (j : Coord) :
    rotate w i k x j = x (ends (i,k)).1 * e (ends (i,k)).2 j -
      w i k * (x (ends (i,k)).2 * e (ends (i,k)).1 j) := rfl

theorem rotate_skew {g : Vec} (hg : ∀ j, g j ≠ 0) (i : Axis) (k : Bool) :
    Skew g (rotate (ratio g) i k) := by
  intro x y
  simp [metric,rotate_apply,e,Pi.single_apply,ratio,mul_sub,sub_mul,sum_sub_distrib,
    mul_ite,ite_mul]
  have hp := hg (ends (i,k)).1
  field_simp [hp]
  ring

/-- Derivative of the exterior square on each coordinate bivector. -/
def action (J : Vec →ₗ[ℝ] Vec) (x : Face) : Biv :=
  wedge (J (e (ends x).1)) (e (ends x).2) + wedge (e (ends x).1) (J (e (ends x).2))

set_option maxHeartbeats 4800000 in
theorem action_rotate (w : Weight) (i : Axis) (k : Bool) (x : Face) :
    action (rotate w i k) x = (turn w i k x).1 • Pi.single (turn w i k x).2 1 := by
  rcases x with ⟨j,l⟩
  funext z
  rcases z with ⟨m,n⟩
  fin_cases i <;> cases k <;> fin_cases j <;> cases l <;> fin_cases m <;> cases n <;>
    simp (config := {decide := true}) [action,wedge,rotate_apply,e,turn,ends]

/-- The selected orientation makes all three complementary pairings positive. -/
theorem wedge_basis (x : Face) : wedge (e (ends x).1) (e (ends x).2) = Pi.single x 1 := by
  rcases x with ⟨i,k⟩
  funext y
  rcases y with ⟨j,l⟩
  fin_cases i <;> cases k <;> fin_cases j <;> cases l <;>
    simp (config := {decide := true}) [wedge,e,ends]

end GravityAction.Rotations
