import GravityAction.Orbit
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
The orbit computation on the affine Einstein slice in Appendix B.
The self-dual Weyl matrix is complex, but the six-form and its
contraction rank are real. No generic rank hypothesis is required.
-/
noncomputable section
namespace GravityAction.WeylOrbit
open Matrix Module Polynomial Filter Topology

abbrev Weyl := Fin 5 → ℂ
abbrev Generator := Fin 3 → ℂ
abbrev Form := Weyl [⋀^Fin 6]→ₗ[ℝ] ℝ

def tensor (z : Weyl) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![z 0,z 2,z 3; z 2,z 1,z 4; z 3,z 4,-z 0-z 1]

def skew (p : Generator) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0,p 0,p 1; -p 0,0,p 2; -p 1,-p 2,0]

def tangent {R : Type*} [CommRing R] (z : Fin 5 → R) : Matrix (Fin 5) (Fin 3) R :=
  !![2*z 2,2*z 3,0; -2*z 2,0,2*z 4;
     z 1-z 0,z 4,z 3; z 4,-2*z 0-z 1,-z 2; -z 3,-z 2,-z 0-2*z 1]

def orbit (z : Weyl) : Generator →ₗ[ℝ] Weyl :=
  (tangent z).mulVecLin.restrictScalars ℝ

theorem commutator (z : Weyl) (p : Generator) :
    tensor (orbit z p) = skew p * tensor z - tensor z * skew p := by
  change tensor ((tangent z).mulVec p) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tensor,tangent,skew,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ] <;> ring

def minor {R : Type*} [CommRing R] (z : Fin 5 → R) :=
  (tangent z).submatrix (![2,3,4] : Fin 3 → Fin 5) id

def diagonal : Weyl := ![1,2,0,0,0]

theorem example_det : (minor diagonal).det = 20 := by
  rw [Matrix.det_fin_three]
  norm_num [minor,tangent,diagonal]

theorem full_rank {z : Weyl} (hz : (minor z).det ≠ 0) :
    finrank ℝ (LinearMap.range (orbit z)) = 6 := by
  have hi : Function.Injective (orbit z) := by
    intro x y he
    apply Matrix.mulVec_injective_of_isUnit (A := minor z) (by rwa [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero])
    ext i
    exact congrFun he (![2,3,4] i)
  rw [← (LinearEquiv.ofInjective _ hi).finrank_eq]
  simp [Generator,finrank_pi_fintype,Complex.finrank_real_complex]

def line (z : Weyl) (i : Fin 5) : ℂ[X] := C (z i) + X * C (diagonal i - z i)

theorem determinant (z : Weyl) (t : ℂ) :
    ((minor (line z)).det).eval t = (minor (z + t • (diagonal - z))).det := by
  rw [Matrix.det_fin_three,Matrix.det_fin_three]
  simp [minor,tangent,line]

theorem nearby (U : Set Weyl) (ho : IsOpen U) (z : Weyl) (hz : z ∈ U) :
    ∃ x ∈ U, (minor x).det ≠ 0 := by
  let P := (minor (line z)).det
  have hn : P ≠ 0 := by
    intro he
    have hh := determinant z 1
    rw [show (minor (line z)).det = 0 from he,eval_zero] at hh
    norm_num [add_comm z,example_det] at hh
  have hr : ∀ᶠ t in 𝓝[≠] (0:ℂ), ¬P.IsRoot t :=
    (nhdsNE_le_cofinite 0) (Polynomial.finite_setOfPred_isRoot hn).compl_mem_cofinite
  let f (t : ℂ) := z + t • (diagonal - z)
  have hc : Continuous f := by unfold f; fun_prop
  have hv : f 0 ∈ U := by simpa [f]
  obtain ⟨t,ht,hn'⟩ := ((hc.continuousWithinAt (x := 0)).eventually (ho.mem_nhds hv)).and hr |>.exists
  exact ⟨f t,ht,by unfold f; rw [← determinant]; exact hn'⟩

/-- After restriction to fixed Ricci, a continuous horizontal six-form
is zero. Real and imaginary generator entries describe the two real
kinds of infinitesimal Lorentz motion in self-dual coordinates. -/
theorem restriction (F : Weyl → Form) (hc : ∀ v, Continuous (fun z => F z v))
    (h : ∀ z p, (F z).curryLeft (orbit z p) = 0) (z : Weyl) : F z = 0 := by
  apply AlternatingMap.ext
  intro v
  change F z v = 0
  by_contra hn
  obtain ⟨x,hx,hd⟩ := nearby {x | F x v ≠ 0} (isOpen_ne_fun (hc v) continuous_const) z hn
  have hh : F x = 0 := by
    apply Orbit.sixZero (F x) (LinearMap.range (orbit x))
    · rintro _ ⟨p,rfl⟩
      exact h x p
    · rw [full_rank hd]
      simp [Weyl,finrank_pi_fintype,Complex.finrank_real_complex]
  exact hx (by rw [hh]; rfl)


end GravityAction.WeylOrbit
