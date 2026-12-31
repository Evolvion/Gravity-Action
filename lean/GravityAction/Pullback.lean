import GravityAction.Homotopy
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
Regularity and exterior differentiation of a parameter-dependent
pullback. The regularity proof reconstructs each form from its contractions.
-/
noncomputable section
namespace GravityAction.Pullback
open ContinuousAlternatingMap Homotopy

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem tests [FiniteDimensional ℝ V] {B : E → Form V n}
    (h : ∀ v, ContDiff ℝ 1 (fun z => B z v)) : ContDiff ℝ 1 B := by
  induction n with
  | zero =>
    let L := constOfIsEmptyLIE ℝ V ℝ (Fin 0)
    have he : B = L ∘ fun z => B z 0 := by
      ext z v
      change B z v = B z 0
      rw [Subsingleton.elim v 0]
    rw [he]
    exact L.toContinuousLinearEquiv.contDiff.comp (h 0)
  | succ n ih =>
    have hc : ContDiff ℝ 1 (fun z => (B z).curryLeft) := by
      apply contDiff_clm_apply_iff.mpr
      intro x
      exact ih (fun v => h (Fin.cons x v))
    let L := alternatizeUncurryFinCLM ℝ V ℝ (n := n)
    have he : B = fun z => ((n+1 : ℕ):ℝ)⁻¹ • L ((B z).curryLeft) := by
      funext z
      change B z = _ • alternatizeUncurryFin (B z).curryLeft
      rw [alternatizeUncurryFin_curryLeft,← Nat.cast_smul_eq_nsmul ℝ,
        inv_smul_smul₀ (by positivity)]
    rw [he]
    have hh := L.contDiff.comp hc
    exact (contDiff_const (c := ((n+1 : ℕ):ℝ)⁻¹)).smul hh

theorem evaluate {B : E → Form V n} {v : Fin n → E → V}
    (h : ContDiff ℝ 1 B) (hv : ∀ i, ContDiff ℝ 1 (v i)) :
    ContDiff ℝ 1 (fun x => B x (fun i => v i x)) := by
  induction n with
  | zero =>
    have he (x : E) : (fun i => v i x) = 0 := Subsingleton.elim _ _
    simp only [he]
    exact (ContinuousAlternatingMap.apply ℝ V ℝ (0 : Fin 0 → V)).contDiff.comp h
  | succ n ih =>
    let C : Form V (n+1) →L[ℝ] V →L[ℝ] Form V n := (curryLeftLI (𝕜 := ℝ) (E := V) (F := ℝ) (n := n)).toContinuousLinearMap
    have hh' : ContDiff ℝ 1 ⇑C := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Form V (n+1)) (F := V →L[ℝ] Form V n) (n := 1) C
    have hh := hh'.comp h
    have hc : ContDiff ℝ 1 (fun x => (B x).curryLeft (v 0 x)) := hh.clm_apply (hv 0)
    have ht := ih hc (v := Fin.tail v) (fun i => hv i.succ)
    have he (x : E) : (fun i => v i x) = Fin.cons (v 0 x) (fun i => Fin.tail v i x) := by
      funext i
      cases i using Fin.cases <;> rfl
    simp only [he]
    exact ht

def form (ω : V → Form V n) (H : E → V) (x : E) :=
  (ω (H x)).compContinuousLinearMap (fderiv ℝ H x)

theorem regular [FiniteDimensional ℝ E] {ω : V → Form V n} {H : E → V}
    (hω : ContDiff ℝ 1 ω) (hH : ContDiff ℝ 2 H) :
    ContDiff ℝ 1 (form ω H) := by
  apply tests
  intro v
  apply evaluate (v := fun i x => fderiv ℝ H x (v i)) (hω.comp (hH.of_le (by norm_num)))
  intro i
  exact (hH.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem closed {ω : V → Form V n} {H : E → V} (hω : ContDiff ℝ 1 ω) (hH : ContDiff ℝ 2 H)
    (hc : ∀ y, extDeriv ω y = 0) (x : E) : extDeriv (form ω H) x = 0 := by
  unfold form
  rw [extDeriv_pullback (hω.differentiable one_ne_zero _) hH.contDiffAt
    (by simp),hc]
  rfl

end GravityAction.Pullback
