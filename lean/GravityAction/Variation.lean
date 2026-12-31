import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-!
Differentiation under a parameter integral on a compact interval.
Finite-dimensional variables allow a uniform local bound on the derivative.
The range can also be a space of continuous alternating forms.
-/
noncomputable section
namespace GravityAction.Variation
open MeasureTheory Filter Set Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F}

def partialX (f : ℝ × E → F) (z : ℝ × E) : E →L[ℝ] F :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ ℝ E)

theorem cont (h : ContDiff ℝ 1 f) : Continuous (partialX f) :=
  (h.continuous_fderiv one_ne_zero).clm_comp continuous_const

theorem atTime (h : ContDiff ℝ 1 f) (t : ℝ) (x : E) :
    HasFDerivAt (fun y => f (t,y)) (partialX f (t,x)) x := by
  have ht := (hasFDerivAt_const t x (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  exact ((h.differentiable one_ne_zero) (t,x)).hasFDerivAt.comp x ht

theorem integrate [FiniteDimensional ℝ E] (h : ContDiff ℝ 1 f) (x : E) :
    HasFDerivAt (fun y => ∫ t : ℝ in 0..1, f (t,y))
      (∫ t : ℝ in 0..1, partialX f (t,x)) x := by
  let s := Metric.closedBall x 1
  have hs : s ∈ 𝓝 x := Metric.closedBall_mem_nhds x zero_lt_one
  have hc : IsCompact s := isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod hc).exists_bound_of_continuousOn
    (cont h).continuousOn
  have ht (y : E) : Continuous (fun t : ℝ => f (t,y)) :=
    h.continuous.comp (continuous_id.prodMk continuous_const)
  have hd : Continuous (fun t : ℝ => partialX f (t,x)) :=
    (cont h).comp (continuous_id.prodMk continuous_const)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le'' (F := fun y t => f (t,y))
    (F' := fun y t => partialX f (t,y)) (bound := fun _ => C) hs
    (Eventually.of_forall fun y => (ht y).aestronglyMeasurable)
    ((ht x).intervalIntegrable _ _) hd.aestronglyMeasurable
    _ intervalIntegrable_const (Eventually.of_forall fun t y _ => atTime h t y)
  filter_upwards [ae_restrict_mem (measurableSet_uIoc)] with t ht'
  rw [Set.uIoc_of_le zero_le_one] at ht'
  exact fun y hy => hC (t,y) ⟨⟨ht'.1.le,ht'.2⟩,hy⟩

theorem regular [FiniteDimensional ℝ E] (h : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun y => ∫ t : ℝ in 0..1, f (t,y)) := by
  apply contDiff_one_iff_fderiv.mpr
  refine ⟨fun x => (integrate h x).differentiableAt,?_⟩
  rw [funext fun x => (integrate h x).fderiv]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x t => partialX f (t,x)) ((cont h).comp continuous_swap) 0 1


end GravityAction.Variation
