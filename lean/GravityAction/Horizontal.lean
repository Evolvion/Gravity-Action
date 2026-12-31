import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Fin.SuccPred
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
Ordered derivatives of the identity Ω_g(a,Lg) = 0 on an open parameter patch.
Only finitely many test directions are used at a time. L models the infinitesimal
action for one fixed vector field. Its dependence on g is linear. No commutation
of mixed derivatives, or combinatorial formula for them, is assumed.
-/
noncomputable section
namespace GravityAction.Horizontal
open Filter Topology
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Successive derivatives, with direction zero applied last. -/
def jet (f : E → F) : {n : ℕ} → (Fin n → E) → E → F
  | 0, _ => f
  | n+1, u => fun g => fderiv ℝ (jet f (n := n) (Fin.tail u)) g (u 0)

variable {f : E → F} {s : Set E} {g : E} {n : ℕ}

theorem jet_smooth (hf : ContDiffAt ℝ ∞ f g) (u : Fin n → E) :
    ContDiffAt ℝ ∞ (jet f u) g := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact ((ih (Fin.tail u)).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem along_jet (hf : ContDiffAt ℝ ∞ f g) (u : Fin n → E) (v : E) :
    HasDerivAt (fun t : ℝ => jet f u (g + t • v)) (fderiv ℝ (jet f u) g v) 0 :=
  ((jet_smooth hf u).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt v

theorem along_action (L : E →ₗ[ℝ] E) (g v : E) :
    HasDerivAt (fun t : ℝ => L (g + t • v)) (L v) 0 := by
  simpa only [map_add, map_smul, one_smul] using
    (((hasDerivAt_id' (0 : ℝ)).smul_const (L v)).const_add (L g))

/-- Differentiate a zero identity on a neighborhood along an arbitrary test. -/
theorem derivative_zero {a : ℝ} (p : E → ℝ) (v : E)
    (hz : ∀ᶠ x in 𝓝 g, p x = 0)
    (hd : HasDerivAt (fun t : ℝ => p (g + t • v)) a 0) : a = 0 := by
  have ht : Tendsto (fun t : ℝ => g + t • v) (𝓝 0) (𝓝 g) := by
    have hc : ContinuousAt (fun t : ℝ => g + t • v) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    simpa using hc.tendsto
  have h : (fun t : ℝ => p (g + t • v)) =ᶠ[𝓝 0] fun _ => 0 := ht.eventually hz
  exact hd.deriv.symm.trans (h.deriv_eq.trans (hasDerivAt_const _ _).deriv)

/-- Ω is the skew derivative of the one-form. -/
def exterior (A : E → E →L[ℝ] ℝ) (g a b : E) : ℝ :=
  fderiv ℝ A g a b - fderiv ℝ A g b a

/-- Infinitesimal covariance and vanishing on gauge directions imply
horizontality of the exterior derivative. -/
theorem horizontal {A : E → E →L[ℝ] ℝ} (L : E →ₗ[ℝ] E) (a : E)
    (ha : DifferentiableAt ℝ A g) (hz : ∀ᶠ x in 𝓝 g, A x (L x) = 0)
    (hinv : fderiv ℝ A g (L g) a + A g (L a) = 0) :
    exterior A g a (L g) = 0 := by
  have hd : HasDerivAt (fun t : ℝ => A (g + t • a)) (fderiv ℝ A g a) 0 :=
    ha.hasFDerivAt.hasLineDerivAt a
  have h := derivative_zero (fun x => A x (L x)) a hz (hd.clm_apply (along_action L g a))
  simp only [zero_smul, add_zero] at h
  unfold exterior
  linear_combination h - hinv


/-- The full polarized horizontal identity. The first term has the
unvaried gauge input. Each other term has exactly one varied input.
There are no multiplicity factors in the ordered derivative. -/
theorem differentiate {B : E → E →L[ℝ] ℝ} (L : E →ₗ[ℝ] E)
    (hs : IsOpen s) (hB : ∀ x ∈ s, ContDiffAt ℝ ∞ B x)
    (hz : ∀ x ∈ s, B x (L x) = 0)
    (hg : g ∈ s) (u : Fin (n+1) → E) :
    jet B u g (L g) + ∑ i, jet B (u ∘ i.succAbove) g (L (u i)) = 0 := by
  induction n generalizing g with
  | zero =>
    have h := derivative_zero (g := g) (fun x => B x (L x)) (u 0)
      (by filter_upwards [hs.mem_nhds hg] using hz)
      ((along_jet (hB g hg) (Fin.tail u) (u 0)).clm_apply (along_action L g (u 0)))
    simpa [jet, Fin.sum_univ_succ] using h
  | succ n ih =>
    let w : Fin (n+1) → E := Fin.tail u
    let P (x : E) := jet B w x (L x) +
      ∑ i, jet B (w ∘ i.succAbove) x (L (w i))
    have ev : ∀ᶠ x in 𝓝 g, P x = 0 := by
      filter_upwards [hs.mem_nhds hg] with x hx using ih hx w
    have dsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
      (along_jet (hB g hg) (w ∘ i.succAbove) (u 0)).clm_apply
        (hasDerivAt_const (0 : ℝ) (L (w i))))
    have hd := derivative_zero P (u 0) ev
      (((along_jet (hB g hg) w (u 0)).clm_apply (along_action L g (u 0))).add dsum)
    simp only [zero_smul, add_zero, map_zero] at hd
    rw [Fin.sum_univ_succ, ← add_assoc]
    have cut (i : Fin (n+1)) :
        jet B (u ∘ i.succ.succAbove) g (L (u i.succ)) =
        fderiv ℝ (jet B (w ∘ i.succAbove)) g (u 0) (L (w i)) := by
      have hh : Fin.tail (u ∘ i.succ.succAbove) = w ∘ i.succAbove := by
        funext j
        simp [Fin.tail, w]
      rw [jet, hh]
      simp only [Function.comp_apply, Fin.succ_succAbove_zero]
      rfl
    simp_rw [cut]
    exact hd



/-- Hold the first variation fixed, keeping the other slot linear. -/
def anchored (A : E → E →L[ℝ] ℝ) (a g : E) : E →L[ℝ] ℝ :=
  fderiv ℝ A g a - (fderiv ℝ A g).flip a

theorem anchored_smooth {A : E → E →L[ℝ] ℝ} (a : E) (ha : ContDiffAt ℝ ∞ A g) :
    ContDiffAt ℝ ∞ (anchored A a) g := by
  have hd := ha.fderiv_right (m := ∞) (by simp)
  let he : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hs : ContDiff ℝ ∞ he := ContinuousLinearMap.contDiff _
  have hf : ContDiffAt ℝ ∞ (fun x => (fderiv ℝ A x).flip) g :=
    hs.contDiffAt.comp g hd
  exact (hd.clm_apply contDiffAt_const).sub (hf.clm_apply contDiffAt_const)

/-- An infinitesimal action preserves the form and takes values in its kernel. -/
structure Symmetry (A : E → E →L[ℝ] ℝ) (L : E →ₗ[ℝ] E) (s : Set E) : Prop where
  patch : IsOpen s
  smooth : ∀ x ∈ s, ContDiffAt ℝ ∞ A x
  conserved : ∀ x ∈ s, A x (L x) = 0
  equivariant : ∀ x ∈ s, ∀ a, fderiv ℝ A x (L x) a + A x (L a) = 0

variable {A : E → E →L[ℝ] ℝ} {L : E →ₗ[ℝ] E}

theorem Symmetry.base (h : Symmetry A L s) (a : E) (hg : g ∈ s) :
    anchored A a g (L g) = 0 :=
  horizontal L a ((h.smooth g hg).differentiableAt (by simp))
    (by filter_upwards [h.patch.mem_nhds hg] using h.conserved) (h.equivariant g hg a)

theorem Symmetry.polarize (h : Symmetry A L s) (a : E) (hg : g ∈ s)
    (u : Fin (n+1) → E) :
    jet (anchored A a) u g (L g) +
      ∑ i, jet (anchored A a) (u ∘ i.succAbove) g (L (u i)) = 0 :=
  differentiate L h.patch (fun x hx => anchored_smooth a (h.smooth x hx))
    (fun _ hx => h.base a hx) hg u


end GravityAction.Horizontal
