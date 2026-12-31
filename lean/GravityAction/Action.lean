import GravityAction.Horizontal
import GravityAction.Scaling
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Tactic.FieldSimp

/-!
Radial testing for smooth real one-forms on open cones. The local action
here is an actual scalar function with the prescribed Fréchet derivative.
Locality in spacetime is a further property of the metric application.
-/
noncomputable section
namespace GravityAction.Action
open Filter Set Topology Horizontal
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → E →L[ℝ] ℝ} {s : Set E} {x : E}

def LocalAction (A : E → E →L[ℝ] ℝ) (s : Set E) : Prop :=
  ∀ x ∈ s, ∃ S : E → ℝ, ∀ᶠ g in 𝓝 x, HasFDerivAt S (A g) g

def Closed (A : E → E →L[ℝ] ℝ) (s : Set E) : Prop :=
  ∀ x ∈ s, ∀ a b, exterior A x a b = 0

def Radial (A : E → E →L[ℝ] ℝ) (s : Set E) : Prop :=
  ∀ x ∈ s, ∀ b, exterior A x x b = 0

structure Domain (A : E → E →L[ℝ] ℝ) (s : Set E) : Prop where
  patch : IsOpen s
  scale : ∀ x ∈ s, ∀ t : ℝ, 0 < t → t • x ∈ s
  smooth : ∀ x ∈ s, ContDiffAt ℝ ∞ A x

theorem Domain.diff (h : Domain A s) (hx : x ∈ s) :
    DifferentiableAt ℝ A x :=
  (h.smooth x hx).differentiableAt (by simp)

theorem Closed.localAction (h : Closed A s) (op : IsOpen s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ A x) : LocalAction A s := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  obtain ⟨S,hs⟩ := (convex_ball x r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    («ω» := A) Metric.isOpen_ball
    (fun z hz => (hd z (hball hz)).differentiableWithinAt)
    (fun z hz a b => sub_eq_zero.mp (h z (hball hz) a b))
  exact ⟨S, Filter.eventually_of_mem (Metric.ball_mem_nhds x hr) hs⟩

theorem LocalAction.closed (h : LocalAction A s)
    (hd : ∀ x ∈ s, ContDiffAt ℝ ∞ A x) : Closed A s := by
  intro x hx a b
  obtain ⟨S,hs⟩ := h x hx
  have hc : ContDiffAt ℝ ((1 : ℕ) + 1 : ℕ) S x := by
    rw [Nat.cast_add, Nat.cast_one]
    apply (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    exact ⟨A, ⟨_, hs, fun _ hg => hg⟩, (hd x hx).of_le (by simp)⟩
  have he : fderiv ℝ S =ᶠ[𝓝 x] A := hs.mono fun _ hg => hg.fderiv
  unfold exterior
  rw [← he.fderiv_eq (𝕜 := ℝ)]
  exact sub_eq_zero.mpr (hc.isSymmSndFDerivAt (by norm_num) a b)

theorem local_iff_closed (h : Domain A s) : LocalAction A s ↔ Closed A s :=
  ⟨fun hl => hl.closed h.smooth, fun hc => hc.localAction h.patch fun _ => h.diff⟩

theorem LocalAction.radial (h : LocalAction A s) (hd : Domain A s) : Radial A s :=
  fun x hx b => h.closed hd.smooth x hx x b


theorem Domain.diff_D (h : Domain A s) (hx : x ∈ s) :
    DifferentiableAt ℝ (fderiv ℝ A) x :=
  ((h.smooth x hx).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)

/-- Differentiate the radial test along an arbitrary variation. -/
theorem Radial.differentiated (r : Radial A s) (h : Domain A s)
    (hx : x ∈ s) (a b : E) :
    fderiv ℝ (fderiv ℝ A) x a x b - fderiv ℝ (fderiv ℝ A) x a b x
      + exterior A x a b = 0 := by
  let D := fderiv ℝ A
  have hd : HasDerivAt (fun t : ℝ => D (x + t • a)) (fderiv ℝ D x a) 0 :=
    HasFDerivAt.hasLineDerivAt (𝕜 := ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ)
      (h.diff_D hx).hasFDerivAt a
  have hg : HasDerivAt (fun t : ℝ => x + t • a) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add x
  have hb := hasDerivAt_const (0 : ℝ) b
  have hh := derivative_zero (g := x) (fun u => exterior A u u b) a
    (Filter.eventually_of_mem (h.patch.mem_nhds hx) fun u hu => r u hu b)
    (((hd.clm_apply hg).clm_apply hb).sub ((hd.clm_apply hb).clm_apply hg))
  simp only [zero_smul, add_zero, map_zero, add_apply, D] at hh
  unfold exterior
  linear_combination hh

/-- Symmetry of the second derivative removes the two mixed terms.
The remaining identity is the degree −2 equation for the defect. -/
theorem Radial.generator (r : Radial A s) (h : Domain A s)
    (hx : x ∈ s) (a b : E) :
    fderiv ℝ (fderiv ℝ A) x x a b - fderiv ℝ (fderiv ℝ A) x x b a
      + 2 * exterior A x a b = 0 := by
  have hsym := (h.smooth x hx).isSymmSndFDerivAt (by simp)
  have ha := r.differentiated h hx a b
  have hb := r.differentiated h hx b a
  rw [hsym a x] at ha
  rw [hsym b x, hsym b a] at hb
  unfold exterior at *
  linear_combination ha - hb

/-- Derivative of the skew pairing along the ray through the metric. -/
theorem Domain.ray (h : Domain A s) (hx : x ∈ s) (a b : E) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => exterior A (u • x) a b)
      (fderiv ℝ (fderiv ℝ A) (t • x) x a b - fderiv ℝ (fderiv ℝ A) (t • x) x b a) t := by
  have hg : HasDerivAt (fun u : ℝ => u • x) x t := by
    simpa using (hasDerivAt_id' t).smul_const x
  have hd := HasFDerivAt.comp_hasDerivAt (E := E →L[ℝ] E →L[ℝ] ℝ) t
    (h.diff_D (h.scale x hx t ht)).hasFDerivAt hg
  have ha := hasDerivAt_const t a
  have hb := hasDerivAt_const t b
  simpa only [map_zero, add_zero, exterior, Function.comp_def, Pi.sub_def] using!
    ((hd.clm_apply ha).clm_apply hb).sub ((hd.clm_apply hb).clm_apply ha)



/-- The pullback under constant scaling fixes the actual two-form.
This follows from the one-direction test at every point of the cone. -/
theorem Radial.invariant (r : Radial A s) (h : Domain A s) (hx : x ∈ s)
    (a b : E) {t : ℝ} (ht : 0 < t) :
    t^2 * exterior A (t • x) a b = exterior A x a b := by
  let f (z : ℝ) := z^2 * exterior A (z • x) a b
  have hd : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt f 0 z := by
    intro z hz
    have hg := r.generator h (h.scale x hx z hz) a b
    simp only [map_smul, smul_apply, smul_eq_mul] at hg
    apply ((hasDerivAt_pow 2 z).mul (h.ray hx a b hz)).congr_deriv
    norm_num
    linear_combination z * hg
  have he := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) ht (show (0 : ℝ) < 1 from zero_lt_one)
  simpa [f] using he

/-- Scalar component of the weighted pullback of the two-form for Sₜg=t⁻²g. -/
def scaledDefect (D : ℕ) (A : E → E →L[ℝ] ℝ) (x a b : E) (t : ℝ) :=
  t^D * ((t^2)⁻¹ ^ 2 * exterior A ((t^2)⁻¹ • x) a b)

theorem Radial.extract (r : Radial A s) (h : Domain A s) (hx : x ∈ s)
    (a b : E) {D : ℕ} (f : ℝ → ℝ)
    (agree : ∀ t : ℝ, 0 < t → f t = scaledDefect D A x a b t)
    (hc : ContinuousAt (iteratedDeriv D f) 0) :
    Scaling.coeff f D = exterior A x a b := by
  let c := exterior A x a b
  have hd : ContDiff ℝ D (fun t : ℝ => c * t ^ D) :=
    contDiff_const.mul (contDiff_id.pow D)
  have he : ∀ t : ℝ, 0 < t → f t = c * t^D := by
    intro t ht
    rw [agree t ht, scaledDefect, r.invariant h hx a b (by positivity), mul_comm]
  unfold Scaling.coeff
  rw [Scaling.right_jet_congr hc (hd.continuous_iteratedDeriv D le_rfl).continuousAt he,
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  simp [c, Nat.factorial_ne_zero]



/-- Analytic criterion with the critical Taylor component explicitly recorded.
No convexity assumption on the entire cone is used. -/
theorem radial_iff_local (h : Domain A s) (D : ℕ)
    (critical : ∀ x ∈ s, ∀ a b, ∃ f : ℝ → ℝ,
      (∀ t : ℝ, 0 < t → f t = scaledDefect D A x a b t) ∧
        ContinuousAt (iteratedDeriv D f) 0 ∧ Scaling.coeff f D = 0) :
    Radial A s ↔ LocalAction A s := by
  refine ⟨fun r => (local_iff_closed h).mpr ?_, fun l => l.radial h⟩
  intro x hx a b
  obtain ⟨f, he, hc, hz⟩ := critical x hx a b
  exact (r.extract h hx a b f he hc).symm.trans hz


end GravityAction.Action
