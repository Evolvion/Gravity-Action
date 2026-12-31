import GravityAction.Action
import GravityAction.Weight

/-! Reconstruction for one-forms. Differentiate the rescaled functional,
including the scaling of the variation itself. The scalar Euler equation
used in Scaling is a conclusion here. -/
noncomputable section
namespace GravityAction.Reconstruction
open Horizontal Action Scaling Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → E →L[ℝ] ℝ} {s : Set E} {x : E} {t : ℝ} {D : ℕ}

def factor (t : ℝ) := (t^2)⁻¹

/-- t^D times the pullback. The second factor comes from scaling the test. -/
def pull (D : ℕ) (A : E → E →L[ℝ] ℝ) (t : ℝ) (x : E) : E →L[ℝ] ℝ :=
  (t^D * factor t) • A (factor t • x)

/-- In the metric convention this is the integral of the scaled trace.
It is defined by a contraction, without varying a putative action. -/
def trace (D : ℕ) (A : E → E →L[ℝ] ℝ) (t : ℝ) (x : E) :=
  -(pull D A t x x)

theorem pull_one (D : ℕ) (A : E → E →L[ℝ] ℝ) (x : E) : pull D A 1 x = A x := by
  simp [pull, factor]

theorem factor_pos (ht : 0 < t) : 0 < factor t := by unfold factor; positivity

theorem pull_D (h : Domain A s) (hx : x ∈ s) (ht : 0 < t) (D : ℕ) :
    HasFDerivAt (pull D A t)
      ((t^D * factor t) • (fderiv ℝ A (factor t • x)).comp
        (factor t • ContinuousLinearMap.id ℝ E)) x := by
  have hc := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul (factor t)
  exact ((h.diff (h.scale x hx _ (factor_pos ht))).hasFDerivAt.comp x hc).const_smul (t^D * factor t)

theorem pull_exterior (h : Domain A s) (hx : x ∈ s) (ht : 0 < t) (D : ℕ) (a b : E) :
    exterior (pull D A t) x a b = scaledDefect D A x a b t := by
  unfold exterior
  rw [(pull_D h hx ht D).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul, scaledDefect, exterior, factor]
  ring

theorem trace_D (h : Domain A s) (hx : x ∈ s) (ht : 0 < t) (D : ℕ) (a : E) :
    fderiv ℝ (trace D A t) x a = -(t^D * factor t) *
      (A (factor t • x) a + fderiv ℝ A (factor t • x) a (factor t • x)) := by
  have hd := ((pull_D h hx ht D).clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)).neg
  have he : fderiv ℝ (trace D A t) x = _ := hd.fderiv
  rw [he]
  simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, id_eq, pull,
    map_smul, smul_eq_mul]
  ring

theorem factor_deriv (ht : 0 < t) :
    HasDerivAt factor (-2 * factor t / t) t := by
  apply ((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht.ne')).congr_deriv
  norm_num [factor]
  field_simp


/-- The error in the Euler equation is exactly the radial contraction
of the exterior derivative, with its weight and sign. -/
theorem euler_error (h : Domain A s) (hx : x ∈ s) (ht : 0 < t) (D : ℕ) (a : E) :
    t * deriv (fun u => pull D A u x a) t - D * pull D A t x a
      - 2 * fderiv ℝ (trace D A t) x a =
      -2 * t^D * factor t * exterior A (factor t • x) (factor t • x) a := by
  have hd := factor_deriv ht
  have hy := hd.smul_const x
  have hh := HasFDerivAt.comp_hasDerivAt (E := E →L[ℝ] ℝ) t
    (h.diff (h.scale x hx _ (factor_pos ht))).hasFDerivAt hy
  have ha := hh.clm_apply (hasDerivAt_const t a)
  have hp := ((hasDerivAt_pow D t).fun_mul hd).fun_mul ha
  have he : deriv (fun u => pull D A u x a) t = _ := hp.deriv
  rw [he, trace_D h hx ht]
  simp only [pull, exterior, Function.comp_apply, map_zero, add_zero, map_smul,
    smul_apply, smul_eq_mul]
  have hD : t * ((D : ℝ) * t^(D-1)) = D * t^D := by
    cases D with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, pow_succ]; ring
  field_simp
  linear_combination factor t * A (factor t • x) a * hD

/-- Only the equation at unit scale is needed if tested at every point. -/
theorem trace_test (h : Domain A s) (D : ℕ) :
    Radial A s ↔ ∀ x ∈ s, ∀ a,
      deriv (fun u => pull D A u x a) 1 - D * A x a = 2 * fderiv ℝ (trace D A 1) x a := by
  constructor
  · intro r x hx a
    have e := euler_error h hx (t := 1) one_pos D a
    rw [r _ (h.scale x hx _ (factor_pos one_pos)) a, mul_zero, one_mul, pull_one] at e
    exact sub_eq_zero.mp e
  · intro he x hx a
    have e := euler_error h hx (t := 1) one_pos D a
    rw [one_mul, pull_one, he x hx a, sub_self] at e
    have hn : (-2 : ℝ) * 1^D * factor 1 ≠ 0 := by simp [factor]
    simpa [factor] using (mul_eq_zero.mp e.symm).resolve_left hn



/-- The subtracted formula now applies to the actual rescaled pairing and
to the derivative of the trace functional, with only smooth extensions at
zero as extra data. Values of those extensions on negative scales may vary. -/
theorem pairing (h : Domain A s) (r : Radial A s) (hx : x ∈ s) (a : E)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ (D + 1 : ℕ) f) (hg : ContDiff ℝ (D + 1 : ℕ) g)
    (fp : ∀ t : ℝ, 0 < t → f t = pull D A t x a)
    (gp : ∀ t : ℝ, 0 < t → g t = fderiv ℝ (trace D A t) x a) :
    coeff g D = 0 ∧
    A x a = (∑ k ∈ Finset.range D, 2 * coeff g k / ((k : ℝ) - D)) + coeff f D +
      2 * ∫ t in (0 : ℝ)..1, tail D g t / t ^ (D + 1) := by
  have he (t : ℝ) (ht : 0 < t) : t * deriv f t - D * f t = 2 * g t := by
    have hu : f =ᶠ[𝓝 t] fun u => pull D A u x a := by
      filter_upwards [Ioi_mem_nhds ht] using fp
    rw [hu.deriv_eq, fp _ ht, gp _ ht]
    have e := euler_error h hx ht D a
    rw [r _ (h.scale x hx _ (factor_pos ht)) a, mul_zero] at e
    exact sub_eq_zero.mp e
  have hh := reconstruct hf hg he
  rw [fp _ one_pos, pull_one] at hh
  exact ⟨critical_source_zero hf (hg.of_le (by simp)) he, hh⟩

/-- A critical coefficient is tested by the actual anchored frequency
expansions. W counts all derivatives on the inputs. The bound W ≤ D
expresses the available total derivative count at degree D. -/
def CriticalInput (D : ℕ) (A : E → E →L[ℝ] ℝ) (s : Set E) : Prop :=
  ∀ x ∈ s, ∀ a b, ∃ f : ℝ → ℝ,
    (∀ t : ℝ, 0 < t → f t = exterior (pull D A t) x a b) ∧
    ContinuousAt (iteratedDeriv D f) 0 ∧
    (coeff f D ≠ 0 → ∃ W : ℕ → ℕ, (∀ m, W m ≤ D) ∧
      ∀ m, m = 0 ∨ 0 < W m → Nonempty (Weight.Expansion (Fin D) W m))

/-- The open-cone analogue of Theorem 6. Only the expansion data for the
critical term are needed. Neither its vanishing nor homogeneity of the
exterior derivative along the ray is assumed. -/
theorem scale_test (h : Domain A s) (input : CriticalInput D A s) :
    Radial A s ↔ LocalAction A s := by
  apply radial_iff_local h D
  intro x hx a b
  obtain ⟨f, he, hc, build⟩ := input x hx a b
  refine ⟨f, fun t ht => (he t ht).trans (pull_exterior h hx ht D a b), hc, ?_⟩
  by_contra hn
  obtain ⟨W, hw, hu⟩ := build hn
  have bound := (Weight.obstruction (B := D)
    (fun j => (hw j).trans (Nat.le_add_left _ _)) hu).1
  rw [Fintype.card_fin] at bound
  omega


end GravityAction.Reconstruction
