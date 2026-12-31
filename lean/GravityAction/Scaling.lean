import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Scalar calculus of a dilation orbit. The inputs are smooth scalar components of
the paired geometric expressions. The dilation equation is imposed only for
positive parameters. No global convergence of a Taylor series is used.
-/

namespace GravityAction.Scaling

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

/-- Taylor coefficient at the flat end of the orbit. -/
def coeff (f : ℝ → ℝ) (k : ℕ) : ℝ := iteratedDeriv k f 0 / k.factorial

/-- Taylor polynomial through degree n. -/
def jet (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), coeff f k * x ^ k

/-- Remove the full jet, including the critical degree. -/
def tail (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f x - jet n f x

variable {n k : ℕ} {f g : ℝ → ℝ}

/-- The integrating factor for the dilation equation at a positive scale. -/
theorem normalized_derivative {x a b : ℝ} (hx : 0 < x)
    (hd : HasDerivAt f a x) (he : x * a - n * f x = 2 * b) :
    HasDerivAt (fun t => f t / t ^ n) (2 * (b / x ^ (n + 1))) x := by
  refine (hd.div (hasDerivAt_pow n x) (pow_ne_zero _ hx.ne')).congr_deriv ?_
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, sub_zero] at he
    simp only [Nat.cast_zero, pow_zero, zero_mul, mul_zero, sub_zero, mul_one, one_pow,
      div_one, zero_add, pow_one]
    field_simp
    linear_combination he
  | succ m =>
    rw [Nat.succ_sub_one]
    simp only [pow_succ]
    field_simp
    linear_combination he

/-- The homogeneous equation determines every positive value from the value at one. -/
theorem euler_power (hd : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t)
    (he : ∀ t : ℝ, 0 < t → t * deriv f t = n * f t) {x : ℝ} (hx : 0 < x) :
    f x = f 1 * x ^ n := by
  have hz : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun y => f y / y ^ n) 0 t := by
    intro t ht
    simpa using normalized_derivative (n := n) (b := 0) ht (hd t ht).hasDerivAt
      (by rw [he t ht, sub_self, mul_zero])
  have h := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun t ht => (hz t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hz t ht).deriv) hx (show (0 : ℝ) < 1 from zero_lt_one)
  exact (div_eq_iff (pow_ne_zero n hx.ne')).mp (by simpa using h)

/-- Equality to the right of zero fixes each derivative continuous at zero. -/
theorem right_jet_congr (hf : ContinuousAt (iteratedDeriv k f) 0)
    (hg : ContinuousAt (iteratedDeriv k g) 0)
    (he : ∀ t : ℝ, 0 < t → f t = g t) :
    iteratedDeriv k f 0 = iteratedDeriv k g 0 := by
  have hp : iteratedDeriv k f =ᶠ[𝓝[>] 0] iteratedDeriv k g := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h : f =ᶠ[𝓝 t] g := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      exact he u hu
    exact h.iteratedDeriv_eq k
  exact tendsto_nhds_unique ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' hp)
    (hg.tendsto.mono_left nhdsWithin_le_nhds)

/-- The only free constant of the homogeneous equation is the actual Taylor
coefficient of degree n. Continuity of this derivative at zero suffices. -/
theorem euler_coefficient (hd : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t)
    (he : ∀ t : ℝ, 0 < t → t * deriv f t = n * f t)
    (hc : ContinuousAt (iteratedDeriv n f) 0) : f 1 = coeff f n := by
  have hcont : ContinuousAt (iteratedDeriv n (fun t : ℝ => f 1 * t ^ n)) 0 := by
    have hp : ContDiff ℝ n (fun t : ℝ => f 1 * t ^ n) := contDiff_const.mul (contDiff_id.pow n)
    exact (hp.continuous_iteratedDeriv n le_rfl).continuousAt
  have h := right_jet_congr hc hcont (fun _ hx => euler_power hd he hx)
  unfold coeff
  rw [h, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  simp [Nat.factorial_ne_zero]

/-- Vanishing of the critical scalar coefficient kills the full scalar defect. -/
theorem defect_vanishes (hd : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t)
    (he : ∀ t : ℝ, 0 < t → t * deriv f t = n * f t)
    (hc : ContinuousAt (iteratedDeriv n f) 0) (hz : coeff f n = 0) :
    f 1 = 0 := (euler_coefficient hd he hc).trans hz

/-- Euler multiplication is diagonal on the jet at zero. -/
theorem derivative_euler_at_zero (hf : ContDiff ℝ (k + 1 : ℕ) f) :
    iteratedDeriv k (fun t => t * deriv f t) 0 = k * iteratedDeriv k f 0 := by
  have hd : ContDiff ℝ k (deriv f) := by
    exact ContDiff.deriv' (by simpa using hf)
  rw [iteratedDeriv_fun_mul (f := fun t : ℝ => t) contDiffAt_id hd.contDiffAt]
  cases k with
  | zero => simp
  | succ m =>
    rw [Finset.sum_eq_single_of_mem 1 (by simp)]
    · simp [iteratedDeriv_fun_id_zero, ← iteratedDeriv_succ']
    · intro i _ hi
      simp [iteratedDeriv_fun_id_zero, hi]

/-- Every coefficient of the scalar source is forced by the corresponding
coefficient of the unknown. In particular the source vanishes in degree n. -/
theorem coefficient_identity (hf : ContDiff ℝ (k + 1 : ℕ) f) (hg : ContDiff ℝ k g)
    (he : ∀ t : ℝ, 0 < t → t * deriv f t - n * f t = 2 * g t) :
    ((k : ℝ) - n) * coeff f k = 2 * coeff g k := by
  have hdf : ContDiff ℝ k (deriv f) := ContDiff.deriv' (by simpa using hf)
  have hfk : ContDiff ℝ k f := hf.of_le (Nat.cast_le.mpr (Nat.le_succ k))
  have hl : ContDiff ℝ k (fun t => t * deriv f t) := contDiff_id.mul hdf
  have hr : ContDiff ℝ k (fun t => (n : ℝ) * f t) := contDiff_const.mul hfk
  have hs : ContDiff ℝ k (fun t => 2 * g t) := contDiff_const.mul hg
  have h := right_jet_congr
    (((hl.sub hr).continuous_iteratedDeriv k le_rfl).continuousAt)
    ((hs.continuous_iteratedDeriv k le_rfl).continuousAt) he
  rw [iteratedDeriv_fun_sub hl.contDiffAt hr.contDiffAt, derivative_euler_at_zero hf,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field] at h
  unfold coeff
  rw [← mul_div_assoc, sub_mul, h, mul_div_assoc]

theorem critical_source_zero (hf : ContDiff ℝ (n + 1 : ℕ) f) (hg : ContDiff ℝ n g)
    (he : ∀ t : ℝ, 0 < t → t * deriv f t - n * f t = 2 * g t) :
    coeff g n = 0 := by
  have h := coefficient_identity hf hg he
  rw [sub_self, zero_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left two_ne_zero

theorem jet_eq_taylor (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    jet n f x = taylorWithinEval f n univ 0 x := by
  rw [jet, taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDerivWithin_univ, smul_eq_mul, sub_zero, coeff]
  ring

/-- Finite Taylor subtraction gives a zero left boundary term in the
integrating-factor formula. -/
theorem tail_limit (hf : ContDiff ℝ n f) :
    Tendsto (fun t => tail n f t / t ^ n) (𝓝[>] 0) (𝓝 0) := by
  have h := (taylor_isLittleO_univ (x₀ := 0) hf).tendsto_div_nhds_zero
  simpa only [tail, jet_eq_taylor, sub_zero] using h.mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)

/-- The subtracted integrand has a finite right limit. Its value assigned
by division at the single endpoint has no effect on the integral. -/
theorem integrand_limit (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    Tendsto (fun t => tail n f t / t ^ (n + 1)) (𝓝[>] 0) (𝓝 (coeff f (n + 1))) := by
  have h := (tail_limit hf).add_const (coeff f (n + 1))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
  simp only [tail, jet, Finset.sum_range_succ _ (n + 1)]
  field_simp
  ring

theorem integrand_integrable (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    IntervalIntegrable (fun t => tail n f t / t ^ (n + 1)) volume 0 1 := by
  let u := fun t => tail n f t / t ^ (n + 1)
  have hc : ContinuousOn (Function.update u 0 (coeff f (n + 1))) (Icc 0 1) := by
    rw [continuousOn_update_iff, Icc_sdiff_left, nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    refine ⟨?_, fun _ => integrand_limit hf⟩
    have hcj : Continuous (jet n f) := by
      unfold jet
      exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_id.pow k)
    exact (hf.continuous.sub hcj).continuousOn.div (continuous_id.pow _).continuousOn
      fun t ht => pow_ne_zero _ ht.1.ne'
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
  intro t ht
  exact Function.update_of_ne ht.1.ne' _ _

/-- The subtracted polynomial satisfies the same dilation equation as the
original function with the appropriate truncated source. -/
theorem jet_derivative (hf : ContDiff ℝ (n + 1 : ℕ) f) (hg : ContDiff ℝ n g)
    (he : ∀ t : ℝ, 0 < t → t * deriv f t - n * f t = 2 * g t)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (jet n f) ((n * jet n f x + 2 * jet n g x) / x) x := by
  have hm (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      HasDerivAt (fun t => coeff f k * t ^ k)
        ((n * (coeff f k * x ^ k) + 2 * (coeff g k * x ^ k)) / x) x := by
    have hkn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have h := coefficient_identity (k := k)
      (hf.of_le (Nat.cast_le.mpr (Nat.succ_le_succ hkn))) (hg.of_le (Nat.cast_le.mpr hkn)) he
    refine ((hasDerivAt_pow k x).const_mul (coeff f k)).congr_deriv ?_
    rw [eq_div_iff hx.ne']
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, mul_zero, pow_zero, mul_one] at h ⊢
      linear_combination h
    | succ i =>
      rw [Nat.succ_sub_one, pow_succ]
      linear_combination x ^ i * x * h
  unfold jet
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  exact HasDerivAt.fun_sum hm

theorem normalized_tail_derivative (hf : ContDiff ℝ (n + 1 : ℕ) f)
    (hg : ContDiff ℝ n g) (he : ∀ t : ℝ, 0 < t → t * deriv f t - n * f t = 2 * g t)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => tail n f t / t ^ n) (2 * (tail n g x / x ^ (n + 1))) x := by
  have hdf := (hf.differentiable (by simp) x).hasDerivAt
  have hjet := jet_derivative hf hg he hx
  refine normalized_derivative hx (hdf.sub hjet) ?_
  simp only [tail]
  rw [mul_sub, mul_div_cancel₀ _ hx.ne']
  linear_combination he x hx

/-- Integrating from the flat endpoint recovers the part above the critical
degree. Convergence is proved using one extra derivative of the source. -/
theorem tail_integral (hf : ContDiff ℝ (n + 1 : ℕ) f) (hg : ContDiff ℝ (n + 1 : ℕ) g)
    (he : ∀ t : ℝ, 0 < t → t * deriv f t - n * f t = 2 * g t) :
    tail n f 1 = 2 * ∫ t in (0 : ℝ)..1, tail n g t / t ^ (n + 1) := by
  have hd {x : ℝ} (hx : 0 < x) :=
    normalized_tail_derivative hf (hg.of_le (Nat.cast_le.mpr (Nat.le_succ n))) he hx
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (show (0 : ℝ) < 1 from zero_lt_one) (fun _ hx => hd hx.1)
    ((integrand_integrable hg).const_mul 2)
    (tail_limit (hf.of_le (Nat.cast_le.mpr (Nat.le_succ n))))
    (hd zero_lt_one).continuousAt.continuousWithinAt
  simpa only [one_pow, div_one, sub_zero, intervalIntegral.integral_const_mul] using h.symm

/-- Reconstruction from the source and one critical datum. This is a scalar
identity for each paired variation. Its hypotheses do not presume any of the
relations between jets or the convergence of the integral. -/
theorem reconstruct (hf : ContDiff ℝ (n + 1 : ℕ) f) (hg : ContDiff ℝ (n + 1 : ℕ) g)
    (he : ∀ t : ℝ, 0 < t → t * deriv f t - n * f t = 2 * g t) :
    f 1 = (∑ k ∈ Finset.range n, 2 * coeff g k / ((k : ℝ) - n)) + coeff f n +
      2 * ∫ t in (0 : ℝ)..1, tail n g t / t ^ (n + 1) := by
  have hj : jet n f 1 = (∑ k ∈ Finset.range n, 2 * coeff g k / ((k : ℝ) - n)) +
      coeff f n := by
    simp only [jet, Finset.sum_range_succ, one_pow, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn := Finset.mem_range.mp hk
    have hc := coefficient_identity (k := k)
      (hf.of_le (Nat.cast_le.mpr (Nat.succ_le_succ hkn.le)))
      (hg.of_le (Nat.cast_le.mpr (Nat.le_succ_of_le hkn.le))) he
    rw [eq_div_iff (sub_ne_zero.mpr (Nat.cast_lt.mpr hkn).ne), mul_comm, hc]
  rw [← hj, ← tail_integral hf hg he, tail, add_sub_cancel]

end

end GravityAction.Scaling
