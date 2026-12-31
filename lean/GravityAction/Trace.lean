import GravityAction.Scaling

/-!
Taylor-subtracted reconstruction on one dilation orbit. The scalar inputs
are the proposed trace and the traced Euler variation of its rescaling.
The same integral applied to the Einstein trace gives the Einstein scalar.
-/
noncomputable section
namespace GravityAction.Trace
open Scaling

def regular (D : ℕ) (u : ℝ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range D, 2 * coeff u k / ((k : ℝ) - D)) +
    2 * ∫ t in (0 : ℝ)..1, tail D u t / t ^ (D + 1)

theorem missing {q u : ℝ → ℝ} {D : ℕ} (hq : ContDiff ℝ (D + 1 : ℕ) q)
    (hu : ContDiff ℝ (D + 1 : ℕ) u)
    (he : ∀ t : ℝ, 0 < t → t * deriv q t - D * q t = 2 * u t) :
    q 1 - regular D u = coeff q D := by
  rw [regular,reconstruct hq hu he]
  ring

/-- At fixed metric data, the trace left out by the integral equals
the trace of the scalar-square correction exactly when the critical
coefficient is the prescribed multiple of the wave operator on R.
The constant c may be fixed before specializing to any data. -/
theorem restore {q u : ℝ → ℝ} (hq : ContDiff ℝ (4 + 1 : ℕ) q)
    (hu : ContDiff ℝ (4 + 1 : ℕ) u)
    (he : ∀ t : ℝ, 0 < t → t * deriv q t - 4 * q t = 2 * u t) (c boxR : ℝ) :
    (coeff q 4 = c * boxR ↔ regular 4 u + (c / 6) * (6 * boxR) = q 1) := by
  have hh := missing (D := 4) hq hu (by simpa using he)
  constructor <;> intro h <;> linarith

def einstein (D : ℕ) (Λ R t : ℝ) := D * Λ - ((D : ℝ) - 2) / 2 * R * t^2

/-- The noncritical scalar reconstructed from the Einstein trace in
every dimension above two, with no truncation of the integral assumed. -/
theorem einstein_action {D : ℕ} (hD : 2 < D) (Λ R : ℝ) :
    regular D (einstein D Λ R) = R - 2 * Λ ∧ coeff (einstein D Λ R) D = 0 := by
  let L : ℝ → ℝ := fun t => R * t^2 - 2 * Λ
  have hL : ContDiff ℝ (D+1 : ℕ) L :=
    (contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const
  have hq : ContDiff ℝ (D+1 : ℕ) (einstein D Λ R) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))
  have he (t : ℝ) (_ : 0 < t) : t * deriv L t - D * L t = 2 * einstein D Λ R t := by
    have hd := ((hasDerivAt_pow 2 t).const_mul R).sub_const (2 * Λ)
    unfold L
    rw [hd.deriv]
    norm_num [einstein]
    ring
  have hc : coeff L D = 0 := by
    have hp : ContDiff ℝ D (fun t : ℝ => R * t^2) := contDiff_const.mul (contDiff_id.pow 2)
    unfold coeff L
    rw [iteratedDeriv_fun_sub hp.contDiffAt contDiffAt_const,
      iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero,iteratedDeriv_const]
    simp [hD.ne',show D ≠ 0 by omega]
  have hh := missing hL hq he
  rw [hc,sub_eq_zero] at hh
  exact ⟨by simpa [L] using hh.symm,
    critical_source_zero hL (hq.of_le (Nat.cast_le.mpr (Nat.le_succ D))) he⟩

end GravityAction.Trace
