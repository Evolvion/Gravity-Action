import GravityAction.Momenta
import GravityAction.Transverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Div

/-!
Extract a square factor from vanishing to first order on a hyperplane.
The transverse line has a symbolic base point. All specializations are
over the reals, and polynomial extensionality recovers divisibility
in the full multivariate ring.
-/
noncomputable section
namespace GravityAction.Divisibility
open Polynomial
variable {σ : Type*}

abbrev R (σ : Type*) := MvPolynomial σ ℝ

/-- Replace x by x − ℓ(x)b + tb with a new variable t. -/
def along (ℓ : R σ) (b : σ → ℝ) : R σ →+* (R σ)[X] :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) fun i =>
    C (MvPolynomial.X i - ℓ * MvPolynomial.C (b i)) + X * C (MvPolynomial.C (b i))

theorem along_X (ℓ : R σ) (b : σ → ℝ) (i : σ) :
    along ℓ b (MvPolynomial.X i) =
    C (MvPolynomial.X i - ℓ * MvPolynomial.C (b i)) + X * C (MvPolynomial.C (b i)) := by
  simp [along]

theorem recover (ℓ P : R σ) (b : σ → ℝ) :
    (along ℓ b P).eval ℓ = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [along]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, along_X]; left; ring

theorem specialize (ℓ P : R σ) (b x : σ → ℝ) (t : ℝ) :
    ((along ℓ b P).map (MvPolynomial.eval x)).eval t =
      MvPolynomial.eval ((x - MvPolynomial.eval x ℓ • b) + t • b) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [along]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, along_X]; left; ring

theorem univariate_square (P : ℝ[X]) (h : P.eval 0 = 0)
    (hd : HasDerivAt (fun t => P.eval t) 0 0) : X^2 ∣ P := by
  have he := (P.hasDerivAt 0).unique hd
  rw [← coeff_zero_eq_eval_zero, coeff_derivative] at he
  rw [X_pow_dvd_iff]
  intro d hd
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · exact P.coeff_zero_eq_eval_zero.trans h
  · simpa using he

theorem square {ℓ P : R σ} (b : σ → ℝ)
    (normal : ∀ x, MvPolynomial.eval (x - MvPolynomial.eval x ℓ • b) ℓ = 0)
    (hz : ∀ x, MvPolynomial.eval x ℓ = 0 → MvPolynomial.eval x P = 0)
    (hd : ∀ x, MvPolynomial.eval x ℓ = 0 →
      HasDerivAt (fun t : ℝ => MvPolynomial.eval (x + t • b) P) 0 0) :
    ℓ^2 ∣ P := by
  have hh : X^2 ∣ along ℓ b P := by
    refine X_pow_dvd_iff.mpr fun d hd' => ?_
    apply MvPolynomial.funext
    intro x
    rw [map_zero, ← coeff_map]
    apply X_pow_dvd_iff.mp _ d hd'
    apply univariate_square
    · simpa only [specialize, zero_smul, add_zero] using hz _ (normal x)
    · simp_rw [specialize]
      exact hd _ (normal x)
  obtain ⟨Q,hQ⟩ := hh
  refine ⟨Q.eval ℓ, ?_⟩
  have he := recover ℓ P b
  rw [hQ, eval_mul, eval_pow, eval_X] at he
  exact he.symm


open Momenta
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Realize a set of scale coordinates as closed momenta. -/
def rescale {q : ι → V} (e : (σ → ℝ) ≃ₗ[ℝ] Scales q) : (σ → ℝ) →ₗ[ℝ] (ι → V) where
  toFun x i := (e x).val i • q i
  map_add' x y := by ext i; simp [add_smul]
  map_smul' t x := by ext i; simp [mul_smul]

theorem rescale_def {q : ι → V} (e : (σ → ℝ) ≃ₗ[ℝ] Scales q) (x : σ → ℝ) (i : ι) :
    rescale e x i = (e x).val i • q i := rfl

theorem closed {q : ι → V} (e : (σ → ℝ) ≃ₗ[ℝ] Scales q) (x : σ → ℝ) :
    ∑ i, rescale e x i = 0 := (e x).property

theorem ones {q : ι → V} (hsum : ∑ i, q i = 0) (e : (σ → ℝ) ≃ₗ[ℝ] Scales q) :
    ∃ b, (∀ i, (e b).val i = 1) ∧ rescale e b = q := by
  let v : Scales q := ⟨fun _ => 1, by
    change ∑ i, (1 : ℝ) • q i = 0
    simpa using hsum⟩
  refine ⟨e.symm v, by simp [v], ?_⟩
  funext i
  simp [rescale_def, v]

/-- In a test slot the full gauge identity forces a square factor.
Both the anchor and a nonanchor test leg are allowed. -/
theorem slot_square [Fintype σ] [DecidableEq σ] {j k : ι} (hjk : j ≠ k)
    {q : ι → V} (hsum : ∑ i, q i = 0) (e : (σ → ℝ) ≃ₗ[ℝ] Scales q)
    (P : R σ) (S : Transverse.Slot (V := V) j) (y z : V)
    (he : ∀ x, MvPolynomial.eval x P = S.B y z (rescale e x)) :
    coordinate e j ^ 2 ∣ P := by
  obtain ⟨b,hb,_⟩ := ones hsum e
  have hc (x : σ → ℝ) : MvPolynomial.eval x (coordinate e j) = (e x).val j := by
    rw [← MvPolynomial.aeval_eq_eval]
    exact eval_coordinate e j x
  have hz (x : σ → ℝ) (h : MvPolynomial.eval x (coordinate e j) = 0) :
      rescale e x j = 0 := by
    rw [rescale_def, ← hc, h, zero_smul]
  apply square b
  · intro x
    simp [hc, hb]
  · intro x hx
    rw [he]
    exact S.constant_zero (closed e x) (hz x hx) k hjk y z
  · intro x hx
    have d : HasDerivAt (fun t : ℝ => S.B y z (rescale e x + t • rescale e b))
        (fderiv ℝ (S.B y z) (rescale e x) (rescale e b)) 0 :=
      (S.regular y z _).hasFDerivAt.hasLineDerivAt _
    rw [S.linear_zero (closed e x) (hz x hx) k hjk y z _ (closed e b)] at d
    simp_rw [he, map_add, map_smul]
    exact d


end GravityAction.Divisibility
