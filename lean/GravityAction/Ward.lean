import GravityAction.Horizontal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
Extract the two principal identities of Lemma 3 from an ordered derivative
of horizontality. The degree parameter is an ordinary real dilation of the
test frequencies. Inputs describe the full, untruncated evaluations as
polynomials, including all lower terms. Normal-coordinate control of the
unvaried gauge input uses the first two vanishing jets.
-/
noncomputable section
namespace GravityAction.Ward
open Polynomial Horizontal
open scoped ContDiff

variable {ι : Type*} [Fintype ι] {W : ℕ}

/-- The whole function is a polynomial of degree at most W. -/
def Below (W : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ P : ℝ[X], P.natDegree ≤ W ∧ ∀ t, f t = P.eval t

/-- Only the displayed leading coefficient is singled out. -/
def Top (W : ℕ) (f : ℝ → ℝ) (c : ℝ) : Prop :=
  Below W (fun t => f t - t^(W+1) * c)

theorem Below.zero : Below W (fun _ => 0) := ⟨0, by simp, by simp⟩

theorem Below.add {f g : ℝ → ℝ} (hf : Below W f) (hg : Below W g) :
    Below W (fun t => f t + g t) := by
  obtain ⟨P, hp, ef⟩ := hf
  obtain ⟨Q, hq, eg⟩ := hg
  exact ⟨P + Q, natDegree_add_le_of_degree_le hp hq, by simp [ef, eg]⟩

theorem Below.sum {f : ι → ℝ → ℝ} (h : ∀ i, Below W (f i)) :
    Below W (fun t => ∑ i, f i t) := by
  choose P hp he using h
  refine ⟨∑ i, P i, natDegree_sum_le_of_forall_le _ _ (fun i _ => hp i), ?_⟩
  intro t
  simp [eval_finsetSum, he]

/-- r counts derivatives on oscillating inputs, s on a fixed input whose
jets of orders strictly below k vanish. -/
theorem Below.jet {f : ℝ → ℝ} {M k : ℕ} (r s : ι → ℕ) (b : ι → ℝ)
    (h : ∀ i, r i + s i ≤ M) (hM : M ≤ W + k)
    (hz : ∀ i, s i < k → b i = 0)
    (expansion : ∀ t, f t = ∑ i, b i * t ^ r i) : Below W f := by
  rw [funext expansion]
  apply Below.sum (f := fun i t => b i * t ^ r i)
  intro i
  by_cases hv : s i < k
  · simpa only [hz i hv, zero_mul] using (Below.zero (W := W))
  refine ⟨monomial (r i) (b i), ?_, fun _ => eval_monomial.symm⟩
  exact (natDegree_monomial_le _).trans (by have := h i; omega)

theorem Below.top {f : ℝ → ℝ} (h : Below W f) : Top W f 0 := by
  simpa [Top] using h

/-- Transport by a vector v differentiates the test field once. -/
theorem Top.transport {f r : ℝ → ℝ} {P : ℝ[X]} {c : ℝ}
    (hp : P.natDegree ≤ W) (hr : Below W r)
    (he : ∀ t, f t = t * c * P.eval t + r t) : Top W f (c * P.coeff W) := by
  unfold Top
  suffices hh : Below W (fun t => t * c * P.eval t - t^(W+1) * (c * P.coeff W)) by
    convert hh.add hr using 1
    ext t
    rw [he]
    ring
  let Q : ℝ[X] := C c * X * P - monomial (W+1) (c * P.coeff W)
  refine ⟨Q, ?_, ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    obtain _ | n := n
    · omega
    rw [show Q = C c * (X * P) - monomial (W+1) (c * P.coeff W) by simp [Q, mul_assoc],
        coeff_sub, coeff_C_mul, coeff_X_mul, coeff_monomial]
    by_cases h : n = W
    · simp [h]
    · simp [Ne.symm h, coeff_eq_zero_of_natDegree_lt (p := P) (n := n) (by omega)]
  · intro t
    simp only [Q, eval_sub, eval_monomial, eval_mul, eval_C, eval_X]
    ring

theorem Top.cancel {f : ℝ → ℝ} {c : ℝ} (h : Top W f c)
    (hf : ∀ t, f t = 0) : c = 0 := by
  obtain ⟨P, hp, he⟩ := h
  have eq : P + monomial (W + 1) c = 0 := by
    apply Polynomial.funext
    intro t
    simp only [eval_add, eval_zero, eval_monomial, ← he, hf]
    ring
  have hc := congrArg (fun p : ℝ[X] => p.coeff (W+1)) eq
  simpa [coeff_eq_zero_of_natDegree_lt (p := P) (n := W+1) (by omega)] using hc


theorem Top.add {f g : ℝ → ℝ} {a b : ℝ} (hf : Top W f a) (hg : Top W g b) :
    Top W (fun t => f t + g t) (a+b) := by
  unfold Top at *
  convert hf.add hg using 1
  ext t
  ring

theorem Top.sum {f : ι → ℝ → ℝ} {c : ι → ℝ} (h : ∀ i, Top W (f i) (c i)) :
    Top W (fun t => ∑ i, f i t) (∑ i, c i) := by
  unfold Top at *
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Below.sum h

/-- Full identities are used before taking a coefficient. -/
theorem Top.balance {f : ℝ → ℝ} {r : ι → ℝ → ℝ} {b : ℝ} {c : ι → ℝ}
    (hf : Top W f b) (hr : ∀ i, Top W (r i) (c i))
    (h : ∀ t, f t + ∑ i, r i t = 0) : b + ∑ i, c i = 0 :=
  (hf.add (Top.sum hr)).cancel h



/-- A finite expansion by derivative orders. n measures derivatives on
oscillatory inputs, j those on the fixed input. -/
def Terms (M k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (n j : Fin m → ℕ) (b : Fin m → ℝ),
    (∀ i, n i + j i ≤ M) ∧ (∀ i, j i < k → b i = 0) ∧
    ∀ t, f t = ∑ i, b i * t ^ n i

theorem Terms.below {M k : ℕ} {f : ℝ → ℝ} (h : Terms M k f) (hM : M ≤ W+k) :
    Below W f := by
  obtain ⟨_, n, j, b, hr, hz, he⟩ := h
  exact Below.jet n j b hr hM hz he

/-- The parameter vector (1,0,…,0) represents the background. The
remaining coordinates give the independent test directions. -/
abbrev Params (m : ℕ) := Fin (m+1) → ℝ

def origin (m : ℕ) : Params m := Pi.single 0 1
def directions (m : ℕ) (i : Fin m) : Params m := Pi.single i.succ 1

/-- On a finite slice g(c) = c₀g + Σ cᵢhᵢ, interpret B(c)(z) as
Ω at g(c) with first argument fixed and second argument L_X g(z).
This avoids imposing a differential operator on a Banach completion
of fields. The identity on the diagonal is the undifferentiated one. -/
structure Slice (m : ℕ) where
  B : Params m → Params m →L[ℝ] ℝ
  patch : Set (Params m)
  domain : IsOpen patch
  base : origin m ∈ patch
  regular : ∀ c ∈ patch, ContDiffAt ℝ ∞ B c
  horizontal : ∀ c ∈ patch, B c c = 0

variable {m : ℕ}

/-- The unvaried action argument. -/
def Slice.fixed (s : Slice m) : ℝ := jet s.B (directions m) (origin m) (origin m)

/-- The term in which the action argument receives variation i. -/
def Slice.hit : {m : ℕ} → Slice m → Fin m → ℝ
  | 0, _, i => i.elim0
  | n+1, s, i => jet s.B (n := n) (directions (n+1) ∘ i.succAbove)
      (origin (n+1)) (directions (n+1) i)

theorem Slice.full (s : Slice m) : s.fixed + ∑ i, s.hit i = 0 := by
  cases m with
  | zero => simpa [fixed, jet] using s.horizontal _ s.base
  | succ n =>
    exact differentiate (LinearMap.id (M := Params (n+1)) (R := ℝ))
      s.domain s.regular s.horizontal s.base (directions (n+1))

/-- The data supplied by a gauge insertion at one test frequency. P
records the principal gauge polarization, and r the lower-order part. -/
structure Insertion (m W M : ℕ) (c : ℝ) where
  sample : ℝ → Slice m
  P : ℝ[X]
  hp : P.natDegree ≤ W
  head : P.coeff W = c
  r : ℝ → ℝ
  hr : Below W r
  principal : ∀ t, (sample t).fixed = t * P.eval t + r t
  lower : ∀ i, Terms (M+1) 0 (fun t => (sample t).hit i)

/-- The test-leg identity also includes the two-leg case m=0. -/
theorem Insertion.gauge {M : ℕ} {c : ℝ} (I : Insertion m W M c)
    (previous : m ≠ 0 → M+1 ≤ W) : c = 0 := by
  have ht := Top.transport (f := fun t => (I.sample t).fixed) (c := 1)
    I.hp I.hr (fun t => by simpa using I.principal t)
  have hc : ∀ i, Top W (fun t => (I.sample t).hit i) 0 :=
    fun i => ((I.lower i).below (W := W) (previous (Fin.pos i).ne')).top
  have hb := Top.balance ht hc (fun t => (I.sample t).full)
  simpa [I.head] using hb

/-- A difference of placements vanishes on a gauge polarization in any
leg once the two tests with that leg vanish. -/
theorem gauge_every_leg {α : Type*} (placement : α → ℝ) (leg : α)
    (h : ∀ i, placement i - placement leg = 0) (i j : α) :
    placement i - placement j = 0 := by
  rw [sub_eq_zero, sub_eq_zero.mp (h i), sub_eq_zero.mp (h j)]

/-- Use a fixed infinitesimal action in each coordinate direction.
N bounds the total order including the unvaried field. The momenta
and the polynomial for every leg are shared by all directions. -/
structure Transport (δ : Type*) (m W N : ℕ) (p : Fin m → δ → ℝ) where
  sample : δ → ℝ → Slice m
  P : Fin m → ℝ[X]
  hp : ∀ i, (P i).natDegree ≤ W
  unvaried : ∀ d, Terms N 2 (fun t => (sample d t).fixed)
  r : δ → Fin m → ℝ → ℝ
  hr : ∀ d i, Below W (r d i)
  transport : ∀ d i t, (sample d t).hit i = t * p i d * (P i).eval t + r d i t

/-- The momentum identity with the anchor suppressed, as its coefficient is zero. -/
theorem Transport.momentum {δ : Type*} {N : ℕ} {p : Fin m → δ → ℝ}
    (T : Transport δ m W N p) (next : N ≤ W+2) :
    ∑ i, (T.P i).coeff W • p i = 0 := by
  funext d
  have ht : ∀ i, Top W (fun t => (T.sample d t).hit i) (p i d * (T.P i).coeff W) :=
    fun i => Top.transport (T.hp i) (T.hr d i) (T.transport d i)
  have hb := Top.balance ((T.unvaried d).below next).top ht
    (fun t => (T.sample d t).full)
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_add,
    mul_comm] using hb

/-- Contract a second metric jet with the prescribed value of the vector
field. The last two indices are the symmetric metric indices. -/
def advect (v : ι → ℝ) (G : ι → ι → ι → ι → ℝ) (q i k : ι) : ℝ :=
  ∑ l, v l * G l q i k

/-- Normal-coordinate jet choice. At a point with ∂g = 0 choose ∂X = 0,
so the value of the Lie derivative is zero. For arbitrary X(0) = v,
construct a symmetric Hessian H of X killing every first derivative
of the Lie derivative as well. This works for any nondegenerate signature. -/
theorem normal_jet [DecidableEq ι] (g inv : ι → ι → ℝ)
    (hi : ∀ i j, ∑ k, g i k * inv k j = if i = j then 1 else 0)
    (v : ι → ℝ) (G : ι → ι → ι → ι → ℝ)
    (sym : ∀ l q i k, G l q i k = G l q k i) :
    ∃ H : ι → ι → ι → ℝ, (∀ q i k, H q i k = H i q k) ∧
      ∀ q i k, advect v G q i k + (∑ a, g k a * H q i a) +
        (∑ a, g i a * H q k a) = 0 := by
  let F := advect v G
  have hf (q i k : ι) : F q i k = F q k i := by
    exact Finset.sum_congr rfl fun l _ => by rw [sym l q i k]
  let B (q i k : ι) := -(F q i k + F i q k - F k q i) / 2
  let H (q i a : ι) := ∑ b, inv a b * B q i b
  have hb (q i k : ι) : B q i k = B i q k := by
    simp only [B, hf k q i]
    ring
  have d (k q i : ι) : ∑ a, g k a * H q i a = B q i k := by
    simp only [H, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hi]
    simp
  refine ⟨H, fun q i k => Finset.sum_congr rfl (fun b _ => by rw [hb q i b]), ?_⟩
  intro q i k
  rw [d, d]
  change F q i k + B q i k + B q k i = 0
  simp only [B, hf q i k]
  ring


end GravityAction.Ward
