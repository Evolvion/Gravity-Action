import Mathlib.Algebra.MvPolynomial.Rename
import GravityAction.Coefficients

/-!
The coefficient of four cubes in Section 6. One distinguished input
can have momentum −p minus the scaled background momenta. Its variation
enters through arbitrary polynomials with fixed constant coefficients.
The total and per-leg degrees force the same coefficient for both placements.
-/
noncomputable section
namespace GravityAction.Placement
open Coefficients MvPolynomial Finset Submodule

abbrev Power := Fin 4 →₀ ℕ
abbrev Scalar := MvPolynomial (Fin 4) ℝ

def background (d : D) : Power := Finsupp.equivFunOnFinite.symm (fun i => d i.succ)
def target : Power := Finsupp.equivFunOnFinite.symm (fun _ => 3)
def leading := index 2 1 1 1 1

theorem only (d : D) (ht : ∑ i, d i = 16) (ho : d 0 ≤ 4)
    (h : background d ≤ target) : d = leading := by
  have h₁ : d 1 ≤ 3 := h 0
  have h₂ : d 2 ≤ 3 := h 1
  have h₃ : d 3 ≤ 3 := h 2
  have h₄ : d 4 ≤ 3 := h 3
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero] at ht
  change d 0 + (d 1 + (d 2 + (d 3 + (d 4 + 0)))) = 16 at ht
  have he : d 0 = 4 ∧ d 1 = 3 ∧ d 2 = 3 ∧ d 3 = 3 ∧ d 4 = 3 := by omega
  obtain ⟨e₀,e₁,e₂,e₃,e₄⟩ := he
  ext i
  fin_cases i
  · exact e₀
  · exact e₁
  · exact e₂
  · exact e₃
  · exact e₄

/-- Admissible coefficients include terms that happen to be zero at
the chosen unshifted covectors. -/
structure Shift (P : Poly) where
  I : Finset D
  total : ∀ d ∈ I, ∑ i, d i = 16
  top : ∀ d ∈ I, d 0 ≤ 4
  cover : P.support ⊆ I
  change : D → Scalar
  fixed : ∀ d ∈ I, (change d).coeff 0 = P.coeff d

variable {P : Poly}

def Shift.value (S : Shift P) : Scalar :=
  ∑ d ∈ S.I, monomial (background d) 1 * S.change d

theorem Shift.extract (S : Shift P) : S.value.coeff target = P.coeff leading := by
  unfold value
  rw [coeff_sum]
  have hz (d : D) (hd : d ∈ S.I) (hn : d ≠ leading) :
      (monomial (background d) 1 * S.change d).coeff target = 0 := by
    have hh : ¬background d ≤ target := fun h =>
      hn (only d (S.total d hd) (S.top d hd) h)
    simp [coeff_monomial_mul',hh]
  by_cases h : leading ∈ S.I
  · have he : background leading = target := by ext i; fin_cases i <;> rfl
    rw [sum_eq_single_of_mem leading h hz]
    simp [he,coeff_monomial_mul',S.fixed leading h]
  · have hp : P.coeff leading = 0 := by
      by_contra hn
      exact h (S.cover (mem_support_iff.mpr hn))
    rw [hp]
    exact sum_eq_zero fun d hd => hz d hd (fun he => h (he ▸ hd))

theorem four_cubes (d : ℝ) (t : Fin 4 → ℝ) :
    eval t (monomial target d) = d * ∏ i, t i ^ 3 := by
  rw [eval_monomial,Finsupp.prod]
  have he : target.support = univ := by
    ext i
    simp only [Finsupp.mem_support_iff,mem_univ,iff_true]
    exact (by decide : (3:ℕ) ≠ 0)
  rw [he]
  rfl

/-- Agreement on nonzero scales suffices for coefficient extraction. -/
theorem factor {H Q : Scalar} {d : ℝ} (hd : d ≠ 0)
    (h : ∀ t : Fin 4 → ℝ, (∀ i, t i ≠ 0) →
      eval t H = d * (∏ i, t i ^ 3) * eval t Q)
    (hz : H.coeff target = 0) : eval 0 Q = 0 := by
  have he : H = monomial target d * Q := by
    apply MvPolynomial.funext_set (fun _ => ({0} : Set ℝ)ᶜ)
      (fun _ => (Set.finite_singleton _).infinite_compl)
    intro t ht
    rw [map_mul,four_cubes]
    exact h t (fun i => ht i (Set.mem_univ _))
  rw [he,coeff_monomial_mul',ite_eq_left le_rfl,tsub_self] at hz
  rw [MvPolynomial.eval_zero,constantCoeff_eq]
  exact (mul_eq_zero.mp hz).resolve_left hd

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Both placements use the same three background lines, with the input
momenta p and −p respectively. The sign is H₁ = placement₁ − placement₀. -/
theorem shared {p b c d e w v : V} (hp : p = b + c + d)
    (hw : w ∈ span ℝ {p,b,c}) (hv : v ∈ span ℝ {-p,b,c})
    (R : Raw p b c d e) (S : Raw (-p) b c d e)
    (A : Shift (R.Y w w)) (B : Shift (S.Y v v))
    (Q : Scalar) {det : ℝ} (hd : det ≠ 0)
    (h : ∀ t : Fin 4 → ℝ, (∀ i, t i ≠ 0) →
      eval t (B.value - A.value) = det * (∏ i, t i ^ 3) * eval t Q) :
    eval 0 Q = 0 := by
  have hc : d = (1:ℝ) • p - b - c := by rw [hp,one_smul]; abel
  have hc' : d = (-1:ℝ) • (-p) - b - c := by rw [hp,neg_one_smul,neg_neg]; abel
  apply factor hd h
  change lcoeff ℝ target (B.value - A.value) = 0
  rw [map_sub]
  change B.value.coeff target - A.value.coeff target = 0
  rw [A.extract,B.extract]
  exact sub_eq_zero.mpr ((S.placement hc' hv).trans (R.placement hc hw).symm)

/-- Restrict a bilinear form to a translated linear combination of the
background momenta. This is the remaining polynomial in (14). -/
def quadratic (B : Fourth.Form V) (p : V) (q : Fin 4 → V) : Scalar :=
  C (B p p) + (∑ i, X i * C (B (q i) p)) + (∑ j, X j * C (B p (q j))) +
    ∑ i, X i * ∑ j, X j * C (B (q j) (q i))

def moved (p : V) (q : Fin 4 → V) (t : Fin 4 → ℝ) := p + ∑ i, t i • q i

theorem quadratic_eval (B : Fourth.Form V) (p : V) (q : Fin 4 → V) (t : Fin 4 → ℝ) :
    eval t (quadratic B p q) = B (moved p q t) (moved p q t) := by
  simp only [quadratic,moved,map_add,map_sum,map_mul,eval_C,eval_X,LinearMap.add_apply,
    LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_add,sum_add_distrib]
  ring

/-- Only the factorization at nonzero scales is required. The shift
of the distinguished input contributes solely its constant term. -/
theorem restrict {p b c d e w v : V} (hp : p = b + c + d)
    (hw : w ∈ span ℝ {p,b,c}) (hv : v ∈ span ℝ {-p,b,c})
    (R : Raw p b c d e) (S : Raw (-p) b c d e)
    (A : Shift (R.Y w w)) (B : Shift (S.Y v v))
    (F : Fourth.Form V) {det : ℝ} (hd : det ≠ 0)
    (h : ∀ t : Fin 4 → ℝ, (∀ i, t i ≠ 0) →
      eval t (B.value - A.value) = det * (∏ i, t i ^ 3) *
        F (-(moved p ![b,c,d,e] t)) (-(moved p ![b,c,d,e] t))) :
    F p p = 0 := by
  have he := shared hp hw hv R S A B (quadratic F p ![b,c,d,e]) hd (by
    intro t ht
    rw [quadratic_eval,h t ht,map_neg,map_neg,LinearMap.neg_apply,neg_neg])
  rw [quadratic_eval] at he
  simpa [moved] using he

end GravityAction.Placement
