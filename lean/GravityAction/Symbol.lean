import GravityAction.Divisibility
import Mathlib.Topology.Algebra.MvPolynomial

/-!
The degree obstruction from a homogeneous integrated symbol. Work on actual
closed momenta, not independent dummy scales. The test slots are treated by
transversality. On each other slot the previously present variables can
supply at most the preceding arity's degree. Genericity, the coordinate
charts, and both kinds of polynomial factors are conclusions.
-/
noncomputable section
namespace GravityAction.Symbol
open MvPolynomial Finset Module Momenta Divisibility

variable {ι δ σ : Type*}

abbrev Poly (ι δ : Type*) := MvPolynomial (ι × δ) ℝ

/-- Component evaluation, with the first index denoting the leg. -/
def value (P : Poly ι δ) (p : ι → δ → ℝ) : ℝ := eval (Function.uncurry p) P

theorem continuous_value (P : Poly ι δ) : Continuous (value P) := by
  apply P.continuous_eval.comp
  exact continuous_pi fun i => (continuous_apply i.2).comp (continuous_apply i.1)

/-- Substitute each momentum qᵢ times its own linear form. -/
def pull (q : ι → δ → ℝ) (l : ι → R σ) : Poly ι δ →ₐ[ℝ] R σ :=
  aeval (fun x : ι × δ => C (q x.1 x.2) * l x.1)

theorem pull_degree {P : Poly ι δ} {W : ℕ} (h : P.IsHomogeneous W)
    (q : ι → δ → ℝ) {l : ι → R σ} (hl : ∀ i, (l i).IsHomogeneous 1) :
    (pull q l P).IsHomogeneous W := by
  simpa only [pull, one_mul] using h.aeval (fun x : ι × δ => C (q x.1 x.2) * l x.1)
    (fun x => (hl x.1).C_mul _)

theorem pull_value (P : Poly ι δ) (q : ι → δ → ℝ) (l : ι → R σ) (x : σ → ℝ) :
    eval x (pull q l P) = value P (fun i => eval x (l i) • q i) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [pull, value]
  | add p r hp hr => simp only [map_add, hp, hr, value]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp]
    simp [value, pull, Function.uncurry, mul_comm]

/-- Number of derivatives on all legs except j, for one monomial. -/
def others [DecidableEq ι] (m : (ι × δ) →₀ ℕ) (j : ι) :=
  ∑ x ∈ m.support with x.1 ≠ j, m x

/-- The factor on an arbitrary leg follows from a bound on the other legs. -/
theorem power [DecidableEq ι] (q : ι → δ → ℝ) (l : ι → R σ)
    (j : ι) {P : Poly ι δ} {W k : ℕ} (h : P.IsHomogeneous W)
    (ho : ∀ m ∈ P.support, k + others m j ≤ W) : l j ^ k ∣ pull q l P := by
  classical
  conv => rhs; rw [P.as_sum, map_sum]
  refine Finset.dvd_sum fun m hm => ?_
  unfold pull
  rw [aeval_monomial, Finsupp.prod]
  apply dvd_mul_of_dvd_right
  let S := m.support.filter fun x => x.1 = j
  have hc : k ≤ ∑ x ∈ S, m x := by
    have eq : (∑ x ∈ S, m x) + others m j = W := by
      rw [h.degree_eq_sum_deg_support hm]
      exact sum_filter_add_sum_filter_not m.support (fun x => x.1 = j) (fun x => m x)
    have := ho m hm
    omega
  apply dvd_trans (pow_dvd_pow (l j) hc)
  rw [← Finset.prod_filter_mul_prod_filter_not m.support (fun x => x.1 = j)]
  rw [← Finset.prod_pow_eq_pow_sum]
  apply dvd_mul_of_dvd_left
  apply Finset.prod_dvd_prod_of_dvd
  intro i hi
  rw [(mem_filter.mp hi).2, mul_pow]
  exact dvd_mul_left _ _


variable [Fintype ι] [Fintype δ]

theorem pull_closed [Fintype σ] [DecidableEq σ] (P : Poly ι δ)
    {q : ι → δ → ℝ} (e : (σ → ℝ) ≃ₗ[ℝ] Scales q) (x : σ → ℝ) :
    eval x (pull q (coordinate e) P) = value P (rescale e x) := by
  rw [pull_value]
  congr 1
  funext i
  rw [← MvPolynomial.aeval_eq_eval, eval_coordinate, rescale_def]

/-- At fixed polarizations, the value with leg j held at y⊙z comes
from a symmetric gauge-invariant coefficient for all closed momenta. -/
def Tested (P : Poly ι δ) (j : ι) : Prop :=
  ∃ (S : Transverse.Slot (V := δ → ℝ) j) (y z : δ → ℝ),
    ∀ p : ι → δ → ℝ, (∑ i, p i) = 0 → value P p = S.B y z p

theorem Tested.square [Fintype σ] [DecidableEq σ] {P : Poly ι δ}
    {q : ι → δ → ℝ} (e : (σ → ℝ) ≃ₗ[ℝ] Scales q) {j k : ι} (h : Tested P j)
    (hne : j ≠ k) (hs : ∑ i, q i = 0) :
    coordinate e j ^ 2 ∣ pull q (coordinate e) P := by
  obtain ⟨S, y, z, he⟩ := h
  exact slot_square hne hs e _ S y z
    (fun x => (pull_closed P e x).trans (he _ (closed e x)))

/-- Pick generic closed data and prove the symbol remains nonzero after
restricting to the scale kernel. -/
theorem witness (P : Poly ι δ) (p : ι → δ → ℝ)
    (hs : ∑ i, p i = 0) (hnz : value P p ≠ 0) :
    ∃ q : ι → δ → ℝ, (∑ i, q i) = 0 ∧ Generic q ∧ value P q ≠ 0 := by
  have ho : IsOpen {v | value P v ≠ 0} :=
    isOpen_ne_fun (continuous_value P) continuous_const
  obtain ⟨q,hq,hc,h⟩ := generic_in _ ho p hnz
  exact ⟨q, hc.trans hs, h, hq⟩

/-- Once there are at least two free scales, the lower bound does not
require a momentum identity or a closed differential form. -/
theorem degree_given_arity [DecidableEq ι] {P : Poly ι δ} {W : ℕ} (a b : ι) (hne : a ≠ b)
    (h : P.IsHomogeneous W) (ha : Tested P a) (hb : Tested P b)
    (old : ∀ j, j ≠ a → j ≠ b → ∀ m ∈ P.support, others m j + 2 < W)
    (hn : finrank ℝ (δ → ℝ) + 2 ≤ Fintype.card ι)
    (q : ι → δ → ℝ) (hq : ∑ i, q i = 0) (hg : Generic q) (hv : value P q ≠ 0) :
    3 * Fintype.card ι ≤ W + 2 := by
  let d := finrank ℝ (δ → ℝ)
  let s := Fintype.card ι - d
  let e : (Fin s → ℝ) ≃ₗ[ℝ] Scales q :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi, Fintype.card_fin, dim_scales hg (by omega)])
  have hgp := scales_general hg (by omega) e
  have hs2 : 2 ≤ s := by unfold s d; omega
  have hsu : s ≤ (univ : Finset ι).card := by rw [card_univ]; exact Nat.sub_le _ _
  have hx : pull q (coordinate e) P ≠ 0 := by
    obtain ⟨x, _, he⟩ := ones hq e
    intro hz
    apply hv
    have ep := pull_closed P e x
    rwa [hz, he, map_zero, eq_comm] at ep
  have hh := pull_degree h q (l := coordinate e)
    (fun i => hgp.linear (by omega) hsu (mem_univ i))
  have cubes (j : ι) (ja : j ≠ a) (jb : j ≠ b) :
      coordinate e j ^ 3 ∣ pull q (coordinate e) P :=
    power q _ _ h (fun m hmem => by have := old j ja jb m hmem; omega)
  have hsq (j : ι) : coordinate e j ^ 2 ∣ pull q (coordinate e) P := by
    by_cases ja : j = a
    · subst j; exact ha.square e hne hq
    by_cases jb : j = b
    · subst j; exact hb.square e hne.symm hq
    exact dvd_trans (pow_dvd_pow _ (by decide : 2 ≤ 3)) (cubes j ja jb)
  have bound := Degrees.background_degree hgp hs2 hsu (mem_univ a) (mem_univ b)
    hne hx hh (fun j _ => hsq j) (fun j _ => cubes j)
  rw [card_univ] at bound
  exact bound

/-- Core lower bound of Section 3, from actual momentum polynomials.
The relative orders are only restricted on the *other* legs, as obtained
by inserting each background variation last. -/
theorem minimum [DecidableEq ι] {P : Poly ι δ} {W : ℕ} (a b : ι) (hne : a ≠ b)
    (h : P.IsHomogeneous W) (ha : Tested P a) (hb : Tested P b)
    (old : ∀ j, j ≠ a → j ≠ b → ∀ m ∈ P.support, others m j + 2 < W)
    (momentum : ∀ q : ι → δ → ℝ, (∑ i, q i) = 0 →
      ∃ H : ι → ℝ, H a = 0 ∧ H b = value P q ∧ ∑ i, H i • q i = 0)
    (p : ι → δ → ℝ) (hs : ∑ i, p i = 0) (hnz : value P p ≠ 0) :
    Fintype.card δ + 2 ≤ Fintype.card ι ∧ 3 * Fintype.card ι ≤ W + 2 := by
  obtain ⟨q,hq,hg,hv⟩ := witness P p hs hnz
  obtain ⟨H,h0,h1,hm⟩ := momentum q hq
  have hH : H ≠ 0 := fun he => hv (by rw [← h1, he]; rfl)
  have hn := arity hg a H h0 hH hm
  have bound := degree_given_arity a b hne h ha hb old hn q hq hg hv
  exact ⟨by simpa only [finrank_pi] using hn, bound⟩


end GravityAction.Symbol
