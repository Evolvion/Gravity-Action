import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
Section 3. Formal integration by parts on a scalar component at a
point. Each letter of a word is a differentiated slot and a coordinate.
A coefficient jet returns its value on any ordered list of derivatives.
The analytic identification of the transferred expansion by compact
tests is external. All lower terms of the product rule are carried along.
-/
noncomputable section
namespace GravityAction.Anchor
open Polynomial Finset

variable {ι δ : Type*} {a b : ι} {n m : ℕ}

abbrev Letter (a : ι) (δ : Type*) := {i : ι // i ≠ a} × δ
abbrev Jet (δ : Type*) := List δ → ℝ

def free (a : ι) (p : ι → δ → ℝ) (u : Letter a δ) : ℝ := p u.1.val u.2

structure Form (a : ι) (δ : Type*) (n : ℕ) where
  size : ℕ
  word : Fin size → List (Letter a δ)
  jet : Fin size → Jet δ
  bound : ∀ i, (word i).length ≤ n

/-- The collected polynomial includes all cancellations at degree n. -/
def Form.top (F : Form a δ n) : MvPolynomial (Letter a δ) ℝ :=
  ∑ i, if (F.word i).length = n then
    ((F.word i).map MvPolynomial.X).prod * MvPolynomial.C (F.jet i []) else 0

variable [Fintype ι] [DecidableEq ι]

/-- Every choice of the free momenta occurs on the closed subspace. -/
theorem complete (u : Letter a δ → ℝ) :
    ∃ p : ι → δ → ℝ, (∑ i, p i) = 0 ∧ free a p = u := by
  let r (i : ι) (d : δ) := if h : i ≠ a then u (⟨i,h⟩,d) else 0
  let p (i : ι) : δ → ℝ := if i = a then -(∑ j ∈ univ.erase a, r j) else r i
  refine ⟨p,?_,?_⟩
  · rw [← sum_erase_add univ p (mem_univ a)]
    have h : ∑ i ∈ univ.erase a, p i = ∑ i ∈ univ.erase a, r i :=
      sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
    rw [h]
    simp [p]
  · funext x
    simp [free,p,r,x.1.property]

/-- Integrating one derivative off b gives a minus sign. It acts
either on the product of the other inputs or on the coefficient.
X is the common frequency scale. -/
def move (b : ι) (p : ι → δ → ℝ) : List (Letter a δ) → Jet δ → ℝ[X]
  | [], c => C (c [])
  | u :: l, c =>
    if u.1.val = b then
      C (-∑ i ∈ univ.erase b, p i u.2) * (X * move b p l c) -
        move b p l (fun s => c (u.2 :: s))
    else C (free a p u) * (X * move b p l c)

theorem leading (b : ι) {p : ι → δ → ℝ} (hp : ∑ i, p i = 0)
    (l : List (Letter a δ)) (c : Jet δ) (hn : l.length ≤ n) :
    (move b p l c).coeff n = if l.length = n then (l.map (free a p)).prod * c [] else 0 := by
  induction l generalizing n c with
  | nil => simp [move,coeff_C,eq_comm]
  | cons u l ih =>
    cases n with
    | zero => simp at hn
    | succ k =>
      have hk : l.length ≤ k := Nat.le_of_succ_le_succ hn
      have hd := ih (fun s => c (u.2 :: s)) (n := k+1) (by omega)
      rw [ite_eq_right (show l.length ≠ k+1 by omega)] at hd
      rw [move]
      split
      next h =>
        have hs : -(∑ i ∈ univ.erase b, p i u.2) = free a p u := by
          have he := congrFun hp u.2
          rw [sum_apply, ← sum_erase_add univ _ (mem_univ b)] at he
          rw [free,h]
          exact (eq_neg_of_add_eq_zero_right he).symm
        rw [coeff_sub,hd,sub_zero,hs,coeff_C_mul,coeff_X_mul,ih c hk]
        simp [mul_ite,mul_assoc]
      next =>
        rw [coeff_C_mul,coeff_X_mul,ih c hk]
        simp [mul_ite,mul_assoc]

def Form.transfer (F : Form a δ n) (b : ι) (p : ι → δ → ℝ) : ℝ[X] :=
  ∑ i, move b p (F.word i) (F.jet i)

/-- Changing the anchor preserves the whole top symbol on closed momenta. -/
theorem Form.symbol (F : Form a δ n) (b : ι) {p : ι → δ → ℝ} (hp : ∑ i, p i = 0) :
    (F.transfer b p).coeff n = MvPolynomial.eval (free a p) F.top := by
  rw [transfer,finsetSum_coeff,top,map_sum]
  apply sum_congr rfl
  intro i _
  rw [leading b hp _ _ (F.bound i)]
  split <;> simp [map_list_prod,List.map_map,Function.comp_def]

theorem Form.above (F : Form a δ n) (b : ι) {p : ι → δ → ℝ} (hp : ∑ i, p i = 0)
    (h : n < m) : (F.transfer b p).coeff m = 0 := by
  rw [transfer,finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  have lt := lt_of_le_of_lt (F.bound i) h
  rw [leading b hp _ _ lt.le,ite_eq_right lt.ne]

theorem Form.detect (F : Form a δ n) (b : ι) (h : F.top ≠ 0) :
    ∃ p : ι → δ → ℝ, (∑ i, p i) = 0 ∧ (F.transfer b p).coeff n ≠ 0 := by
  by_contra! hz
  apply h
  apply MvPolynomial.funext
  intro u
  obtain ⟨p,hp,rfl⟩ := complete u
  rw [map_zero,← F.symbol b hp,hz p hp]

/-- The parameter can include the metric, point, ordered pair and
polarizations. The two maxima may be attained at different parameters.
Equality is required for the full collected expansions after transfer. -/
theorem independent {Ω : Type*} (F : Ω → Form a δ n) (G : Ω → Form b δ m)
    (hf : ∃ x, (F x).top ≠ 0) (hg : ∃ y, (G y).top ≠ 0)
    (forward : ∀ x p, (∑ i, p i) = 0 → (F x).transfer b p = (G x).transfer b p)
    (backward : ∀ x p, (∑ i, p i) = 0 → (G x).transfer a p = (F x).transfer a p) :
    n = m ∧ ∀ x p, (∑ i, p i) = 0 →
      MvPolynomial.eval (free a p) (F x).top = MvPolynomial.eval (free b p) (G x).top := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  rcases lt_trichotomy n m with h | rfl | h
  · obtain ⟨p,hp,hv⟩ := (G y).detect b hy
    exact (hv (by rw [← forward y p hp,(F y).above b hp h])).elim
  · refine ⟨rfl,fun z p hp => ?_⟩
    rw [← (F z).symbol b hp,← (G z).symbol b hp,forward z p hp]
  · obtain ⟨p,hp,hv⟩ := (F x).detect a hx
    exact (hv (by rw [← backward x p hp,(G x).above a hp h])).elim

end GravityAction.Anchor
