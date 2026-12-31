import GravityAction.Anchor
import GravityAction.Ward
import GravityAction.Selection
import GravityAction.Symbol

/-!
Section 3, from full horizontal Taylor evaluations to the weight obstruction.
The analytic input is the expansion on each finite test slice. The leading
identities, generic choice of momenta, test-slot multiplicities, simultaneous
degree estimate and arity selection are proved, not additional hypotheses.
-/
noncomputable section
namespace GravityAction.Weight
open Ward Symbol Selection

abbrev Legs (m : ℕ) := Fin (m+2)
abbrev Momentum (δ : Type*) := δ → ℝ

variable {δ : Type*} [Fintype δ] {m : ℕ} {W : ℕ → ℕ}

/-- The coefficient of a test polarization before taking its principal gauge
part. For each closed p, give the differentiated frequency experiment that
has that contraction as its indicated coefficient. -/
structure Test (W : ℕ → ℕ) (m : ℕ) (P : Poly (Legs m) δ) (j : Legs m) where
  B : Momentum δ → Momentum δ → (Legs m → Momentum δ) → ℝ
  regular : ∀ x y, Differentiable ℝ (B x y)
  add : ∀ x y z p, B (x + y) z p = B x z p + B y z p
  scale : ∀ (t : ℝ) x y p, B (t • x) y p = t * B x y p
  symmetric : ∀ x y p, B x y p = B y x p
  test : ∀ p : Legs m → Momentum δ, (∑ i, p i) = 0 → ∀ y,
    Nonempty (Insertion m (W m) (W (m-1)) (B (p j) y p))
  x : Momentum δ
  y : Momentum δ
  polarization : ∀ p, (∑ i, p i) = 0 → value P p = B x y p

/-- An anchored nonzero coefficient at m background variations. Its two test
legs are 0 and b+1. The arity, homogeneity and contributions of the other
legs are the data before applying the leading horizontal identities. -/
structure Expansion (δ : Type*) [Fintype δ] (W : ℕ → ℕ) (m : ℕ) where
  b : Fin (m+1)
  P : Poly (Legs m) δ
  homogeneous : P.IsHomogeneous (W m)
  first : Test W m P 0
  second : Test W m P b.succ
  old : ∀ j, j ≠ 0 → j ≠ b.succ → ∀ d ∈ P.support, others d j ≤ W (m-1)
  transport : ∀ q : Legs m → Momentum δ, (∑ i, q i) = 0 →
    ∃ T : Transport δ (m+1) (W m) (W (m+1)) (Fin.tail q),
      (T.P b).coeff (W m) = value P q
  anchored : ∃ F : Anchor.Form (0 : Legs m) δ (W m), F.top ≠ 0 ∧
    ∀ p : Legs m → Momentum δ, (∑ i, p i) = 0 →
      value P p = MvPolynomial.eval (Anchor.free 0 p) F.top

/-- A nonzero collected coefficient is visible on the closed subspace,
also after transfer to the second test slot. -/
theorem Expansion.nonzero (E : Expansion δ W m) :
    ∃ p, (∑ i, p i) = 0 ∧ value E.P p ≠ 0 := by
  obtain ⟨F,hF,he⟩ := E.anchored
  obtain ⟨p,hp,hv⟩ := F.detect E.b.succ hF
  exact ⟨p,hp,by rw [he p hp,← F.symbol E.b.succ hp]; exact hv⟩

theorem Test.tested_of_gap {P : Poly (Legs m) δ} {j : Legs m}
    (T : Test W m P j) (h : m ≠ 0 → W (m-1)+1 ≤ W m) : Tested P j := by
  refine ⟨⟨T.B, T.regular, T.add, T.scale, T.symmetric, ?_⟩, T.x, T.y, T.polarization⟩
  intro p hp z
  obtain ⟨I⟩ := T.test p hp z
  exact I.gauge h

theorem Test.tested {P : Poly (Legs m) δ} {j : Legs m}
    (T : Test W m P j) (h : First W m) : Tested P j :=
  T.tested_of_gap fun hm => by have := h.previous hm; omega

theorem Expansion.relation (E : Expansion δ W m) (h : First W m)
    (q : Legs m → Momentum δ) (hq : ∑ i, q i = 0) :
    ∃ H : Legs m → ℝ, H 0 = 0 ∧ H E.b.succ = value E.P q ∧ ∑ i, H i • q i = 0 := by
  obtain ⟨T,ht⟩ := E.transport q hq
  let H : Legs m → ℝ := Fin.cons 0 (fun i => (T.P i).coeff (W m))
  refine ⟨H, rfl, by simpa [H] using ht, ?_⟩
  rw [Fin.sum_univ_succ]
  simpa only [H, Fin.cons_zero, zero_smul, zero_add, Fin.cons_succ, Fin.tail, Momentum] using T.momentum h.next

/-- Principal-symbol estimate derived at the selected arity. -/
theorem Expansion.minimum (E : Expansion δ W m) (h : First W m) :
    Fintype.card δ ≤ m ∧ 3*(m+2) ≤ W m + 2 := by
  obtain ⟨p,hp,hv⟩ := E.nonzero
  have he := Symbol.minimum 0 E.b.succ (Fin.succ_ne_zero E.b).symm E.homogeneous
    (E.first.tested h) (E.second.tested h) ?_ (E.relation h) p hp hv
  · simpa only [Legs, Fintype.card_fin, Nat.add_le_add_iff_right] using he
  intro j hj hj' d hd
  have hm : m ≠ 0 := by
    intro hm
    subst m
    apply hj'
    have hb : E.b = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ E.b.isLt))
    rw [hb]
    apply Fin.ext
    have hh : j.val ≠ 0 := fun he => hj (Fin.ext he)
    have hlt : j.val < 2 := j.isLt
    change j.val = 1
    omega
  have := h.previous hm
  have := E.old j hj hj' d hd
  omega

/-- A nonzero defect with the local expansion and degree budget of Section 3
forces B ≥ D+2. At equality the least maximizing arity and degree are fixed. -/
theorem obstruction {B : ℕ}
    (budget : ∀ j, W j ≤ 2*(j+1) + B)
    (realized : ∀ j, j = 0 ∨ 0 < W j → Nonempty (Expansion δ W j)) :
    Fintype.card δ + 2 ≤ B ∧
      (B = Fintype.card δ + 2 →
        First W (Fintype.card δ) ∧ W (Fintype.card δ) = 3*Fintype.card δ + 4) := by
  obtain ⟨r,h⟩ := least budget
  obtain ⟨E⟩ := realized r h.present
  obtain ⟨hd,hdeg⟩ := E.minimum h
  have hw := Degrees.weight_and_equality (D := Fintype.card δ) (n := r + 2) (B := B)
    (by omega) hdeg (by have := budget r; omega)
  refine ⟨hw.1, fun he => ?_⟩
  obtain ⟨hr,hh⟩ := hw.2.2 he
  rw [← show r = Fintype.card δ by omega]
  exact ⟨h, by omega⟩

end GravityAction.Weight
