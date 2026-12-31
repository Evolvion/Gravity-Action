import GravityAction.Flat
import GravityAction.Blocks
import GravityAction.Ward

/-!
Extract separate infinitesimal rotations at a vanishing leg, apply exchange,
then use the degree of the polynomial in closed plane representatives.
The passage from the metric symbol to the plane coordinates is an input.
-/
noncomputable section
namespace GravityAction.FlatDegree
open Flat Polynomial

variable {D W : ℕ}

structure Balance (D : ℕ) (c : ℝ) where
  j : Fin (D+1)
  Δ : Fin (D+1) → ℝ[X]
  J : Fin (D+1) → ℝ[X]
  minor : (Δ j).coeff 0 ≠ 0
  others : ∀ i, i ≠ j → (Δ i).coeff 0 = 0
  order : ∀ i, X^2 ∣ J i
  weighted : ∀ r : ℝ, ∑ i, (Δ i).eval r * (J i).eval r = 0
  quadratic : (J j).coeff 2 = c

theorem Balance.separate {c : ℝ} (b : Balance D c) : c = 0 := by
  have he : ∑ i, b.Δ i * b.J i = 0 := by
    apply Polynomial.funext
    intro x
    simp [eval_finsetSum,b.weighted]
  have hc (i : Fin (D+1)) :
      (b.Δ i * b.J i).coeff 2 = (b.Δ i).coeff 0 * (b.J i).coeff 2 := by
    obtain ⟨p,hp⟩ := b.order i
    rw [hp,mul_left_comm,coeff_X_pow_mul',coeff_X_pow_mul']
    simp
  have h := congrArg (fun p : ℝ[X] => p.coeff 2) he
  simp only [finsetSum_coeff,hc,coeff_zero] at h
  rw [Finset.sum_eq_single b.j (fun i _ hi => by rw [b.others i hi,zero_mul])
    (by simp),b.quadratic] at h
  exact (mul_eq_zero.mp h).resolve_left b.minor

abbrev V (D : ℕ) := Vec (Fin D)

/-- The polarized coefficient in one leg with all other arguments fixed.
The input is the full weighted identity on the independent momenta. -/
structure Slice (g : V D) (B : Form (Fin D)) : Prop where
  left : ∀ x y, B x y = B y x
  right : ∀ x y u v, B x y u v = B x y v u
  shear : ∀ x v, B x x x v = 0
  vary : ∀ i j x y u v, Nonempty (Balance D
    (B (turn g i j x) y u v + B x (turn g i j y) u v +
    B x y (turn g i j u) v + B x y u (turn g i j v)))

theorem Slice.invariant {g : V D} {B : Form (Fin D)} (s : Slice g B) : Invariant g B :=
  ⟨s.left,s.right,s.shear,fun i j x y u v => by
    obtain ⟨b⟩ := s.vary i j x y u v
    exact b.separate⟩

/-- Value of the representative polynomial at a pair of missing blocks.
The limiting identification with the bidegree-(2,2) coefficient is supplied
by the chart. The separate invariance and cancellation are consequences. -/
structure Boundary (g : V D) (c : ℝ) where
  P : V D → V D → V D → V D → ℝ
  exchange : ∀ x u y v, P x u y v = -P y v x u
  slices : ∀ y v, ∃ B, Slice g B ∧ ∀ x u, P x u y v = B x x u u
  value : ∃ x u y v, P x u y v = c

theorem Boundary.vanish {g : V D} (hD : 2 ≤ D) (hg : ∀ i, g i ≠ 0)
    {c : ℝ} (b : Boundary g c) : c = 0 := by
  obtain ⟨x,u,y,v,h⟩ := b.value
  rw [← h]
  refine alternating hg (i := ⟨0,by omega⟩) (j := ⟨1,by omega⟩) (by intro he; have ht := congrArg Fin.val he; exact Nat.zero_ne_one ht)
    b.P b.exchange ?_ x u y v
  intro a d
  obtain ⟨B,hb,he⟩ := b.slices a d
  exact ⟨B,hb.invariant,he⟩

/-- D+2 plane representatives in two coordinates each, subject to D
closure equations. A block label outside J can index any unused axes. -/
structure Chart (D W : ℕ) where
  g : V D
  metric : ∀ i, g i ≠ 0
  P : MvPolynomial (Fin (D+4)) ℝ
  degree : P.totalDegree + (3*D+4) ≤ W
  nonzero : P ≠ 0
  block : Fin (D+4) → Fin (D+4)
  J : Finset (Fin (D+4))
  count : J.card = D/2 + 2
  boundary : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → ∀ x : Fin (D+4) → ℝ,
      (∀ a, block a = i ∨ block a = j → x a = 0) →
      Nonempty (Boundary g (MvPolynomial.eval x P))

theorem Chart.bound (hD : 2 ≤ D) (c : Chart D W) : 3*D+4+D/2 < W := by
  by_contra! h
  apply c.nonzero
  apply Blocks.twoMissing c.P c.block c.J (by have := c.count; have := c.degree; omega)
  intro i hi j hj hij x hx
  obtain ⟨b⟩ := c.boundary i hi j hj hij x hx
  exact b.vanish hD c.metric

end GravityAction.FlatDegree
