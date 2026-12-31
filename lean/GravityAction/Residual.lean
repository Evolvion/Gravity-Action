import GravityAction.Weight
import GravityAction.Closure

/-!
Closedness step of Appendix A. A residual two-form has no a priori
closedness, so its seven-slot coefficient is tested only on its two
gauge legs. The proof never uses a momentum identity for that residual.
-/
noncomputable section
namespace GravityAction.Residual
open Rotations Curvature Sectional Closure Weight Symbol

abbrev Seven := Legs 5
abbrev Form (ι : Type) := ContinuousMultilinearMap ℝ (fun _ : ι => Riem) ℝ

/-- Input after subtraction of the leading six-slot term. The preceding
six-slot degree is bounded by 15. The integrated coefficients of degree
18 are supplied before the two gauge identities have been extracted. -/
structure Term where
  W : ℕ → ℕ
  previous : W 4 ≤ 15
  degree : W 5 = 18
  a : Seven
  b : Seven
  distinct : a ≠ b
  P : Poly Seven Coord
  homogeneous : P.IsHomogeneous 18
  first : Test W 5 P a
  second : Test W 5 P b
  old : ∀ j, j ≠ a → j ≠ b → ∀ d ∈ P.support, others d j ≤ W 4

/-- Cubic factors on the five differentiated legs, squares on the two
test legs. These require 19 derivatives, while only 18 are available. -/
theorem Term.zero (T : Term) (p : Seven → Vec) (hp : ∑ i, p i = 0) : value T.P p = 0 := by
  by_contra hn
  obtain ⟨q,hq,hg,hv⟩ := witness T.P p hp hn
  have ht := T.previous
  have hd := T.degree
  have hgap : 5 ≠ (0:ℕ) → T.W 4 + 1 ≤ T.W 5 := by omega
  have hb := degree_given_arity T.a T.b T.distinct T.homogeneous
    (T.first.tested_of_gap hgap) (T.second.tested_of_gap hgap)
    (fun j ja jb d hm => by have := T.old j ja jb d hm; omega)
    (by simp [Seven,Legs,Coord]) q hq hg hv
  simp [Seven,Legs] at hb

/-- If the symbol of the transgressed exterior derivative is the cyclic
sum of the three residual placements (including their signs), the
exterior derivative vanishes. The symbol formula is an explicit input. -/
theorem closed (b : Coord ↪ Seven) (dω : Form Seven)
    (symbol : ∀ p u : Seven → Vec, ∑ i, p i = 0 →
      ∃ T : Fin 3 → Term,
        minor b p * dω (fun j => K (p j) (u j)) = ∑ i, value (T i).P p) : dω = 0 := by
  apply detect b (by simp [Seven,Legs])
  intro p u hp
  obtain ⟨T,he⟩ := symbol p u hp
  rw [he]
  exact Finset.sum_eq_zero fun i _ => (T i).zero p hp

/-- Once closedness restores the full horizontal expansion, the
six-input cancellation excludes the residual. Here j counts backgrounds, so the arity is j+2. -/
theorem no_residual (W : ℕ → ℕ)
    (budget : ∀ j, W j ≤ 2*(j+2) + 4)
    (six : W 4 ≤ 15)
    (realized : ∀ j, j = 0 ∨ 0 < W j → Nonempty (Expansion Coord W j)) : False := by
  obtain ⟨r,h⟩ := Selection.least (B := 6) (W := W) (fun j => by have := budget j; omega)
  obtain ⟨E⟩ := realized r h.present
  obtain ⟨hd,hdeg⟩ := E.minimum h
  simp only [Coord,Fintype.card_fin] at hd
  have := budget r
  have hr : r = 4 := by omega
  subst r
  omega

end GravityAction.Residual
