import GravityAction.Exclusion
import GravityAction.Minors
import GravityAction.Weight
import GravityAction.Action

/-!
The fourth-order implication on a real normed parameter domain. This
interface separates the passage from metric jets to local expansions and
rank-one polynomial data from the proof that such data force closedness.
-/
noncomputable section
namespace GravityAction.Converse
open Rotations Exclusion Intersection Weight MvPolynomial Action

abbrev Labels := Option Coord
abbrev Inputs := Labels × Coord → ℝ

/-- Specializing the full polynomial to six fixed polarization partners
gives the scalar quotient from the signed minors. Genericity of the plane
tests is proved in Frames and is not an input to this reduction. -/
def Charts (P : Minors.Columns Coord) : Prop :=
  ∃ Q : PlaneCharts.Poly, Relabel.Symbol Q ∧ ∃ y : Labels → Vec, ∃ w : Vec,
    ∀ p : Labels → Vec, eval (Function.uncurry p) P = PlaneCharts.value Q (PlaneCharts.pack p y w)

theorem Charts.zero {P : Minors.Columns Coord} (h : Charts P) : P = 0 := by
  obtain ⟨Q,hQ,y,w,he⟩ := h
  apply MvPolynomial.funext
  intro t
  have hh := he (Function.curry t)
  rw [Exclusion.zero hQ,PlaneCharts.value,map_zero] at hh
  rw [map_zero]
  exact hh

/-- The five nonanchor placements on rank-one input polarizations.
Transport data contain the lower orders of the horizontal identity. -/
structure Six (N : ℕ) where
  H : Labels → Minors.Columns Coord
  degree : (H none).IsHomogeneous 16
  transport : ∀ p : Labels → Vec,
    ∃ T : Ward.Transport Coord 5 16 N (p ∘ finSuccEquiv 4),
      ∀ i, (T.P i).coeff 16 = eval (Function.uncurry p) (H (finSuccEquiv 4 i))
  representatives : ∀ P : Minors.Columns Coord, P.IsHomogeneous 12 →
    (∀ i, H i = Minors.minor i * P) → Charts P

theorem Six.zero {N : ℕ} (h : Six N) (hn : N ≤ 18) : ∀ i, h.H i = 0 := by
  have he (p : Labels → Vec) : ∑ i, eval (Function.uncurry p) (h.H i) • p i = 0 := by
    obtain ⟨T,ht⟩ := h.transport p
    rw [← (finSuccEquiv 4).sum_comp]
    simpa only [ht,Function.comp_apply] using T.momentum hn
  obtain ⟨P,hp,hm⟩ := Minors.twelve h.H he h.degree
  have h0 := (h.representatives _ hp hm).zero
  intro i
  rw [hm,h0,mul_zero]

def Realized (D : ℕ) (W : ℕ → ℕ) : Prop :=
  ∀ m, m = 0 ∨ 0 < W m → Nonempty (Expansion (Fin D) W m)

/-- If a six-leg, degree-sixteen symbol is reached, the metric reduction
must give its rank-one placements. Other arities need no such input. -/
def AtSix (W : ℕ → ℕ) : Prop :=
  Selection.First W 4 → W 4 = 16 → ∃ t : Six (W 5), t.H none ≠ 0

theorem three (W : ℕ → ℕ) (budget : ∀ m, W m ≤ 2*(m+1)+4) (hr : Realized 3 W) :
    False := by
  have hh := (obstruction budget hr).1
  simp at hh

theorem four (W : ℕ → ℕ) (budget : ∀ m, W m ≤ 2*(m+1)+6)
    (hr : Realized 4 W) (hs : AtSix W) : False := by
  obtain ⟨hf,hw⟩ := (obstruction budget hr).2 (by simp)
  simp only [Fintype.card_fin] at hf hw
  obtain ⟨t,ht⟩ := hs hf hw
  exact ht (t.zero (by simpa [hw] using hf.next) none)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → E →L[ℝ] ℝ} {s : Set E}

/-- The local-potential conclusion under the two dimension-specific
symbol reductions. It does not assert spacetime locality of the potential. -/
theorem potential (op : IsOpen s) (hd : ∀ x ∈ s, DifferentiableAt ℝ A x)
    (reduce : ∀ x ∈ s, ∀ a b, Horizontal.exterior A x a b ≠ 0 →
      ∃ W : ℕ → ℕ, ((∀ m, W m ≤ 2*(m+1)+4) ∧ Realized 3 W) ∨
         ((∀ m, W m ≤ 2*(m+1)+6) ∧ Realized 4 W ∧ AtSix W)) :
    LocalAction A s := by
  refine Closed.localAction ?_ op hd
  intro x hx a b
  by_contra hn
  obtain ⟨W,⟨hw,hr⟩|⟨hw,hr,hs⟩⟩ := reduce x hx a b hn
  · exact three W hw hr
  · exact four W hw hr hs

end GravityAction.Converse
