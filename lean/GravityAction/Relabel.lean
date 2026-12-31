import GravityAction.Quadratic

/-!
Comparison of the two evaluations in equation (14). Start with a
polynomial in the five free momenta and six partners. Relabel the
background frames, transfer each scale into its partner and identify
the resulting factor with the descended quadratic of Lemma 5.
-/
noncomputable section
namespace GravityAction.Relabel
open Rotations Frames Planes PlaneCharts Quadratic Intersection Placement

def Same (q z : Data) : Prop :=
  z 10 = q 10 ∧ ∀ i : Leg, Oriented (q (left i)) (q (right i)) (z (left i)) (z (right i))

theorem same_value {P : Poly} {q z : Data} {B : Fourth.Form Vec} (h : Represents P q B)
    (hz : Same q z) : value P z = B (-moment z) (-moment z) := by
  choose p y hp h₁ h₂ using hz.2
  have he (i) : charts q i (p i) = z (left i) := h₁ i
  have hf (i) : charts q i (y i) = z (right i) := h₂ i
  have hr : repack q p y = z := by
    simp only [repack,he,hf,← hz.1]
    funext j
    fin_cases j <;> rfl
  have hm : total (charts q) p = moment z := by simp [total,moment,he]
  simpa only [hr,hm] using h p y hp

theorem rotated {q z : Data} {i : Coord} (h : Same (q ∘ turn i) z) :
    Same q (z ∘ turn (-i)) := by
  have ht (j : Coord) :
      Oriented (q (a j)) (q (b j)) ((z ∘ turn (-i)) (a j)) ((z ∘ turn (-i)) (b j)) := by
    have hh := h.2 (some (j-i))
    fin_cases i <;> fin_cases j <;> exact hh
  refine ⟨h.1,fun j => ?_⟩
  cases j with
  | none => exact h.2 none
  | some j => exact ht j

theorem moment_turn (z : Data) (i : Coord) : moment (z ∘ turn i) = moment z := by
  unfold moment
  rw [Fintype.sum_option,Fintype.sum_option]
  congr 1
  have he (j : Coord) : (z ∘ turn i) (left (some j)) = z (left (some (i+j))) := by
    fin_cases i <;> fin_cases j <;> rfl
  simp only [he]
  exact Equiv.sum_comp (Equiv.addLeft i) (fun j => z (left (some j)))

def scaled (z : Data) (t : Coord → ℝ) : Data :=
  ![z 0,z 1,t 0 • z 2,z 3,t 1 • z 4,z 5,t 2 • z 6,z 7,t 3 • z 8,z 9,z 10]

def partners (z : Data) (t : Coord → ℝ) : Data :=
  ![z 0,z 1,z 2,t 0 • z 3,z 4,t 1 • z 5,z 6,t 2 • z 7,z 8,t 3 • z 9,z 10]

def move (z : Data) (t : Coord → ℝ) : Data := partners (scaled z t) (fun i => (t i)⁻¹)

theorem move_same {q z : Data} (h : Same q z) {t : Coord → ℝ} (ht : ∀ i, t i ≠ 0) :
    Same q (move z t) := by
  refine ⟨h.1,fun j => ?_⟩
  cases j with
  | none => exact (h.2 none).scale (ht 3)
  | some j =>
    fin_cases j
    · exact h.2 (some 0)
    · exact (h.2 (some 1)).scale (ht 0)
    · exact (h.2 (some 2)).scale (ht 1)
    · exact (h.2 (some 3)).scale (ht 2)

theorem moment_move (z : Data) (t : Coord → ℝ) :
    moment (move z t) = moved (z 0) ![z 2,z 4,z 6,z 8] t := by
  simp [moment,Fintype.sum_option,Coord,Fin.sum_univ_succ,move,scaled,partners,left,a,moved]
  abel


def minor (z : Data) : ℝ := vol (z 2) (z 4) (z 6) (z 8)

theorem minor_scale (z : Data) (t : Coord → ℝ) :
    minor (scaled z t) = (∏ i, t i) * minor z := by
  unfold minor vol
  rw [← Matrix.det_mul_column]
  congr 1
  ext i j
  fin_cases i <;> rfl

theorem restore_scales (z : Data) (t : Coord → ℝ) (ht : ∀ i, t i ≠ 0) :
    partners (move z t) t = scaled z t := by
  funext k
  fin_cases k <;> simp [partners,move,scaled,smul_smul,ht]

/-- Metric input: the two raw placements at the five fixed covectors
and their expansions when the distinguished momentum is shifted. The
identity uses the original polynomial and unexpanded minor. -/
structure Expansion (P : Poly) (z : Data) where
  positive : Coefficients.Raw (z 0) (z 2) (z 4) (z 6) (z 8)
  negative : Coefficients.Raw (-(z 0)) (z 2) (z 4) (z 6) (z 8)
  output0 : Shift (positive.Y (z 10) (z 10))
  output1 : Shift (negative.Y (z 1) (z 1))
  identity : ∀ t : Coord → ℝ, (∀ i, t i ≠ 0) →
    MvPolynomial.eval t (output1.value - output0.value) =
      minor (scaled z t) * value P (scaled z t)

/-- The cyclic sign and partner degrees of the common quotient. -/
structure Symbol (P : Poly) : Prop extends Laws P where
  cycle : ∀ (z : Data) (i : Coord), value P (z ∘ turn i) = (-1:ℝ)^i.val * value P z
  squares : ∀ (z : Data) (t : Coord → ℝ),
    value P (partners z t) = (∏ i, t i ^ 2) * value P z
  expansions : ∀ z : Data, minor z ≠ 0 → Nonempty (Expansion P z)

variable {P : Poly} {q z : Data} {B : Fourth.Form Vec} {i : Coord}

theorem scaled_value (s : Symbol P) (h : Represents P q B) (hz : Same (q ∘ turn i) z)
    (t : Coord → ℝ) (ht : ∀ j, t j ≠ 0) :
    minor (scaled z t) * value P (scaled z t) =
      (-1:ℝ)^i.val * minor z * (∏ j, t j ^ 3) *
      B (-(moved (z 0) ![z 2,z 4,z 6,z 8] t)) (-(moved (z 0) ![z 2,z 4,z 6,z 8] t)) := by
  have he := same_value h (rotated (move_same hz ht))
  rw [moment_turn,moment_move] at he
  have hs := s.cycle (move z t ∘ turn (-i)) i
  rw [Frames.cycle,he] at hs
  have hh := s.squares (move z t) t
  rw [restore_scales z t ht,hs] at hh
  rw [minor_scale,hh,Finset.prod_pow,Finset.prod_pow]
  ring

theorem compare (s : Symbol P) (h : Represents P q B) (hz : Same (q ∘ turn i) z)
    (hd : minor z ≠ 0) (hp : z 0 = z 2 + z 4 + z 6)
    (hw : z 10 ∈ Submodule.span ℝ {z 0,z 2,z 4})
    (hv : z 1 ∈ Submodule.span ℝ {-(z 0),z 2,z 4}) : B (z 0) (z 0) = 0 := by
  obtain ⟨E⟩ := s.expansions z hd
  let C : Comparison (z 0) (z 2) (z 4) (z 6) (z 8) (z 10) (z 1) ((-1:ℝ)^i.val) B :=
    ⟨E.positive,E.negative,E.output0,E.output1,fun t ht =>
      (E.identity t ht).trans (scaled_value s h hz t ht)⟩
  exact C.zero (pow_ne_zero _ (by norm_num)) hp hd hw hv

end GravityAction.Relabel
