import GravityAction.Weight
import GravityAction.FlatDegree
import GravityAction.Bianchi

/-!
The degree obstruction of Theorem 12. The two geometric inputs beyond the
horizontal expansions are the plane chart at flat data and, at count 18,
curvature descent of the degree-16 symbol. Neither bound on these symbols
is assumed. The parity condition records the action of minus the identity.
-/
noncomputable section
namespace GravityAction.Total
open Selection Weight FlatDegree

variable {D k : ℕ} {W : ℕ → ℕ}

structure Data (D k : ℕ) (W : ℕ → ℕ) : Prop where
  budget : ∀ j, W j ≤ k
  realized : ∀ j, j = 0 ∨ 0 < W j → Nonempty (Expansion (Fin D) W j)
  flat : First W D → k < W D + 2 → Nonempty (Chart D (W D))

theorem Data.selected (h : Data D k W) :
    ∃ m, First W m ∧ D ≤ m ∧ 3*(m+2) ≤ W m + 2 := by
  obtain ⟨m,hm⟩ := least (B := k) (W := W)
    (fun j => (h.budget j).trans (Nat.le_add_left _ _))
  obtain ⟨E⟩ := h.realized m hm.present
  obtain ⟨hd,hb⟩ := E.minimum hm
  exact ⟨m,hm,by simpa using hd,hb⟩

theorem Data.lower (h : Data D k W) (hD : 2 ≤ D) : 3*D+6 ≤ k := by
  obtain ⟨m,hm,hd,hb⟩ := h.selected
  apply Degrees.total_degree (n := m+2) (by omega) hb (h.budget m)
  intro he ht
  have : m = D := by omega
  subst m
  obtain ⟨c⟩ := h.flat hm ht
  have := c.bound hD
  omega

theorem Data.eighteen (h : Data 4 18 W) : First W 4 ∧ W 4 = 16 := by
  obtain ⟨m,hm,hd,hb⟩ := h.selected
  have ha := h.budget m
  have : m = 4 := by omega
  subst m
  refine ⟨hm,?_⟩
  by_contra hn
  obtain ⟨c⟩ := h.flat hm (by omega)
  have := c.bound (by decide)
  omega

/-- Curvature descent supplies a linear family together with detection
of the nonzero six-slot coefficient on actual curvatures. -/
structure LinearTerm where
  g : Rotations.Vec
  regular : ∀ i, g i ≠ 0
  L : Orbit.Pencil Curvature.Riem
  horizontal : Bianchi.Horizontal g L
  detected : ∃ T U, L T U ≠ 0

theorem four (h : Data 4 k W)
    (parity : ∃ a : ℝ, a ≠ 0 ∧ (-1:ℝ)^k * a = a)
    (descend : k = 18 → First W 4 → W 4 = 16 → Nonempty LinearTerm) :
    20 ≤ k := by
  have hk := h.lower (by decide)
  by_contra! hh
  have he : k = 18 := by
    by_contra ne
    have : k = 19 := by omega
    obtain ⟨a,ha,eq⟩ := parity
    rw [this] at eq
    norm_num at eq
    exact ha (by linarith)
  subst k
  obtain ⟨hf,hw⟩ := h.eighteen
  obtain ⟨l⟩ := descend rfl hf hw
  obtain ⟨T,U,ht⟩ := l.detected
  apply ht
  rw [Bianchi.linear_six l.regular l.horizontal]
  rfl

end GravityAction.Total
