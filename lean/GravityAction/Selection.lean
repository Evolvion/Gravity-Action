import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-! Selection of the least maximizer in Section 3, with no truncation
of the set of arities. Index m counts background directions, so the
paper's n is m+2. A missing term can be assigned degree zero. -/
namespace GravityAction.Selection

def First (W : ℕ → ℕ) (m : ℕ) : Prop :=
  (∀ j, W j + 2*m ≤ W m + 2*j) ∧ (∀ j < m, W j + 2*m < W m + 2*j)

variable {W : ℕ → ℕ} {m B : ℕ}

theorem least (bound : ∀ j, W j ≤ 2*(j+1) + B) : ∃ m, First W m := by
  classical
  let slack (j : ℕ) := 2*(j+1) + B - W j
  have he : ∃ a : ℕ, ∃ j, slack j = a := ⟨_,0,rfl⟩
  let a := Nat.find he
  have ha : ∃ j, slack j = a := Nat.find_spec he
  let m := Nat.find ha
  have hm : slack m = a := Nat.find_spec ha
  have low (j : ℕ) : a ≤ slack j := Nat.find_min' he ⟨j,rfl⟩
  refine ⟨m, ?_, ?_⟩
  · intro j
    have := low j
    unfold slack at *
    have := bound j
    have := bound m
    omega
  · intro j hj
    have ne : slack j ≠ a := Nat.find_min ha hj
    have := low j
    unfold slack at *
    have := bound j
    have := bound m
    omega

theorem First.previous (h : First W m) (hm : m ≠ 0) : W (m-1)+2 < W m := by
  have := h.2 (m-1) (by omega)
  omega

theorem First.next (h : First W m) : W (m+1) ≤ W m + 2 := by
  have := h.1 (m+1)
  omega

/-- At positive arity a zero degree assigned to an absent symbol cannot
win, even if the original two-slot degree is zero. -/
theorem First.present (h : First W m) : m = 0 ∨ 0 < W m := by
  by_cases hm : m = 0
  · exact Or.inl hm
  · have := h.previous hm
    omega

end GravityAction.Selection
