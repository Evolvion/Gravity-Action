import GravityAction.Pullback

/-!
The four spatial integrations in Appendix A on a finite parameter
family. The domain is a coordinate cube and the parameter space is
finite dimensional. Equal values on opposite faces remove the boundary
term. In particular compact support in the open cube suffices.
-/
noncomputable section
namespace GravityAction.Transgression
open Homotopy ContinuousAlternatingMap

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

theorem negative (B : ℝ × E → Form (ℝ × E) (n+1)) :
    primitive (-B) = -primitive B := by
  funext x
  simp [primitive,intervalIntegral.integral_neg]

theorem congr (B : ℝ × E → Form (ℝ × E) (n+1)) {x y : E}
    (h : ∀ t, B (t,x) = B (t,y)) : primitive B x = primitive B y := by
  simp only [primitive,h]

theorem step [FiniteDimensional ℝ E] {B : ℝ × E → Form (ℝ × E) (n+1)}
    (hb : ContDiff ℝ 1 B) (boundary : ∀ x, B (1,x) = B (0,x)) :
    extDeriv (primitive B) = -primitive (extDeriv B) := by
  funext x
  apply eq_neg_of_add_eq_zero_left
  rw [cylinder hb x,boundary,sub_self]

abbrev Cube (E : Type*) := ℝ × ℝ × ℝ × ℝ × E

def Matched (B : Cube E → Form (Cube E) n) : Prop :=
  (∀ x, B (1,x) = B (0,x)) ∧
  (∀ t x, B (t,1,x) = B (t,0,x)) ∧
  (∀ t u x, B (t,u,1,x) = B (t,u,0,x)) ∧
  (∀ t u v x, B (t,u,v,1,x) = B (t,u,v,0,x))

def integrate (B : Cube E → Form (Cube E) (n+4)) :=
  primitive (primitive (primitive (primitive B)))

variable [FiniteDimensional ℝ E]

/-- The four minus signs cancel. The convention also agrees with
placing four spatial arguments after the variation arguments. -/
theorem commute {B : Cube E → Form (Cube E) (n+4)}
    (h : ContDiff ℝ 1 B) (hd : Matched B) :
    extDeriv (integrate B) = integrate (extDeriv B) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hd
  have ha := step h h₁
  have hb := step (regular h) (fun x => congr _ fun t => h₂ t x)
  have hc := step (regular (regular h)) (fun x => congr _ fun u => congr _ fun t => h₃ t u x)
  have he := step (regular (regular (regular h)))
    (fun x => congr _ fun v => congr _ fun u => congr _ fun t => h₄ t u v x)
  unfold integrate
  rw [he,hc,hb,ha]
  simp only [negative,neg_neg]

/-- Pull back a form to a family, then integrate its four spatial
coordinates. Closedness of the input is not required. -/
theorem exterior {ω : V → Form V (n+4)} {H : Cube E → V}
    (hω : ContDiff ℝ 1 ω) (hH : ContDiff ℝ 2 H)
    (hd : Matched (Pullback.form ω H)) :
    extDeriv (integrate (Pullback.form ω H)) = integrate (Pullback.form (extDeriv ω) H) := by
  have he : extDeriv (Pullback.form ω H) = Pullback.form (extDeriv ω) H := by
    funext x
    unfold Pullback.form
    exact extDeriv_pullback (hω.differentiable one_ne_zero _) hH.contDiffAt (by simp)
  rw [commute (Pullback.regular hω hH) hd,he]

end GravityAction.Transgression
