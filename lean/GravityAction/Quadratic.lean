import GravityAction.PlaneCharts
import Mathlib.Algebra.MvPolynomial.Funext

/-!
Quadratic descent by affine representatives. A polynomial on a line
with the homogeneous scaling law is its quadratic coefficient. Compute
that coefficient algebraically, with no Taylor expansion at a zero leg.
-/
noncomputable section
namespace GravityAction.Quadratic
open Planes PlaneCharts Rotations Frames Polynomial
variable {σ : Type} {V : Type} [AddCommGroup V] [Module ℝ V]

def along (u : σ → ℝ) (L : V →ₗ[ℝ] (σ → ℝ)) (x : V) :=
  MvPolynomial.eval₂Hom C (fun i => C (u i) + C (L x i) * X)

theorem along_eval (u : σ → ℝ) (L : V →ₗ[ℝ] (σ → ℝ)) (x : V)
    (P : MvPolynomial σ ℝ) (t : ℝ) :
    eval t (along u L x P) = MvPolynomial.eval (u + L (t • x)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [along]
  | add p q hp hq => rw [map_add,eval_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,eval_mul,hp,map_mul]
    simp only [along,MvPolynomial.eval₂Hom_X',eval_add,eval_mul,eval_C,eval_X,
      MvPolynomial.eval_X,Pi.add_apply,map_smul,Pi.smul_apply,smul_eq_mul]
    rw [mul_comm (L x i)]

/-- Track the homogeneous pieces of orders zero, one and two under
adjoining a variable to a monomial. -/
theorem coefficients (u : σ → ℝ) (L : V →ₗ[ℝ] (σ → ℝ)) (P : MvPolynomial σ ℝ) :
    ∃ c : ℝ, ∃ f : V →ₗ[ℝ] ℝ, ∃ B : Fourth.Form V, ∀ x,
      (along u L x P).coeff 0 = c ∧ (along u L x P).coeff 1 = f x ∧
      (along u L x P).coeff 2 = B x x := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨a,0,0,fun x => by simp [along]⟩
  | add p q hp hq =>
    obtain ⟨a,f,A,ha⟩ := hp
    obtain ⟨b,g,B,hb⟩ := hq
    refine ⟨a+b,f+g,A+B,fun x => ?_⟩
    obtain ⟨a₀,a₁,a₂⟩ := ha x
    obtain ⟨b₀,b₁,b₂⟩ := hb x
    simp [a₀,a₁,a₂,b₀,b₁,b₂]
  | mul_X p i hp =>
    obtain ⟨a,f,A,ha⟩ := hp
    let l := (LinearMap.proj i : (σ → ℝ) →ₗ[ℝ] ℝ).comp L
    refine ⟨a*u i, u i • f + a • l, u i • A + f.smulRight l,fun x => ?_⟩
    obtain ⟨a₀,a₁,a₂⟩ := ha x
    rw [map_mul,show along u L x (MvPolynomial.X i) = C (u i) + C (L x i)*X from
      MvPolynomial.eval₂Hom_X' _ _ _,mul_add,← mul_assoc]
    simp [coeff_mul_C,a₀,a₁,a₂,l,LinearMap.smulRight_apply,mul_comm]

theorem homogeneous (u : σ → ℝ) (L : V →ₗ[ℝ] (σ → ℝ)) (P : MvPolynomial σ ℝ)
    (h : ∀ x : V, ∀ t : ℝ, t ≠ 0 →
      MvPolynomial.eval (u + L (t • x)) P = t^2 * MvPolynomial.eval (u + L x) P) :
    ∃ B : Fourth.Form V, ∀ x, MvPolynomial.eval (u + L x) P = B x x := by
  obtain ⟨_,_,B,hB⟩ := coefficients u L P
  refine ⟨B,fun x => ?_⟩
  have he : along u L x P = C (MvPolynomial.eval (u + L x) P)*X^2 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton (0:ℝ)).infinite_compl.mono
    intro t ht
    change eval t _ = eval t _
    rw [along_eval,h x t ht,eval_mul,eval_C,eval_pow,eval_X,mul_comm]
  rw [← (hB x).2.2,he,coeff_C_mul_X_pow,ite_eq_left rfl]


variable {ι : Type} [Fintype ι] [Nonempty ι] {L : ι → Pair →ₗ[ℝ] V}

/-- Adjoin a first plane to the remaining collection. -/
def frames (L : ι → Pair →ₗ[ℝ] V) (J : Pair →ₗ[ℝ] V) (i : Option ι) :=
  i.elim J L

def addFirst (x : Pair) (q : Tuple ι) (i : Option ι) := i.elim x q

omit [Fintype ι] in
theorem enlarged (h : Cover L) (J : Pair →ₗ[ℝ] V) : Cover (frames L J) := by
  intro i
  obtain ⟨j⟩ := ‹Nonempty ι›
  apply top_unique
  rw [← h (i.elim j id)]
  apply Submodule.span_mono
  rintro _ ⟨k,hk,y,rfl⟩
  refine ⟨some k, ?_, y, rfl⟩
  cases i <;> simp_all only [ne_eq,Option.elim_some,Option.some.injEq,
    id_eq,reduceCtorEq,not_false_eq_true]

omit [Nonempty ι] in
theorem anchor {a : V} {J : Pair →ₗ[ℝ] V} (hj : J (1,0) = a)
    {q y : Tuple ι} (hc : total L q = -a) (hy : Partners q y) :
    total (frames L J) (addFirst (1,0) q) = 0 ∧
      Partners (addFirst (1,0) q) (addFirst (0,1) y) := by
  constructor
  · change (∑ i, frames L J i (addFirst (1,0) q i)) = 0
    rw [Fintype.sum_option]
    change J (1,0) + total L q = 0
    rw [hj,hc,add_neg_cancel]
  · intro i
    cases i with
    | none => simp [det,addFirst]
    | some i => exact hy i


abbrev Six := Option Leg → Pair →ₗ[ℝ] Vec

def encode (M : Six) (p y : Tuple (Option Leg)) : Data :=
  pack (fun i => M (some i) (p (some i))) (fun i => M (some i) (y (some i))) (M none (y none))

def read (P : Poly) (M : Six) (p y : Tuple (Option Leg)) : ℝ := value P (encode M p y)

def directions (M : Six) : Tuple (Option Leg) →ₗ[ℝ] Data where
  toFun p := encode M p 0
  map_add' p q := by
    funext j
    fin_cases j <;> simp [encode,pack]
  map_smul' t p := by
    funext j
    fin_cases j <;> simp [encode,pack]

theorem encode_shift (M : Six) (p r y : Tuple (Option Leg)) (t : ℝ) :
    encode M (p + t • r) y = encode M p y + directions M (t • r) := by
  funext j
  fin_cases j <;> simp [encode,pack,directions]

/-- These identities come from the gauge symbol and the two homogeneous
degrees of P. They make sense also in a dependent pair of columns. -/
structure Laws (P : Poly) : Prop where
  shear : ∀ (M : Six) (p : Tuple (Option Leg)), total M p = 0 →
    ∀ y (t : Option Leg → ℝ), read P M p (fun i => y i + t i • p i) = read P M p y
  balance : ∀ (M : Six) (p : Tuple (Option Leg)), total M p = 0 →
    ∀ y (t : ℝ), t ≠ 0 → read P M (t • p) (t⁻¹ • y) = read P M p y
  first : ∀ (p y : Leg → Vec) (w : Vec) (t : ℝ),
    value P (pack p y (t • w)) = t^2 * value P (pack p y w)

variable {P : Poly} {q : Data}

theorem Laws.invariant (law : Laws P) (M : Six) :
    Invariant (LinearMap.ker (total M)) (read P M) where
  shear p hp := law.shear M p hp
  balance p hp := law.balance M p hp
  line p _ r _ y := by
    refine ⟨along (flatten (encode M p y)) (flatten.comp (directions M)) r P,fun t => ?_⟩
    rw [along_eval,read,value,encode_shift,map_add,LinearMap.comp_apply]

def six (q : Data) (z : Vec) : Six := frames (charts q) (axes z (q 10))

theorem first_pair (q : Data) (z : Vec) : axes z (q 10) (1,0) = z := by
  simp [axes_apply]

theorem read_first (q : Data) (P : Poly) (z : Vec) (p y : Tuple Leg) :
    read P (six q z) (addFirst (1,0) p) (addFirst (0,1) y) = value P (repack q p y) := by
  have he : six q z none (addFirst (0,1) y none) = q 10 := by
    change axes z (q 10) (0,1) = _
    simp [axes_apply]
  unfold read encode
  rw [he]
  rfl

theorem same (law : Laws P) (hq : Mixed.Full q) (z : Vec)
    {p y r s : Tuple Leg} (hp : total (charts q) p = -z) (hy : Partners p y)
    (hr : total (charts q) r = -z) (hs : Partners r s) :
    value P (repack q p y) = value P (repack q r s) := by
  obtain ⟨c,hc⟩ := Planes.constant (enlarged (cover hq) (axes z (q 10)))
    (law.invariant (six q z))
  obtain ⟨h₁,h₂⟩ := anchor (first_pair q z) hp hy
  obtain ⟨h₃,h₄⟩ := anchor (first_pair q z) hr hs
  rw [← read_first q P z,← read_first q P z r s]
  exact (hc _ _ h₁ h₂).trans (hc _ _ h₃ h₄).symm

theorem scale (law : Laws P) (z : Vec) (p y : Tuple Leg)
    (hp : total (charts q) p = -z) (hy : Partners p y) (t : ℝ) (ht : t ≠ 0) :
    value P (repack q (t • p) (t⁻¹ • y)) = t^2 * value P (repack q p y) := by
  have hh := law.balance (six q z) _ (anchor (first_pair q z) hp hy).1 (addFirst (0,1) y) t ht
  rw [read_first] at hh
  have he : six q z none ((t⁻¹ • addFirst (0,1) y) none) = t⁻¹ • q 10 := by
    change axes z (q 10) (t⁻¹ • (0,1)) = _
    rw [map_smul]
    simp [axes_apply]
  unfold read encode at hh
  rw [he,law.first] at hh
  rw [← hh]
  change _ = t^2 * (t⁻¹^2 * value P (repack q (t • p) (t⁻¹ • y)))
  rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ ht,one_pow,one_mul]


/-- The descended quadratic evaluates P on every closed choice of the
other five normalized representatives, including the original frame. -/
def Represents (P : Poly) (q : Data) (B : Fourth.Form Vec) : Prop :=
  ∀ p y, Partners p y → value P (repack q p y) =
    B (-(total (charts q) p)) (-(total (charts q) p))

theorem Represents.original {B : Fourth.Form Vec} (h : Represents P q B) :
    value P q = B (-moment q) (-moment q) := by
  have he : total (charts q) base = moment q := by
    simp [moment,total,base,left_apply]
  have hh := h base fixed (fun i => by simp [base,fixed,det])
  rwa [restore,he] at hh

theorem descent (law : Laws P) (hq : Mixed.Full q) :
    ∃ B : Fourth.Form Vec, Represents P q B := by
  obtain ⟨S,hS⟩ := compensate hq
  let p (z : Vec) := translated (S (-z - moment q))
  have hr (z : Vec) : MvPolynomial.eval (offset q S + linear q S z) P =
      value P (repack q (p z) fixed) := by
    rw [← affine]; rfl
  have hp (z) : Partners (p z) fixed := preserve _
  have hom (z : Vec) (t : ℝ) (ht : t ≠ 0) :
      MvPolynomial.eval (offset q S + linear q S (t • z)) P =
        t^2 * MvPolynomial.eval (offset q S + linear q S z) P := by
    rw [hr,hr,← scale law z (p z) fixed (hS z) (hp z) t ht]
    exact same law hq (t • z) (hS _) (hp _) (by rw [map_smul,hS,smul_neg]) ((hp z).scale ht)
  obtain ⟨B,hB⟩ := homogeneous _ _ P hom
  refine ⟨B,fun r s hs => ?_⟩
  rw [← hB,hr]
  exact same law hq _ (by rw [neg_neg]) hs (hS _) (hp _)

end GravityAction.Quadratic
