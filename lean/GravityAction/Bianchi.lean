import GravityAction.Rotations

/-!
The derivative acts on both bivector slots of the raw tensor. Proving
its equality to the derivative in the Bianchi subspace removes any
assumption about projection, orbit dimension or choice of spanning orbits.
-/
noncomputable section
namespace GravityAction.Bianchi
open Axes Curvature Rotations Finset Orbit

/-- Infinitesimal action on a rank-four tensor, via its two antisymmetric pairs. -/
def move (J : Vec →ₗ[ℝ] Vec) : Raw →ₗ[ℝ] Raw where
  toFun T p q := (∑ x, action J x p * T x q) + (∑ y, T p y * action J y q)
  map_add' T U := by
    funext p q
    simp [mul_add,add_mul,sum_add_distrib,add_add_add_comm]
  map_smul' t T := by
    funext p q
    simp [mul_add,mul_sum,mul_left_comm,mul_assoc]

variable (w : Axes.Weight) (i : Axis) (k : Bool)

theorem move_unit (x y : Face) :
    move (rotate w i k) (unit x y) =
      (turn w i k x).1 • unit (turn w i k x).2 y +
      (turn w i k y).1 • unit x (turn w i k y).2 := by
  funext p q
  simp only [move,LinearMap.coe_mk,AddHom.coe_mk]
  rw [sum_eq_single x, sum_eq_single y]
  · simp [action_rotate,unit_apply,Pi.single_apply,ite_and,mul_ite,ite_mul]
    split_ifs <;> rfl
  · intro j _ hj
    simp [unit_apply,hj]
  · simp
  · intro j _ hj
    simp [unit_apply,hj]
  · simp

theorem vol_sum : vol = ∑ j : Axis, (unit (r j) (s j) + unit (s j) (r j)) := by
  funext p q
  rcases p with ⟨j,l⟩
  rcases q with ⟨m,n⟩
  cases l <;> cases n <;> simp [Finset.sum_apply,unit_apply,vol,r,s,ite_and,eq_comm]

theorem cyclic_sum {Z : Type*} [AddCommMonoid Z] (f : Axis → Z) :
    ∑ j, f j = f i + f (i+1) + f (i+2) := by
  fin_cases i <;> simp [Axis, Fin.sum_univ_succ] <;> abel

/-- The oriented four-vector is fixed by all six generators. -/
theorem move_vol : move (rotate w i k) vol = 0 := by
  obtain ⟨ma,mb,mc,md,na,nb,nc,nd⟩ := turn_table w i
  have hr (l : Bool) : turn w i l (r i) = (0,r i) := by simp [turn,r]
  have hs (l : Bool) : turn w i l (s i) = (0,s i) := by simp [turn,s]
  rw [vol_sum, cyclic_sum i]
  change move _ ((unit (r i) (s i) + unit (s i) (r i)) +
    (unit (a i) (b i) + unit (b i) (a i)) + (unit (c i) (d i) + unit (d i) (c i))) = 0
  cases k <;>
    simp only [map_add,move_unit,hr,hs,ma,mb,mc,md,na,nb,nc,nd] <;> module

theorem bianchi_sym_unit (x y : Face) : bianchi (sym (unit x y)) = vol x y / 2 := by
  rcases x with ⟨j,l⟩
  rcases y with ⟨m,n⟩
  unfold bianchi
  rw [sum_eq_single j]
  · cases l <;> cases n <;> simp [sym,unit_apply,vol,r,s]
  · intro o _ ho
    simp [sym,unit_apply,r,s,ho]
  · simp

theorem unit_formula (x y : Face) :
    (products.P x y).val = (1/2 : ℝ) • (unit x y + unit y x) - (vol x y / 6) • vol := by
  change projectRaw (unit x y) = _
  rw [projectRaw, bianchi_sym_unit]
  have hs : sym (unit x y) = (1/2 : ℝ) • (unit x y + unit y x) := by
    funext p q
    simp [sym,unit_apply,and_comm]
    ring
  rw [hs,show vol x y / 2 / 3 = vol x y / 6 by ring]

set_option maxHeartbeats 800000 in
theorem turn_pair (x y : Face) :
    (turn w i k x).1 * vol (turn w i k x).2 y +
      (turn w i k y).1 * vol x (turn w i k y).2 = 0 := by
  obtain ⟨ma,mb,mc,md,na,nb,nc,nd⟩ := turn_table w i
  have hr (l : Bool) : turn w i l (r i) = (0,r i) := by simp [turn,r]
  have hs (l : Bool) : turn w i l (s i) = (0,s i) := by simp [turn,s]
  have h1 : i + 1 ≠ i := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h3 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
  cases k <;> rcases face_cases i x with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases face_cases i y with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [hr,hs,ma,mb,mc,md,na,nb,nc,nd] <;>
    simp [vol,r,s,a,b,c,d,h1,h2,h3,Ne.symm h1,Ne.symm h2,Ne.symm h3]

/-- Equality in the ambient tensor space. In particular there is no
projection of the infinitesimal action in the horizontality hypothesis. -/
theorem move_product (x y : Face) :
    move (rotate w i k) (products.P x y).val = (delta products w i k x y).val := by
  simp only [delta, Submodule.coe_add,Submodule.coe_smul_of_tower,unit_formula,
    map_sub,map_smul,map_add,move_unit,move_vol]
  apply sub_eq_zero.mp
  calc
    _ = ((turn w i k x).1 * vol (turn w i k x).2 y +
      (turn w i k y).1 * vol x (turn w i k y).2) • ((1/6:ℝ) • vol) := by module
    _ = 0 := by rw [turn_pair,zero_smul]

theorem move_combine (t : Face × Face → ℝ) :
    move (rotate w i k) (combine products.P t).val = (combine (delta products w i k) t).val := by
  simp [combine,move_product]

/-- Horizontality at every curvature tensor against every skew endomorphism.
The equality for U uses the derivative of the four-index tensor itself. -/
def Horizontal (g : Vec) (L : Pencil Riem) : Prop :=
  ∀ J : Vec →ₗ[ℝ] Vec, Skew g J → ∀ T U : Riem, move J T.val = U.val → (L T).curryLeft U = 0

/-- Lemma 14 in a diagonal frame of any real signature. Horizontality
already suffices, without an extra hypothesis of frame invariance. -/
theorem linear_six {g : Vec} (hg : ∀ j, g j ≠ 0) {L : Pencil Riem}
    (h : Horizontal g L) : L = 0 := by
  have hb : Basic products (ratio g) L := by
    intro u v t
    exact h _ (rotate_skew hg u v) _ _ (move_combine (ratio g) u v t)
  exact hb.vanishes (fun _ _ => div_ne_zero (hg _) (hg _))

end GravityAction.Bianchi
