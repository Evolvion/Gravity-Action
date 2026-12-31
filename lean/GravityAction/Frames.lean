import Mathlib.Topology.Algebra.Polynomial
import GravityAction.Intersection
import GravityAction.PlaneRank
import GravityAction.Mixed

/-!
Genericity for the four restrictions. A frame lists four ordered pairs,
the final pair and the fixed partner of slot zero. For each of the four
choices of the second slot, test the two generators and their sum. The
nonvanishing of each product is certified at an explicit frame and
propagated by polynomial interpolation.
-/
noncomputable section
namespace GravityAction.Frames
open Rotations Intersection Polynomial Filter Topology

abbrev Scene (R : Type) := Fin 11 → Column R
abbrev Data := Scene ℝ

def a (i : Coord) : Fin 11 := ![0,2,4,6] i
def b (i : Coord) : Fin 11 := ![1,3,5,7] i
def turn (i : Coord) : Fin 11 → Fin 11 :=
  ![a i, b i, a (i+1), b (i+1), a (i+2), b (i+2), a (i+3), b (i+3), 8, 9, 10]

def first {R : Type} (q : Scene R) : PlaneRank.Frames R := fun i => q i.castSucc.castSucc.castSucc

def localTest {R : Type} [CommRing R] (q : Scene R) (p : Column R) : R :=
  let L := cut (q 0) (q 1) (q 10)
  test (q 0) (q 1) (q 10) (q 8) (L (q 2) (q 3)) (L (q 4) (q 5)) (L (q 6) (q 7)) p

def score {R : Type} [CommRing R] (q : Scene R) : R :=
  localTest q (q 0) * localTest q (q 1) * localTest q (q 0 + q 1)

def trial : Data :=
  ![![1,1,1,0],![1,2,3,0],e 0,e 3,e 1,e 3,e 2,e 3,e 3,e 0+e 1,e 2]

theorem cycle (i : Coord) (q : Data) : (q ∘ turn (-i)) ∘ turn i = q := by
  funext k
  fin_cases i <;> fin_cases k <;> rfl

theorem expand_vol (x y z u : Vec) :
    vol x y z u =
      x 0 * (y 1*z 2*u 3 - y 1*z 3*u 2 - y 2*z 1*u 3 + y 2*z 3*u 1 + y 3*z 1*u 2 - y 3*z 2*u 1)
    - x 1 * (y 0*z 2*u 3 - y 0*z 3*u 2 - y 2*z 0*u 3 + y 2*z 3*u 0 + y 3*z 0*u 2 - y 3*z 2*u 0)
    + x 2 * (y 0*z 1*u 3 - y 0*z 3*u 1 - y 1*z 0*u 3 + y 1*z 3*u 0 + y 3*z 0*u 1 - y 3*z 1*u 0)
    - x 3 * (y 0*z 1*u 2 - y 0*z 2*u 1 - y 1*z 0*u 2 + y 1*z 2*u 0 + y 2*z 0*u 1 - y 2*z 1*u 0) := by
  unfold vol Coord at *
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.det_fin_three,Matrix.submatrix_apply,
    Fin.val_succ,Fin.val_zero,frame,Matrix.of_apply]
  norm_num [Fin.succAbove,Fin.succ,Fin.castSucc]
  ring

set_option maxHeartbeats 1500000 in
theorem trial_score : score trial ≠ 0 := by
  have h (i : Coord) : vol (trial 0) (trial 1) (trial 10) (e i) = if i = 3 then 1 else 0 := by
    fin_cases i <;> norm_num [expand_vol,trial,e,Pi.single_apply]
  have hc (i : Coord) (hi : i ≠ 3) : cut (trial 0) (trial 1) (trial 10) (e i) (e 3) = e i := by
    simp [cut,h,hi]
  have hv : trial 0 + trial 1 = ![2,3,4,0] := by
    funext j
    fin_cases j <;> norm_num [trial]
  unfold score localTest
  dsimp only
  rw [hv]
  have h0 : trial 2 = e 0 := rfl
  have h1 : trial 4 = e 1 := rfl
  have h2 : trial 6 = e 2 := rfl
  have h3 : trial 3 = e 3 := rfl
  have h5 : trial 5 = e 3 := rfl
  have h7 : trial 7 = e 3 := rfl
  simp only [h0,h1,h2,h3,h5,h7,hc 0 (by decide),hc 1 (by decide),hc 2 (by decide)]
  norm_num [test,minors,expand_vol,trial,e,Pi.single_apply]


def along (q r : Data) : Scene ℝ[X] :=
  fun i j => C (q i j) + X * C (r i j - q i j)

def atVec (t : ℝ) (x : Column ℝ[X]) : Vec := fun j => eval t (x j)

theorem eval_vol (t : ℝ) (a b c d : Column ℝ[X]) :
    eval t (vol a b c d) = vol (atVec t a) (atVec t b) (atVec t c) (atVec t d) := by
  change (evalRingHom t) _ = _
  unfold vol
  rw [RingHom.map_det]
  congr 1
  ext i j
  fin_cases i <;> rfl

theorem eval_cut (t : ℝ) (x y w a b : Column ℝ[X]) :
    atVec t (cut x y w a b) = cut (atVec t x) (atVec t y) (atVec t w) (atVec t a) (atVec t b) := by
  funext j
  simp only [atVec,cut,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,eval_sub,eval_mul,eval_vol]

theorem eval_score (q r : Data) (i : Coord) (t : ℝ) :
    eval t (score (along q r ∘ turn i)) = score ((q + t • (r-q)) ∘ turn i) := by
  have hh (k : Fin 11) : atVec t (along q r k) = (q + t • (r-q)) k := by
    funext j
    simp [atVec,along]
  have add (x y : Column ℝ[X]) : atVec t (x + y) = atVec t x + atVec t y := by
    funext j
    simp [atVec]
  simp only [score,localTest,test,minors,Function.comp_apply,eval_mul,eval_vol,eval_cut,add,hh]

theorem eval_design (q r : Data) (t : ℝ) :
    eval t (PlaneRank.design (first (along q r))).det =
      (PlaneRank.design (first (q + t • (r-q)))).det := by
  change (evalRingHom t) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  have h (u : PlaneRank.Test) (k : Coord) :
      eval t (PlaneRank.samples (first (along q r)) u k) =
        PlaneRank.samples (first (q + t • (r-q))) u k := by
    fin_cases u <;> simp [PlaneRank.samples,first,along]
  change eval t (PlaneRank.samples (first (along q r)) i (PlaneRank.pairs j).1 *
    PlaneRank.samples (first (along q r)) i (PlaneRank.pairs j).2) = _
  rw [eval_mul,h,h]
  rfl

/-- At each step we may keep all previous nonzero tests. The only
continuity used in this density argument is that of real polynomials. -/
def passes (i : Option Coord) (q : Data) : ℝ :=
  i.elim (PlaneRank.design (first q)).det (fun j => score (q ∘ turn j))

theorem polynomial (i : Option Coord) (q r : Data) :
    ∃ P : ℝ[X], ∀ t : ℝ, P.eval t = passes i (q + t • (r-q)) := by
  cases i with
  | none => exact ⟨_,eval_design q r⟩
  | some i => exact ⟨_,eval_score q r i⟩

theorem possible (i : Option Coord) : ∃ q, passes i q ≠ 0 := by
  cases i with
  | none =>
    let q : Data := fun j => if h : j.val < 8 then PlaneRank.exampleFrames ⟨j,h⟩ else 0
    have hh : first q = PlaneRank.exampleFrames := by
      funext j
      simp [first,q,j.isLt]
    change ∃ r : Data, (PlaneRank.design (first r)).det ≠ 0
    exact ⟨q,by rw [hh,PlaneRank.example_det]; exact one_ne_zero⟩
  | some i =>
    refine ⟨trial ∘ turn (-i),?_⟩
    change score ((trial ∘ turn (-i)) ∘ turn i) ≠ 0
    rw [cycle]
    exact trial_score

theorem witness (I : Finset (Option Coord)) : ∃ q, ∀ i ∈ I, passes i q ≠ 0 := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨q,hq⟩ := ih
    obtain ⟨r,hr⟩ := possible i
    obtain ⟨P,hP⟩ := polynomial i q r
    have hn : P ≠ 0 := by
      intro he
      have hh := hP 1
      rw [he,eval_zero] at hh
      exact hr (by simpa [add_comm q] using hh.symm)
    have ha : ∀ᶠ t in 𝓝[≠] (0:ℝ), ¬P.IsRoot t :=
      (nhdsNE_le_cofinite 0) (finite_setOfPred_isRoot hn).compl_mem_cofinite
    have hb : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ j ∈ I, passes j (q+t • (r-q)) ≠ 0 := by
      apply (eventually_all_finset I).mpr
      intro j hj
      obtain ⟨Q,hQ⟩ := polynomial j q r
      simp_rw [← hQ]
      exact Q.continuous.continuousWithinAt.eventually (isOpen_ne.mem_nhds (by simpa [hQ] using hq j hj))
    obtain ⟨t,ht,ht'⟩ := (ha.and hb).exists
    refine ⟨q+t • (r-q),fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [← hP]
      exact ht
    · exact ht' j hj


structure Good (q : Data) : Prop where
  full : Mixed.Full q
  rank : (PlaneRank.design (first q)).det ≠ 0
  ready : ∀ i : Coord, score (q ∘ turn i) ≠ 0

theorem good_of_passes (q : Data) (hf : Mixed.Full q) (h : ∀ i, passes i q ≠ 0) : Good q := by
  refine ⟨hf,?_,fun i => ?_⟩
  · simpa only [passes,Option.elim_none] using h none
  · simpa only [passes,Option.elim_some] using h (some i)

/-- All four plane comparisons, spanning conditions and the ten determining
tests hold simultaneously in every nonempty open set of eleven vectors. -/
theorem nearby (U : Set Data) (hu : IsOpen U) (z : Data) (hz : z ∈ U) :
    ∃ q ∈ U, Good q := by
  obtain ⟨x,hx,hfull⟩ := Mixed.full_in U hu z hz
  obtain ⟨r,hr⟩ := witness Finset.univ
  have ha : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, passes i (x + t • (r-x)) ≠ 0 := by
    apply eventually_all.mpr
    intro i
    obtain ⟨P,hP⟩ := polynomial i x r
    have hn : P ≠ 0 := by
      intro he
      have hh := hP 1
      rw [he,eval_zero] at hh
      exact hr i (Finset.mem_univ _) (by simpa [add_comm x] using hh.symm)
    simp_rw [← hP]
    exact (nhdsNE_le_cofinite 0) (finite_setOfPred_isRoot hn).compl_mem_cofinite
  let f (t : ℝ) := x + t • (r-x)
  have hc : Continuous f := by unfold f; fun_prop
  have hv : f 0 ∈ U := by simpa [f]
  have hb : ∀ᶠ t in 𝓝[≠] (0:ℝ), Mixed.Full (f t) := by
    unfold Mixed.Full
    apply eventually_all.mpr
    intro I
    by_cases hI : I.card ≤ Module.finrank ℝ Vec
    · have hcont : Continuous fun t : ℝ => fun i : I => f t i.val := by fun_prop
      have hi : LinearIndependent ℝ (fun i : I => f 0 i.val) := by
        simpa [f] using (show LinearIndependent ℝ (fun i : I => x i.val) from hfull I hI)
      exact (hcont.continuousWithinAt.eventually hi.eventually).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h => (hI h).elim
  obtain ⟨t,ht,hg,hi⟩ := ((hc.continuousWithinAt.eventually (hu.mem_nhds hv)).and (ha.and hb)).exists
  exact ⟨f t,ht,good_of_passes (f t) hi hg⟩

end GravityAction.Frames
