import GravityAction.Spatial

/-!
The degree-four response in the rest frame. The two scalar coefficients
are recovered from the trace response and one nonzero trace-free test.
-/
noncomputable section
namespace GravityAction.Calibration
open Spatial Matrix

theorem fixed {B : Mat} (hs : B.IsSymm) (h : act quarter B = B) :
    ∃ a b : ℝ, B = a • axis 0 + b • (1:Mat) := by
  have he (i j : Axis) := congrArg (fun M : Mat => M i j) h
  have h₁ := he 0 1
  have h₂ := he 0 2
  have h₃ := he 1 1
  have h₄ := he 1 2
  simp [act,quarter,Matrix.mul_apply,Fin.sum_univ_succ,Axis,Matrix.vecMul,dotProduct] at h₁ h₂ h₃ h₄
  have h01 : B 0 1 = 0 := by linarith
  have h02 : B 0 2 = 0 := by linarith
  have h12 : B 1 2 = 0 := by linarith [hs.apply 1 2]
  refine ⟨B 0 0 - B 1 1,B 1 1,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axis,h01,h02,h12,h₃,
      hs.apply 0 1,hs.apply 0 2,hs.apply 1 2]

def model (a b : ℝ) : Response :=
  a • LinearMap.id + b • (Matrix.traceLinearMap Axis ℝ ℝ).smulRight (1 : Mat)

theorem model_apply (a b : ℝ) (A : Mat) :
    model a b A = a • A + (b*A.trace) • (1:Mat) := by
  simp [model,smul_smul]

theorem model_covariant (a b : ℝ) : Covariant (model a b) := by
  intro R hr A _
  have ht : (act R A).trace = A.trace := by
    rw [act,trace_mul_comm,← Matrix.mul_assoc,hr.1,Matrix.one_mul]
  rw [model_apply,ht,model_apply,act,act]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    hr.2.1]

theorem acts_zero {F : Response} (hf : Covariant F) {A R : Mat}
    (hr : Proper R) (ha : A.IsSymm) (hz : F A = 0) : F (act R A) = 0 := by
  rw [hf R hr A ha,hz]
  simp [act]

theorem decompose (A : Mat) (h : A.IsSymm) :
    A = A 0 0 • axis 0 + A 1 1 • axis 1 + A 2 2 • axis 2 +
      A 0 1 • edge 0 1 + A 1 2 • edge 1 2 + A 2 0 • edge 2 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axis,edge,h.apply 0 1,h.apply 1 2,h.apply 2 0]

theorem propagate {F : Response} (hf : Covariant F) (h₀ : F (axis 0) = 0)
    (A : Mat) (hA : A.IsSymm) : F A = 0 := by
  obtain ⟨_,hc,ht⟩ := rotations
  obtain ⟨c₁,c₂,c₃,c₄⟩ := cycle_action
  have h₁ : F (axis 1) = 0 := by rw [← c₁]; exact acts_zero hf hc (axis_sym _) h₀
  have h₂ : F (axis 2) = 0 := by rw [← c₂]; exact acts_zero hf hc (axis_sym _) h₁
  have he : F (edge 0 1) = 0 := by
    have hh := acts_zero hf ht (axis_sym _) h₀
    rw [tilt_action,map_add,map_add,map_smul,map_smul,map_smul,h₀,h₁,
      smul_zero,smul_zero,zero_add,zero_add] at hh
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  have he' : F (edge 1 2) = 0 := by rw [← c₃]; exact acts_zero hf hc (edge_sym _ _) he
  have he'' : F (edge 2 0) = 0 := by rw [← c₄]; exact acts_zero hf hc (edge_sym _ _) he'
  rw [decompose A hA]
  simp [map_add,map_smul,h₀,h₁,h₂,he,he',he'']

/-- The irreducibility step in Theorem 8, proved with three explicit
proper rotations and without assuming reflection symmetry. -/
theorem classify (F : Response) (hf : Covariant F) (hs : (F (axis 0)).IsSymm) :
    ∃ a b : ℝ, ∀ A : Mat, A.IsSymm → F A = a • A + (b*A.trace) • (1:Mat) := by
  have hq := hf quarter rotations.1 (axis 0) (axis_sym _)
  rw [quarter_fixed] at hq
  obtain ⟨a,b,he⟩ := fixed hs hq.symm
  have hg : Covariant (F - model a b) := by
    intro R hr A hA
    rw [LinearMap.sub_apply,LinearMap.sub_apply,hf _ hr _ hA,model_covariant _ _ _ hr _ hA]
    simp [act,Matrix.mul_sub,Matrix.sub_mul]
  have hz : (F - model a b) (axis 0) = 0 := by
    rw [LinearMap.sub_apply,he,model_apply]
    simp [axis]
  refine ⟨a,b,fun A hA => ?_⟩
  have hh := propagate hg hz A hA
  rwa [LinearMap.sub_apply,sub_eq_zero,model_apply] at hh

def contract (A B : Mat) : ℝ := ∑ i, ∑ j, A i j * B i j

theorem positive {A : Mat} (ha : A ≠ 0) : 0 < contract A A := by
  obtain ⟨i,j,h⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact ha (Matrix.ext h)
  have he (k l : Axis) : 0 ≤ A k l * A k l := mul_self_nonneg _
  exact Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun l _ => he k l)
    ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun l _ => he _ l)
      ⟨j,Finset.mem_univ _,mul_self_pos.mpr h⟩⟩

theorem scalar (A : Mat) (t : ℝ) : contract A (t • A) = t * contract A A := by
  simp [contract,Finset.mul_sum,mul_left_comm]

def readWeyl (F : Response) (A : Mat) : ℝ := -contract A (F A) / contract A A
def readScalar (F : Response) : ℝ := -(F 1).trace / 18

/-- Spatial rest-frame symbols of the two model variations. -/
def weyl : Response := model (-1) (1/3)
def scalarSquare : Response := model 0 (-2)

/-- A single nonzero trace-free test and the response to the spatial
identity recover both coefficients in the model basis. The identification
of the models with the two curvature actions is a geometric input. -/
theorem reconstruction (F : Response) (hf : Covariant F) (hs : (F (axis 0)).IsSymm)
    (A : Mat) (hsA : A.IsSymm) (ha : A ≠ 0) (ht : A.trace = 0)
    (B : Mat) (hb : B.IsSymm) :
    F B = readWeyl F A • weyl B + readScalar F • scalarSquare B := by
  obtain ⟨a,b,h⟩ := classify F hf hs
  have hw : readWeyl F A = -a := by
    unfold readWeyl
    rw [h A hsA,ht,mul_zero,zero_smul,add_zero,scalar]
    exact (div_eq_iff (positive ha).ne').mpr (by ring)
  have hr : readScalar F = -(3*a+9*b) / 18 := by
    unfold readScalar
    rw [h 1 (by simp)]
    simp [Axis]
    ring
  rw [h B hb,hw,hr,weyl,scalarSquare,model_apply,model_apply]
  module

/-- The ambiguity left by a vanishing trace is the Weyl response.
The degree-four rest-frame response vanishes if its one test is zero. -/
theorem trace_free (F : Response) (hf : Covariant F) (hs : (F (axis 0)).IsSymm)
    (ht : (F 1).trace = 0) (A : Mat) (hsA : A.IsSymm) (ha : A ≠ 0) (hA : A.trace = 0)
    (B : Mat) (hb : B.IsSymm) :
    F B = readWeyl F A • weyl B ∧ (contract A (F A) = 0 → F B = 0) := by
  have he := reconstruction F hf hs A hsA ha hA B hb
  simp [readScalar,ht] at he
  exact ⟨he,fun hz => by simpa [readWeyl,hz] using he⟩

end GravityAction.Calibration
