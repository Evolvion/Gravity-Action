import Mathlib.Data.Fintype.Sum
import GravityAction.Mixed
import GravityAction.Truncation
import GravityAction.Rigidity

/-!
From polarized divergence equations to an exact expansion for each
component of the density. The pure input maps stand for A ⊗ p³ and A ⊗ p⁴.
The two inputs to the theorem describe the order-five coefficient and
the polarized mixed coefficient after differentiating the divergence.
-/
noncomputable section
namespace GravityAction.Jets
open Mixed Truncation Submodule Finset Polarization
open scoped ContDiff

variable {X U V E P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pure tensor directions, with a precise spanning condition. -/
structure Directions (P X V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  pure : P → X → V
  generates : span ℝ (Set.range (Function.uncurry pure)) = ⊤

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Extensionality of a multiderivative on pure jet directions. -/
theorem Directions.extend (s : Directions P X V) {n : ℕ} (T : Block V E n)
    (h : ∀ a : Fin n → P, ∀ p : Fin n → X, T (fun i => s.pure (a i) (p i)) = 0) : T = 0 := by
  classical
  have aux (I : Finset (Fin n)) (x : Fin n → V)
      (hx : ∀ i ∉ I, ∃ a p, x i = s.pure a p) : T x = 0 := by
    induction I using Finset.induction_on generalizing x with
    | empty =>
      choose a p he using fun i => hx i (notMem_empty _)
      rw [funext he]
      exact h a p
    | @insert i I _ ih =>
      let B := T.toMultilinearMap.toLinearMap x i
      have hh : (⊤ : Submodule ℝ V) ≤ LinearMap.ker B := by
        rw [← s.generates]
        apply span_le.mpr
        rintro _ ⟨⟨a,p⟩,rfl⟩
        change T (Function.update x i (s.pure a p)) = 0
        apply ih
        intro j hj
        by_cases hji : j = i
        · exact ⟨a,p,by simp [hji]⟩
        · simpa only [Function.update_of_ne hji] using hx j (by simp [hji,hj])
      have he : T (Function.update x i (x i)) = 0 := hh (show x i ∈ ⊤ from mem_top)
      rwa [Function.update_eq_self] at he
  exact ContinuousMultilinearMap.ext fun x => aux univ x (by simp)

variable {D : ℕ} {F : U → V → E}

/-- Output tensor evaluated on two covectors. -/
structure Output (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  eval : E →ₗ[ℝ] Pairing X
  faithful : ∀ v, eval v = 0 → v = 0

/-- Order-five coefficient of the polarized divergence. -/
def Principal (F : U → V → E) (D : ℕ) (s : Directions P X V) (M : Output X E) : Prop :=
  ∀ u v (a : Fin D → P),
    let B (p : Fin D → X) := M.eval
      (iteratedFDeriv ℝ D (F u) v (fun i => s.pure (a i) (p i)))
    (∀ x y, Continuous fun p => B p x y) ∧ (∀ p i, B p (p i) = 0)

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem principal {s : Directions P X V} {M : Output X E} (hd : Module.finrank ℝ X = D)
    (hn : 0 < D) (h : Principal F D s M) (u : U) (v : V) :
    iteratedFDeriv ℝ D (F u) v = 0 := by
  let : NeZero D := ⟨hn.ne'⟩
  apply s.extend
  intro a p
  apply M.faithful
  obtain ⟨hc,hk⟩ := h u v a
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  let B (q : Fin D → X) := (M.eval
    (iteratedFDeriv ℝ D (F u) v (fun i => s.pure (a i) (q i)))).flip y
  exact Rigidity.annihilatesFrame (by simp [hd]) B (fun z => hc z y)
    (fun q i => LinearMap.congr_fun (hk q i) y) p x

abbrev Labels (D m : ℕ) := Fin m ⊕ Fin (order D m)
def fourth (D m : ℕ) : Finset (Labels D m) :=
  univ.map ⟨Sum.inl,Sum.inl_injective⟩

/-- At each step the next row may be used to eliminate the lower terms
of the divergence equation. The actual derivative is tied to one component
of the full system, with arbitrary polarizations and covectors. -/
def Rows (F : U → V → E) (D : ℕ) (r : Directions P X U) (s : Directions P X V)
    (M : Output X E) : Prop :=
  ∀ m < D, (m+1 < D → Cut F D (m+1)) → ∀ u (a : Fin (order D m) → P) (b : Fin m → P),
    ∃ Y : (Labels D m → X) → Finset (Labels D m) → Pairing X,
      (∀ q, System m q (Y q)) ∧ (∀ S x y, Continuous fun q => Y q S x y) ∧
      ∀ q, Y q (fourth D m) = M.eval
        (iteratedFDeriv ℝ (order D m) (part F m) u
          (fun i => r.pure (a i) (q (Sum.inr i))) (fun j => s.pure (b j) (q (Sum.inl j))))

/-- From both polarized equations to the finite weighted expansion of
Lemma 4. For D = 3 and D = 4 the cutoffs are respectively four and six. -/
theorem polynomial [FiniteDimensional ℝ X] {s : Directions P X V} {r : Directions P X U}
    {M : Output X E} (hd : Module.finrank ℝ X = D) (dim : D = 3 ∨ D = 4)
    (smooth : ∀ u, ContDiff ℝ ∞ (F u)) (regular : ∀ m < D, ContDiff ℝ ∞ (part F m))
    (top : Principal F D s M) (mixed : Rows F D r s M) (u : U) (v : V) :
    F u v = expansion F D u v := by
  apply graded (by omega) smooth regular (principal hd (by omega) top)
  intro m hm prev z
  apply r.extend
  intro a p
  apply s.extend
  intro b q
  obtain ⟨Y,sys,hc,he⟩ := mixed m hm prev z a b
  apply M.faithful
  have size : Fintype.card (Labels D m) = m + (2*(D-m)-1) :=
    (Fintype.card_sum (α := Fin m) (β := Fin (order D m))).trans
      (congrArg₂ Nat.add (Fintype.card_fin m) (Fintype.card_fin (order D m)))
  have hh := rows D hd dim hm size Y sys hc
    (Sum.elim q p) (fourth D m) (by simp [fourth])
  rw [he] at hh
  exact hh

end GravityAction.Jets
