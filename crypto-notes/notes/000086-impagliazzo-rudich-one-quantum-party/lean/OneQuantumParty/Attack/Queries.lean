import Shared.Quantum.Queries.PolynomialMethod
import OneQuantumParty.Picture.Basic
import OneQuantumParty.Attack.Access
import OneQuantumParty.Attack.Purification

/-!
# The parties' queries nearly preserve the picture (Lemma 10.5)

Both proofs need Bob to be unpredictable: no unread point has weight above `q`.
-/

noncomputable section
namespace OneQuantumParty
open Finset Function Matrix Shared.Quantum
variable {X Y B Q : Type} [Fintype X] [DecidableEq X]

/-- The paper's D⁺(v): the points that Bob has queried, and the one that he is about to query. -/
def View.queriedWith (point : B → X) (v : View X Y B) : Finset X := insert (point v.memory) v.queried

theorem View.card_queriedWith_sdiff (point : B → X) (v : View X Y B) : (v.queriedWith point \ v.queried).card ≤ 1 :=
  card_le_one.2 fun x hx x' hx' => by
    simp only [View.queriedWith, mem_sdiff, mem_insert] at hx hx'
    rw [hx.1.resolve_right hx.2, hx'.1.resolve_right hx'.2]

namespace Picture
variable [Fintype Y] [Nonempty Y] [Fintype Q] {k T : ℕ} {q γ : ℝ} {S : View X Y B → Finset X}

/-- Unpredictable points have little influence. -/
theorem Light.sum_influence_le {ξ : Picture X Y B Q} (light : ξ.Light S q) (valid : ξ.Valid k T) (hq : 0 ≤ q) :
    ∑ x ∈ ξ.unread, ξ.weight S x * influence ξ.alice x ≤ q * (k * mass ξ.alice) :=
  calc _ ≤ ∑ x ∈ ξ.unread, q * influence ξ.alice x :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (light x hx) (influence_nonneg _ _)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left valid.degree.sum_influence_le hq

/-- `ξ'` is the picture after one more query, by which Bob's points have grown to at most `S`. -/
structure AfterQuery (ξ ξ' : Picture X Y B Q) (k T : ℕ) (S : View X Y B → Finset X) : Prop where
  record_eq : ξ'.record = ξ.record
  mass_eq : mass ξ'.alice = mass ξ.alice
  valid : ξ'.Valid (k + 1) T
  weight_le : ∀ x, ξ'.weight View.queried x ≤ ξ.weight S x

section Alice
variable {X' Y' W E : Type} [Fintype X'] [DecidableEq X'] [Fintype Y'] [DecidableEq Y'] [AddCommGroup Y']
  [Fintype W] [DecidableEq W] [Fintype E] [DecidableEq E]

/-- **A query of Alice** goes to the oracle, though in the picture it should go to her table. The two agree outside
Bob's points, on which her query has little amplitude. -/
theorem alice_query (o : Access X Y X' Y') {ξ : Picture X Y B (Memory X' Y' W × E)} (valid : ξ.Valid k T)
    (light : ξ.Light View.queried q) (hγ : 0 < γ) (hq : q ≤ γ ^ 2) :
    ∃ ξ', ξ.AfterQuery ξ' k T View.queried ∧ ∀ f : B → (X → Y) → Ket _ → ℝ, (∀ b H, IsTest (f b H)) →
      (ξ.ex fun b H ψ => f b H (queryOp (o.oracle H) *ᵥ ψ)) ≤ ξ'.ex f + 4 * γ * mass ξ.alice := by
  refine ⟨{ ξ with alice := fun G => queryOp (o.oracle (overwrite G ξ.record)) *ᵥ ξ.alice G },
    ⟨rfl, by simp [mass], ⟨fun G₀ => ?degree, fun v h => (valid.queried v h).trans k.le_succ, valid.spent⟩,
      fun _ => le_rfl⟩, fun f test => ?close⟩
  case degree =>
    have linear : DegreeIn (fun H : X' → Y' => H) 1 fun H => (queryOp H : Op (Memory X' Y' W × E)) :=
      ((degreeIn_standardOracle _).kronecker (.const (d := 0) 1)).kronecker (.const (d := 0) 1)
    refine (DegreeIn.mulVec (linear.comp (m := 1) fun x => ⟨{o.point x}, by simp, fun G G' h => ?_⟩)
      (valid.degree G₀)).mono (by omega)
    simp [Access.oracle, overwrite, piecewise, h _ (mem_singleton_self _)]
  case close =>
    simp only [ex, Law.ex_comm ξ.views, mass, ← Law.ex_const_mul, ← Law.ex_add]
    refine Law.ex_mono _ fun G => ex_test_queryOp_le ξ.views (fun v => test _ _) hγ (fun x => ?_) _
    cases recorded : ξ.record (o.point x) with
    | some y => simpa [Access.oracle, oracle, overwrite, recorded] using sq_nonneg γ
    | none =>
      refine (Law.pr_mono _ fun v differ => ?_).trans ((light _ (ξ.mem_unread.2 recorded)).trans hq)
      exact mem_domain.2 fun h => differ (by simp [Access.oracle, oracle, overwrite, recorded, h])

end Alice

/-- Drawing the value at `x` again, for Alice only, costs about its influence. -/
theorem ex_test_resample_le {f : (X → Y) → Ket Q → ℝ} (test : ∀ G, IsTest (f G)) (U : (X → Y) → Ket Q) (x : X)
    (hγ : 0 < γ) : ((unif (X → Y)).ex fun G => f G (U G)) ≤
      ((unif (X → Y)).ex fun G => (unif Y).ex fun y => f (update G x y) (U G)) +
        2 * γ * mass U + influence U x / γ := by
  have tested := (unif (X → Y)).ex_mono fun G => (unif Y).ex_mono fun y =>
    (test (update G x y)).le_add hγ (U (update G x y)) (U G)
  simp only [Law.ex_add, Law.ex_const_mul, Law.ex_div_const, Law.ex_const] at tested
  rw [ex_resample x fun G => f G (U G), ex_resample x fun G => normSq (U G), ← two_mul_influence,
    mul_div_mul_left _ _ two_ne_zero] at tested
  unfold mass
  linarith

/-- **A query of Bob** returns a value of Alice's table. The picture is restored when we give this value to him and draw
her value again. His point is unpredictable, so she hardly depends on it. -/
theorem bob_query (point : B → X) (store : B → Y → B) {ξ : Picture X Y B Q} (valid : ξ.Valid k T)
    (light : ξ.Light (View.queriedWith point) q) (hγ : 0 < γ) (hq : 0 ≤ q) (hkq : k * q ≤ γ ^ 2) :
    ∃ ξ', ξ.AfterQuery ξ' k T (View.queriedWith point) ∧ ∀ f : B → (X → Y) → Ket Q → ℝ, (∀ b H, IsTest (f b H)) →
      (ξ.ex fun b H => f (store b (H (point b))) H) ≤ ξ'.ex f + 4 * γ * mass ξ.alice := by
  -- The view after the query, if Alice's table has the value `y` at Bob's point.
  let after (v : View X Y B) (y : Y) : View X Y B :=
    let answer := ξ.oracle v (fun _ => y) (point v.memory)
    ⟨store v.memory answer, update v.table (point v.memory) (some answer)⟩
  have queried (v : View X Y B) (y : Y) : (after v y).queried = v.queriedWith point := domain_update ..
  refine ⟨{ ξ with views := ξ.views.bind fun v => (unif Y).map (after v) },
    ⟨rfl, rfl, ⟨valid.degree.mono subset_rfl k.le_succ, fun _ h => ?few, valid.spent⟩, fun x => ?weight⟩,
    fun f test => ?close⟩
  case few =>
    obtain ⟨v, hv, h⟩ := Law.mem_support_bind.1 h
    obtain ⟨y, -, rfl⟩ := Law.mem_support_map.1 h
    exact queried v y ▸ (card_insert_le _ _).trans (Nat.succ_le_succ (valid.queried v hv))
  case weight => simp only [weight, Law.pr_eq, Law.ex_bind, Law.ex_map, queried, Law.ex_const, le_refl]
  case close =>
    have each (v : View X Y B) :
        ((unif (X → Y)).ex fun G => f (store v.memory (ξ.oracle v G (point v.memory))) (ξ.oracle v G) (ξ.alice G)) ≤
        ((unif Y).ex fun y => (unif (X → Y)).ex fun G => f (after v y).memory (ξ.oracle (after v y) G) (ξ.alice G)) +
          2 * γ * mass ξ.alice +
          (∑ x ∈ ξ.unread, (if x ∈ v.queriedWith point then 1 else 0) * influence ξ.alice x) / γ := by
      have nonneg (x : X) : 0 ≤ (if x ∈ v.queriedWith point then 1 else 0) * influence ξ.alice x :=
        mul_nonneg (by split_ifs <;> norm_num) (influence_nonneg _ _)
      have oracle_after (y : Y) (G : X → Y) : ξ.oracle (after v y) G = ξ.oracle v (update G (point v.memory) y) := by
        funext x
        by_cases h : x = point v.memory
        · cases recorded : ξ.record (point v.memory) <;> simp [oracle, overwrite, after, h, recorded]
        · simp [oracle, overwrite, after, h]
      rw [Law.ex_comm]
      simp only [oracle_after]
      cases recorded : ξ.record (point v.memory) with
      | none =>
        refine (ex_test_resample_le (fun G => test _ _) ξ.alice (point v.memory) hγ).trans
          (add_le_add (by simp [oracle, overwrite, after]) (div_le_div_of_nonneg_right ?_ hγ.le))
        exact le_trans (by simp [View.queriedWith]) (single_le_sum (fun x _ => nonneg x) (ξ.mem_unread.2 recorded))
      | some answer =>
        have hidden (y : Y) (G : X → Y) : ξ.oracle v (update G (point v.memory) y) = ξ.oracle v G := by
          funext x
          by_cases h : x = point v.memory <;> simp [oracle, overwrite, h, recorded]
        refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (mass_nonneg _)))
          (div_nonneg (sum_nonneg fun x _ => nonneg x) hγ.le)
        simp only [hidden]
        simp [after, oracle, overwrite_of_some recorded]
    refine (ξ.views.ex_mono each).trans ?_
    simp only [Law.ex_add, Law.ex_const, Law.ex_div_const, Law.ex_sum, Law.ex_mul_const, ← Law.pr_eq]
    rw [add_assoc]
    refine add_le_add le_rfl (le_sub_iff_add_le'.1 ((div_le_iff₀ hγ).2 ((light.sum_influence_le valid hq).trans ?_)))
    linarith [mul_le_mul_of_nonneg_right hkq (mass_nonneg ξ.alice), mul_nonneg (sq_nonneg γ) (mass_nonneg ξ.alice)]

end Picture
end OneQuantumParty
