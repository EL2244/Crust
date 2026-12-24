import QuantumIdealCipher.Composition.Reachable

/-! # A game and an attacker together are a distinguisher

The game calls the attacker, who queries an oracle with a memory. For each query of the game, the distinguisher runs the
attacker in the part of the state where the game calls her, and then makes the game's own query in the other part. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
open scoped Kronecker
variable {K Q P T W N M : Type} [Fintype Q] [Fintype N] [Fintype M]

/-- Applies `V` to the message, the attacker's registers `N` and the oracle's memory `M`, in the part of the state where
the game calls the attacker. -/
def whenCalled (V : Op (Q × N × M)) (ψ : Ket ((((Q ⊕ T) × W) × N) × M)) : Ket ((((Q ⊕ T) × W) × N) × M) := fun z =>
  z.1.1.1.elim (fun x => (V *ᵥ fun y => ψ (((.inl y.1, z.1.1.2), y.2.1), y.2.2)) (x, z.1.2, z.2)) fun _ => ψ z

theorem whenCalled_mul (V V' : Op (Q × N × M)) (ψ : Ket ((((Q ⊕ T) × W) × N) × M)) :
    whenCalled (V * V') ψ = whenCalled V (whenCalled V' ψ) := by
  funext ⟨⟨⟨x, _⟩, _⟩, _⟩
  cases x <;> simp only [whenCalled, Sum.elim_inl, Sum.elim_inr, ← mulVec_mulVec]

variable [DecidableEq Q] [Fintype P] [DecidableEq P] [Fintype T] [DecidableEq T] [Fintype W] [DecidableEq W]
  [DecidableEq M] (A : Simulator Q P)

/-! ## The attacker with an oracle that has a memory -/

variable (M) in
/-- A step of the attacker, beside the memory of her oracle. -/
def stepBeside (s : ℕ) : Op (Q × (P × A.Memory) × M) :=
  (A.step s ⊗ₖ (1 : Op M)).submatrix (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm

theorem isUnitary_stepBeside (s : ℕ) : IsUnitary (stepBeside M A s) :=
  isUnitary_reindex ((A.step_isUnitary s).kronecker isUnitary_one) _

/-- The attacker's call, up to the step after query number `t`. -/
def nestedCall (O : Op (P × M)) : ℕ → Op (Q × (P × A.Memory) × M)
  | 0 => stepBeside M A 0
  | t + 1 => stepBeside M A (t + 1) * (1 : Op Q) ⊗ₖ onOuter O * nestedCall O t

/-- The attacker with the oracle `Z`, whose calls are all alike. -/
@[reducible] def nested (Z : StatefulOracle P) : StatefulOracle Q where
  Memory := (P × A.Memory) × Z.Memory
  start := tensor A.start Z.start
  call _ := nestedCall A (Z.call 0) A.queries

/-! ## The distinguisher -/

variable {Z : K → StatefulOracle P} {O : K → Op T} {t : ℕ}
  {ψ : ∀ k, Ket ((((Q ⊕ T) × W) × P × A.Memory) × (Z k).Memory)}

theorem Reachable.attackerStep (h : Reachable (fun k => (Z k).beside (O k)) t ψ) (s : ℕ) :
    Reachable (fun k => (Z k).beside (O k)) t fun k => whenCalled (stepBeside (Z k).Memory A s) (ψ k) := by
  let own : StatefulOracle Q := ⟨P × A.Memory, A.start, A.step⟩
  have valid : own.IsValid := ⟨A.start_isState, A.step_isUnitary⟩
  convert h.isometry (((valid.beside (isUnitary_one (ι := T))).call_isUnitary s).onOuter (W := W)) using 1
  funext k ⟨⟨⟨x, w⟩, a⟩, m⟩
  rw [kronecker_one_mulVec]
  rcases x with x | x
  · refine .trans ?_ (beside_inl own _ s _ x w a).symm
    exact (ActsOn.reindex (A.step s ⊗ₖ 1) (Equiv.prodAssoc ..).symm).trans (.left _ m) _ (x, a)
  · refine .trans ?_ (beside_inr own _ s _ x w a).symm
    rw [one_mulVec]
    rfl

variable (alike : ∀ k t, (Z k).call t = (Z k).call 0) (idle : ∃ φ, IsState φ ∧ ∀ k, O k *ᵥ φ = φ)
include alike idle

theorem Reachable.attackerCall (h : Reachable (fun k => (Z k).beside (O k)) t ψ) (s : ℕ) :
    Reachable (fun k => (Z k).beside (O k)) (t + s) fun k => whenCalled (nestedCall A ((Z k).call 0) s) (ψ k) := by
  induction s with
  | zero => exact h.attackerStep A 0
  | succ s ih =>
    let parts : P × Q × W × A.Memory ⊕ (T × W) × P × A.Memory ≃ ((Q ⊕ T) × W) × P × A.Memory :=
      { toFun := Sum.elim (fun y => ((.inl y.2.1, y.2.2.1), y.1, y.2.2.2)) fun y => ((.inr y.1.1, y.1.2), y.2)
        invFun z := z.1.1.map (fun x => (z.2.1, x, z.1.2, z.2.2)) fun x => ((x, z.1.2), z.2)
        left_inv := by rintro (_ | _) <;> rfl
        right_inv := by rintro ⟨⟨_ | _, _⟩, _⟩ <;> rfl }
    simp only [nestedCall, whenCalled_mul]
    refine attackerStep A (t := t + s + 1) ?_ _
    refine Reachable.query_left idle ih parts (fun k a z => ?_) fun _ _ _ => by rfl
    rw [alike k (t + s)]
    exact ((ActsOn.right (onOuter ((Z k).call 0)) a.1).trans (.onOuter ((Z k).call 0) a.2.2) _ z :)

/-- One query of the game. -/
theorem Reachable.gameQuery {χ : ∀ k, Ket (((Q ⊕ T) × W) × (nested A (Z k)).Memory)}
    (h : Reachable (fun k => (Z k).beside (O k)) t fun k => χ k ∘ Equiv.prodAssoc ..) (j : ℕ) :
    Reachable (fun k => (Z k).beside (O k)) (t + A.queries + 1)
      fun k => (onOuter (((nested A (Z k)).beside (O k)).call j) *ᵥ χ k) ∘ Equiv.prodAssoc .. := by
  let parts : T × W × P × A.Memory ⊕ (Q × W) × P × A.Memory ≃ ((Q ⊕ T) × W) × P × A.Memory :=
    { toFun := Sum.elim (fun y => ((.inr y.1, y.2.1), y.2.2)) fun y => ((.inl y.1.1, y.1.2), y.2)
      invFun z := z.1.1.elim (fun x => .inr ((x, z.1.2), z.2)) fun x => .inl (x, z.1.2, z.2)
      left_inv := by rintro (_ | _) <;> rfl
      right_inv := by rintro ⟨⟨_ | _, _⟩, _⟩ <;> rfl }
  exact (h.attackerCall A alike idle A.queries).query_right idle parts
    (fun k a m x => beside_inr (nested A (Z k)) (O k) j (χ k) x a.1 (a.2, m))
    fun k b m => beside_inl (nested A (Z k)) (O k) j (χ k) b.1.1 b.1.2 (b.2, m)

/-- The game and the attacker together are one distinguisher. -/
theorem exists_distinguisher [Nonempty T] (game : QueryAlgorithm (Q ⊕ T) Bool) :
    ∃ D : QueryAlgorithm (P ⊕ T) Bool, D.queries = game.queries * (A.queries + 1) ∧ ∀ k,
      D.probAgainst ((Z k).beside (O k)) (· = true) = game.probAgainst ((nested A (Z k)).beside (O k)) (· = true) := by
  have reachable (t : ℕ) : Reachable (fun k => (Z k).beside (O k)) (t * (A.queries + 1))
      fun k => game.jointState ((nested A (Z k)).beside (O k)) t ∘ Equiv.prodAssoc .. := by
    induction t with
    | zero =>
      rw [Nat.zero_mul]
      convert Reachable.start (Z := fun k => (Z k).beside (O k)) (game.start_isState.tensor A.start_isState) using 1
      funext k z
      rw [QueryAlgorithm.jointState_zero]
      exact (mul_assoc ..).symm
    | succ t ih =>
      rw [add_one_mul, ← add_assoc]
      convert (ih.gameQuery A alike idle t).isometry ((game.step_isUnitary t).kronecker isUnitary_one) using 1
      funext k z
      simp only [QueryAlgorithm.jointState_succ, Function.comp_apply, kronecker_one_mulVec]
      rfl
  obtain ⟨D, queries, accepts⟩ := (reachable game.queries).exists_algorithm fun z => game.output z.1
  exact ⟨D, queries, fun k => (accepts k).trans (Fintype.sum_equiv (Equiv.prodAssoc ..) _ _ fun _ => rfl)⟩

end QuantumIdealCipher
