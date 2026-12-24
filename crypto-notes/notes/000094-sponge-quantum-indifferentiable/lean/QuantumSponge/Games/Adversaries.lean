import QuantumSponge.Definitions.Games
import QuantumSponge.Parties.Inlining
import QuantumSponge.Parties.Substitution

/-! # An adversary can run the simulator

Whatever can be done with `n` queries, in the sense of `UsesQueries`, an adversary can do between two of its steps. -/

noncomputable section
namespace QuantumSponge
open Matrix Finset Shared.Quantum Distinguisher
open scoped Kronecker
variable {K Q F In Mid Out : Type} [Fintype Q] [Fintype F] [Fintype In] [Fintype Mid] [Fintype Out] {O : K → Op F} {m n : ℕ}

/-- What remains to be done by an adversary that holds the register `V`. -/
abbrev AdversaryAt (Q F V : Type) [Fintype Q] [Fintype F] [Fintype V] : Type 1 := Distinguisher Q (fun _ : Unit => F) V

variable (Q) in
/-- With `n` queries to `O k`, an adversary can apply `f k` to its register and then go on in any way. -/
def CanApply (O : K → Op F) (f : K → Ket In → Ket Out) (n : ℕ) : Prop :=
  ∀ next : AdversaryAt Q F Out, ∃ A : AdversaryAt Q F In, (A.cost 0 fun _ => 1) ≤ n + (next.cost 0 fun _ => 1) ∧
    ∀ (k : K) (W : Type) rest (ψ : Ket (In × W)),
      A.untilReply (O k) rest ψ = next.untilReply (O k) rest fun x => f k (fun i => ψ (i, x.2)) x.1

namespace CanApply
variable {f f' : K → Ket In → Ket Out}

theorem congr (h : CanApply Q O f m) (le : m ≤ n) (e : ∀ k ψ, f k ψ = f' k ψ) : CanApply Q O f' n := by
  obtain rfl : f = f' := funext₂ e
  exact fun next => (h next).imp fun _ h => ⟨h.1.trans (Nat.add_le_add_right le _), h.2⟩

theorem trans {f : K → Ket In → Ket Mid} {g : K → Ket Mid → Ket Out} (hf : CanApply Q O f m) (hg : CanApply Q O g n) :
    CanApply Q O (fun k ψ => g k (f k ψ)) (m + n) := fun next => by
  obtain ⟨B, costB, hB⟩ := hg next
  obtain ⟨A, costA, hA⟩ := hf B
  exact ⟨A, by omega, fun k W rest ψ => (hA k W rest ψ).trans (hB k W rest _)⟩

theorem isometry [DecidableEq In] {V : Matrix Out In ℂ} (hV : IsIsometry V) : CanApply Q O (fun _ ψ => V *ᵥ ψ) 0 := fun next =>
  ⟨.isometry V hV next, by rw [cost_isometry, zero_add], fun _ _ _ _ => Fintype.sum_unique _⟩

theorem rename (e : In ≃ Out) : CanApply Q O (fun _ ψ => ψ ∘ e.symm) 0 := by
  classical
  exact (isometry (isIsometry_basisMap e.injective)).congr le_rfl fun _ => basisMap_equiv_mulVec e

/-- To undo an isometry, measure whether the register is in its range, and give up if it is not. -/
theorem undo [DecidableEq In] [DecidableEq Out] [Nonempty Out] {V : Matrix In Out ℂ} (hV : IsIsometry V) :
    CanApply Q O (fun _ ψ => Vᴴ *ᵥ ψ) 0 := fun next => by
  obtain ⟨o⟩ := ‹Nonempty Out›
  let M (i : Option In) : Matrix Out In ℂ := i.elim Vᴴ fun i => ketbra (ket o) (ket i) * (1 - V * Vᴴ)
  have complete (ψ : Ket In) : ∑ i, normSq (M i *ᵥ ψ) = normSq ψ := by
    have outside : normSq (Vᴴ *ᵥ ψ) + normSq (ψ - V *ᵥ Vᴴ *ᵥ ψ) = normSq ψ := by
      rw [normSq_sub, braket_mulVec_right, ← normSq_eq_re, hV.normSq_mulVec]; ring
    simp only [M, Fintype.sum_option, Option.elim, ← mulVec_mulVec, ketbra_mulVec, braket_ket_left, normSq_smul, normSq_ket, mul_one,
      sub_mulVec, one_mulVec]
    exact outside
  refine ⟨.measure M complete fun i => i.elim next fun _ => .output false, ?_, fun k W rest ψ => ?_⟩
  · rw [cost]
    exact Finset.sup_le fun i _ => by cases i; exacts [Nat.le_add_left _ _, Nat.zero_le _]
  · rw [untilReply, Fintype.sum_option]
    exact add_eq_left.2 (sum_eq_zero fun _ _ => rfl)

theorem query (V : Type) [Fintype V] [DecidableEq V] : CanApply Q O (fun k ψ => O k ⊗ₖ (1 : Op V) *ᵥ ψ) 1 := fun next =>
  ⟨.hash (R := fun _ : Unit => F) () next, le_rfl, fun k W rest ψ => by simp only [kronecker_one_mulVec]; rfl⟩

end CanApply

theorem UsesQueries.canApply [DecidableEq F] [DecidableEq In] [DecidableEq Out] [Nonempty Out] {V : K → Matrix Out In ℂ}
    (h : UsesQueries O V n) : CanApply Q O (fun k ψ => V k *ᵥ ψ) n := by
  obtain ⟨w, enter, leave, U, hEnter, hLeave, hU, computes⟩ := h
  have middle (m : ℕ) : CanApply Q O (fun k ψ => evolve (fun s => U s * O k ⊗ₖ (1 : Op (Fin w))) m *ᵥ ψ) m := by
    induction m with
    | zero => exact .isometry isUnitary_one
    | succ m ih =>
      exact ((ih.trans (.query (Fin w))).trans (.isometry (hU m))).congr le_rfl fun k ψ => by simp only [evolve_succ, ← mulVec_mulVec]
  refine (((CanApply.isometry hEnter).trans (middle n)).trans (.undo hLeave)).congr (by omega) fun k ψ => ?_
  rw [mulVec_mulVec ψ, computes, mulVec_mulVec, ← Matrix.mul_assoc, hLeave.conjTranspose_mul, Matrix.one_mul]

/-- An adversary can set up a register in a basis state when its first message arrives. -/
theorem exists_initializing {V M : Type} [Fintype V] [Fintype M] [DecidableEq M] (O : K → Op F) (μ : M) (B : AdversaryAt Q F (Q × V × M)) :
    ∃ A : AdversaryAt Q F (Q × V), (A.cost 0 fun _ => 1) ≤ (B.cost 0 fun _ => 1) ∧
      ∀ (k : K) {Kind W : Type} {R : Kind → Type} [∀ κ, Fintype (R κ)] [Fintype W] (H : ∀ κ, Op (R κ)) (game : Distinguisher Q R W) ψ,
        game.playFrom H (O k) V A ψ = game.playFrom H (O k) (V × M) B fun x => ket μ x.2.2 * ψ (x.1, x.2.1) := by
  classical
  have append : CanApply Q O (fun _ (ψ : Ket (Q × V)) (x : Q × V × M) => ket μ x.2.2 * ψ (x.1, x.2.1)) 0 := by
    refine ((CanApply.isometry (isIsometry_basisMap (Prod.mk_left_injective (α := Q × V) μ))).trans
      (.rename (.prodAssoc Q V M))).congr le_rfl fun _ ψ => funext fun x => ?_
    show ∑ y, (if ((x.1, x.2.1), x.2.2) = (y, μ) then 1 else 0) * ψ y = _
    by_cases h : x.2.2 = μ <;> simp [ket_def, h]
  obtain ⟨A, cheap, same⟩ := append B
  refine ⟨A, by omega, fun k Kind W R _ _ H game => ?_⟩
  induction game with
  | output b =>
    refine fun ψ => congrArg (if b then · else 0) ?_
    have one : ∑ m, ‖ket μ m‖ ^ 2 = 1 := normSq_ket μ
    simp only [normSq, Fintype.sum_prod_type, norm_mul, mul_pow, ← sum_mul, one, one_mul]
  | measure N _ next ih =>
    exact fun ψ => sum_congr rfl fun i _ => (ih i _).trans (congrArg ((next i).playFrom H (O k) _ B)
      (funext fun x => (congrFun (mulVec_smul (N i) (ket μ x.2.2) fun w => ψ (w, x.2.1)) x.1).symm))
  | call next _ => exact fun ψ => same k _ _ _
  | hash κ next ih =>
    exact fun ψ => (ih _).trans (congrArg (next.playFrom H (O k) _ B)
      (funext fun x => (congrFun (mulVec_smul (H κ) (ket μ x.2.2) fun w => ψ ((w, x.1.2), x.2.1)) x.1.1).symm))

variable {Msg : Type} [DecidableEq Msg] [DecidableEq F] {length : Msg → ℕ∞}

/-- An adversary whose hash queries include those of the simulator can make its call `t`, on a part of its register. -/
theorem Simulator.canApply (S : Simulator F length) {t : ℕ} (few : S.queries t ≤ n) {T : Finset (Msg × ℕ)} (sub : S.requests t ⊆ T)
    (V : Type) [Fintype V] : CanApply Q (fun H => hashQuery length H T) (fun H => applyOuter (W := V) (S.call H t)) n := by
  classical
  have part {R : Type} [Fintype R] {O : Hash Msg → Op R} {n : ℕ} (h : QueryImplements O (fun H => S.call H t) n) :
      QueryImplements O (fun H => wired (.refl (F × V)) (S.call H t)) n :=
    (h.kronecker_one V).submatrix (nextToMemory _ _) (nextToMemory _ _)
  have isometry (H) : IsIsometry (wired (.refl (F × V)) (S.call H t)) :=
    (part (S.usesQueries t).queryImplements).isIsometry (k := H) (IsIsometry.either isUnitary_one (isUnitary_standardOracle _))
  rcases isEmpty_or_nonempty ((F × V) × S.Memory (t + 1)) with after | _
  · have : IsEmpty ((F × V) × S.Memory t) := ⟨fun x => ((isometry 0).isState_mulVec (isState_ket x)).nonempty.elim after.false⟩
    exact (CanApply.rename (Equiv.equivOfIsEmpty _ _)).congr n.zero_le fun _ _ => funext after.elim
  suffices CanApply Q (fun H => hashQuery length H T) (fun H ψ => wired (.refl (F × V)) (S.call H t) *ᵥ ψ) n from
    this.congr le_rfl fun H ψ => funext (wired_mulVec _ _ ψ)
  rcases isEmpty_or_nonempty T with empty | _
  · -- With no request to make, the call does not depend on the hash function.
    refine (CanApply.isometry (isometry 0)).congr n.zero_le fun H ψ => ?_
    have same : hashQuery length 0 (S.requests t) = hashQuery length H (S.requests t) :=
      Matrix.ext fun x => empty.elim ⟨x.1.1, sub x.1.2⟩
    rw [show S.call 0 t = S.call H t from (S.usesQueries t).eq_of_oracle_eq (congrArg _ same)]
  · exact (usesQueries_of_queryImplements (part (S.call_of_oracle few (hashQuery_of_subset length sub)))).canApply.congr
      (one_mul n).le fun _ _ => rfl

end QuantumSponge
