import EKEX.Definitions.Attackers
import Shared.Quantum.Programs.Reads

/-! # Eve's oracle and the solver's oracle

Eve queries the hash function. The solver's oracle has 1024 more input bits. Every prefix of 1024 bits turns it into a hash
function, so a circuit that reads a prefix can run Eve at no extra cost. -/

noncomputable section
namespace EKEX
open Matrix Function Complexity Shared.Quantum

/-- Circuits with the gates `G`, and an oracle with inputs `In` and 1088 output bits that costs 2¹⁰ gates. -/
@[reducible] def GateSet.model (G : GateSet) (In : Type) [Fintype In] [DecidableEq In] (short : Fintype.card In ≤ 3000) :
    Model where
  gates := G.gates
  small := G.small
  inverse := G.inverse
  hadamard := G.hadamard
  phase := G.phase
  perm := G.permutation 3 le_rfl
  In := In
  Out := Fin 1088
  queryCost := 2 ^ 10
  query_le := by rw [Fintype.card_fin]; omega

/-- The model whose oracle is the hash function. -/
@[reducible] def shortModel (G : GateSet) : Model := G.model (Fin 1088) (by rw [Fintype.card_fin]; omega)

/-- The model whose oracle is the solver's. -/
@[reducible] def longModel (G : GateSet) : Model :=
  G.model LongInput (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega)

section
variable {P ι : Type} [Fintype P] [DecidableEq P] [Fintype ι] [DecidableEq ι]

/-- Applies `U k` to the qubits `ι` when the qubits `P` hold `k`. -/
def keyed (U : (P → Bool) → Op (ι → Bool)) : Op (P ⊕ ι → Bool) :=
  (controlled U).submatrix (Equiv.sumArrowEquivProdArrow P ι Bool) (Equiv.sumArrowEquivProdArrow P ι Bool)

omit [DecidableEq P] [Fintype ι] [DecidableEq ι] in
theorem keyed_apply (U : (P → Bool) → Op (ι → Bool)) (y x : P ⊕ ι → Bool) :
    keyed U y x = if y ∘ .inl = x ∘ .inl then U (y ∘ .inl) (y ∘ .inr) (x ∘ .inr) else 0 := rfl

omit [DecidableEq P] [Fintype ι] [DecidableEq ι] in
theorem keyed_const (U : Op (ι → Bool)) : keyed (fun _ : P → Bool => U) = onWires .inr U := by
  ext y x
  rw [keyed_apply]
  split_ifs with h
  · exact (onWires_of_agree .inr U fun | .inl i, _ => congrFun h i | .inr i, hi => (hi ⟨i, rfl⟩).elim).symm
  · exact (onWires_of_not_agree .inr U fun e => h (funext fun i => e (.inl i) (by simp))).symm

omit [DecidableEq P] [DecidableEq ι] in
/-- A query with the prefix `k` is one query to the longer oracle. -/
theorem keyed_query {A B : Type} [Fintype A] [Fintype B] (w : A ⊕ B ↪ ι) : ∃ w' : (P ⊕ A) ⊕ B ↪ P ⊕ ι,
    ∀ H : (P ⊕ A → Bool) → B → Bool,
      onWires w' (xorOracle H) = keyed fun k => onWires w (xorOracle fun x => H (Sum.elim k x)) := by
  let w' : (P ⊕ A) ⊕ B ↪ P ⊕ ι := (Equiv.sumAssoc P A B).toEmbedding.trans (.sumMap (.refl P) w)
  have split (v : (P ⊕ A) ⊕ B → Bool) (x : P ⊕ ι → Bool) : overwrite w' v x =
      Sum.elim (fun p => v (.inl (.inl p))) (overwrite w (Sum.elim (fun a => v (.inl (.inr a))) fun b => v (.inr b)) (x ∘ .inr)) := by
    refine ((eq_overwrite_iff ..).2 ⟨?_, funext ?_⟩).symm
    · rintro (p | i) hi
      · exact (hi ⟨.inl (.inl p), rfl⟩).elim
      · refine overwrite_of_notMem w _ _ ?_
        rintro ⟨a | b, rfl⟩
        exacts [hi ⟨.inl (.inr a), rfl⟩, hi ⟨.inr b, rfl⟩]
    · rintro ((p | a) | b)
      exacts [rfl, overwrite_apply w _ _ (.inl a), overwrite_apply w _ _ (.inr b)]
  refine ⟨w', fun H => Matrix.ext fun y x => ?_⟩
  have halves (k : P → Bool) (z : ι → Bool) : y = Sum.elim k z ↔ y ∘ .inl = k ∧ y ∘ .inr = z := by simp [funext_iff]
  simp only [keyed_apply, xorOracle, onWires_basisMap, basisMap_apply, split, halves]
  by_cases h : y ∘ .inl = x ∘ .inl
  · have : (x ∘ w') ∘ .inl = Sum.elim (x ∘ .inl) (((x ∘ .inr) ∘ w) ∘ .inl) := funext (by rintro (_ | _) <;> rfl)
    rw [ite_eq_left h, h, this]
    exact if_congr (and_iff_right rfl) rfl rfl
  · rw [ite_eq_right h]; exact ite_eq_right fun e => h e.1

end

variable {G : GateSet} {α β : Type} [Register α] [Register β] {c : ℝ}

section
variable {P In : Type} [Fintype P] [DecidableEq P] [Fintype In] [DecidableEq In] {short : Fintype.card In ≤ 3000}
  (long : Fintype.card (P ⊕ In) ≤ 3000)

theorem exactly_withPrefix {ι : Type} [Fintype ι] [DecidableEq ι] {U : ((In → Bool) → Block) → Op (ι → Bool)}
    (h : @Exactly (G.model In short) ι _ _ c U) :
    @Exactly (G.model _ long) _ _ _ c fun H : (P ⊕ In → Bool) → Block =>
      keyed fun k : P → Bool => U fun x => H (Sum.elim k x) := by
  letI := G.model _ long
  refine @Exactly.induction (G.model In short) ι _ _ c U
    (fun c (U : ((In → Bool) → Block) → Op (ι → Bool)) => Exactly c fun H : (P ⊕ In → Bool) → Block =>
      keyed fun k : P → Bool => U fun x => H (Sum.elim k x)) h
    (fun _ _ _ => Exactly.mono) (Exactly.one.congr fun _ => ?_) (fun _ _ _ _ h h' => (h.andThen h').congr fun _ => ?_)
    (fun g (hg : g ∈ G.gates) w => ((Exactly.gate hg w).embed .inr).congr fun _ => (keyed_const _).symm)
    fun w : In ⊕ Fin 1088 ↪ ι => ?_
  · rw [keyed, controlled_one, submatrix_one_equiv]
  · rw [keyed, keyed, submatrix_mul_equiv, controlled_mul, keyed]
  · obtain ⟨w', e⟩ := keyed_query (P := P) w
    exact (Exactly.query w').congr e

theorem realizes_withPrefix {V : ((In → Bool) → Block) → Matrix β α ℂ} (h : @Realizes α β _ _ (G.model In short) c V) :
    @Realizes _ _ _ _ (G.model _ long) c fun H : (P ⊕ In → Bool) → Block =>
      controlled fun k : P → Bool => V fun x => H (Sum.elim k x) := by
  obtain ⟨iso, ι, _, _, U, u, v, hU, close⟩ := h
  letI := G.model _ long
  have placed {α : Type} [Register α] (u : Idx α ↪ ι) :
      place (α := (P → Bool) × α) (ι := P ⊕ ι) ((positions P).toEmbedding.sumMap u) =
        (controlled fun _ : P → Bool => place u).submatrix (Equiv.sumArrowEquivProdArrow P ι Bool) (Equiv.refl _) := by
    ext z ⟨k, a⟩
    have : pad (κ := Idx ((P → Bool) × α)) ((positions P).toEmbedding.sumMap u) (qubits (k, a)) =
        Sum.elim k (pad u (qubits a)) :=
      pad_eq (fun | .inl j => (F2.toBool_ofBool _).symm | .inr j => pad_apply u _ j) fun
        | .inl p, h => (h ⟨.inl ⟨p, ()⟩, rfl⟩).elim
        | .inr _, h => pad_of_notMem u _ fun ⟨j, e⟩ => h ⟨.inr j, congrArg Sum.inr e⟩
    rw [place, basisMap_apply, this]
    exact (if_congr (by simp [funext_iff]) rfl rfl).trans (ite_and (z ∘ .inl = k) (z ∘ .inr = pad u (qubits a)) _ _)
  refine ⟨fun H => isIsometry_controlled fun k => iso _, P ⊕ ι, _, _, _, (positions P).toEmbedding.sumMap u,
    (positions P).toEmbedding.sumMap v, exactly_withPrefix long hU, fun H => ?_⟩
  have bound (f : (P → Bool) → (In → Bool) → Block) :
      defect (α := (P → Bool) × α) (β := (P → Bool) × β) (keyed fun k => U (f k)) ((positions P).toEmbedding.sumMap u)
        ((positions P).toEmbedding.sumMap v) (controlled fun k => V (f k)) ≤ c * precision := by
    have pos : 0 ≤ c * precision := (opNorm_nonneg _).trans (close (f fun _ => false))
    have renamed {κ μ ν τ : Type} [Fintype τ] (σ : κ ≃ μ) (A : Matrix μ ν ℂ) (B : Matrix μ τ ℂ) (C : Matrix τ ν ℂ) :
        A.submatrix σ (Equiv.refl ν) - B.submatrix σ (Equiv.refl τ) * C = (A - B * C).submatrix σ (Equiv.refl ν) := rfl
    rw [defect, placed, placed, keyed, submatrix_mul_equiv, renamed, opNorm_submatrix_equiv]
    refine (opNorm_le_iff_sq pos).2 fun ψ => ?_
    rw [norm₂_sq, norm₂_sq, normSq_eq_sum_fst, normSq_eq_sum_fst, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := (opNorm_le_iff_sq pos).1 (close (f k)) fun a => ψ (k, a)
    rw [norm₂_sq, norm₂_sq, sub_mulVec] at this
    simp only [controlled_mul, sub_mulVec, Pi.sub_apply, controlled_mulVec]
    exact this
  exact bound fun k x => H (Sum.elim k x)

theorem runs_withPrefix {V : ((In → Bool) → Block) → Matrix β α ℂ} (h : @Runs (G.model In short) α β _ _ c V) :
    letI := G.model _ long
    Reads c fun H (k : P → Bool) => V fun x => H (Sum.elim k x) := by
  obtain ⟨A, A', _, _, a₀, a₀', U, h₀, h₀', ⟨forward, backward⟩, e⟩ := h
  letI := G.model _ long
  refine ⟨A, A', _, _, a₀, a₀', _, h₀, h₀', Reversible.rewire ⟨realizes_withPrefix long forward,
    (realizes_withPrefix long backward).congr fun _ => (conjTranspose_controlled _).symm⟩ .assoc .assoc, fun H y a' x => ?_⟩
  change (if y.1 = x.1 then U _ (y.2, a') (x.2, a₀) else 0) = if a' = a₀' then if y.1 = x.1 then V _ y.2 x.2 else 0 else 0
  by_cases h : y.1 = x.1
  · rw [ite_eq_left h, ite_eq_left h]; exact e ..
  · rw [ite_eq_right h, ite_eq_right h, ite_self]

end

/-- **A circuit that reads a prefix simulates the hash function at no cost.** -/
theorem _root_.Shared.Quantum.Runs.withPrefix {V : Hash → Matrix β α ℂ} (h : @Runs (shortModel G) α β _ _ c V) :
    letI := longModel G
    Reads c fun H (k : Fin 1024 → Bool) => V fun x => H (Sum.elim k x) :=
  runs_withPrefix (P := Fin 1024) (In := Fin 1088) (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega) h

end EKEX
