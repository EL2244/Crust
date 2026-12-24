import AndGates.Circuits.Counting
import Shared.Complexity.Boolean.Basic

/-!
# The two descriptions of a circuit agree

Multiplicative complexity is defined with ordinary Boolean circuits, while the proofs use sequences of products of
affine functions (`HasAnds`). The result of this file is that both count the same thing: `MC_le_iff` and `MCMap_le_iff`.
-/

namespace AndGates

open Complexity Finset

variable {n m A : ℕ}

private theorem and_fn (b : Fin 2 → Bool) : (Gate.and 2).fn b = (b 0 && b 1) := by
  show decide (∀ i : Fin 2, b i = true) = _
  simp [Fin.forall_fin_two]

private theorem xor_fn (b : Fin 2 → Bool) : (Gate.mod 2 2).fn b = (b 0 ^^ b 1) := by
  show decide ([b 0, b 1].count true % 2 ≠ 0) = _
  cases b 0 <;> cases b 1 <;> rfl

/-! ## From Boolean circuits to products -/

private def ofBool (b : Bool) : 𝔽₂ := if b then 1 else 0

/-- An AND gate gives the product of two of its arguments, and an XOR gate their sum. -/
private theorem andXor.cases {g : Gate} (h : andXor g) : ∃ a a', (∀ b, ofBool (g.fn b) = ofBool (b a) + ofBool (b a')) ∨
    g = .and 2 ∧ ∀ b, ofBool (g.fn b) = ofBool (b a) * ofBool (b a') := by
  rcases h with rfl | rfl
  · exact ⟨(0 : Fin 2), (1 : Fin 2), .inr ⟨rfl, fun b => (congrArg ofBool (and_fn b)).trans
      ((by decide : ∀ a b, ofBool (a && b) = ofBool a * ofBool b) _ _)⟩⟩
  · exact ⟨(0 : Fin 2), (1 : Fin 2), .inl fun b => (congrArg ofBool (xor_fn b)).trans
      ((by decide : ∀ a b, ofBool (a ^^ b) = ofBool a + ofBool b) _ _)⟩

theorem Computes.hasAnds {C : Circuit (Fin n) (Fin m)} {f : Vec n → Vec m} (h : Computes C f) (allowed : C.Over andXor) :
    HasAnds f (andCount C) := by
  classical
  let wire (s : Source (Fin n) C.size) (x : Vec n) : 𝔽₂ := ofBool (C.wire (fun i => decide (x i = 1)) s)
  have source {A W} (hW : Reaches (affine (Vec n)) A W) (s) (hs : ∀ j, s = .gate j → wire (.gate j) ∈ W) : wire s ∈ W := by
    cases s with
    | input i => exact hW.le ⟨.proj i, 0, funext fun x => (by decide : ∀ a : 𝔽₂, ofBool (decide (a = 1)) = a + 0) (x i)⟩
    | const b => exact hW.le (const_mem_affine (ofBool b))
    | gate j => exact hs j rfl
  -- Go through the gates in order, and spend one product at each AND gate.
  have upTo (k : ℕ) (hk : k ≤ C.size) : ∃ W, Reaches (affine (Vec n)) #{j | C.gate j = .and 2 ∧ j.val < k} W ∧
      ∀ j : Fin C.size, j.val < k → wire (.gate j) ∈ W := by
    induction k with
    | zero => exact ⟨_, Reaches.start.mono (Nat.zero_le _), nofun⟩
    | succ k ih =>
      obtain ⟨W, hW, mem⟩ := ih (by omega)
      have arg (a) : wire (C.arg ⟨k, hk⟩ a) ∈ W := source hW _ fun j e => mem j (C.acyclic _ a j e)
      have step {W'} (le : W ≤ W') (new : wire (.gate ⟨k, hk⟩) ∈ W') (j : Fin C.size) (hj : j.val < k + 1) :
          wire (.gate j) ∈ W' := by
        obtain hj | rfl := Nat.lt_succ_iff_lt_or_eq.1 hj
        exacts [le (mem j hj), new]
      obtain ⟨a, a', xor | ⟨isAnd, and⟩⟩ := andXor.cases (allowed ⟨k, hk⟩)
      · refine ⟨W, hW.mono (card_le_card fun j => by simp; grind), step le_rfl ?_⟩
        convert W.add_mem (arg a) (arg a') using 1
        exact funext fun x => (congrArg ofBool (C.value_eq ..)).trans (xor _)
      · refine ⟨_, (hW.gate (arg a) (arg a')).mono (card_lt_card ?_), step le_sup_left ?_⟩
        · exact ⟨fun j => by simp; grind, fun h => by simpa [isAnd] using @h ⟨k, hk⟩⟩
        · convert gate_mem W _ using 1
          exact funext fun x => (congrArg ofBool (C.value_eq ..)).trans (and _)
  obtain ⟨W, hW, mem⟩ := upTo C.size le_rfl
  refine hasAnds_pi_iff.2 ⟨W, by simpa [andCount, Fintype.card_subtype] using hW, fun k => ?_⟩
  convert source hW (C.out k) fun j _ => mem j j.2 using 1
  funext x
  simp only [wire, ← C.eval_eq, h x k]
  exact (by decide : ∀ a : 𝔽₂, a = ofBool (decide (a = 1))) _

/-! ## From products to Boolean circuits -/

/-- The function `w` is an input, a constant, or one of the first `j` functions in the sequence `g`. -/
private def Earlier (g : ℕ → Vec n → 𝔽₂) (j : ℕ) (w : Vec n → 𝔽₂) : Prop :=
  (∃ i, w = fun x => x i) ∨ (∃ c, w = fun _ => c) ∨ ∃ i < j, w = g i

/-- A straight-line program of sums and of at most `A` products contains all the functions in `S`. -/
private def Program (A : ℕ) (S : Set (Vec n → 𝔽₂)) : Prop :=
  ∃ (s : ℕ) (g : ℕ → Vec n → 𝔽₂) (ands : Finset ℕ), #ands ≤ A ∧ (∀ w ∈ S, Earlier g s w) ∧
    ∀ j < s, ∃ u v, Earlier g j u ∧ Earlier g j v ∧ (g j = u + v ∨ j ∈ ands ∧ g j = u * v)

variable {S T : Set (Vec n → 𝔽₂)}

private theorem Program.subset (h : Program A T) (sub : S ⊆ T) : Program A S := by
  obtain ⟨s, g, ands, card, mem, valid⟩ := h
  exact ⟨s, g, ands, card, fun w hw => mem w (sub hw), valid⟩

private theorem Program.step {B : ℕ} {u v w : Vec n → 𝔽₂} (h : Program A S) (hu : u ∈ S) (hv : v ∈ S)
    (hw : w = u + v ∧ B = A ∨ w = u * v ∧ B = A + 1) : Program B (insert w S) := by
  obtain ⟨s, g, ands, card, mem, valid⟩ := h
  obtain ⟨ands', sub, card', last⟩ : ∃ ands', ands ⊆ ands' ∧ #ands' ≤ B ∧ (w = u + v ∨ s ∈ ands' ∧ w = u * v) := by
    obtain ⟨hw, rfl⟩ | ⟨hw, rfl⟩ := hw
    · exact ⟨ands, subset_rfl, card, .inl hw⟩
    · exact ⟨insert s ands, subset_insert .., (card_insert_le ..).trans (by omega), .inr ⟨by simp, hw⟩⟩
  have keep {j j' f} (h : Earlier g j f) (hj : j ≤ s) (hj' : j ≤ j') : Earlier (Function.update g s w) j' f :=
    h.imp_right (.imp_right fun ⟨i, hi, e⟩ => ⟨i, by omega, by rwa [Function.update_of_ne (by omega)]⟩)
  refine ⟨s + 1, Function.update g s w, ands', card', ?_, fun j hj => ?_⟩
  · rintro f (rfl | hf)
    exacts [.inr (.inr ⟨s, by simp⟩), keep (mem f hf) le_rfl (by omega)]
  · obtain hj | rfl := Nat.lt_succ_iff_lt_or_eq.1 hj
    · obtain ⟨u, v, hu, hv, eq⟩ := valid j hj
      rw [Function.update_of_ne hj.ne]
      exact ⟨u, v, keep hu hj.le le_rfl, keep hv hj.le le_rfl, eq.imp_right (.imp_left (@sub j))⟩
    · exact ⟨u, v, keep (mem u hu) le_rfl le_rfl, keep (mem v hv) le_rfl le_rfl, by simpa using last⟩

/-- Sums are free. -/
private theorem Program.span (h : Program A S) (zero : 0 ∈ S) : Program A (Submodule.span 𝔽₂ S : Set (Vec n → 𝔽₂)) := by
  have add {w} (hw : w ∈ Submodule.span 𝔽₂ S) : ∀ T, S ⊆ T → Program A T → Program A (insert w T) := by
    have old {w} (hw : w ∈ S) (T) (sub : S ⊆ T) (hT : Program A T) : Program A (insert w T) :=
      hT.subset (Set.insert_subset (sub hw) le_rfl)
    induction hw using Submodule.span_induction with
    | mem w hw => exact old hw
    | zero => exact old zero
    | add u v _ _ hu hv =>
      intro T sub hT
      exact ((hv _ (sub.trans (Set.subset_insert ..)) (hu T sub hT)).step (u := u) (v := v) (by simp) (by simp)
        (.inl ⟨rfl, rfl⟩)).subset fun f => by simp; tauto
    | smul c u _ hu =>
      obtain rfl | rfl := F2.eq_zero_or_one c
      · simpa only [zero_smul] using old zero
      · simpa only [one_smul] using hu
  have all (R : Finset (Vec n → 𝔽₂)) (hR : ∀ w ∈ R, w ∈ Submodule.span 𝔽₂ S) : Program A (S ∪ R) := by
    induction R using Finset.cons_induction with
    | empty => simpa using h
    | cons w R _ ih =>
      exact (add (hR w (by simp)) _ Set.subset_union_left (ih fun f hf => hR f (by simp [hf]))).subset fun f => by
        simp
  classical
  exact (all {w | w ∈ Submodule.span 𝔽₂ S} (by simp)).subset fun w hw => .inr (by simpa using hw)

private theorem program_of_reaches {W : Submodule 𝔽₂ (Vec n → 𝔽₂)} (h : Reaches (affine (Vec n)) A W) :
    Program A (W : Set (Vec n → 𝔽₂)) := by
  induction h with
  | start =>
    have empty : Program 0 {w : Vec n → 𝔽₂ | Earlier 0 0 w} := ⟨0, 0, ∅, le_rfl, fun _ h => h, nofun⟩
    refine (empty.span (.inr (.inl ⟨0, rfl⟩))).subset fun w hw => ?_
    obtain ⟨a, c, hw⟩ := mem_affine_iff.1 hw
    rw [show w = (∑ i, a i • fun x => x i) + fun _ => c from funext fun x => by simp [hw, dotProduct, Finset.sum_apply]]
    exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨i, rfl⟩)))
      (Submodule.subset_span (.inr (.inl ⟨c, rfl⟩)))
  | @gate _ W u v _ hu hv ih =>
    simpa [Submodule.span_insert, sup_comm] using (ih.step hu hv (.inr ⟨rfl, rfl⟩)).span (.inr W.zero_mem)

theorem HasAnds.exists_circuit {f : Vec n → Vec m} (h : HasAnds f A) :
    ∃ C, C.Over andXor ∧ Computes C f ∧ andCount C ≤ A := by
  classical
  obtain ⟨W, hW, hf⟩ := hasAnds_pi_iff.1 h
  obtain ⟨s, g, ands, card, mem, valid⟩ := program_of_reaches hW
  let val (x : Fin n → Bool) (j : Fin s) : Bool := g j (ofBool ∘ x) = 1
  have source {j w} (h : Earlier g j w) (hj : j ≤ s) : ∃ src : Fin n ⊕ Bool ⊕ Fin s,
      (∀ i, src = .inr (.inr i) → i.val < j) ∧ ∀ x, src.elim x (Sum.elim id (val x)) = decide (w (ofBool ∘ x) = 1) := by
    obtain ⟨i, rfl⟩ | ⟨c, rfl⟩ | ⟨i, hi, rfl⟩ := h
    · exact ⟨.inl i, nofun, fun x => (by decide : ∀ b, b = decide (ofBool b = 1)) (x i)⟩
    · exact ⟨.inr (.inl (c = 1)), nofun, fun x => rfl⟩
    · exact ⟨.inr (.inr ⟨i, by omega⟩), by rintro _ ⟨⟩; exact hi, fun x => rfl⟩
  have gates (j : Fin s) : ∃ (gate : Gate) (arg : Fin gate.arity → Fin n ⊕ Bool ⊕ Fin s), andXor gate ∧
      (gate = .and 2 → j.val ∈ ands) ∧ (∀ a i, arg a = .inr (.inr i) → i.val < j) ∧
      ∀ x, val x j = gate.fn fun a => (arg a).elim x (Sum.elim id (val x)) := by
    obtain ⟨u, v, hu, hv, eq⟩ := valid j j.2
    obtain ⟨a, ha, ea⟩ := source hu j.2.le
    obtain ⟨b, hb, eb⟩ := source hv j.2.le
    have below : ∀ (k : Fin 2) i, ![a, b] k = .inr (.inr i) → i.val < j := Fin.forall_fin_two.2 ⟨ha, hb⟩
    obtain eq | ⟨isAnd, eq⟩ := eq
    · refine ⟨.mod 2 2, ![a, b], .inr rfl, fun e => absurd (congrArg (·.fn fun _ => true) e) (by decide), below,
        fun x => Eq.trans ?_ (xor_fn _).symm⟩
      refine Eq.trans ?_ (congrArg₂ xor (ea x) (eb x)).symm
      simp only [val, eq]
      exact (by decide : ∀ a b : 𝔽₂, decide (a + b = 1) = (decide (a = 1) ^^ decide (b = 1))) _ _
    · refine ⟨.and 2, ![a, b], .inl rfl, fun _ => isAnd, below, fun x => Eq.trans ?_ (and_fn _).symm⟩
      refine Eq.trans ?_ (congrArg₂ and (ea x) (eb x)).symm
      simp only [val, eq]
      exact (by decide : ∀ a b : 𝔽₂, decide (a * b = 1) = (decide (a = 1) && decide (b = 1))) _ _
  choose gate arg allowed isAnd below eq using gates
  choose out _ hout using fun k => source (mem _ (hf k)) le_rfl
  obtain ⟨C, e, -, same, -, -, eval⟩ := Circuit.exists_of_graph gate arg out Fin.val below val fun x j => eq j x
  refine ⟨C, fun j => same j ▸ allowed _, fun x k => ?_, le_trans ?_ card⟩
  · have : (ofBool ∘ fun i => decide (x i = 1)) = x := funext fun i => (by decide : ∀ a : 𝔽₂, ofBool (decide (a = 1)) = a) _
    simp only [eval, hout, this]
  · rw [andCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_le_card_of_injOn (fun j => (e j).val) (fun j hj => isAnd _ (by simpa [same] using hj))
      (Fin.val_injective.comp e.injective).injOn

/-! ## Multiplicative complexity -/

/-- Every map has a circuit with exactly `MCMap f` AND gates. -/
theorem exists_optimal_circuit (f : Vec n → Vec m) : ∃ C, C.Over andXor ∧ Computes C f ∧ andCount C = MCMap f := by
  obtain ⟨A, h⟩ := HasAnds.exists_bound f
  obtain ⟨C, allowed, computes, -⟩ := h.exists_circuit
  exact Nat.sInf_mem (s := {A | ∃ C, C.Over andXor ∧ Computes C f ∧ andCount C = A}) ⟨_, C, allowed, computes, rfl⟩

theorem MCMap_le_iff {f : Vec n → Vec m} : MCMap f ≤ A ↔ HasAnds f A := by
  refine ⟨fun le => ?_, fun h => ?_⟩
  · obtain ⟨C, allowed, computes, count⟩ := exists_optimal_circuit f
    exact (computes.hasAnds allowed).mono (count ▸ le)
  · obtain ⟨C, allowed, computes, count⟩ := h.exists_circuit
    exact le_trans (Nat.sInf_le ⟨C, allowed, computes, rfl⟩) count

theorem MC_le_iff {f : Vec n → 𝔽₂} : MC f ≤ A ↔ HasAnds f A := by
  simp [MC, MCMap_le_iff, hasAnds_pi_iff, hasAnds_iff]

end AndGates
