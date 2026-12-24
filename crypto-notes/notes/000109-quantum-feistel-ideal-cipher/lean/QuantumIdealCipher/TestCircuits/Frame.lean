import QuantumIdealCipher.TestCircuits.OracleCircuits
import QuantumIdealCipher.TestCircuits.Placement

/-! # Inverse circuits and placed circuits on sketches

The main result is a frame rule, as in separation logic. A circuit that is placed among further registers treats their
named words as known outside, and ignores their fresh words. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix
variable {σ : Shape} {C W R O C' W' V : Type} [AddCommGroup V] [Module F2 V] {K : Submodule F2 V}

/-! ## The span of the named words -/

theorem mem_namedSpan {x : W → Option V} {i : W} {v : V} (h : x i = some v) : v ∈ namedSpan x :=
  Submodule.subset_span ⟨i, h⟩

theorem namedSpan_le {x : W → Option V} : namedSpan x ≤ K ↔ ∀ i v, x i = some v → v ∈ K :=
  ⟨fun h _ _ e => h (mem_namedSpan e), fun h => Submodule.span_le.2 fun v ⟨i, e⟩ => h i v e⟩

theorem namedSpan_some (x : W → V) : (namedSpan fun i => some (x i)) = .span F2 (Set.range x) := by
  simp only [namedSpan, Option.some.injEq]
  rfl

theorem namedSpan_elim (x : W → Option V) (y : O → Option V) : namedSpan (Sum.elim x y) = namedSpan x ⊔ namedSpan y :=
  eq_of_forall_ge_iff fun K => by simp only [sup_le_iff, namedSpan_le, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem Placement.namedSpan_join (p : Placement C W R O C' W') (s : Sketch C W V) (r : Sketch R O V) :
    namedSpan (p.join (s, r)).2 = namedSpan s.2 ⊔ namedSpan r.2 :=
  eq_of_forall_ge_iff fun K => by
    rw [← namedSpan_elim, namedSpan_le, namedSpan_le, p.word.surjective.forall]
    simp only [Placement.join_snd_word]

variable [Fintype W]

theorem mem_namedSpan_iff {x : W → Option V} {v : V} : v ∈ namedSpan x ↔ ∃ a, Sums x a v := by
  classical
  refine ⟨fun h => ?_, fun ⟨a, h⟩ => h.2 ▸ combine_mem _ (fun i => ?_) a⟩
  · induction h using Submodule.span_induction with
    | mem v h => exact h.elim fun i e => ⟨_, .reg e⟩
    | zero => exact ⟨0, .zero⟩
    | add _ _ _ _ h h' => exact h.elim fun _ h => h'.elim fun _ h' => ⟨_, h.add h'⟩
    | smul c _ _ h => exact h.elim fun _ h => ⟨_, h.smul c⟩
  · cases hi : x i with
    | none => exact Submodule.zero_mem _
    | some w => exact mem_namedSpan hi

/-! ## The knowledge of all registers from the knowledge of some -/

namespace Placement
variable [Fintype O] [Fintype W'] (p : Placement C W R O C' W')

theorem sum_word {M : Type} [AddCommMonoid M] (f : W' → M) :
    ∑ i, f i = ∑ i, f (p.word (.inl i)) + ∑ i, f (p.word (.inr i)) := by
  rw [← p.word.sum_comp, Fintype.sum_sum_type]

/-- What is known over `K`, if `N` is known over `K` and the other words `y`. -/
def extend (K : Submodule F2 V) (y : O → Option V) (N : Knowledge W V) : Knowledge W' V := fun a v =>
  v ∈ K ∧ ∃ w, Sums y (fun i => a (p.word (.inr i))) w ∧ N (fun i => a (p.word (.inl i))) (v + w)

/-- The knowledge of all the registers, from that of the circuit's own. -/
theorem knowledge_join (s : Sketch C W V) (r : Sketch R O V) :
    knowledge K (p.join (s, r)).2 = p.extend K r.2 (knowledge (K ⊔ namedSpan r.2) s.2) := by
  ext a v
  have split : Sums (p.join (s, r)).2 a v ↔
      ∃ w, Sums r.2 (fun i => a (p.word (.inr i))) w ∧ Sums s.2 (fun i => a (p.word (.inl i))) (v + w) := by
    rw [Sums, combine_eq_sum, p.sum_word, p.word.surjective.forall]
    simp only [join_snd_word, Sum.forall, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨⟨own, others⟩, rfl⟩
      exact ⟨_, ⟨others, rfl⟩, own, (add_add_cancel_right _ _).symm⟩
    · rintro ⟨w, others, own⟩
      exact ⟨⟨own.1, others.1⟩, (congrArg₂ _ own.2 others.2).trans (add_add_cancel_right v w)⟩
  rw [knowledge, split]
  constructor
  · rintro ⟨⟨w, others, own⟩, known⟩
    exact ⟨known, w, others, own, Submodule.add_mem_sup known (mem_namedSpan_iff.2 ⟨_, others⟩)⟩
  · rintro ⟨known, w, others, own, -⟩
    exact ⟨⟨w, others, own⟩, known⟩

/-- The circuit's tests have the same outcomes among all the registers. -/
theorem passes_extend {y : O → Option V} {N : Knowledge W V} (values : ∀ a v, N a v → v ∈ K ⊔ namedSpan y) (kind u) :
    (p.extend K y N).Passes kind (p.form u) ↔ N.Passes kind u := by
  have dot (a : Form W') : a ⬝ᵥ p.form u = (fun i => a (p.word (.inl i))) ⬝ᵥ u := by
    rw [dotProduct, p.sum_word]
    simp [form, dotProduct]
  cases kind with
  | equality => simp [Knowledge.Passes, extend, form, Sums, combine_eq_sum]
  | uniformity =>
    refine ⟨fun h a v ha => ?_, fun h a v ⟨_, w, _, ha⟩ => (dot a).trans (h _ _ ha)⟩
    obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.1 (values a v ha)
    obtain ⟨b, hb⟩ := mem_namedSpan_iff.1 hw
    simpa [dot] using h (fun i => Sum.elim a b (p.word.symm i)) k ⟨hk, w, by simpa using hb, by simpa using ha⟩

theorem vecMul_matrix [DecidableEq W] [DecidableEq W'] (M : (Matrix W W F2)ˣ) (a : Form W') (j : W ⊕ O) :
    (a ᵥ* (p.matrix M).val) (p.word j) =
      Sum.elim ((fun i => a (p.word (.inl i))) ᵥ* M.val) (fun i => a (p.word (.inr i))) j := by
  classical
  change ∑ i, a i * p.rows M i (p.word j) = _
  rw [p.sum_word]
  rcases j with j | j <;> simp [rows, form, Form.reg_apply, vecMul, dotProduct]

/-- The same placement beside the port of an oracle. -/
def withPort (σ : Shape) : Placement (σ.Request × C) (σ.Port ⊕ W) R O (σ.Request × C') (σ.Port ⊕ W') :=
  ⟨(Equiv.prodAssoc _ _ _).trans (.prodCongr (.refl _) p.control),
    (Equiv.sumAssoc _ _ _).trans (.sumCongr (.refl _) p.word)⟩

omit [Fintype W] [Fintype O] [Fintype W'] in
theorem withPort_join {A : Type} (z : σ.Request) (x : σ.Port → A) (s : C × (W → A)) (r : R × (O → A)) :
    (p.withPort σ).join (((z, s.1), Sum.elim x s.2), r) = ((z, (p.join (s, r)).1), Sum.elim x (p.join (s, r)).2) := by
  refine Prod.ext rfl (funext fun i => ?_)
  obtain ⟨i, rfl⟩ := (p.withPort σ).word.surjective i
  rw [join_snd_word]
  rcases i with (i | i) | i
  exacts [rfl, (p.join_snd_word (s, r) (.inl i)).symm, (p.join_snd_word (s, r) (.inr i)).symm]

end Placement

variable [DecidableEq W]

theorem Step.runKnowledge_eq (S : Step C W) (c : C) (N : Knowledge W V) :
    S.runKnowledge (c, N) = (S.next N.Passes c, fun a => N (a ᵥ* (S.matrix c).val)) := by
  cases S <;> simp [runKnowledge, next, matrix]

namespace TestCircuit.Moves
variable {T : TestCircuit C W} {s t : Sketch C W V}

/-- The inverse circuit leads back. -/
theorem inv [Finite C] (h : T.Moves K s t) : T.inv.Moves K t s := by
  rw [Moves, ← h]
  generalize s.known K = z
  clear h
  induction T generalizing z with
  | nil => rfl
  | cons S T ih =>
    obtain ⟨c, N⟩ := z
    rw [inv_cons, List.foldl_append, List.foldl_cons (l := T), ih]
    rcases S with ⟨π, M⟩ | ⟨kind, tree, stays⟩
    · simp only [List.foldl, Step.inv, Step.runKnowledge, Equiv.symm_apply_apply, vecMul_vecMul, Units.inv_mul,
        vecMul_one]
    · simp [Step.inv, Step.runKnowledge, stays]

variable [Fintype O] [Fintype W'] [DecidableEq W'] (p : Placement C W R O C' W') {cond : R → Bool} (r : Sketch R O V)

/-- **The frame rule.** -/
theorem placeIf (h : T.Moves (K ⊔ namedSpan r.2) s t) (hr : cond r.1 = true) :
    (T.placeIf p cond).Moves K (p.join (s, r)) (p.join (t, r)) := by
  -- The map `F` adds the other registers, and it commutes with every step.
  let F (z : C × Knowledge W V) : C' × Knowledge W' V := (p.control (z.1, r.1), p.extend K r.2 z.2)
  have known (s : Sketch C W V) : Sketch.known K (p.join (s, r)) = F (s.known (K ⊔ namedSpan r.2)) :=
    Prod.ext rfl (p.knowledge_join s r)
  have values : ∀ a v, (s.known (K ⊔ namedSpan r.2)).2 a v → v ∈ K ⊔ namedSpan r.2 := fun _ _ h => h.2
  rw [Moves, known, known, ← h]
  generalize s.known (K ⊔ namedSpan r.2) = z at values
  clear h
  induction T generalizing z with
  | nil => rfl
  | cons S T ih =>
    obtain ⟨c, N⟩ := z
    have step : (S.placeIf p cond).runKnowledge (F (c, N)) = F (S.runKnowledge (c, N)) := by
      simp only [F, Step.runKnowledge_eq, Step.next_placeIf, hr, ite_true, p.passes_extend values]
      rcases S with ⟨π, M⟩ | ⟨kind, tree, stays⟩
      · refine Prod.ext rfl (funext fun a => funext fun v => ?_)
        simp only [Step.placeIf, Step.matrix, Equiv.symm_apply_apply, hr, ite_true, Placement.extend, p.vecMul_matrix,
          Sum.elim_inl, Sum.elim_inr]
      · simp [Step.placeIf, Step.matrix]
    rw [placeIf_cons, List.foldl_cons, step]
    exact ih _ (by rw [Step.runKnowledge_eq]; exact fun _ => values _)

theorem place (h : T.Moves (K ⊔ namedSpan r.2) s t) : (T.place p).Moves K (p.join (s, r)) (p.join (t, r)) :=
  h.placeIf p r rfl

end TestCircuit.Moves

/-! ## Circuits with queries -/

namespace OracleCircuit

/-- An oracle with no words is no oracle. -/
theorem Moves.of_absent {T : OracleCircuit .absent C W} {s t} (h : T.Moves (.absent : Oracle _ V) K s t) :
    T.steps.Moves K s t := by
  induction h with
  | steps moves _ =>
    have wordless (A : Set (Entry .absent V)) : spanOf A ≤ K :=
      Submodule.span_le.2 fun _ ⟨_, _, p, _⟩ => p.elim (·.elim0) (·.2.elim0)
    simpa [OracleCircuit.steps, sup_of_le_left (wordless _), List.filterMap_map] using moves
  | query z y s =>
    rw [Subsingleton.elim (y + _) y]
    exact .refl _
  | append _ _ h h' =>
    rw [OracleCircuit.steps, List.filterMap_append]
    exact h.append h'

variable [Fintype O] [Fintype W'] [DecidableEq W'] (p : Placement C W R O C' W')

/-- The circuit among further registers, with the same port. -/
def place (T : OracleCircuit σ C W) : OracleCircuit σ C' W' :=
  T.map (Option.map (Step.placeIf (p.withPort σ) fun _ => true))

/-- The frame rule, with queries. -/
theorem Moves.place {F : Oracle σ V} {T : OracleCircuit σ C W} {s t} (r : Sketch R O V)
    (h : T.Moves F (K ⊔ namedSpan r.2) s t) :
    (T.place p).Moves F K ((p.withPort σ).join (s, r)) ((p.withPort σ).join (t, r)) := by
  have span (s : Sketch _ _ V) :
      K ⊔ namedSpan ((p.withPort σ).join (s, r)).2 = K ⊔ namedSpan r.2 ⊔ namedSpan s.2 := by
    rw [Placement.namedSpan_join, sup_comm (namedSpan s.2), sup_assoc]
  induction h with
  | @steps T s t moves held =>
    have placed : OracleCircuit.place p (T.map some) = (T.place (p.withPort σ)).map some := by
      simp [OracleCircuit.place, TestCircuit.placeIf, Function.comp_def]
    rw [placed]
    exact .steps (.place _ r (by rwa [span, sup_right_comm])) (by rwa [span, span])
  | query z y s =>
    rw [Sketch.atPort, Sketch.atPort, p.withPort_join, p.withPort_join]
    exact .query z y _
  | append _ _ h h' =>
    rw [OracleCircuit.place, List.map_append]
    exact h.append h'

end OracleCircuit

variable [Fintype O] [Fintype W'] [DecidableEq W'] {E : Type} (p : Placement C W R O C' W')

/-- Each circuit of the family, among further registers. -/
def CircuitFamily.place (T : CircuitFamily σ C W E) : CircuitFamily σ C' W' E :=
  T.map (Option.map fun S e => (S e).placeIf (p.withPort σ) fun _ => true)

theorem CircuitFamily.given_place (T : CircuitFamily σ C W E) (e : E) : (T.place p).given e = (T.given e).place p := by
  simp [place, given, OracleCircuit.place, Function.comp_def]

@[simp] theorem CircuitFamily.queries_place (T : CircuitFamily σ C W E) : (T.place p).queries = T.queries := by
  simp [place, queries, Function.comp_def]

end QuantumIdealCipher
