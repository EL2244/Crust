import RigidMatrices.Claims.Program

/-!
# Programs as terms

It is easier to reason about terms than about registers. A term does not determine its value, because products may be
slightly wrong and lifts are not unique. But a run of a program gives each term *one* value, wherever it occurs. So we
consider valuations of all terms at once. This file and the next show that any finitely many terms are computed by a
program.
-/

noncomputable section

namespace RigidMatrices.Claims

open Finset

/-- An expression in the inputs `α` and the operations of a program. `lift t k` is the `k`-th coefficient of a lift. -/
inductive Term (φ : Format) (α : Type)
  | input (a : α)
  | zero
  | add (s t : Term φ α)
  | neg (t : Term φ α)
  | left (c : Fin φ.constants) (t : Term φ α)
  | right (t : Term φ α) (c : Fin φ.constants)
  | mul (s t : Term φ α)
  | lift (t : Term φ α) (k : Fin φ.length)

variable {K α : Type} [Field K] {φ : Format} {N n b : ℕ} {T : Tables K φ N n}
  {val val' : Term φ α → Square N (Fin n → K)}

namespace Term

/-- The value of the term is a possible result of its last operation. -/
def Obeys (T : Tables K φ N n) (b : ℕ) (val : Term φ α → Square N (Fin n → K)) : Term φ α → Prop
  | input _ => True
  | zero => val zero = 0
  | add s t => val (add s t) = val s + val t
  | neg t => val (neg t) = -val t
  | left c t => val (left c t) = T.const c * val t
  | right t c => val (right t c) = val t * T.const c
  | mul s t => RankAtPlaces b (val (mul s t) - val s * val t)
  | lift t _ => (T.Member .product fun k => val (lift t k)) ∧ val (lift t 0) = val t

/-- The number of operations. -/
def size : Term φ α → ℕ
  | input _ | zero => 0
  | add s t | mul s t => s.size + t.size + 1
  | neg t | left _ t | right t _ | lift t _ => t.size + 1

/-- All coefficients of a lift come from one instruction, which we name by the first of them. -/
def instruction : Term φ α → Term φ α
  | lift t _ => lift t 0
  | t => t

open Classical in
/-- The terms that are computed on the way to a term. -/
def parts : Term φ α → Finset (Term φ α)
  | input a => {input a}
  | zero => {zero}
  | add s t => insert (add s t) (s.parts ∪ t.parts)
  | neg t => insert (neg t) t.parts
  | left c t => insert (left c t) t.parts
  | right t c => insert (right t c) t.parts
  | mul s t => insert (mul s t) (s.parts ∪ t.parts)
  | lift t _ => univ.image (lift t) ∪ t.parts

@[simp] theorem mem_parts (t : Term φ α) : t ∈ t.parts := by cases t <;> simp [parts]

theorem parts_subset {s t : Term φ α} (h : s ∈ t.parts) : s.parts ⊆ t.parts := by
  classical
  induction t with
  | input | zero => exact mem_singleton.1 h ▸ Subset.refl _
  | add a b iha ihb | mul a b iha ihb =>
    obtain rfl | h | h := mem_insert.1 h |>.imp_right mem_union.1
    exacts [Subset.refl _, fun u hu => by simp [parts, iha h hu], fun u hu => by simp [parts, ihb h hu]]
  | neg a ih | left _ a ih | right a _ ih =>
    obtain rfl | h := mem_insert.1 h
    exacts [Subset.refl _, fun u hu => mem_insert_of_mem (ih h hu)]
  | lift a _ ih =>
    obtain ⟨k, -, rfl⟩ | h := mem_union.1 h |>.imp_left mem_image.1
    exacts [Subset.refl _, fun u hu => mem_union_right _ (ih h hu)]

theorem size_instruction (t : Term φ α) : t.instruction.size = t.size := by cases t <;> rfl

theorem obeys_instruction {t : Term φ α} : t.instruction.Obeys T b val ↔ t.Obeys T b val := by cases t <;> rfl

/-- Whether a term obeys depends only on the results of its own instruction, and on its smaller parts. -/
theorem Obeys.congr {t : Term φ α} (h : t.Obeys T b val)
    (same : ∀ s ∈ t.parts, s.instruction = t.instruction ∨ s.size < t.size → val' s = val s) : t.Obeys T b val' := by
  have own := same t t.mem_parts (.inl rfl)
  have old (s hs) (lt : size s < t.size) := same s hs (.inr lt)
  cases t with
  | input => trivial
  | zero => exact own.trans h
  | add s t | mul s t =>
    rwa [Obeys, own, old s (by simp [parts]) (by rw [size]; omega), old t (by simp [parts]) (by rw [size]; omega)]
  | neg t | left _ t | right t _ => rwa [Obeys, own, old t (by simp [parts]) (Nat.lt_succ_self _)]
  | lift t _ =>
    have all (k) := same (lift t k) (by simp [parts]) (.inl rfl)
    simpa only [Obeys, all, old t (by simp [parts]) (Nat.lt_succ_self _)] using h

/-! ## Terms in registers

Each term of a finite set `E` has a register of its own, and `label` names the term that a register holds. -/

variable {V : Type} {E : Finset (Term φ α)} {register : Term φ α → V} {label : V → Term φ α} {t : Term φ α}

variable (K E register) in
/-- The instruction gives the term `t` a possible value, and leaves the registers of other instructions alone. -/
def Performs (i : Instruction φ V) (t : Term φ α) : Prop := ∀ ⦃N n⦄ ⦃T : Tables K φ N n⦄ ⦃b y z⦄, i.Step T b y z →
  t.Obeys T b (z ∘ register) ∧ ∀ s ∈ E, s.instruction ≠ t.instruction → z (register s) = y (register s)

variable (inverse : ∀ t ∈ E, label (register t) = t)
include inverse

/-- An operation with one result is written into the register of its term. -/
theorem performs_set (closed : t.parts ⊆ E) (op : Operation φ V)
    (right : ∀ {N n} {T : Tables K φ N n} {b y} (val : Term φ α → _), op.Result T b y (val t) →
      (∀ s, s ∈ t.parts ∧ s.size < t.size → val s = y (register s)) → t.Obeys T b val) :
    Performs K E register (.set (register t) op) t := by
  have injective {s} (hs : s ∈ E) (e : register s = register t) : s = t := by
    rw [← inverse s hs, e, inverse t (closed t.mem_parts)]
  rintro N n T b y _ ⟨z, result, rfl⟩
  refine ⟨right (y := y) _ (by simpa using result) fun s ⟨hs, lt⟩ => ?_, fun s hs ne => ?_⟩
  · exact ite_eq_right fun e => lt.ne (congrArg _ (injective (closed hs) e))
  · exact ite_eq_right fun e => ne (congrArg _ (injective hs e))

/-- A lift is written into the registers of all its coefficients. -/
theorem exists_performs_lift {k : Fin φ.length} (closed : (lift t k).parts ⊆ E) :
    ∃ i, Performs K E register i (lift t k) := by
  classical
  let target : Term φ α → Option (Fin φ.length)
    | lift s k => if s = t then some k else none
    | _ => none
  have other (s : Term φ α) (ne : s.instruction ≠ lift t 0) : target s = none := by
    cases s with
    | lift s k => exact ite_eq_right fun e : s = t => ne (congrArg (lift · 0) e)
    | _ => rfl
  have own (k) : target (label (register (lift t k))) = some k := by
    rw [inverse _ (closed (by simp [parts]))]
    exact ite_eq_left rfl
  have source : target (label (register t)) = none := by
    rw [inverse _ (closed (by simp [parts]))]
    exact other t fun e => by simpa [size_instruction, size] using congrArg size e
  refine ⟨.lift (fun v => target (label v)) (register t), ?_⟩
  rintro N n T b y _ ⟨z, member, leading, rfl⟩
  refine ⟨?_, fun s hs ne => by simp only [inverse s hs, other s ne, Option.elim]⟩
  simpa only [Obeys, Function.comp, own, source, Option.elim] using And.intro member leading

/-- Every term but an input has an instruction. -/
theorem exists_performs (closed : t.parts ⊆ E) (computed : ∀ a, t ≠ input a) : ∃ i, Performs K E register i t := by
  have set := performs_set (K := K) inverse closed
  cases t with
  | input a => exact absurd rfl (computed a)
  | zero => exact ⟨_, set .zero fun _ h _ => h⟩
  | add s t => exact ⟨_, set (.add (register s) (register t)) fun _ h old => by
      rwa [Obeys, old s (by simp [parts, size]), old t (by simp [parts, size])]⟩
  | mul s t => exact ⟨_, set (.mul (register s) (register t)) fun _ h old => by
      rwa [Obeys, old s (by simp [parts, size]), old t (by simp [parts, size])]⟩
  | neg t => exact ⟨_, set (.neg (register t)) fun _ h old => by rwa [Obeys, old t (by simp [parts, size])]⟩
  | left c t => exact ⟨_, set (.left c (register t)) fun _ h old => by rwa [Obeys, old t (by simp [parts, size])]⟩
  | right t c => exact ⟨_, set (.right (register t) c) fun _ h old => by rwa [Obeys, old t (by simp [parts, size])]⟩
  | lift t k => exact exists_performs_lift inverse closed

/-- Carry out these instructions in the order of their sizes. -/
theorem exists_instructions (D : Finset (Term φ α)) (closed : ∀ t ∈ D, t.parts ⊆ E) :
    ∃ program : List (Instruction φ V), ∀ {N n} {T : Tables K φ N n} {b y z}, Runs T b y program z →
      (∀ t ∈ D, t.Obeys T b (z ∘ register)) ∧ ∀ a, input a ∈ E → z (register (input a)) = y (register (input a)) := by
  classical
  induction D using Finset.induction_on_max_value (size : Term φ α → ℕ) with
  | empty => exact ⟨[], fun (e : _ = _) => ⟨by simp, fun _ _ => by rw [e]⟩⟩
  | insert t D _ largest ih =>
    obtain ⟨program, correct⟩ := ih fun s hs => closed s (mem_insert_of_mem hs)
    by_cases given : ∃ a, t = input a
    · obtain ⟨a, rfl⟩ := given
      exact ⟨program, fun runs => ⟨(forall_mem_insert ..).2 ⟨trivial, (correct runs).1⟩, (correct runs).2⟩⟩
    obtain ⟨i, step⟩ := exists_performs (K := K) inverse (closed t (mem_insert_self t D)) (not_exists.1 given)
    refine ⟨i :: program, ?_⟩
    rintro N n T b y z ⟨y', runs, last⟩
    obtain ⟨new, kept⟩ := step last
    refine ⟨(forall_mem_insert ..).2 ⟨new, fun s hs => ?_⟩, fun a ha => (kept _ ha ?_).trans ((correct runs).2 a ha)⟩
    · by_cases same : s.instruction = t.instruction
      · exact obeys_instruction.1 (same ▸ obeys_instruction.2 new)
      refine ((correct runs).1 s hs).congr fun u hu used => kept u (closed s (mem_insert_of_mem hs) hu) fun e => ?_
      have := largest s hs
      have := congrArg size e
      simp only [size_instruction] at this
      exact used.elim (fun e' => same (e'.symm.trans e)) (by omega)
    · cases t with
      | input a => exact absurd ⟨a, rfl⟩ given
      | _ => nofun

end Term

end RigidMatrices.Claims
