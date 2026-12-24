import OneWayActions.Definitions.BlackBox
import OneWayActions.ZeroKnowledge.HonestVerifier

/-!
# An efficient algorithm can take the place of its black box

If a machine with the oracle `O` computes a function, then it can answer all questions to the black box of that function. So
whatever is efficient with the box is efficient with `O`.
-/

noncomputable section
namespace OneWayActions.Oracle
open Complexity Cryptography Classical

variable {α : Type} [Coded α] {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)] {O B : Oracle}

/-! ## Replacing one oracle by another -/

theorem Computes.trans (box : O.Computes B) {f : ∀ a, Y a} (h : B.Computes f) : O.Computes f :=
  computes_iff.2 ((computes_iff.1 h).trans (O' := fun _ => O) ((computes_iff.1 box).pull _ PTime.var))

theorem Computes.draws (box : O.Computes B) {μ : ∀ a, Law (Y a)} (h : B.Draws μ) : O.Draws μ :=
  let ⟨coins, g, few, efficient, same⟩ := h
  ⟨coins, g, few, box.trans efficient, same⟩

/-! ## Answering for a box -/

theorem computes_join {boxes : List Oracle} (h : ∀ B ∈ boxes, O.Computes B) : O.Computes (join boxes) := by
  simp only [computes_iff] at h ⊢
  induction boxes with
  | nil => exact (PTime.const false).oTime.congr fun _ => by simp [join]
  | cons B boxes ih =>
    obtain ⟨first, others⟩ := List.forall_mem_cons.1 h
    have tail : PTime enc fun question : List Bool => question.tail := by ptime
    refine (((first.pull _ tail).pair ((ih others).pull _ tail)).apply (γ := fun _ => Bool) fun question answers =>
      if question = [] then false else if question.getD 0 false then answers.2 else answers.1).congr ?_
    rintro (_ | ⟨_ | _, _⟩) <;> simp [join]

/-- To answer a question to the box, parse it and compute the function. The hypotheses say that the inputs can be parsed. -/
theorem Efficient.computes_boxOf {f : ∀ a, X a → Y a} (h : O.Efficient f)
    (parameters : Recognized (enc : List Bool → Tree) fun _ => α := by ptime) (inputs : Recognized enc X := by ptime) :
    O.Computes (boxOf f) := by
  have questions : Recognized (enc : List Bool → Tree) fun _ => (Σ a, X a) × ℕ × Bool :=
    .prod (.sigma parameters (inputs.pull _ PTime.var)) (by ptime)
  have parsed : PTime enc fun q : List Bool => [q].filterMap fun q => ofPrefix ((Σ a, X a) × ℕ × Bool) q := by ptime
  have value := (PolyTimeWith.oTime h).pull (e' := ext enc fun _ : List Bool => (Σ a, X a) × ℕ × Bool) (fun p => p.2.1)
    (show PTime _ _ from PTime.var.fst)
  have answers := OTime.map (O := fun _ => O)
    (f := fun q p => decide (q = encode p ∧ (encode (f p.1.1 p.1.2))[p.2.1]? = some p.2.2)) parsed
    (value.apply fun p code => decide (p.1 = encode p.2 ∧ code[p.2.2.1]? = some p.2.2.2))
  refine computes_iff.2 ((answers.apply fun _ l => decide (true ∈ l)).congr fun q => decide_eq_decide.2 ?_)
  simp only [List.mem_map, decide_eq_true_eq]
  exact ⟨fun ⟨input, j, b, code, bit⟩ => ⟨(input, j, b), by simp [code], code, bit⟩,
    fun ⟨(input, j, b), _, holds⟩ => ⟨input, j, b, holds⟩⟩

/-- An efficient eavesdropper is given by an efficient function on all strings. -/
theorem Draws.exists_guess {eve : α → Law F2} (h : O.Draws eve) :
    ∃ (E : Oracle) (coins : α → ℕ), O.Computes E ∧ PolyTime coins ∧ eve = E.guess coins := by
  obtain ⟨coins, g, few, efficient, same⟩ := h
  have bit := (efficient_iff.1 efficient).apply fun _ guess => decide (guess = 1)
  obtain ⟨M, fast, computes⟩ := OTime.exists_algorithm (x := fun p : Σ a, Str (coins a) => encode (p.1, p.2))
    (bit.pull id (.of_word PTree.self))
  refine ⟨M.run O, coins, computes_iff.2 (fast.oTime (O := fun _ => O) PTime.self), few, funext fun a => ?_⟩
  refine (same a).trans (law_congr fun r => ?_)
  rw [computes ⟨a, r⟩]
  exact (by decide : ∀ x : F2, x = if decide (x = 1) then 1 else 0) _

/-! ## The algorithms of a primitive -/

theorem Samples.exists_sampler {Y : ℕ → Type} [∀ n, Coded (Y n)] {μ : ∀ n, Law (Y n)} (h : O.Samples μ) :
    ∃ sampler : Sampler μ, O.Computes (boxOf sampler.run) := by
  obtain ⟨ν, ⟨coins, run, few, efficient, same⟩, close⟩ := h
  have := few.ptime
  exact ⟨⟨⟨coins, few, run⟩, fun n k => same (n, k) ▸ close n k⟩, efficient.computes_boxOf⟩

theorem InSZK.exists_proofSystem {L : Set α} (h : O.InSZK L) (instances : Recognized (enc : List Bool → Tree) fun _ => α) :
    ∃ Z : ProofSystem L, ∀ B ∈ Z.boxes, O.Computes B := by
  obtain ⟨V, P, proof⟩ := h
  obtain ⟨simulator, ε, ⟨coins, run, few, efficient, same⟩, negligible, close⟩ := proof.exists_simulator
  have views : Recognized enc fun x => (V x).View := by
    have coins := proof.sizes.ptime.fst
    have question := proof.sizes.ptime.snd.snd.fst
    have answer := proof.sizes.ptime.snd.snd.snd
    ptime
  have := few.ptime
  refine ⟨⟨V, P, ⟨coins, few, run⟩, proof.sizes, proof.complete, proof.sound, ε, negligible,
    fun x mem => same x ▸ close x mem⟩, ?_⟩
  simp only [ProofSystem.boxes, List.forall_mem_cons]
  exact ⟨proof.ask.computes_boxOf instances views, proof.accepts.computes_boxOf instances views,
    efficient.computes_boxOf instances, nofun⟩

end OneWayActions.Oracle
