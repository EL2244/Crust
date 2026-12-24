import EvaluationWithoutOT.Dealer.Hints
import EvaluationWithoutOT.Learner.Learning

/-!
# Sampling the record of a dialogue afterwards

Suppose that the real record, which nobody can compute, *follows* a dialogue. The parties read no hidden cell, so these
cells may be drawn after the execution. It is therefore enough for an attacker to sample the record nearly correctly for
each fixed execution, and she does so if her hint contains the words that both parties have presented.
-/

noncomputable section
namespace EvaluationWithoutOT.Dealer

variable {Δ : ℕ → Dealer} {μ : Law (Tables Addr)} {Msg V : Type} {N g e i n T : ℕ} (X : Setting Δ μ Msg N g)
  (D : Dialogue (Query Request) (Answer (Option Reply)) V Msg) {O O' : Tables Addr} {hint : Hint}

/-! ## Executions -/

variable (Δ) in
/-- The execution, as a function of the tables and the initial memories. -/
abbrev execution (ω : World Addr V) := D.run (oracle (services Δ) ω.1) ω.2

theorem execution_asked (ω : World Addr V) (i : ℕ) (p : Party) : ((execution Δ D ω i).asked p).length ≤ i := by
  induction i generalizing p with
  | zero => exact le_rfl
  | succ i ih =>
    simp only [Dialogue.run, Dialogue.move, Function.update_apply]
    split_ifs
    exacts [Nat.succ_le_succ (ih _), Nat.le_succ_of_le (ih p)]

theorem take_messages (ω : World Addr V) (h : i ≤ n) :
    (execution Δ D ω n).messages.take i = (execution Δ D ω i).messages := by
  induction h with
  | refl => exact List.take_of_length_le (D.length_messages _ ω.2 i).le
  | step h ih => exact (List.take_append_of_le_length (Nat.le_trans h (D.length_messages _ ω.2 _).ge)).trans ih

namespace Setting

/-! ## Following a dialogue -/

/-- The record `σ` is not ahead of the first `i` moves, and its opened words are a hint for one move more. -/
structure Tracks (O : Tables Addr) (run : ℕ → Dialogue.State (Query Request) V Msg) (i : ℕ)
    (σ : Record Msg Observation) : Prop where
  adequate : X.Adequate O (X.common (run i).asked) σ
  guides : ∀ H, X.common (run (i + 1)).asked H ⊆ openedWords σ.marks H
  few : X.FewWords (openedWords σ.marks)

/-- The joint law of the real record and the two memories after `i` moves. -/
def joint (i : ℕ) : Law (Record Msg Observation × V × V) :=
  (μ.prod D.starts).map fun ω =>
    (X.realRecord ω.1 (execution Δ D ω i).messages, (execution Δ D ω i).memory alice, (execution Δ D ω i).memory bob)

/-- For the first `T` moves the real record makes the memories independent and keeps track, up to the error `δ`. -/
structure Follows (T : ℕ) (δ : ℝ) : Prop where
  short : T ≤ N
  asks : D.AsksOnly (analyzed X.analyses X.s)
  indep : ∀ i ≤ T, NearlyIndepGiven δ (X.joint D i)
  tracks : ∀ i ≤ T, ((μ.prod D.starts).pr fun ω =>
    ¬X.Tracks ω.1 (execution Δ D ω) i (X.realRecord ω.1 (execution Δ D ω i).messages)) ≤ δ

/-- The probability that the record loses track, given the execution. -/
def miss (i : ℕ) (ω : World Addr V) : ℝ :=
  (X.target ω.1 (execution Δ D ω i).messages).pr (¬X.Tracks ω.1 (execution Δ D ω) i ·)

variable {X D} {δ : ℝ} {ω : World Addr V}

/-- This is what the general eavesdropper achieves, by Lemma 9.5(c). -/
theorem Follows.of_learns {δ' : ℝ} (short : T ≤ N) (asks : D.AsksOnly (analyzed X.analyses X.s))
    (learns : ∀ i ≤ T, Learns (services Δ) X.analyses μ X.known X.s D X.plan i δ') (le : δ' ≤ δ) : X.Follows D T δ where
  short := short
  asks := asks
  indep i hi := (learns i hi).indep.imp fun _ h => ⟨h.1, h.2.mono le⟩
  tracks i hi := by
    refine le_trans (Law.pr_mono _ fun ω => mt fun keepsUp => ?_) ((learns i hi).keepsUp.trans le)
    exact ⟨X.adequate_of_notAhead keepsUp.free keepsUp.notAhead, keepsUp.notBehind,
      X.fewWords_opened _ ((D.length_messages _ ω.2 i).trans_le (hi.trans short))⟩

/-! ## Sampling the record for a fixed execution -/

/-- The parties read no hidden cell. -/
theorem Follows.execution_eq (h : X.Follows D T δ) (alike : X.Alike O O') (v : V × V) :
    execution Δ D (O, v) = execution Δ D (O', v) := by
  have same (l m) : oracle (services Δ) O (D.ask l m) = oracle (services Δ) O' (D.ask l m) := by
    obtain ⟨allowed, small⟩ := h.asks l m
    generalize D.ask l m = q at allowed small
    cases q with
    | gen k => exact congrArg Answer.number (alike.gen_eq k)
    | test p => exact congrArg Answer.bit (by rw [alike.isKeyFor])
    | ask H shown r =>
      simp only [oracle, alike.resolve_eq]
      exact congrArg Answer.reply (Option.map_congr fun sk _ => serve_of_visible
        (fun _ ha => alike.session_eq _ sk (not_hidden ha)) _ (X.level_le _ small) (allowed H shown r rfl))
  funext i
  induction i with
  | zero => rfl
  | succ i ih => exact (congrArg (D.move _) ih).trans (by simp only [execution, Dialogue.run, Dialogue.move, same])

/-- So the hidden cells may be drawn after the execution. -/
theorem Follows.ex_redraw (h : X.Follows D T δ) (φ : (ℕ → Dialogue.State (Query Request) V Msg) → Tables Addr → ℝ) :
    ((μ.prod D.starts).ex fun ω => (X.redraw ω.1).ex (φ (execution Δ D ω))) =
      (μ.prod D.starts).ex fun ω => φ (execution Δ D ω) ω.1 := by
  classical
  rw [Law.ex_prod', Law.ex_prod']
  refine Law.ex_congr _ fun v => Eq.trans (Law.ex_congr _ fun O₀ => ?_) (X.source.indep X.hidden _)
  exact (X.redraw O₀).ex_congr_support (ψ := fun O => φ (execution Δ D (O, v)) O) fun O hO => by
    rw [h.execution_eq (alike_of_mem hO)]

theorem Follows.ex_miss_le (h : X.Follows D T δ) (hi : i ≤ T) : (μ.prod D.starts).ex (X.miss D i) ≤ δ := by
  classical
  refine le_trans ?_ (h.tracks i hi)
  rw [Law.pr_eq, ← h.ex_redraw fun run O => if ¬X.Tracks O run i (X.realRecord O (run i).messages) then 1 else 0]
  refine Law.ex_mono _ fun ω => ?_
  rw [← Law.pr_eq, miss, target, Law.pr_map]
  exact Law.pr_mono_support _ fun O hO => mt fun t =>
    ⟨t.adequate.mono (alike_of_mem hO).symm fun _ _ => id, t.guides, t.few⟩

/-- An attacker who nearly samples the record given the execution nearly samples it jointly with the memories. -/
theorem Follows.close_joint {α : Type} (h : X.Follows D T δ) (A : Law α)
    (f : α → Dialogue.State (Query Request) V Msg → (Query Request → Answer (Option Reply)) → Record Msg Observation)
    {ε : World Addr V → ℝ}
    (close : ∀ ω : World Addr V, ω.1 ∈ μ.support → Close (ε ω)
      ((X.redraw ω.1).bind fun O => A.map fun a => f a (execution Δ D ω i) (oracle (services Δ) O))
      (X.target ω.1 (execution Δ D ω i).messages)) :
    Close ((μ.prod D.starts).ex ε) (A.bind fun a => D.outcome (μ.map (oracle (services Δ))) i (f a))
      (X.joint D i) := by
  convert close_bind_on_support (μ.prod D.starts) fun ω hω => (close ω (Law.mem_support_prod.1 hω).1).map
    (·, (execution Δ D ω i).memory alice, (execution Δ D ω i).memory bob) using 1 <;> refine Law.ext' fun φ => ?_
  · refine Eq.trans ?_ (h.ex_redraw fun run O => A.ex fun a =>
      φ (f a (run i) (oracle (services Δ) O), (run i).memory alice, (run i).memory bob)).symm
    rw [Law.ex_comm]
    rfl
  · exact (h.ex_redraw fun run O => φ (X.realRecord O (run i).messages, (run i).memory alice, (run i).memory bob)).symm

/-- With a hint that contains the common words, the attacker computes the imitated record unless it loses track. -/
theorem close_replay (h₀ : ω.1 ∈ μ.support) (alike : X.Alike ω.1 O) (hi : i ≤ N) (he : e < g) (few : X.FewWords hint)
    (sub : ∀ H, X.common (execution Δ D ω i).asked H ⊆ hint H) :
    Close ((X.coins.map fun c => X.imitatedRecord c hint e O (execution Δ D ω i).messages).pr
        (¬X.Tracks ω.1 (execution Δ D ω) i ·))
      (X.coins.map fun c => (X.replay c hint e (execution Δ D ω i).messages).run (oracle (services Δ) O))
      (X.coins.map fun c => X.imitatedRecord c hint e O (execution Δ D ω i).messages) := by
  rw [Law.pr_map]
  exact (close_map_map _ _ _).mono <| Law.pr_mono _ fun c => mt fun t =>
    (X.exists_replay ..).choose_spec.2 _ h₀ O alike ((D.length_messages _ ω.2 i).trans_le hi) few he
      (t.adequate.mono alike sub)

end Setting

variable (Δ μ) in
/-- Every dialogue with queries from `ok` is followed for `T` moves, with the error `δ`, by a plan of size `N` that has
`g` leaks to spare. -/
def Followable (ok : Set (Query Request)) (T N g : ℕ) (δ : ℝ) : Prop :=
  ∀ (V Msg : Type) (D : Dialogue (Query Request) (Answer (Option Reply)) V Msg), D.AsksOnly ok →
    ∃ X : Setting Δ μ Msg N g, X.Follows D T δ

end EvaluationWithoutOT.Dealer
