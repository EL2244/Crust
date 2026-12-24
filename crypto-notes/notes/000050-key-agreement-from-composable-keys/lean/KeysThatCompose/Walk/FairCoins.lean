import KeysThatCompose.Background.Protocols
import KeysThatCompose.Background.RandomCircuits
import KeysThatCompose.Walk.Realization

/-!
# No setup, and only fair coins

So far the parties share a public input and draw their secrets exactly. Now Bob draws the input and attaches it to his
messages, and Alice tosses fair coins in advance and turns them into her secret once she has seen it. The outcome
changes by at most `2 · 2⁻ⁿ`. So an outcome that is correct and secret gives key agreement.
-/

noncomputable section
namespace KeysThatCompose.Walk
open Complexity Cryptography Filter

section
variable {W V A B M Ω : Type}

/-- No circuit of size `S` that sees the public input and the transcript has advantage above `ε` against Bob's bit. -/
def KeepsSecret [Bits W] [Bits V] (μ : Law W) (run : W → Law (Outcome V)) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ E : W × V → F2, HasCirc E S → (μ.ex fun w => edge (run w) fun v => .pure (E (w, v))) ≤ ε

theorem KeepsSecret.mono [Bits W] [Bits V] {μ : Law W} {run : W → Law (Outcome V)} {S S' : ℕ} {ε ε' : ℝ}
    (h : KeepsSecret μ run S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : KeepsSecret μ run S' ε' :=
  fun E hE => (h E (hE.mono hS)).trans hε

/-! ## Sending the public input -/

section
variable [Finite Ω] [Nonempty Ω] (P : W → Protocol A B M F2) (R : ℕ) (bob : Law (W × A)) (alice : W → Ω → B) (w₀ : W)

/-- Bob draws the input together with his secret. Alice reads it from the first message, and so never needs the default
value `w₀`. -/
@[reducible] def sendingInput : Protocol (W × A) Ω (W × M) F2 :=
  let input (t : List (W × M)) : W := t.head?.elim w₀ (·.1)
  { secretA := bob
    secretB := unif Ω
    messages := R
    sayA a t := (a.1, (P a.1).sayA a.2 (t.map (·.2)))
    sayB ω t := (input t, (P (input t)).sayB (alice (input t) ω) (t.map (·.2)))
    keyA a t := (P a.1).keyA a.2 (t.map (·.2))
    keyB ω t := (P (input t)).keyB (alice (input t) ω) (t.map (·.2)) }

theorem next_sendingInput (a : W × A) (ω : Ω) (t : List M) :
    (sendingInput P R bob alice w₀).next a ω (t.map (a.1, ·)) = (a.1, (P a.1).next a.2 (alice a.1 ω) t) := by
  simp only [Protocol.next, List.length_map, List.map_map, Function.comp_def, List.map_id']
  rcases t with _ | ⟨first, t⟩
  · rfl
  · split_ifs <;> rfl

theorem history_sendingInput (a : W × A) (ω : Ω) (i : ℕ) :
    (sendingInput P R bob alice w₀).history a ω i = ((P a.1).history a.2 (alice a.1 ω) i).map (a.1, ·) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Protocol.history, ih, next_sendingInput, List.map_append, List.map_singleton]

theorem outcome_sendingInput (pos : 0 < R) (messages : ∀ w, (P w).messages = R) :
    (sendingInput P R bob alice w₀).outcome = bob.bind fun a => (law (alice a.1)).map fun b =>
      (fun i => (a.1, (P a.1).view a.2 b (i.cast (messages a.1).symm)),
        (P a.1).keyA a.2 ((P a.1).transcript a.2 b), (P a.1).keyB b ((P a.1).transcript a.2 b)) := by
  refine bob.bind_congr fun a => (unif Ω).map_congr fun ω => ?_
  obtain ⟨first, t, eq⟩ := List.exists_cons_of_length_pos (l := (P a.1).history a.2 (alice a.1 ω) R) (by simpa)
  refine Prod.ext (funext fun i => ?_) ?_
  · simp only [Protocol.view, history_sendingInput, next_sendingInput]
    rfl
  · simp [Protocol.transcript, history_sendingInput, messages, eq, Function.comp_def]

end

/-! ## A protocol that is close to the ideal one -/

section
variable [Bits W] [Bits V] [Bits M] {P : Protocol A B M F2} {μ : Law W} {run : W → Law (Outcome V)} {δ ε : ℝ} {S : ℕ}

/-- Up to the layout of the messages, the outcome of `P` is within `δ` of that of `run` on an input from `μ`. -/
def Approximates (P : Protocol A B M F2) (μ : Law W) (run : W → Law (Outcome V)) (δ : ℝ) : Prop :=
  ∃ layout : W × V → Fin P.messages → M, IsProj layout ∧
    Close δ P.outcome (μ.bind fun w => (run w).map fun r => (layout (w, r.1), r.2))

theorem Approximates.error_le (h : Approximates P μ run δ) : P.error ≤ (μ.ex fun w => disagreement (run w)) + δ :=
  let ⟨_, _, close⟩ := h
  close.pr_le fun r => r.2.1 ≠ r.2.2

theorem Approximates.unpredictable (h : Approximates P μ run δ) (secret : KeepsSecret μ run S ε) :
    Unpredictable P.session S (1 / 2 + (ε + δ)) := by
  obtain ⟨layout, wiring, close⟩ := h
  intro E hE
  have real : (P.session.pr fun p => E p.1 = p.2) ≤
      (μ.ex fun w => (run w).pr fun r => E (layout (w, r.1)) = r.2.1) + δ := close.pr_le fun r => E r.1 = r.2.1
  have ideal := secret _ (hE.comp_proj wiring)
  simp only [edge_pure, Law.ex_sub, Law.ex_const] at ideal
  linarith

end
end

theorem rounding_is_small {L : Level} [Robust L] : L fun n _ ε => (1 / 2 ^ n + 1 / 2 ^ n : ℝ) ≤ ε :=
  have once : L fun n _ ε => (1 / 2 ^ n : ℝ) ≤ ε := Robust.of_le_inv_two_pow (.of_forall fun _ => le_rfl)
  Robust.error_add once once

namespace Realization
variable {L : Level} [Robust L] {W V : ℕ → Type} [∀ n, Bits (W n)] [∀ n, Coded (W n)] [∀ n, Coded (Idx (W n))]
  [∀ n, Bits (V n)] {R : ℕ → ℕ} {run : ∀ n, W n → Law (Outcome (V n))} {μ : ∀ n, Law (W n)}

theorem exists_protocol (h : Realization R run) (pos : ∀ n, 0 < R n) (hμ : PApprox enc μ) (hW : PSpace enc W) :
    ∃ (r : ℕ → ℕ) (P : ∀ n, Protocol (W n × h.A n) (Str (r n)) (W n × h.M n) F2), Protocol.IsEfficient P ∧
      (∀ n, (P n).messages = R n) ∧ ∀ n, Approximates (P n) (μ n) (run n) (1 / 2 ^ n + 1 / 2 ^ n) := by
  obtain ⟨secretA, secretB, sayA, sayB, keyA, keyB⟩ := h.efficient
  -- Samplers that use fair coins.
  obtain ⟨bob, drawBob, closeBob⟩ := PApprox.exists_sample (e := enc) (k := fun n => n)
    (ν := fun n => (μ n).bind fun w => (h.protocol n w).secretA.map fun a => (w, a)) (by ptime) .self
  obtain ⟨ρ, sample, closeAlice⟩ := secretB.exists_sample (k := fun p => p.1) (by ptime)
  obtain ⟨r, alice, hr, drawAlice, eq⟩ := PSample.common (Z := fun n _ => h.B n) (f := fun n w => ρ ⟨n, w⟩) sample
    (bounded_of_pspace hW)
  obtain ⟨default, hdefault, -⟩ := drawBob.exists_ptime
  refine ⟨r, fun n => sendingInput (h.protocol n) (R n) (bob n) (alice n) (default n).1, ?_, fun _ => rfl, fun n => ?_⟩
  · have short := Protocol.short_iff_bounded.2 (bounded_of_pspace (hW.prod h.space))
    refine ⟨samplable_iff.2 drawBob, ?_, h.count.polyTime, short, ?_, ?_, ?_, ?_⟩ <;> efficient
  · refine ⟨fun p i => (p.1, h.layout n p.2 i),
      .pi fun i => IsProj.id.fst.prodMk ((h.wiring n i).comp IsProj.id.snd), ?_⟩
    have ideal (w : W n) : ((run n w).map fun r => (fun i : Fin (R n) => (w, h.layout n r.1 i), r.2)) =
        (h.protocol n w).outcome.map fun r => (fun i => (w, r.1 (i.cast (h.messages n w).symm)), r.2) := by
      rw [h.outcome]
      rfl
    rw [outcome_sendingInput _ _ _ _ _ (pos n) (h.messages n), (μ n).bind_congr ideal]
    have close (w : W n) : Close (1 / 2 ^ n) (law (alice n w)) (h.protocol n w).secretB := eq n w ▸ closeAlice ⟨n, w⟩
    exact (closeBob n).bind_bind fun a => (close a.1).map _

/-- **An outcome that is correct and secret gives key agreement.** -/
theorem keyAgreement (h : Realization R run) (pos : ∀ n, 0 < R n) (hμ : PApprox enc μ) (hW : PSpace enc W)
    (correct : L fun n _ ε => ((μ n).ex fun w => disagreement (run n w)) ≤ ε)
    (secret : L fun n => KeepsSecret (μ n) (run n)) : KeyAgreementIn R L := by
  obtain ⟨r, P, efficient, messages, near⟩ := h.exists_protocol pos hμ hW
  refine keyAgreementIn_of_protocol efficient (hW.prod h.space) (fun n => (messages n).le)
    (Robust.error_le (Robust.error_add correct rounding_is_small) (.of_forall fun n => (near n).error_le)) ?_
  refine reduce_with_loss secret (by monotonic) (by monotonic) (.const 1) (fun _ => 3) (.const 3)
    (.of_forall fun n S ε tiny _ secret => ?_)
  exact ((near n).unpredictable secret).looks_uniform.mono le_rfl (by push_cast; linarith)

/-- It is enough that Eve is wrong one time in `q n`. -/
theorem keyAgreement_of_weak {q : ℕ → ℕ} (h : Realization R run) (pos : ∀ n, 0 < R n) (hμ : PApprox enc μ)
    (hW : PSpace enc W) (hq : PTime enc q) (large : ∀ᶠ n in atTop, 0 < q n)
    (correct : L fun n _ ε => ((μ n).ex fun w => disagreement (run n w)) ≤ ε)
    (secret : L fun n S _ => KeepsSecret (μ n) (run n) S (1 / 2 - 1 / q n)) : KeyAgreementIn R L := by
  obtain ⟨r, P, efficient, messages, near⟩ := h.exists_protocol pos hμ hW
  refine keyAgreementIn_of_weak (q := fun n => q n * 2) efficient (hW.prod h.space) (fun n => (messages n).le)
    (by ptime) (large.mono fun _ _ => by omega)
    (Robust.error_le (Robust.error_add correct rounding_is_small) (.of_forall fun n => (near n).error_le)) ?_
  refine reduce_with_loss secret (fun _ _ _ _ _ h hS _ => h.mono hS le_rfl) (fun _ _ _ _ _ h hS _ => h.mono hS le_rfl)
    (.const 0) (fun n => 4 * q n) (by ptime) (large.mono fun n large S ε tiny small secret => ?_)
  have bound : 4 * ε ≤ 1 / q n := (le_div_iff₀ (Nat.cast_pos.2 large)).2 (by push_cast at small; linarith)
  refine ((near n).unpredictable secret).mono le_rfl ?_
  rw [Nat.cast_mul, Nat.cast_ofNat, ← div_div]
  linarith

end Realization
end KeysThatCompose.Walk
