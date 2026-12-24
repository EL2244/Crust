import Shared.Cryptography.OneWay.Transcripts
import WhiteBox.Sanity.StrongOracles

/-!
# Key agreement, oblivious transfer and encryption cannot be had for free

This tests the conclusions of the main theorem: against adversaries with a strong enough oracle, none of the three exists.
The reason is the textbook one. In unlimited time an eavesdropper can draw coins that fit the transcript, and take the place
of the party who is to learn the bit.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Filter

variable {O : Oracle} {a b m : ℕ → ℕ}

theorem not_negligible_of_half_le {ε : ℕ → ℝ} (large : ∀ t, 1 / 2 ≤ ε t) : ¬Negligible ε := fun h =>
  one_half_pos.not_ge (ge_of_tendsto' (h 0) (by simpa using large))

/-- Whoever draws `y` afresh, given `X y`, does as well as the holder of `y`. -/
theorem ex_resampled {Y V : Type} (ρ : Law Y) (X : Y → V) (φ : V → Y → ℝ) :
    (ρ.ex fun y => φ (X y) y) = ρ.ex fun y => (ρ.cond (X · = X y)).ex (φ (X y)) := (ρ.ex_ex_cond X φ).symm

/-! ## Key agreement -/

theorem keyAgreement_can_be_broken (P : ∀ t, Protocol (Str (a t)) (Str (b t)) (Str (m t)) F2) :
    ¬∃ᶠ B in strongOracles, IsKeyAgreement (.oracles O B) P := fun resists => by
  obtain ⟨_, h⟩ := resists.exists
  have hm : PTime enc m := h.efficient.sizes.ptime.snd.snd.fst
  have count : PTime enc fun t => (P t).messages := h.efficient.sizes.ptime.snd.snd.snd
  exact not_negligible_of_half_le (fun t => sub_le_iff_le_add.1 (P t).half_sub_error_le_statDist)
    ((negligible_statDist_of_strongOracles (resists.mono fun _ h => Setting.Indistinguishable.looksLike h.secure)).add
      h.correct)

/-! ## Encryption -/

theorem encryption_can_be_broken (E : ∀ t, Encryption (Str (a t)) (Str (b t)) F2 (Str (m t))) :
    ¬∃ᶠ B in strongOracles, IsEncryption (.oracles O B) E := fun resists => by
  obtain ⟨_, h⟩ := resists.exists
  have ha : PTime enc a := h.sizes.ptime.fst
  have hm : PTime enc m := h.sizes.ptime.snd.snd
  obtain ⟨ε, small, correct⟩ := h.correct
  refine not_negligible_of_half_le (fun t => ?_)
    ((negligible_statDist_of_strongOracles (resists.mono fun _ h => Setting.Indistinguishable.looksLike h.secure)).add
      (small.add small))
  -- Decrypt with a random secret key that fits the public key.
  let misreads (μ : F2) (z : Str (a t) × Str (m t)) : ℝ :=
    ((E t).gen.cond (·.1 = z.1)).pr fun k => (E t).dec k.2 z.2 ≠ some μ
  have errs (μ : F2) : ((E t).view fun _ => μ).ex (misreads μ) ≤ ε t :=
    ((ex_resampled (E t).gen (·.1) fun pk k => ((E t).enc pk μ).pr ((E t).dec k.2 · ≠ some μ)).trans
      ((E t).gen.ex_congr fun k => Law.ex_comm _ ((E t).enc k.1 μ) _)).ge.trans (correct t μ)
  have both : 1 ≤ ((E t).view fun _ => 0).ex fun z => misreads 0 z + misreads 1 z := Law.const_le_ex _ fun z =>
    (Law.pr_true _).ge.trans (Law.pr_le_add _ fun k _ => not_and_or.1 fun ⟨zero, one⟩ => by simp [zero] at one)
  have near := (close_statDist ((E t).view fun _ => 0) ((E t).view fun _ => 1)).abs_ex_sub_le (φ := misreads 1)
    (fun _ => Law.pr_nonneg ..) fun _ => Law.pr_le_one ..
  rw [Law.ex_add] at both
  linarith [errs 0, errs 1, (abs_le.1 near).2]

/-! ## Oblivious transfer -/

namespace Transfer
variable {a b m : ℕ} (T : Transfer a b m) (μ : F2 → F2) (σ : F2)

/-- All the messages, without the coins of either party. -/
def overheard : Law (Fin T.messages → Str m) := law fun z : Str a × Str b => (T.run μ σ).view z.1 z.2

theorem overheard_eq_sender : T.overheard μ σ = (T.senderView μ σ).map (·.2) := rfl

theorem overheard_eq_receiver : T.overheard μ σ = (T.receiverView μ σ).map (·.2) := rfl

/-- The chance that the receiver outputs a given bit can be read off the messages, whatever the sender's input. -/
theorem exists_reader : ∃ reader : (Fin T.messages → Str m) → Law F2,
    ∀ μ, (T.run μ σ).error = ((T.overheard μ σ).bind reader).pr (μ σ ≠ ·) := by
  let P : Protocol ((F2 → F2) × Str a) (Str b) (Str m) F2 :=
    { T.run 0 σ with secretA := unif _, sayA := fun x => T.sender x.1 x.2, keyA := 0 }
  have history (μ x y i) : (T.run μ σ).history x y i = P.history (μ, x) y i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Protocol.history, ih]; rfl
  have view (μ x y) : (T.run μ σ).view x y = P.view (μ, x) y := funext fun i => congrArg (P.next (μ, x) y) (history ..)
  choose fitsA fitsB rectangle using P.exists_view_rectangle
  refine ⟨fun v => ((unif (Str b)).cond (fitsB v)).map (T.output σ · (List.ofFn v)), fun μ => ?_⟩
  refine Eq.trans ((unif (Str a)).ex_congr fun x => ?_) (ex_unif_pair _).symm
  simp only [Protocol.transcript_eq_ofFn_view, view]
  refine (ex_resampled (unif (Str b)) (P.view (μ, x)) fun v y => (Law.pure y).pr (μ σ ≠ T.output σ · (List.ofFn v))).trans
    (Law.ex_congr _ fun y => ?_)
  simp only [rectangle, ((rectangle _ (μ, x) y).1 rfl).1, true_and]
  rfl

end Transfer

/-- The messages hide the bit that is transferred. To see this, change the receiver's choice, then the bit that she no longer
learns, and then her choice again. -/
theorem IsTransfer.overheard_looksLike {s : Setting} {T : ∀ t, Transfer (a t) (b t) (m t)} (h : IsTransfer s T)
    {μ μ' : F2 → F2} (same : μ 1 = μ' 1) :
    LooksLike s.hostile (fun t => (T t).overheard μ 0) fun t => (T t).overheard μ' 0 := by
  have sizes := (h.efficient 0 0).sizes.ptime
  have ha : PTime enc a := sizes.fst
  have hb : PTime enc b := sizes.snd.fst
  have hm : PTime enc m := sizes.snd.snd.fst
  have count : PTime enc fun t => (T t).messages := sizes.snd.snd.snd
  obtain ⟨_, -, sender⟩ := h.sender
  obtain ⟨_, -, receiver⟩ := h.receiver
  replace sender (μ σ) := (sender μ σ).looksLike
  replace receiver (μ σ) := (receiver μ σ).looksLike
  have choice (μ : F2 → F2) : LooksLike s.hostile (fun t => (T t).overheard μ 0) fun t => (T t).overheard μ 1 := by
    simpa only [Transfer.overheard_eq_sender] using ((sender μ 0).trans (sender μ 1).symm).map fun _ z => z.2
  have unlearned : LooksLike s.hostile (fun t => (T t).overheard μ 1) fun t => (T t).overheard μ' 1 := by
    have simulated := receiver μ 1
    rw [same] at simulated
    simpa only [Transfer.overheard_eq_receiver] using (simulated.trans (receiver μ' 1).symm).map fun _ z => z.2
  exact (choice μ).trans (unlearned.trans (choice μ').symm)

theorem transfer_can_be_broken (T : ∀ t, Transfer (a t) (b t) (m t)) :
    ¬∃ᶠ B in strongOracles, IsTransfer (.oracles O B) T := fun resists => by
  obtain ⟨_, h⟩ := resists.exists
  obtain ⟨μ, μ', differ, same⟩ : ∃ μ μ' : F2 → F2, μ 0 ≠ μ' 0 ∧ μ 1 = μ' 1 := ⟨id, 1, zero_ne_one, rfl⟩
  have hidden : Negligible fun t => statDist ((T t).overheard μ 0) ((T t).overheard μ' 0) :=
    negligible_statDist_of_strongOracles (O := O) (resists.mono fun _ h => h.overheard_looksLike same)
  refine not_negligible_of_half_le (fun t => ?_) (hidden.add ((h.correct μ 0).add (h.correct μ' 0)))
  obtain ⟨reader, errs⟩ := (T t).exists_reader 0
  have near := ((close_statDist ((T t).overheard μ 0) ((T t).overheard μ' 0)).bind_left reader).pr_le (μ' 0 ≠ ·)
  have both := (((T t).overheard μ 0).bind reader).pr_le_add (E := fun _ => True) (F := (μ 0 ≠ ·)) (G := (μ' 0 ≠ ·))
    fun bit _ => differ.ne_or_ne bit
  rw [Law.pr_true] at both
  linarith [errs μ, errs μ']

/-! ## One oracle for all schemes -/

/-- **Whatever oracle the parties have, there is a setting in which all three conclusions of Theorem 5.1 fail.** -/
theorem public_keys_need_hardness (O : Oracle) : ∃ B : Oracle,
    ¬(Setting.oracles O B).HasKeyAgreement ∧ ¬(Setting.oracles O B).HasTransfer ∧ ¬(Setting.oracles O B).HasEncryption := by
  have lengths {a b m : ℕ → ℕ} {P : ∀ t, Protocol (Str (a t)) (Str (b t)) (Str (m t)) F2} {s : Setting}
      (h : IsEfficientProtocol s P) : PolyTime a ∧ PolyTime b ∧ PolyTime m :=
    ⟨h.sizes.ptime.fst.polyTime, h.sizes.ptime.snd.fst.polyTime, h.sizes.ptime.snd.snd.fst.polyTime⟩
  refine Eventually.exists (f := strongOracles) (.and ?_ (.and ?_ ?_))
  · exact eventually_no_scheme (fun _ _ _ _ _ h => lengths h.efficient)
      (fun _ _ _ => (countable_protocols O).mono fun _ => Exists.imp fun _ => IsKeyAgreement.efficient)
      fun _ _ _ => keyAgreement_can_be_broken
  · exact eventually_no_scheme (fun _ _ _ _ _ h => lengths (h.efficient 0 0)) (fun _ _ _ => countable_transfers O)
      fun _ _ _ => transfer_can_be_broken
  · exact eventually_no_scheme
      (fun _ _ _ _ _ h => ⟨h.sizes.ptime.fst.polyTime, h.sizes.ptime.snd.fst.polyTime, h.sizes.ptime.snd.snd.polyTime⟩)
      (fun _ _ _ => countable_encryptions O) fun _ _ _ => encryption_can_be_broken

end WhiteBox
