import OneWayHelp.Machines.Injective
import OneWayHelp.Machines.Reduces
import OneWayHelp.Main
import Shared.Cryptography.Levels

/-!
# Tests of the definitions

The positive and the negative theorems already test each other, since they are about the same kinds of reduction. Here
we check that ordinary security means negligible success, that the range of agreement probabilities has the expected
members, that an oracle shows the whole of its object, that the helper's challenger needs no rewinding, that a primitive
reduces to itself, and that each of the three notions of security can hold and can fail. We also check that being an
implementation, being falsifiable and being useless can each hold and fail.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography Filter

/-- Ordinary security asks for a negligible success probability. (`Negligible` is Mathlib's `SuperpolynomialDecay`.) -/
theorem not_violated_iff_negligible {success : ℕ → ℝ} (nonneg : ∀ n, 0 ≤ success n) :
    (∀ d, ¬Security.ordinary.Violated success d) ↔ Negligible success := by
  simp only [Security.Violated, not_frequently, not_le, negligible_def, abs_of_nonneg (nonneg _)]
  refine ⟨fun h d => (h d).mono fun _ => le_of_lt, fun h d => ?_⟩
  filter_upwards [h (d + 1), eventually_gt_atTop 1] with n small large
  exact small.trans_lt (one_div_pow_lt_one_div_pow_of_lt (Nat.one_lt_cast.2 large) d.lt_succ_self)

/-- A constant agreement probability is in the range. -/
theorem agreementInRange_const {c : ℝ} (pos : 0 < c) (le : c ≤ 999 / 1000) : AgreementInRange fun _ => c where
  noticeable := ⟨1, by
    simpa only [pow_one] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const pos⟩
  imperfect ℓ := by linarith [one_div_pow_le_one_div_pow_of_le (one_le_two (α := ℝ)) (Nat.le_add_left 10 ℓ)]

/-- So is the upper end of the paper's range. -/
theorem agreementInRange_overwhelming : AgreementInRange fun ℓ => 1 - 1 / 2 ^ ℓ where
  noticeable := ⟨1, (eventually_ge_atTop 2).mono fun ℓ large => by
    have h₁ : 1 / (ℓ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast large)
    have h₂ : 1 / (2 : ℝ) ^ ℓ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (le_self_pow₀ one_le_two (by omega))
    rw [pow_one]
    linarith⟩
  imperfect _ := sub_le_sub_left (one_div_pow_le_one_div_pow_of_le one_le_two (Nat.le_add_right ..)) 1

/-- No part of an implementation or an adversary is left out of its oracle, where it could escape the time bound. -/
theorem ask_determines (ε : ℕ → ℝ) (s : Security) : ∀ P ∈ [OWF s, KA ε s, helper],
    Function.Injective (ask (Ω := P.Candidate)) ∧ ∀ n, Function.Injective (ask (Ω := P.Adversary n)) := by
  refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩⟩
  · exact ⟨ask_injective_family fun _ => ask_injective_function, fun _ => ask_injective_function⟩
  · exact ⟨ask_injective_family fun _ => ask_injective_exchange, fun _ => ask_injective_eavesdropper⟩
  · exact ⟨ask_injective_family fun _ => ask_injective_helper, fun _ => ask_injective_attack⟩

/-- The challenger's two messages in the helper's game. Its coins are the two secret keys. -/
structure ChallengerMoves (κ : Param) where
  first : KeyA κ × KeyB κ → Session κ × Reply κ
  second : (KeyA κ × KeyB κ) × Table κ → Index κ → Option (Block κ)

instance {κ : Param} : Oracle (ChallengerMoves κ) := ⟨fun G => Sum.map G.first G.second⟩

set_option synthInstance.maxSize 1024 in
/-- The challenger of `Helper.wins` computes each message in polynomial time from its coins and from what it has heard,
without querying the adversary. So it is an interactive machine, as Definition 7.5 requires. -/
theorem challenger_is_interactive : BlackBox fun (Z : ∀ κ, Helper κ) κ =>
    ChallengerMoves.mk (fun k => (Z κ).challenge k.1 k.2) fun (k, guess) => (Z κ).opened k.1 k.2 guess := by
  have moves {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {κ : α → Param} {Z : ∀ a, Helper (κ a)}
      (hκ : PTime e κ) (hZ : Offers e Z O) : Offers e
        (fun a => ChallengerMoves.mk (fun k => (Z a).challenge k.1 k.2) fun q => (Z a).opened q.1.1 q.1.2 q.2) O :=
    oTime_sumMap (fun a (k : KeyA (κ a) × KeyB (κ a)) => (Z a).challenge k.1 k.2)
      (fun a (q : (KeyA (κ a) × KeyB (κ a)) × Table (κ a)) => (Z a).opened q.1.1 q.1.2 q.2)
      (by oracletime) (by oracletime)
  have : PTime (enc : Param → Tree) fun κ => κ.val := PTree.self
  exact shortAnswers_helper.blackBox
    ⟨⟨.ceil 0, Sum.inl 0⟩, recognized_param,
      (by ptime : Recognized enc fun κ => Session κ × Reply κ ⊕ (Index κ → Option (Block κ)))⟩
    (moves (κ := Prod.snd) PTree.self ((shortAnswers_helper.offers _ Prod.fst).apply (i := Prod.snd) PTree.self))

/-- The reductions that Theorem 5.1(b) rules out do not fail for a formal reason: one-way functions can be the target of
such a reduction, and the helper can be its source. -/
theorem reductions_to_themselves :
    (∀ s, ParameterAwareFullyBlackBox (OWF s) (OWF s)) ∧ ParameterAwareFullyBlackBox helper helper := by
  have forward {ι : Type} [Coded ι] {Θ : ι → Type} [∀ i, Oracle (Θ i)] (short : ShortAnswers (∀ i, Θ i) fun r => r)
      (presentable : Presentable Θ) : BlackBox fun x : ∀ i, Θ i => x :=
    short.blackBox presentable ((short.offers _ Prod.fst).apply (i := Prod.snd) PTree.self)
  have itself (P : Primitive) (efficient : BlackBox fun x : P.Candidate => x)
      (short : ShortAnswers P.Candidate fun r => r) (presentable : Presentable P.Adversary)
      (short' : ShortAnswers (∀ n, P.Adversary n) fun r => r) : ParameterAwareFullyBlackBox P P :=
    have same : Reduces P P (fun x => x) .univ := fun _ _ _ _ _ _ _ A _ hA => ⟨A, hA, fun _ d _ _ h => ⟨d, h⟩⟩
    let ⟨S, hS, works⟩ := same.exists_machine short presentable short' (fun A => A) (fun _ _ => rfl) fun _ _ _ h => h
    ⟨fun x => x, ⟨efficient, fun _ h => h⟩, fun d => ⟨S, hS, works d trivial⟩⟩
  exact ⟨fun s => itself (OWF s) (forward shortAnswers_functions presentable_functions) shortAnswers_functions
      presentable_functions shortAnswers_functions,
    itself helper (forward shortAnswers_helper presentable_helpers) shortAnswers_helper presentable_attacks
      shortAnswers_attacks⟩

/-- The helper can be insecure: in the efficient implementation, Bob's reply is his secret key. (It can also be secure,
and the other two primitives insecure, by `SeparatingOracle`.) -/
theorem helper_can_be_insecure : ∃ Z, helper.Implements Z ∧ ¬helper.SecureRelativeTo Z Z := by
  have hκ : PTime (fun p : (∀ κ, Helper κ) × ℕ => enc p.2) fun p => (Param.ceil p.2).val :=
    ptime_ceil (n := Prod.snd) PTree.self
  have efficient : BlackBoxPPT fun (_ : ∀ κ, Helper κ) (n : ℕ) =>
      Law.pure (Attack.mk (κ := .ceil n) (fun _ _ => none) fun view => view.1.2) :=
    shortAnswers_helper.blackBoxPPT presentable_attacks
      (.pure (.attack (PTime.oTime (by ptime)) (PTime.oTime (by ptime))))
  refine ⟨Insecure.implementation, fun κ => ⟨_, Insecure.hasTables κ⟩, fun secure =>
    secure _ efficient 0 (Eventually.of_forall fun n => ?_).frequently⟩
  rw [pow_zero, div_one]
  exact (Law.pr_eq_one (unif (KeyA (.ceil n) × KeyB (.ceil n))) fun k => (rfl : k.2 = k.2)).ge

/-- Key agreement can be secure: our protocol is, relative to the oracle of `BothCanBeSecure`. -/
theorem keyAgreement_can_be_secure {ε : ℕ → ℝ} (range : AgreementInRange ε) :
    ∃ (x : ((OWF .ordinary).joint helper).Candidate) (C : _ → ℕ → Exchange),
      BlackBox C ∧ (KA ε .ordinary).Implements (C x) ∧ (KA ε .ordinary).SecureRelativeTo x (C x) := by
  obtain ⟨x, valid, secure⟩ := bothCanBeSecure
  obtain ⟨C, -, h⟩ := togetherTheyGiveKeyAgreement
  obtain ⟨⟨efficient, implements⟩, -, preserves⟩ := h ε .ordinary range
  exact ⟨x, C, efficient, implements x valid, preserves x valid secure⟩

/-- A helper whose Alice never recovers Bob's key is not an implementation. -/
theorem not_hasTables_of_silent (κ : Param) (Z : Helper κ) (θ : Session κ → Table κ) :
    ¬{ Z with dec := fun _ => none }.HasTables θ := fun h => by
  have wrong := (Law.pr_eq_one (unif (KeyA κ × KeyB κ)) fun k => (nofun : none ≠ some k.2)).ge.trans h.correct
  have large : 1 < (2 : ℝ) ^ (κ.val / 2) := one_lt_pow₀ one_lt_two (by have := κ.large; omega)
  exact ((div_lt_one (by positivity)).2 large).not_ge wrong

/-- One-way functions are falsifiable. -/
theorem oneWay_falsifiable : (OWF .ordinary).Falsifiable := by
  have short := shortAnswers_functions.prod_id shortAnswers_functions
  have both := short.offers (fun p : _ × ℕ => enc p.2) Prod.fst
  have hn : PTime (fun p : ((∀ ℓ, Str ℓ → Str ℓ) × ∀ ℓ, Str ℓ → Str ℓ) × ℕ => enc p.2) fun p => p.2 := PTree.self
  have verdict {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {ℓ : α → ℕ}
      {f g : ∀ a, Str (ℓ a) → Str (ℓ a)} (hℓ : PTime e ℓ) (hf : Offers e f O) (hg : Offers e g O) :
      OPPT e (fun a => law fun v => decide (f a (g a (f a v)) = f a v)) O := by
    replace hf := offers_function.1 hf
    replace hg := offers_function.1 hg
    oracletime
  refine ⟨fun f n A => law fun v : Str n => decide (f n (A (f n v)) = f n v),
    short.blackBoxPPT (Θ := fun _ : ℕ => Bool) ⟨⟨0, true⟩, .nat, .bool⟩
      (((verdict hn (both.fst.apply hn) (both.snd.apply hn)).offersRandom (Ω := fun _ => Bool) (fun _ b => b)
        PTime.var.weaken.oTime).congr fun _ => rfl),
    fun f A d => ?_⟩
  simp only [Law.pr_bind, pr_law, decide_eq_true_eq]
  rfl

/-- Infinitely-often one-way functions are not: no challenger sees that an adversary succeeds at all large lengths. -/
theorem not_falsifiable_infinitelyOften : ¬(OWF .infinitelyOften).Falsifiable := by
  rintro ⟨challenger, -, h⟩
  let sometimes (p : ℕ → Prop) [DecidablePred p] (n : ℕ) : Law (Str n → Str n) := .pure (if p n then id else fun _ => 0)
  have always := (h (fun _ => id) (fun _ => .pure id) 0).1 (Eventually.of_forall fun n => by
    rw [pow_zero, div_one]
    exact (Law.pr_eq_one (unif (Str n)) fun _ => rfl).ge)
  have fails (p : ℕ → Prop) [DecidablePred p] (gaps : ∃ᶠ n in atTop, ¬p n) :
      ¬∃ᶠ n : ℕ in atTop, 1 / (n : ℝ) ^ 0 ≤ ((Law.pure id).bind (challenger (fun _ => id) n)).pr (· = true) ∧ p n := by
    intro accepted
    have broken := (h (fun _ => id) (sometimes p) 0).2
      (accepted.mono fun n h => by simpa only [sometimes, ite_eq_left h.2] using h.1)
    obtain ⟨n, gap, succeeds, pos⟩ := (gaps.and_eventually (Eventually.and broken (eventually_gt_atTop 0))).exists
    simp only [sometimes, ite_eq_right gap, Law.ex_pure, inverts, id, pow_zero, div_one, eq_comm (a := (0 : Str n)),
      pr_str_eq] at succeeds
    exact ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two pos.ne')).not_ge succeeds
  rcases frequently_or_distrib.1 (always.mono fun n h => (and_or_left.1 ⟨h, Nat.even_or_odd n⟩)) with even | odd
  · exact fails Even (Nat.frequently_odd.mono fun _ => Nat.not_even_iff_odd.2) even
  · exact fails Odd (Nat.frequently_even.mono fun _ => Nat.not_odd_iff_even.2) odd

/-- Length-preserving functions of which no security is asked. -/
abbrev PlainFunction : Primitive where
  Candidate := ∀ ℓ, Str ℓ → Str ℓ
  Implements _ := True
  Adversary ℓ := Str ℓ → Str ℓ
  Breaks _ _ _ := False

/-- It is the security of the function that helps: together with an arbitrary function, the helper still gives no key
agreement. So such functions are useless in the presence of the helper. -/
theorem plainFunction_useless {ε : ℕ → ℝ} (range : AgreementInRange ε) :
    ¬ForallExistsSemiBlackBox (KA ε .ordinary) (PlainFunction.joint helper) ∧
      ∀ Y, Useless ForallExistsSemiBlackBox Y PlainFunction (KA ε .ordinary) {helper} := by
  suffices none : ¬ForallExistsSemiBlackBox (KA ε .ordinary) (PlainFunction.joint helper) from
    ⟨none, fun _ _ mem reduction => absurd (mem ▸ reduction) none⟩
  intro reduction
  obtain ⟨Z, valid, secure, -, noAgreement⟩ := separatingOracle
  obtain ⟨C, efficient, agree, preserves⟩ := reduction (fun _ => id, Z) ⟨trivial, valid⟩
  have hZ := shortAnswers_helper.offers (fun p : (∀ κ, Helper κ) × ℕ => enc p.2) Prod.fst
  have identity : Offers (fun p : (∀ κ, Helper κ) × ℕ => enc p.2) (fun _ (ℓ : ℕ) (v : Str ℓ) => v) fun p => ask p.1 :=
    .family (offers_function.2 PTime.var.oTime)
  have both := identity.pair hZ
  have pairs := shortAnswers_functions.prod_id shortAnswers_helper
  have plain : PlainFunction.SecureRelativeTo Z fun _ => id := fun _ _ _ => id
  have joint := (plain.joint secure shortAnswers_helper presentable_functions presentable_attacks).computed
    (F := fun Z => ((fun _ => id : PlainFunction.Candidate), Z)) shortAnswers_helper Basic.presentable_pairs both
  exact noAgreement ε range (fun Z => C (fun _ => id, Z))
    (shortAnswers_helper.blackBox presentable_exchanges ((efficient.offers both).apply (i := Prod.snd) PTree.self)) agree
    ((preserves joint).computed (F := Prod.snd) pairs presentable_eavesdroppers (pairs.offers _ Prod.fst).snd)

/-- With infinitely-often security and semi-black-box reductions, the function is useless beside the helper, although
the two together do give key agreement. -/
theorem infinitelyOften_useless {ε : ℕ → ℝ} (range : AgreementInRange ε) :
    SemiBlackBox (KA ε .infinitelyOften) ((OWF .infinitelyOften).joint helper) ∧
      Useless SemiBlackBox SemiBlackBox (OWF .infinitelyOften) (KA ε .infinitelyOften) {helper} :=
  let ⟨C, _, together⟩ := togetherTheyGiveKeyAgreement
  ⟨⟨C, (together ε _ range).1, (together ε _ range).2.2⟩,
    fun _ mem _ => mem ▸ helperSufficesInfinitelyOften.2 ε range⟩

end OneWayHelp
