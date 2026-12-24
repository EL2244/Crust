import VrfRefine.AsconRing.Main
import VrfRefine.AsconRing.Witness.Aes
/-! # Pins for the games against quantum queries -/
set_option exponentiation.threshold 400
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas.Std Classical Function Vrf.Ring Vrf.Ring.Code Vrf.Ring.Scheme Vrf.Core Vrf.Qrom Common MeasureTheory
open VrfRefine.AsconRingHash (crate)
/-- A claim in a suite holds for all families of that suite, and so for one that holds the crate. -/
theorem suites_read : (∀ P, InAes P ↔ ∀ ω F, Drawn (aesRun ω) .Aes withPerms F → P ω fun o => crateCode _ (F o) .Aes) ∧
    (∀ P, InAes P → ∃ ω c o, P ω c ∧ c o = crateCode _ crate .Aes) ∧
    (∀ P, InShake P → ∀ ω F, Family ω .Shake F → P ω fun t => crateCode _ (F t) .Shake) ∧
    ∀ P, InShake P → ∃ ω c t, P ω c ∧ c t = crateCode _ crate .Shake :=
  ⟨fun _ => .rfl, fun _ h => let ⟨_, _, _, _, ω, _, _, _, F, a, b⟩ := Main.aesOwn; ⟨ω, _, _, h ω F a, congrArg (crateCode _ · _) b⟩,
    fun _ h ω F => h ω _ F, fun _ h => let ⟨_, ω, _, _, _, F, a, b⟩ := Main.own; ⟨ω, _, _, h ω _ F a, congrArg (crateCode _ · _) b⟩⟩
section
variable {Z Ω : Type} {R : Z → Type} [∀ z, Fintype (R z)] [∀ z, Nonempty (R z)] {ρ : (z : design.Z) → Prog Z R (design.RZ z)}
/-- The budget counts quantum queries, classical calls and requests, each by its own number. -/
theorem meets_reads {I C α : Type} {RC : C → Type} (A : I → Prog _ (Two (Reach ρ) RC) α) (q d h n) :
    Meets A q d h n ↔ Played Sum.isLeft Sum.isLeft 1 q d h A ∧ ∀ i, Law.Calls (!·.isLeft) (A i) n := .rfl
/-- The owner's goal reads the messages and coins. -/
theorem steered_reads {N B : Type} (c : (spelt ρ).Code) (t) (κ : PMF B) (Φ : QGoal In Block Out N B) (A) : steered c t κ Φ A =
    (Env.fixed t).Pr ((fun r => Φ r.2 (r.1.filterMap fun d =>
      (c.verify d.1 d.2.1 d.2.2.1 d.2.2.2).map (⟨d.1.map strings.pk, input d.2.1, ·⟩))) <$> A.serve (coining κ) []) := rfl
variable [MeasurableSpace Ω] (μ : Measure Ω) (t : Ω → (y : _) → Reach ρ y) (E₀ : Env Z R) (c : Ω → (spelt ρ).Code)
/-- Each clause under any key, played with the code, with the budget of each named program. -/
theorem owned_reads {ε} (H : Owned μ t E₀ c ε) (q d h n : ℕ) : let w := spelt ρ; let L := ringsOn ρ; let C o := (c o).ring (Reach ρ)
    (∀ A plain, Short n A → Vrf.Qrom.Counted all all 1 q d h (A ()) → let B := L.keysOf (w.claims A ()); let e := ε q d h n + twin design.F (side E₀) B
      Lists B all 1 q d h (n * 1024) ∧ Capped μ (fun o => (C o).wrong (.fixed (t o)) (w.truth ((routed ρ).truth Out plain)) A) e ∧
      Capped μ (fun o => (C o).exceeds (.fixed (t o)) A) e) ∧
    (∀ (D : Set Out) (A : Unit → Prog _ _ w.Claim), Vrf.Qrom.Counted all second 1 q d h (A ()) →
      Capped μ (fun o => (C o).hits (.fixed (t o)) (fun _ => D) A) (Vrf.Core.work q d (h + 1) * mass (unif Out) D)) ∧
    ∀ (β : PMF In) (A : Talks (Reach ρ) Block Unit In (List w.Claim)) (p η : ℝ) (x : In) (D : Finset Out) (k : ℕ), Leaves (·.length ≤ n) A →
      Vrf.Qrom.Counted first first 1 q d h A → (D.card : ℝ) ≤ p * 2 ^ 256 →
      let B := L.pairsOf (Prod.fst <$> Talks.run β (List.map w.claim <$> A)); let e := ε q d h n + twin design.F (side E₀) B
      Lists B all 1 q d h (n * 1025) ∧
      Capped μ (fun o => steered (c o) (t o) β (qhitsAll (fun _ : Fin 1 => x) fun _ => D) A) (Vrf.Core.work q d (h + n + 1) * p ^ 1 + e) ∧
      (Spread (β.map id) η → Capped μ (fun o => steered (c o) (t o) β (qsteers 0 k id fun _ => D) A) (k * p + √(Vrf.Core.work q d (h + n) * η) + e)) := by
  intro w L C
  refine ⟨fun A p a b => ?_, fun D A b => (H q d h n).2.1 (fun _ => D) _ A (fun _ => le_rfl) b, fun β A p η x D k a b e => ?_⟩
  · have r := (H q d h n).1 A a b
    exact ⟨r.1, r.2.1 p, r.2.2⟩
  · have r := (H q d h n).2.2 Unit In β A p a b
    exact ⟨r.1, r.2.1 1 (fun _ => x) (fun _ => D) (injective_of_subsingleton _) fun _ => e, r.2.2 0 k id (fun _ => D) η fun _ => e⟩
/-- Each clause beside honest members, likewise. -/
theorem kept_reads {T z s v} (H : Kept μ t E₀ c T z s v) (U q d h n : ℕ) (c₀ : (spelt ρ).Code) :
    let w := spelt ρ; let L := ringsOn ρ; let C o := (c o).ring (Reach ρ); let C₀ := c₀.ring (Reach ρ); let S o := (C o).system U false
    let told (A : L.Player Out U Prop) := tell design.F (side E₀) (L.teller T A)
    let up (A : w.Player (Reach ρ) U Prop) := (w.relay U false id).run A
    let rest : ℝ := √(Vrf.Core.work q d h * (U / 2 ^ 320)) + n * U / 2 ^ 320 + n * U / 2 ^ 256
    (∀ A : w.Player (Reach ρ) U Prop, Meets A q d h n → L.Lands T (up A) q d h n ∧
      |∫ o, (S o).real (.fixed (t o)) A ∂μ - ((routed ρ).upon E₀ Out).Pr (((w.blind (L.told T Out U) c₀).game (unif Out)).run A ())|
        ≤ z q d h n + told (up A) + rest) ∧
    (∀ A : _ → Prog _ (C₀.Sides U) Prop, Meets A q d h n → let B b := up ((C₀.side U b).run A)
      (∀ b, L.Lands T (B b) q d h n) ∧
      |∫ o, (C o).anonymous U (.fixed (t o)) A ∂μ| ≤ 2 * (z q d h n + rest) + told (B true) + told (B false)) ∧
    (∀ A : (C₀.system U false).Tester, Meets A q d h n → let B b := up (((C₀.system U false).answers (fun _ => unif Out) b).run A)
      (∀ b, L.Lands T (B b) q d h n) ∧
      |∫ o, (S o).pseudorandom (.fixed (t o)) (fun _ => unif Out) A ∂μ| ≤ 2 * (z q d h n + rest) + told (B true) + told (B false)) ∧
    (∀ A : w.Player (Reach ρ) U w.Claim, Meets A q d h n → let B := L.forging ((w.relay U false w.claim).run A)
      L.Lands T B q d (h + (2 + v)) n ∧ Capped μ (fun o => (S o).chance (.fixed (t o)) (C o).forges A)
        (z q d (h + v) n + told B + s q d h n + U / 2 ^ 160)) ∧
    ∀ A : w.Player (Reach ρ) U (Fin U × Slice U8 × w.Claim), Meets A q d h n → let B := L.framing ((w.relay U false w.frame).run A)
      L.Lands T B q d (h + (2 + v)) (n + 1) ∧ Capped μ (fun o => (S o).chance (.fixed (t o)) (C o).frames A)
        (z q d (h + v) n + told B + s q d h n + Vrf.Core.work q d (h + n + 1) ^ 2 / 2 ^ 256 + (n + 1) * (2 ^ 160 + U) / 2 ^ 320) := by
  have k := H U q d h n c₀
  refine ⟨fun A a => ?_, fun A a => ?_, fun A a => ?_, k.2.2.2.2.1, k.2.2.2.2.2⟩
  · obtain ⟨l, p, ⟨-, rfl⟩, b⟩ := k.2.1 A a; exact ⟨l, b.trans_eq (by dsimp only; ring)⟩
  · obtain ⟨l, p, ⟨-, rfl⟩, b⟩ := k.2.2.1 A a; exact ⟨l, b.trans_eq (by dsimp only; ring)⟩
  · obtain ⟨l, p, ⟨-, rfl⟩, b⟩ := k.2.2.2.1 A a; exact ⟨l, b.trans_eq (by dsimp only; ring)⟩
/-- Correctness is for all numbers of members and all attackers whose last list has 1,024 keys. -/
theorem correct_reads (η) : Correct μ t c η ↔ ∀ U (A : (spelt ρ).Player (Reach ρ) U ((spelt ρ).Request U)),
    (∀ pk, Leaves (·.2.1.length = 1024) (A pk)) →
    Capped μ (fun o => (((c o).ring (Reach ρ)).system U false).chance (.fixed (t o)) ((c o).ring (Reach ρ)).gaps A) η := .rfl
end
/-- Means are means, and each game of Means is the code's at its tables against the model's on the oracles. -/
theorem means_reads {Ω Q : Type} {R : Q → Type} [MeasurableSpace Ω] (μ : Measure Ω) (t : Ω → (z : Q) → R z) (E : Env Q R) :
    (∀ f b, Averages μ f b ↔ Integrable f μ ∧ ∫ o, f o ∂μ = b) ∧
    (Mixes μ t E ↔ ∀ p : Prog Q R Prop, Averages μ (fun o => (Env.fixed (t o)).Pr p) (E.Pr p)) ∧
    ∀ (M : Ring Q R) (w : Wire M) (c : Ω → w.Code), w.Means μ t E c → let C o := (c o).ring R
      (∀ T A, Capped μ (fun o => (C o).wrong (.fixed (t o)) (w.truth T) A) (M.wrong E T (w.claims A))) ∧
      (∀ A, Capped μ (fun o => (C o).exceeds (.fixed (t o)) A) (M.exceeds E (w.claims A))) ∧
      (∀ T (A : Unit → Prog Q R w.Claim), Capped μ (fun o => (C o).hits (.fixed (t o)) (T ∘ w.inp) A) (M.hits E T fun _ => w.claim <$> A ())) ∧
      ∀ n b, (∀ A : w.Player R n _, Capped μ (fun o => ((C o).system n b).chance (.fixed (t o)) (C o).gaps A)
          ((M.system n b).chance E M.gaps ((w.relay n b w.request).run A))) ∧
        (∀ A : w.Player R n _, Capped μ (fun o => ((C o).system n b).chance (.fixed (t o)) (C o).forges A)
          ((M.system n b).chance E M.forges ((w.relay n b w.claim).run A))) ∧
        (∀ A : w.Player R n _, Capped μ (fun o => ((C o).system n b).chance (.fixed (t o)) (C o).frames A)
          ((M.system n b).chance E M.frames ((w.relay n b w.frame).run A))) ∧
        ∀ A : w.Player R n _, Averages μ (fun o => ((C o).system n b).real (.fixed (t o)) A) ((M.system n b).real E ((w.relay n b id).run A)) :=
  ⟨fun _ _ => .rfl, .rfl, fun _ _ _ h => h⟩
/-- The claims on the two suites, read back. -/
theorem carries_read : (AesCarries → ∀ ω, let E := (suite.scheme ω .none).upon (Setup.Aes.ideal ω) Out
      Mixes (draws ω) withPerms E ∧ ∀ F, Drawn (aesRun ω) .Aes withPerms F →
        (spelt (aesRun ω)).Means (draws ω) withPerms E fun o => crateCode _ (F o) .Aes) ∧
    (ShakeCarries → ∀ ω F, Family ω .Shake F → (spelt (shakeRun ω)).Means (uniform ω) id
      ((routed (shakeRun ω)).upon (.random fun _ => unif _) Out) fun t => crateCode _ (F t) .Shake) ∧
    (Routes → ∀ ω, (spelt (aesRun ω)).Lifts 0 ∧ ∀ t X, Computes X .Aes (tablesOf (aesRun ω) t) →
      (spelt (aesRun ω)).Carries (crateCode _ X .Aes) (.fixed t)) :=
  ⟨id, fun h ω F => (h ω).2 _ F, fun h ω => (h _ _ _ (Setup.aes_cost (a := suite) ω).plain).imp_right fun k t X => k t X _⟩
/-- The premises of Transfers hold in the suite Aes. -/
theorem transfers_met (H : Transfers) (ω η) (G : (ringsOn (aesRun ω)).Correct (Setup.Aes.ideal ω) 1024 η) (F)
    (hF : Drawn (aesRun ω) .Aes withPerms F) : Correct (draws ω) withPerms (fun o => crateCode _ (F o) .Aes) η :=
  (H _ _ _ _ _ _ _ _ F (Setup.aes_cost (a := suite) ω).plain ((Vrf.Ring.suiteFacts setup lanes In Bytes .none ω).2 suite).2.1
    (Main.carries.1 ω).1 hF).2.2 η G
/-- The terms of the headlines. -/
theorem headlines_read :
    (AesAnyKey → InAes fun ω c => Owned (draws ω) withPerms (Setup.Aes.ideal ω) c (fun q d h n => aesErr (Vrf.Core.work q d (h + (n + 1) * 2 ^ 22))) ∧
      ∀ A (h n : ℕ), Short n A → Law.Calls onProof (A ()) h → Unique (draws ω) withPerms (Setup.Aes.ideal ω) c A
        (6 * (h + (n + 1) * 2 ^ 22) / 2 ^ 128 + 3 * (h + (n + 1) * 2 ^ 22) ^ 2 / 2 ^ 256)) ∧
    (AesCorrect → InAes fun ω c => Correct (draws ω) withPerms c (1 / 2 ^ 744)) ∧
    (AesHonest → InAes fun ω c => Kept (draws ω) withPerms (Setup.Aes.ideal ω) c (suite.told ω .none)
      (fun q d h n => (aes 128 In Bytes).hideErr (2 ^ 108) 3 (Vrf.Core.work q d h) n)
      (fun q d h n => aesErr (Vrf.Core.work q d (h + (n + 3) * suite.calls)) + Vrf.Core.work q d (h + (n + 3) * suite.calls) ^ 2 / 2 ^ 256) (2 * suite.calls)) ∧
    (ShakeAnyKey → InShake fun ω c => Owned (uniform ω) id (.random fun _ => unif _) c
      fun q d h n => soundErr 13 (Vrf.Core.work q d (h + (n + 1) * 2 ^ 18))) ∧
    (ShakeHonest → InShake fun ω c => Correct (uniform ω) id c (1 / 2 ^ 744) ∧ Kept (uniform ω) id (.random fun _ => unif _) c (Setup.told ω .none)
      (fun q d h n => √(Vrf.Core.work q d h / 2 ^ 128) + n / 2 ^ 1000 + 2 * prefixes (2 ^ 128) (Vrf.Core.work q d h) n + 8 * prefixes (2 ^ 256) (Vrf.Core.work q d h) n)
      (fun q d h n => soundErr 13 (Vrf.Core.work q d (h + (n + 3) * (90784 : ℕ))) + Vrf.Core.work q d (h + (n + 3) * (90784 : ℕ)) ^ 2 / 2 ^ 256) 181568) :=
  ⟨id, id, fun H ω F a => H ω F a 3, id, fun H ω u F a => (H ω u F a).symm⟩
/-- The price of hiding holds 2 · prefixes (2^128) W n. That is at least 1 from 2^64 requests on, and once W n reaches 2^126. -/
theorem hiding_ends (W n : ℝ) (h : 2 ^ 64 ≤ n ∨ 2 ^ 126 ≤ W * n) : 1 ≤ 2 * prefixes (2 ^ 128) W n := by
  unfold prefixes
  rcases h with h | h
  · have := Real.sqrt_nonneg (W * (n / 2 ^ 128)); have := pow_le_pow_left₀ (by positivity) h 2
    linarith
  · have : 1 / 2 ≤ √(W * (n / 2 ^ 128)) := Real.le_sqrt_of_sq_le (by rw [← mul_div_assoc]; linarith)
    have := sq_nonneg n
    linarith
/-- Left-or-right anonymity and pseudorandomness pay that term twice, which is at least 1 once n² reaches 2^127 or W n reaches 2^124. -/
theorem sides_end (W n : ℝ) (h : 2 ^ 127 ≤ n ^ 2 ∨ 2 ^ 124 ≤ W * n) : 1 ≤ 2 * prefixes (2 ^ 128) W n + 2 * prefixes (2 ^ 128) W n := by
  unfold prefixes
  rcases h with h | h
  · have := Real.sqrt_nonneg (W * (n / 2 ^ 128))
    linarith
  · have : 1 / 4 ≤ √(W * (n / 2 ^ 128)) := Real.le_sqrt_of_sq_le (by rw [← mul_div_assoc]; linarith)
    have := sq_nonneg n
    linarith
/-- In the suite Aes that term lies below the price of hiding, for every bound m. -/
theorem hiding_holds (m n : ℕ) (W : ℝ) : 2 * prefixes (2 ^ 128) W n ≤ suite.hideErr (2 ^ 108) m W n := by
  have k (S : Setup) (a : S.Aes In Bytes) : 2 * prefixes (Fintype.card S.z.Sent) W n ≤ a.hideErr (2 ^ 108) m W n := by
    have s : 0 ≤ S.stuck In Bytes := ENNReal.toReal_nonneg
    have p (D : ℕ) : 0 ≤ prefixes D W n := by unfold prefixes; positivity
    have := p (Fintype.card S.z.Salt); have := p (Fintype.card S.z.D)
    have c : 0 ≤ a.clash (2 ^ 108) m := by unfold Setup.Aes.clash Setup.Aes.load; positivity
    unfold Setup.Aes.hideErr Setup.renewing
    exact le_add_of_nonneg_of_le (by positivity) (by linarith)
  have e : (Fintype.card setup.z.Sent : ℝ) = 2 ^ 128 := by
    rw [show Fintype.card setup.z.Sent = _ from Code.Counting.card_bv 128]; norm_num
  have r := k setup suite
  rw [e] at r
  exact r
/-- The figures, read back, and budgets that meet them. -/
theorem figured_reads : (∀ ε n₀ c W b, Small ε n₀ c W b ↔ ∀ q d h n : ℕ, n ≤ n₀ → Vrf.Core.work q d (h + (n + 3) * c) ≤ W → ε q d h n ≤ b) ∧
    (AesFigured → InAes fun ω c => (∃ ε, Owned (draws ω) withPerms (Setup.Aes.ideal ω) c ε ∧ Small ε (2 ^ 64) (2 ^ 22) (2 ^ 100) (6 / 2 ^ 28)) ∧
      (∃ z s v, Kept (draws ω) withPerms (Setup.Aes.ideal ω) c (suite.told ω .none) z s v ∧ (Small z (2 ^ 32) 0 (2 ^ 80) (1 / 2 ^ 6) ∧
        Small z (2 ^ 20) 0 (2 ^ 64) (1 / 2 ^ 20)) ∧ Small s (2 ^ 64) (2 ^ 21) (2 ^ 100) (6 / 2 ^ 28) ∧ v ≤ 2 ^ 22) ∧
      ∀ A (h n : ℕ), Short n A → Law.Calls all (A ()) h → Lists ((ringsOn (aesRun ω)).keysOf ((spelt (aesRun ω)).claims A ())) all 1 0 0 h (n * 1024)) ∧
    (ShakeFigured → InShake fun ω c => (∃ ε, Owned (uniform ω) id (.random fun _ => unif _) c ε ∧ Small ε (2 ^ 64) (2 ^ 18) (2 ^ 100) (1 / 2 ^ 26)) ∧
      ∃ z s v, Kept (uniform ω) id (.random fun _ => unif _) c (Setup.told ω .none) z s v ∧ (Small z (2 ^ 32) 0 (2 ^ 80) (1 / 2 ^ 6) ∧
        Small z (2 ^ 20) 0 (2 ^ 64) (1 / 2 ^ 20)) ∧ Small s (2 ^ 64) (2 ^ 17) (2 ^ 100) (1 / 2 ^ 26) ∧ v ≤ 2 ^ 18) ∧
    Vrf.Core.work (2 ^ 38) (2 ^ 38) (2 ^ 78) ≤ 2 ^ 80 ∧ Vrf.Core.work (2 ^ 48) (2 ^ 48) (2 ^ 97 + (2 ^ 64 + 3) * 2 ^ 22) ≤ 2 ^ 100 := by
  have k (a c : ℝ) (a0 : 0 ≤ a) (h : c ≤ (2 * a) ^ 2) : Vrf.Core.work a a c ≤ (4 * a) ^ 2 := by
    have := root_le (by positivity) h
    unfold Vrf.Core.work; rw [Real.sqrt_mul_self a0]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact ⟨fun _ _ _ _ _ => .rfl, id, id, (k _ _ (by positivity) (by norm_num)).trans (by norm_num), (k _ _ (by positivity) (by norm_num)).trans (by norm_num)⟩
end VrfRefine.AsconRing
