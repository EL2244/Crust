import KeysThatCompose.Background.PublicInput
import KeysThatCompose.Walk.Amplification
import KeysThatCompose.Walk.Cancellation
import KeysThatCompose.Walk.Parties
import KeysThatCompose.Walk.Relays

/-!
# From a staircase to a shared secret (Section 2.2)

Bob is never any better than Eve at reading Alice's bit. The secret is his *guess* at that bit.

1. In one run Bob stops, relays or reads (`Walk/Strategies`). This is an efficient protocol with two messages for each
   round (`Staircase.realization`).
2. His guess is right more often than not, so Alice knows a little about it (`Staircase.disagreement_run`).
3. To Eve his guesses cancel, unless she sees Alice's bit at the top or notices a relay (`Staircase.cancellation`).
4. Many runs and a majority vote, which takes one more message, turn Alice's lead into a key (`keyAgreement_of_lead`).

The staircase may depend on a public input, which Bob draws and sends with his first message.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography Filter Walk

/-! ## One run -/

section
variable {W P K A Q R : Type} {μ : Law W} {St : W → Staircase P K A Q R} {m S : ℕ} {ε : ℝ}

/-- Alice has a lead on almost every public input, if Read is rarely wrong. -/
theorem pr_no_lead_le : (μ.pr fun w => 1 / 2 - 1 / (16 * m + 4 : ℕ) < disagreement ((St w).run m)) ≤
    (2 : ℕ) * μ.ex fun w => (St w).misread m := by
  rw [← Law.ex_const_mul]
  refine μ.pr_le_ex (fun w => mul_nonneg (Nat.cast_nonneg 2) (St w).misread_nonneg) fun w none => ?_
  have positive : (0 : ℝ) < 2 * (4 * m + 1) := by positivity
  rw [Staircase.disagreement_run, sub_lt_sub_iff_left,
    show (1 / (16 * m + 4 : ℕ) : ℝ) = 1 / 2 / (2 * (4 * m + 1)) by rw [div_div]; push_cast; ring,
    div_lt_div_iff_of_pos_right positive] at none
  push_cast
  linarith

/-- Bob's guess is a fair coin to an Eve who sees neither Alice's bit at the top nor a relay. -/
theorem guess_is_secret [Bits W] [Bits Q] [Bits R] (top : Hides μ (fun w => (St w).stop m 0) S ε)
    (relays : ∀ (j : Fin m) (a : F2),
      withInput μ (fun w => (St w).stop m (j + a.val) a) ≈[S, ε] withInput μ fun w => (St w).relayed j a)
    (bottom : (μ.ex fun w => (St w).misread m) ≤ ε) : KeepsSecret μ (fun w => (St w).run m) S ε := by
  intro E hE
  have bound {ν ν' : W → Law (Fin (m + 1) → Q × R)} (h : withInput μ ν ≈[S, ε] withInput μ ν') :
      (μ.ex fun w => saysOne (fun t => .pure (E (w, t))) (ν w) - saysOne (fun t => .pure (E (w, t))) (ν' w)) ≤ ε :=
    (μ.ex_sub _ _).trans_le (abs_le.1 (h E hE)).2
  have average := μ.ex_mono fun w => (St w).cancellation (m := m) fun t => .pure (E (w, t))
  simp only [Law.ex_add, Law.ex_const_mul, Law.ex_sum] at average
  have noticed := Finset.sum_le_sum (s := .univ) fun a _ => Finset.sum_le_sum (s := .univ) fun j _ => bound (relays j a)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat] at noticed
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * (4 * m + 1) by positivity)
  linarith [bound top, mul_nonneg m.cast_nonneg (Indist.nonneg top)]

/-- On an exact staircase, Eve learns about Bob's guess only by seeing Alice's bit at the top. -/
theorem Staircase.IsExact.edge_le {St : Staircase P K A Q R} (h : St.IsExact m) (T : (Fin (m + 1) → Q × R) → Law F2) :
    edge (St.run m) T ≤ advantage T (St.stop m 0 1) (St.stop m 0 0) := by
  have cancelled := St.cancellation T
  simp only [h.relayed_eq, h.misread_eq, sub_self, Finset.sum_const_zero, mul_zero, add_zero] at cancelled
  rcases le_total (edge (St.run m) T) 0 with none | some
  · exact none.trans (abs_nonneg _)
  · exact ((le_mul_of_one_le_left some (by linarith [m.cast_nonneg (α := ℝ)])).trans cancelled).trans (le_abs_self _)

theorem ex_misread_le : (μ.ex fun w => (St w).misread m) ≤ (2 : ℕ) * μ.pr fun w => ¬(St w).IsExact m := by
  classical
  rw [Law.pr_eq, ← Law.ex_const_mul]
  refine μ.ex_mono fun w => ?_
  by_cases h : (St w).IsExact m
  · simp [h, h.misread_eq]
  · rw [ite_eq_left h, Staircase.misread, F2.sum_univ]
    exact (add_le_add (Law.pr_le_one _ _) (Law.pr_le_one _ _)).trans (by norm_num)

end

/-! ## Key agreement -/

variable {L : Level} [Robust L] {W P K A Q R : ℕ → Type} [∀ n, Coded (P n)] [∀ n, Coded (K n)] [∀ n, Coded (A n)]
  [∀ n, Bits (W n)] [∀ n, Coded (W n)] [∀ n, Coded (Idx (W n))] [∀ n, Bits (Q n)] [∀ n, Coded (Q n)]
  [∀ n, Coded (Idx (Q n))] [∀ n, Bits (R n)] [∀ n, Coded (R n)] [∀ n, Coded (Idx (R n))]
  {μ : ∀ n, Law (W n)} {St : ∀ n, W n → Staircase (P n) (K n) (A n) (Q n) (R n)} {m : ℕ → ℕ}

/-- **The walk.** Suppose that Alice's bit is hidden at the top, that a relay looks like a step down if her bit is 1 and
like a stop if it is 0, and that her bit is public at the bottom. Then `m + 1` rounds and a vote agree on a key. -/
theorem keyAgreement_of_staircase (efficient : PStaircase (ext enc W) fun p => St p.1 p.2) (hμ : PApprox enc μ)
    (hm : PTime enc m) (top : L fun n => Hides (μ n) fun w => (St n w).stop (m n) 0)
    (relays : L fun n S ε => ∀ (j : Fin (m n)) (a : F2), withInput (μ n) (fun w => (St n w).stop (m n) (j + a.val) a)
      ≈[S, ε] withInput (μ n) fun w => (St n w).relayed j a)
    (bottom : L fun n _ ε => ((μ n).ex fun w => (St n w).misread (m n)) ≤ ε) (hW : PSpace enc W := by ptime)
    (hQ : PSpace enc Q := by ptime) (hR : PSpace enc R := by ptime) : KeyAgreementIn (fun n => 2 * m n + 3) L := by
  refine keyAgreement_of_lead (q := fun n => 16 * m n + 4) (Staircase.realization efficient hm hQ hR)
    (fun _ => by omega) (Staircase.samplable_run efficient hm.weaken) hμ hW (by ptime) (by ptime) (fun _ => by omega)
    ?lead ?secret
  case lead => exact Robust.error_mul bottom (.const 2) (.of_forall fun _ => pr_no_lead_le)
  case secret =>
    have all := Robust.and top (Robust.and relays bottom (by monotonic) (by monotonic)) (by monotonic) (by monotonic)
    exact Robust.imp all (by monotonic) (.of_forall fun _ _ _ h => guess_is_secret h.1 h.2.1 h.2.2)

omit [∀ n, Coded (P n)] [∀ n, Coded (K n)] [∀ n, Coded (A n)] in
/-- Eve notices no relay if it is exactly a step down when Alice's bit is 1, while for the bit 0 a relay and a stop are
made in the same way from two challenges that she cannot tell apart. -/
theorem relays_are_hidden {Y : ℕ → Type} [∀ n, Bits (Y n)] [∀ n, Coded (Y n)] [∀ n, Coded (Idx (Y n))]
    {challenge : ∀ n, W n → F2 → Law (Y n)} (hidden : L fun n => Hides (μ n) (challenge n))
    (plant : ∀ n, Fin (m n) → W n → Y n → Law (Fin (m n + 1) → Q n × R n)) (hm : PTime enc m)
    (efficient : PApprox (ext enc fun n => Fin (m n) × W n × Y n) fun p => plant p.1 p.2.1 p.2.2.1 p.2.2.2)
    (down : ∀ n w (j : Fin (m n)), (St n w).relayed j 1 = (St n w).stop (m n) (j + 1) 1)
    (relay : ∀ n w j, (St n w).relayed j 0 = (challenge n w 1).bind (plant n j w))
    (stop : ∀ n w (j : Fin (m n)), (St n w).stop (m n) j 0 = (challenge n w 0).bind (plant n j w))
    (hW : PSpace enc W := by ptime) (hY : PSpace enc Y := by ptime) (hQ : PSpace enc Q := by ptime)
    (hR : PSpace enc R := by ptime) :
    L fun n S ε => ∀ (j : Fin (m n)) (a : F2), withInput (μ n) (fun w => (St n w).stop (m n) (j + a.val) a)
      ≈[S, ε] withInput (μ n) fun w => (St n w).relayed j a := by
  refine Robust.imp (Hides.process_forall hidden plant efficient) (fun _ _ _ _ _ h hS hε j => (h j).mono hS hε)
    (.of_forall fun n S ε planted j a => ?_)
  rcases F2.eq_zero_or_one a with rfl | rfl
  · simpa only [Hides, ZMod.val_zero, add_zero, relay, stop] using (planted j).symm
  · simp only [down]
    exact (Indist.refl _).mono le_rfl (Indist.nonneg (planted j))

/-- **The walk with perfect relays** needs hardness only at the top. -/
theorem keyAgreement_of_exact (efficient : PStaircase (ext enc W) fun p => St p.1 p.2) (hμ : PApprox enc μ)
    (hm : PTime enc m) (exact : L fun n _ ε => ((μ n).pr fun w => ¬(St n w).IsExact (m n)) ≤ ε)
    (top : L fun n => Hides (μ n) fun w => (St n w).stop (m n) 0) (hW : PSpace enc W := by ptime)
    (hQ : PSpace enc Q := by ptime) (hR : PSpace enc R := by ptime) : KeyAgreementIn (fun n => 2 * m n + 3) L := by
  refine keyAgreement_of_staircase efficient hμ hm top ?relays ?bottom hW hQ hR
  case relays =>
    refine Robust.imp exact (by monotonic) (.of_forall fun n S ε rare j a => Close.indist (.mono ?_ rare))
    exact .of_bad (μ n) fun w h => congrArg (Law.map · (w, ·)) ((not_not.1 h).relayed_eq j a).symm
  case bottom => exact Robust.error_mul exact (.const 2) (.of_forall fun _ => ex_misread_le)

/-- With perfect relays it is even enough that Alice's bit is hidden on a noticeable fraction of the public inputs. The
parties then walk on many inputs at once and XOR the results. -/
theorem keyAgreement_of_sometimes_hidden {q : ℕ → ℕ} (efficient : PStaircase (ext enc W) fun p => St p.1 p.2)
    (hμ : PApprox enc μ) (hm : PTime enc m) (hq : PTime enc q) (pos : ∀ᶠ n in atTop, 0 < q n)
    (exact : L fun n _ ε => ((μ n).pr fun w => ¬(St n w).IsExact (m n)) ≤ ε)
    (top : L fun n => SometimesHides (μ n) (fun w => (St n w).stop (m n) 0) (1 / q n)) (hW : PSpace enc W := by ptime)
    (hQ : PSpace enc Q := by ptime) (hR : PSpace enc R := by ptime) : KeyAgreementIn (fun n => 2 * m n + 3) L := by
  have bottom := Robust.error_mul exact (.const 2)
    (.of_forall fun n => ex_misread_le (μ := μ n) (St := St n) (m := m n))
  refine keyAgreement_of_occasional_lead (q := fun n => 16 * m n + 4) (k := fun n => q n * 2)
    (Staircase.realization efficient hm hQ hR) (fun _ => by omega) (Staircase.samplable_run efficient hm.weaken) hμ hW
    (by ptime) (by ptime) (fun _ => by omega) (by ptime) (pos.mono fun _ _ => by omega)
    (Robust.error_mul bottom (.const 2) (.of_forall fun _ => pr_no_lead_le)) ?_
  refine reduce_with_loss (Robust.and top exact (by monotonic) (by monotonic)) (by monotonic)
    (fun _ _ _ _ _ h hS hε T hT => (h T (hT.mono hS)).trans (Law.pr_mono _ fun _ le => le.trans hε)) (.const 0)
    (fun n => q n * 2) (hq.pbound.mul (.const 2)) (pos.mono fun n pos S ε _ small ⟨top, rare⟩ T hT => ?_)
  -- At most half of the inputs on which the bit is hidden have a staircase that is not exact.
  have nonneg : 0 ≤ ε := (Law.pr_nonneg _ _).trans rare
  have grows : ε ≤ (q n * 2 : ℕ) * ε := le_mul_of_one_le_left nonneg (Nat.one_le_cast.2 (by omega))
  have half : ε ≤ 1 / (q n * 2 : ℕ) := (le_div_iff₀' (Nat.cast_pos.2 (by omega))).2 small
  have split := (top T hT).trans <| (μ n).pr_le_add (G := fun w => ¬(St n w).IsExact (m n))
    (F := fun w => (edge ((St n w).run (m n)) fun t => T (w, t)) ≤ (q n * 2 : ℕ) * ε)
    fun w hidden => or_iff_not_imp_right.2 fun h => (((not_not.1 h).edge_le _).trans hidden).trans grows
  have twice : (1 / (q n * 2 : ℕ) : ℝ) = 1 / q n / 2 := by rw [Nat.cast_mul, Nat.cast_ofNat, div_div]
  linarith

end KeysThatCompose
