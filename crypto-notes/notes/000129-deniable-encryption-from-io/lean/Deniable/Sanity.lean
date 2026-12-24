import Shared.Cryptography.Basic
import Deniable.Definitions

/-!
# Tests of the definitions

These facts are about any protocol, and the main theorem does not use them. They show that the definitions ask for what one
expects: a deniable protocol keeps the plaintext secret, a lie survives when the coercer replays the protocol, and neither
correctness nor deniability comes with the other.
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace Deniable
open Complexity Cryptography Filter

/-- The statements cover every polynomial `ℓ`. -/
theorem polyTime_polynomial (p : Polynomial ℕ) : PolyTime fun n => p.eval n := by
  refine PTime.polyTime ?_
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.addNat hq
  | monomial d a => simp only [Polynomial.eval_monomial]; ptime

variable {ℓ : ℕ → ℕ} {P : ∀ n, Protocol (ℓ n)}

/-- All that the coercer is given has polynomial length, so a circuit of polynomial size can read it. -/
theorem IsEfficient.lengths (efficient : IsEfficient P) (length : PolyTime ℓ) :
    (PTime enc fun n => (P n).crs) ∧ (PTime enc fun n => (P n).sender) ∧ (PTime enc fun n => (P n).receiver) ∧
      (PTime enc fun n => (P n).first) ∧ (PTime enc fun n => (P n).second) ∧ PTime enc fun n => (P n).third := by
  have := length.ptime
  have crs := efficient.setup.length
  have sender : PTime enc fun n => (P n).sender := efficient.coins.ptime.fst
  have receiver : PTime enc fun n => (P n).receiver := efficient.coins.ptime.snd
  have first := efficient.message₁.length (x := fun _ => 0) (by ptime)
  have second := efficient.message₂.length (x := fun _ => 0) (by ptime)
  exact ⟨crs, sender, receiver, first, second, efficient.message₃.length (x := fun _ => 0) (by ptime)⟩

/-- What an eavesdropper sees. -/
def Protocol.overheard {ℓ : ℕ} (P : Protocol ℓ) (m : Str ℓ) : Law (Str P.crs × P.Transcript) := do
  let crs ← P.setup
  let s ← unif (Str P.sender)
  let r ← unif (Str P.receiver)
  pure (crs, P.transcript crs s r m)

/-- **Deniable encryption is encryption.** -/
theorem Bideniable.secret (h : Bideniable P) (m₀ m₁ : ∀ n, Str (ℓ n)) :
    Indistinguishable (fun n => (P n).overheard (m₀ n)) fun n => (P n).overheard (m₁ n) := by
  simpa [Protocol.view, Protocol.coerce, Protocol.overheard] using
    (h m₀ m₁).map (f := fun _ p => (p.1, p.2.1)) (.of_isProj fun _ => by fun_prop)

/-- **The two definitions cover every case.** Whoever lies, the view looks like one in which Alice sent what she claims and Bob
fakes what he claims. -/
theorem view_of_claims (bi : Bideniable P) (off : OffTheRecord P) (m : ∀ n, Str (ℓ n)) (α β : ∀ n, Lie (ℓ n)) :
    Indistinguishable (fun n => (P n).view (m n) (α n) (β n))
      fun n => (P n).view ((α n).getD (m n)) none (some ((β n).getD (m n))) := fun c => by
  let a n := (α n).getD (m n)
  let b n := (β n).getD (m n)
  filter_upwards [((bi m m).trans ((off m m m).1.trans (off m m m).2).symm) c, Indistinguishable.refl (L := Polynomially)
    (fun n => (P n).view (m n) none (β n)) c, (off a m m).1.symm c, ((off a b m).1.trans (off a b m).2).symm c] with n h₁ h₂ h₃ h₄
  simp only [a, b] at h₃ h₄
  cases hα : α n <;> cases hβ : β n <;> simp only [hα, hβ, Option.getD_none, Option.getD_some] at * <;> assumption

/-- The coercer replays the protocol on the randomness that it was given. It gets the recorded transcript, and Bob gets `m`. -/
def Protocol.Replays {ℓ : ℕ} (P : Protocol ℓ) (m : Str ℓ) : Str P.crs × P.Evidence → Prop
  | (crs, tr, s, r) => P.transcript crs s r m = tr ∧ P.decrypt crs r tr = m

/-- **Fake randomness passes the replay,** except with negligible probability. -/
theorem Bideniable.replays (h : Bideniable P) (length : PolyTime ℓ) (efficient : IsEfficient P) (correct : Correct P)
    (m₀ m₁ : ∀ n, Str (ℓ n)) :
    Negligible fun n => ((P n).view (m₁ n) (some (m₀ n)) (some (m₀ n))).pr fun v => ¬(P n).Replays (m₀ n) v := by
  classical
  have := length.ptime
  obtain ⟨_, _, _, _, _, _⟩ := efficient.lengths length
  have h₁ := efficient_iff.1 efficient.message₁
  have h₂ := efficient_iff.1 efficient.message₂
  have h₃ := efficient_iff.1 efficient.message₃
  have h₄ := efficient_iff.1 efficient.decrypt
  simp only at h₁ h₂ h₃ h₄
  have test : PolySize fun n v => if (P n).Replays (m₀ n) v then (0 : F2) else 1 :=
    Efficient.polySize_fix (f := fun n m v => if (P n).Replays m v then (0 : F2) else 1)
      (efficient_iff.2 (.ite (by simp only [Protocol.Replays, Protocol.transcript]; ptime) (.const _) (.const _))) m₀
  refine ((indistinguishable_iff_negligible.1 (h m₀ m₁).symm _ test).add correct).of_le (.of_forall fun n => ?_)
  have honest : (((P n).view (m₀ n) none none).pr fun v => ¬(P n).Replays (m₀ n) v) ≤ (P n).error := by
    rw [Protocol.error, unif_prod]
    exact (P n).setup.ex_mono fun crs => (unif _).ex_mono fun s => (unif _).pr_mono
      (E := fun r => ¬(P n).Replays (m₀ n) (crs, (P n).transcript crs s r (m₀ n), s, r)) fun r fails => ⟨m₀ n, (fails ⟨rfl, ·⟩)⟩
  simp only [ite_eq_right_iff, zero_ne_one, imp_false]
  rw [abs_of_nonneg (Law.pr_nonneg _ _)]
  linarith

/-- Alice's randomness gives her two messages, for the plaintext `m`. -/
def Protocol.AliceReplays {ℓ : ℕ} (P : Protocol ℓ) (m : Str ℓ) : Str P.crs × P.Evidence → Prop
  | (crs, tr, s, _) => P.message₁ crs s = tr.1 ∧ P.message₃ crs s m tr.2.1 = tr.2.2

/-- Bob's randomness gives his message, and decrypts the transcript to `m`. -/
def Protocol.BobReplays {ℓ : ℕ} (P : Protocol ℓ) (m : Str ℓ) : Str P.crs × P.Evidence → Prop
  | (crs, tr, _, r) => P.message₂ crs r tr.1 = tr.2.1 ∧ P.decrypt crs r tr = m

theorem pr_draw_le {α β : Type} (ρ : Law α) (f : α → Law β) {E : β → Prop} {F : α → Prop}
    (h : ∀ a, ∀ b ∈ (f a).support, E b → F a) : (ρ.bind f).pr E ≤ ρ.pr F := by
  classical
  rw [Law.pr_bind, Law.pr_eq]
  refine ρ.ex_mono fun a => ?_
  split_ifs with holds
  exacts [Law.pr_le_one _ _, (Law.pr_eq_zero_iff.2 fun b mem e => holds (h a b mem e)).le]

/-- An event in the view that needs a wrong decryption is no more likely than one. -/
theorem Protocol.pr_view_le_error {ℓ : ℕ} (P : Protocol ℓ) (m : Str ℓ) (α β : Lie ℓ) {E : Str P.crs × P.Evidence → Prop}
    (h : ∀ crs s r, ∀ s' ∈ (α.elim (pure s) fun m' => P.fakeSender crs s m' (P.transcript crs s r m) : Law _).support,
      ∀ r' ∈ (β.elim (pure r) fun m' => P.fakeReceiver crs m' (P.transcript crs s r m) : Law _).support,
      E (crs, P.transcript crs s r m, s', r') → ∃ m, P.decrypt crs r (P.transcript crs s r m) ≠ m) :
    (P.view m α β).pr E ≤ P.error := by
  rw [Protocol.error, unif_prod]
  refine P.setup.ex_mono fun crs => (unif _).ex_mono fun s => pr_draw_le (unif _) _
    (E := fun evidence => E (crs, evidence)) fun r evidence mem => ?_
  simp only [Law.bind_eq, Law.pure_eq, Law.mem_support_bind, Law.support_pure, Finset.mem_singleton] at mem
  obtain ⟨s', alice, r', bob, rfl⟩ := mem
  exact h crs s r s' alice r' bob

/-- **Off the record, each story passes its half of the replay,** though both are false and they differ. -/
theorem OffTheRecord.replays (h : OffTheRecord P) (length : PolyTime ℓ) (efficient : IsEfficient P) (correct : Correct P)
    (m₀ m₁ m₂ : ∀ n, Str (ℓ n)) :
    (Negligible fun n => ((P n).view (m₂ n) (some (m₀ n)) (some (m₁ n))).pr fun v => ¬(P n).AliceReplays (m₀ n) v) ∧
      Negligible fun n => ((P n).view (m₂ n) (some (m₀ n)) (some (m₁ n))).pr fun v => ¬(P n).BobReplays (m₁ n) v := by
  classical
  have := length.ptime
  obtain ⟨_, _, _, _, _, _⟩ := efficient.lengths length
  have h₁ := efficient_iff.1 efficient.message₁
  have h₂ := efficient_iff.1 efficient.message₂
  have h₃ := efficient_iff.1 efficient.message₃
  have h₄ := efficient_iff.1 efficient.decrypt
  simp only at h₁ h₂ h₃ h₄
  have rare {μ ν : ∀ n, Law (Str (P n).crs × (P n).Evidence)} (alike : Indistinguishable μ ν) {E : ∀ n, _ → Prop}
      (test : PolySize fun n v => if E n v then (0 : F2) else 1) (le : ∀ n, ((μ n).pr fun v => ¬E n v) ≤ (P n).error) :
      Negligible fun n => (ν n).pr fun v => ¬E n v := by
    refine ((indistinguishable_iff_negligible.1 alike.symm _ test).add correct).of_le (.of_forall fun n => ?_)
    simp only [ite_eq_right_iff, zero_ne_one, imp_false]
    rw [abs_of_nonneg (Law.pr_nonneg _ _)]
    linarith [le n]
  obtain ⟨first, second⟩ := h m₀ m₁ m₂
  refine ⟨rare (first.trans second) ?_ fun n => ?_, rare second ?_ fun n => ?_⟩
  · exact Efficient.polySize_fix (f := fun n m v => if (P n).AliceReplays m v then (0 : F2) else 1)
      (efficient_iff.2 (.ite (by simp only [Protocol.AliceReplays]; ptime) (.const _) (.const _))) m₀
  · refine (P n).pr_view_le_error _ _ _ fun crs s r s' alice r' _ fails => absurd ?_ fails
    obtain rfl : s' = s := by simpa using alice
    exact ⟨rfl, rfl⟩
  · exact Efficient.polySize_fix (f := fun n m v => if (P n).BobReplays m v then (0 : F2) else 1)
      (efficient_iff.2 (.ite (by simp only [Protocol.BobReplays]; ptime) (.const _) (.const _))) m₁
  · refine (P n).pr_view_le_error _ _ _ fun crs s r s' _ r' bob fails => ⟨m₁ n, fun same => fails ?_⟩
    obtain rfl : r' = r := by simpa using bob
    exact ⟨rfl, same⟩

/-- **Secrecy is not enough.** However well a correct protocol encrypts, it is deniable in neither sense if a lying Alice hands
over her real randomness. -/
theorem not_deniable_of_real_randomness (length : PolyTime ℓ) (efficient : IsEfficient P) (correct : Correct P)
    (real : ∀ n crs s m tr, (P n).fakeSender crs s m tr = .pure s) (pos : ∀ n, 0 < ℓ n) : ¬Bideniable P ∧ ¬OffTheRecord P := by
  have caught (h : Negligible fun n => ((P n).view 1 (some 0) (some 0)).pr fun v => ¬(P n).AliceReplays 0 v) : False := by
    refine absurd ((h.add correct).of_le (δ' := fun _ => 1) (.of_forall fun n => ?_) 0) (by simp)
    have : (((P n).view 1 (some 0) (some 0)).pr ((P n).AliceReplays 0)) ≤ (P n).error := by
      refine (P n).pr_view_le_error _ _ _ fun crs s r s' alice r' _ passes => ?_
      obtain rfl : s' = s := by simpa [real] using alice
      have same : (P n).transcript crs s' r 0 = (P n).transcript crs s' r 1 := Prod.ext rfl (Prod.ext rfl passes.2)
      by_contra! right
      exact zero_ne_one (congrFun ((right 0).symm.trans ((congrArg _ same).trans (right 1))) ⟨0, pos n⟩)
    rw [abs_one, Law.pr_not]
    linarith
  refine ⟨fun h => caught ?_, fun h => caught (h.replays length efficient correct (fun _ => 0) (fun _ => 0) fun _ => 1).1⟩
  refine (h.replays length efficient correct (fun _ => 0) fun _ => 1).of_le (.of_forall fun n => ?_)
  rw [abs_of_nonneg (Law.pr_nonneg _ _)]
  refine Law.pr_mono _ fun (crs, tr, s, r) fails passes => fails ?_
  obtain ⟨rfl, -⟩ := passes
  exact ⟨rfl, rfl⟩

/-- Alice sends one bit in the clear. -/
abbrev inTheClear : Protocol 1 where
  crs := 0
  sender := 0
  receiver := 0
  first := 0
  second := 0
  third := 1
  setup := .pure 0
  message₁ _ _ := 0
  message₂ _ _ _ := 0
  message₃ _ _ m _ := m
  decrypt _ _ tr := tr.2.2
  fakeSender _ _ _ _ := .pure 0
  fakeReceiver _ _ _ := .pure 0

/-- Efficiency and correctness are easy to have without deniability. -/
theorem inTheClear_not_deniable :
    IsEfficient (fun _ => inTheClear) ∧ Correct (fun _ => inTheClear) ∧ ¬Bideniable fun _ => inTheClear := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · constructor <;> dsimp only <;> efficient
  · simpa [Correct, Protocol.error, Protocol.transcript] using Negligible.zero
  · simpa [Protocol.overheard, Protocol.transcript, Law.pr_pure] using
      indistinguishable_iff_negligible.1 (h.secret (fun _ => 1) fun _ => 0) (fun _ v => v.2.2.2 0) (.of_isProj fun _ => by fun_prop) 0

/-- Alice sends one bit under a pad that Bob does not have. She lies by showing the pad that fits her claim. -/
abbrev unsharedPad : Protocol 1 where
  crs := 0
  sender := 1
  receiver := 0
  first := 0
  second := 0
  third := 1
  setup := .pure 0
  message₁ _ _ := 0
  message₂ _ _ _ := 0
  message₃ _ s m _ := s + m
  decrypt _ _ _ := 0
  fakeSender _ _ m tr := .pure (tr.2.2 + m)
  fakeReceiver _ _ _ := .pure 0

theorem view_unsharedPad (m : Str 1) (α β : Lie 1) :
    unsharedPad.view m α β = law fun z : Str 1 => (0, (0, 0, z), z + α.getD m, 0) := by
  rw [← law_comp (law_add_right m)]
  have empty : unif (Str 0) = .pure 0 :=
    ((unif _).bind_congr fun r => congrArg Law.pure (Subsingleton.elim r 0)).trans (Law.bind_const ..)
  cases α <;> cases β <;>
    simp only [Protocol.view, Protocol.coerce, empty, Option.getD_none, Option.getD_some, add_add_cancel_right] <;> rfl

/-- Efficiency and both kinds of deniability are easy to have without correctness. -/
theorem unsharedPad_not_correct : IsEfficient (fun _ => unsharedPad) ∧ Bideniable (fun _ => unsharedPad) ∧
    OffTheRecord (fun _ => unsharedPad) ∧ ¬Correct fun _ => unsharedPad := by
  refine ⟨?_, fun _ _ => .of_eq fun _ => ?_, fun _ _ _ => ⟨.of_eq fun _ => ?_, .of_eq fun _ => ?_⟩, fun h => ?_⟩
  · constructor <;> dsimp only <;> efficient
  iterate 3 simp only [view_unsharedPad, Option.getD_some, Option.getD_none]
  have : unsharedPad.error = 1 := Law.pr_eq_one _ fun _ => ⟨1, zero_ne_one⟩
  simpa [this] using h 0

end Deniable
