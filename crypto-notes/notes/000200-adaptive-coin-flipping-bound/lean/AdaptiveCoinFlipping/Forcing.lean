import AdaptiveCoinFlipping.Definitions
import Shared.Probability.Basic

/-!
# Forcing an outcome, one message at a time

An adversary consists of what it does at the root and an adversary for each subtree. This gives rules for
`CanForce` that follow the shape of the protocol.
-/

noncomputable section

namespace AdaptiveCoinFlipping

variable {n : ℕ} {M : Type}

/-- How the adversary goes on after the first message `a`. -/
def Adversary.after (A : Adversary n M) (a : M) : Adversary n M where
  corrupted h := A.corrupted (a :: h)
  stays_corrupted h := A.stays_corrupted (a :: h)
  send h := A.send (a :: h)

/-- The adversary that starts with `C` corrupted, sends `first` if it may, and goes on as `rest a` after `a`. -/
def Adversary.cons (C : Finset (Fin n)) (first : M) (rest : M → Adversary n M)
    (stays : ∀ a, C ⊆ (rest a).corrupted []) : Adversary n M where
  corrupted | [] => C | a :: h => (rest a).corrupted h
  stays_corrupted | [] => stays | a :: h => (rest a).stays_corrupted h
  send | [] => first | a :: h => (rest a).send h

theorem Adversary.corrupted_nil_subset (A : Adversary n M) (h : List M) : A.corrupted [] ⊆ A.corrupted h := by
  induction h generalizing A with
  | nil => exact subset_rfl
  | cons a h ih => exact (A.stays_corrupted [] a).trans (ih (A.after a))

theorem Adversary.CorruptsAtMost.nonneg {A : Adversary n M} {k : ℝ} (h : A.CorruptsAtMost k) : 0 ≤ k :=
  (Nat.cast_nonneg _).trans (h [])

namespace Protocol

variable {P : Protocol n M} {A : Adversary n M} {i : Fin n} {μ : Law M} {next : M → Protocol n M}
  {C C' : Finset (Fin n)} {k k' p p' : ℝ} {b : Bool}

theorem outcome_message : (message i μ next).outcome A =
    (if i ∈ A.corrupted [] then .pure (A.send []) else μ).bind fun a => (next a).outcome (A.after a) := by
  have shift (a : M) (P : Protocol n M) (h : List M) : P.outcome A (a :: h) = P.outcome (A.after a) h := by
    induction P generalizing h with
    | output => rfl
    | message _ _ _ ih => exact Law.bind_congr _ fun c => ih c (h ++ [c])
  exact Law.bind_congr _ fun a => shift a (next a) []

theorem outcome_idle_message [Nonempty M] :
    (message i μ next).outcome .idle = μ.bind fun a => (next a).outcome .idle :=
  outcome_message

theorem allows_message : (message i μ next).Allows A ↔
    (i ∈ A.corrupted [] → A.send [] ∈ μ.support) ∧ ∀ a ∈ μ.support, (next a).Allows (A.after a) := by
  have shift (a : M) (P : Protocol n M) (h : List M) : P.Allows A (a :: h) ↔ P.Allows (A.after a) h := by
    induction P generalizing h with
    | output => exact Iff.rfl
    | message _ _ _ ih => exact and_congr_right' (forall₂_congr fun c _ => ih c (h ++ [c]))
  exact and_congr_right' (forall₂_congr fun a _ => shift a (next a) [])

theorem CanForce.mono (h : P.CanForce k b p) (hk : k ≤ k') (hp : p' ≤ p) : P.CanForce k' b p' :=
  let ⟨A, allowed, few, wins⟩ := h
  ⟨A, allowed, fun h => (few h).trans hk, hp.trans wins⟩

theorem canForce_floor (hk : 0 ≤ k) : P.CanForce ⌊k⌋₊ b p ↔ P.CanForce k b p :=
  ⟨fun h => h.mono (Nat.floor_le hk) le_rfl,
    fun ⟨A, allowed, few, wins⟩ => ⟨A, allowed, fun h => Nat.cast_le.2 (Nat.le_floor (few h)), wins⟩⟩

/-- `CanForce`, when the players in `C` are already corrupted and count toward `k`. -/
def CanForceFrom (P : Protocol n M) (C : Finset (Fin n)) (k : ℝ) (b : Bool) (p : ℝ) : Prop :=
  ∃ A : Adversary n M, C ⊆ A.corrupted [] ∧ P.Allows A ∧ A.CorruptsAtMost k ∧ p ≤ (P.outcome A).mass b

theorem CanForceFrom.canForce (h : P.CanForceFrom C k b p) : P.CanForce k b p :=
  let ⟨A, _, h⟩ := h
  ⟨A, h⟩

theorem CanForceFrom.mono (h : P.CanForceFrom C k b p) (hC : C' ⊆ C) (hp : p' ≤ p) : P.CanForceFrom C' k b p' :=
  let ⟨A, starts, allowed, few, wins⟩ := h
  ⟨A, hC.trans starts, allowed, few, hp.trans wins⟩

theorem canForceFrom_output [Nonempty M] (hC : C.card ≤ k) (c : Bool) :
    (output c : Protocol n M).CanForceFrom C k b ((Law.pure c).mass b) :=
  ⟨⟨fun _ => C, fun _ _ => subset_rfl, fun _ => Classical.ofNonempty⟩,
    subset_rfl, trivial, fun _ => hC, le_rfl⟩

/-- An honest speaker draws from `μ`. For a corrupted one, the best message is at least as good as a draw from any
law `ν` on the allowed messages. -/
theorem canForceFrom_message {ν : Law M} {p : M → ℝ} (hC : C.card ≤ k) (hν : ν.support ⊆ μ.support)
    (h : ∀ a, (next a).CanForceFrom C k b (p a)) :
    (message i μ next).CanForceFrom C k b ((if i ∈ C then ν else μ).ex p) := by
  unfold CanForceFrom at h
  choose rest starts allowed few wins using h
  obtain ⟨best, mem, good⟩ := ν.exists_mem_ex_le p
  refine ⟨.cons C best rest starts, subset_rfl, allows_message.2 ⟨fun _ => hν mem, fun a _ => allowed a⟩,
    fun | [] => hC | a :: h => few a h, ?_⟩
  rw [outcome_message]
  calc (if i ∈ C then ν else μ).ex p
      ≤ (if i ∈ C then .pure best else μ).ex p := by split_ifs; exacts [good, le_rfl]
    _ ≤ _ := Law.ex_mono _ wins

/-- By corrupting everyone, the adversary forces one of the outcomes with certainty. -/
theorem exists_canForce_all [Nonempty M] (P : Protocol n M) : ∃ b, P.CanForce n b 1 := by
  have all : ((Finset.univ : Finset (Fin n)).card : ℝ) ≤ n := by simp
  suffices ∃ c, ∀ b, P.CanForceFrom .univ n b ((Law.pure c).mass b) from
    this.imp fun c h => by simpa [Law.mass_pure] using (h c).canForce
  induction P with
  | output c => exact ⟨c, fun _ => canForceFrom_output all c⟩
  | message i μ next ih =>
    choose c hc using ih
    obtain ⟨a, ha⟩ := μ.support_nonempty
    refine ⟨c a, fun b => (canForceFrom_message (ν := .pure a) all ?_ fun a => hc a b).mono subset_rfl ?_⟩
    · simpa using ha
    · simp

end Protocol

theorem mem_support_coin {q : ℝ} (pos : 0 < q) (lt_one : q < 1) (b : Bool) : b ∈ (coin q).support := by
  rw [Law.mem_support_iff_pos, mass_coin pos.le lt_one.le]
  split_ifs <;> linarith

theorem mem_support_coin_half (b : Bool) : b ∈ (coin (1 / 2)).support := mem_support_coin (by norm_num) (by norm_num) b

theorem mass_not (μ : Law Bool) (b : Bool) : μ.mass (!b) = 1 - μ.mass b :=
  (μ.pr_congr fun c => by cases b <;> simp).trans (μ.pr_not (· = b))

/-- Withstanding means that neither outcome can be forced with probability near 1. -/
theorem withstands_iff {M : ℕ → Type} {P : ∀ n, Protocol n (M n)} {k : ℕ → ℝ} :
    Withstands P k ↔ ∃ p < 1, ∀ᶠ n in Filter.atTop, ∀ b, ¬(P n).CanForce (k n) b p := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨1 - c / 2, by linarith, h.mono fun n h b ⟨A, allowed, few, wins⟩ => ?_⟩
    linarith [h A allowed few (!b), mass_not ((P n).outcome A) b]
  · rintro ⟨p, hp, h⟩
    refine ⟨1 - p, by linarith, h.mono fun n h A allowed few b => not_lt.1 fun rare => ?_⟩
    exact h (!b) ⟨A, allowed, few, by linarith [mass_not ((P n).outcome A) b]⟩

end AdaptiveCoinFlipping
