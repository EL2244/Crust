import SemiHonest.Short.State
import SemiHonest.Short.Phase

/-!
# Eve, and the measure on augmented transcripts

Eve reads the messages one at a time and runs a learning phase after each. Both the real execution and its imitation are
compared with a measure `ν` on her augmented transcripts, in which every message counts once and her queries get uniformly
random answers.
-/

noncomputable section
namespace SemiHonest.Short
open Classical Finset

/-- An augmented transcript lists each message with Eve's notes at the end of the phase that follows it. -/
abbrev Augmented (Z M : Type) := List (M × Notes Z)

variable {Z I S M : Type} [Fintype Z] [Fintype I] [Nonempty I] [Fintype S]

namespace Setting
variable (P : Setting Z I S M) (t : Augmented Z M)

/-- At first every point is free and every world is kept. -/
def initial : State P where
  history := []
  notes := ⟨.empty, fun _ => none, ∅⟩
  Kept _ _ := True
  kept_follows _ := P.follows_nil _ _ _
  kept_local _ _ := .const _

def state : State P := t.foldl (fun st e => st.advance e.1 e.2) P.initial

@[simp] theorem state_snoc (m : M) (τ : Notes Z) : P.state (t ++ [(m, τ)]) = (P.state t).advance m τ := by simp [state]

theorem history_state : (P.state t).history = t.map Prod.fst := by
  induction t using List.reverseRec with
  | nil => rfl
  | append_singleton t e ih => rw [P.state_snoc t e.1 e.2]; simp [State.advance, ih]

@[simp] theorem length_history_state : (P.state t).history.length = t.length := by simp [history_state]

theorem sound_state (q : 0 ≤ P.params.q) : (P.state t).Sound := by
  induction t using List.reverseRec with
  | append_singleton t e ih => exact P.state_snoc t e.1 e.2 ▸ ih.advance e.1 e.2
  | nil =>
    refine (⟨fun z => ?_, fun _ _ _ => by simp [initial, Notes.spent, Notes.Free, Table.empty]⟩ : P.initial.Sound)
    refine le_trans (sum_nonpos fun u _ => ?_) (mul_nonneg (by simpa [initial]) (Side.total_nonneg _ _))
    split_ifs with covers
    · obtain ⟨-, z', -, asked⟩ := covers
      rw [Side.weight, show (P.initial.side _).prior u = 0 from ite_eq_right ?_, zero_mul]
      rintro ⟨w, -, rfl⟩
      rw [State.dom_view] at asked
      simp [State.queries, initial] at asked
    · rfl

/-- **Eve**, on the oracle `H` and the messages `h`. -/
def eve (H : Z → Bool) (h : List M) : Law (Augmented Z M) :=
  h.foldl (fun μ m => μ.bind fun t => (((P.state t).phase m).against H).map fun τ => t ++ [(m, τ)]) (.pure [])

theorem eve_snoc (H : Z → Bool) (h : List M) (m : M) :
    P.eve H (h ++ [m]) = (P.eve H h).bind fun t => (((P.state t).phase m).against H).map fun τ => t ++ [(m, τ)] := by
  simp [eve]

/-- **Lemma 9.5(a).** Eve asks at most one query in each step. -/
theorem cheap_eve (h : List M) : Cheap (h.length * P.params.steps) (P.eve · h) := by
  induction h using List.reverseRec with
  | nil => exact .const _
  | append_singleton h m ih =>
    simp only [eve_snoc, List.length_append, List.length_singleton, Nat.succ_mul]
    exact ih.bind fun t => ((P.state t).phase m).cheap.map _

theorem messages_of_mem_eve {H : Z → Bool} {h : List M} {t} (mem : t ∈ (P.eve H h).support) : t.map Prod.fst = h := by
  induction h using List.reverseRec generalizing t with
  | nil => simpa [eve] using mem
  | append_singleton h m ih =>
    simp only [eve_snoc, Law.mem_support_bind, Law.mem_support_map] at mem
    obtain ⟨t, ht, τ, -, rfl⟩ := mem
    simp [ih ht]

/-! ## The measure `ν` -/

variable [Fintype M]

/-- The integral of `φ` over the augmented transcripts of `n` rounds. -/
def ν : ℕ → (Augmented Z M → ℝ) → ℝ
  | 0, φ => φ []
  | n + 1, φ => ν n fun t => ∑ m, ((P.state t).phase m).lazily.ex fun τ => φ (t ++ [(m, τ)])

variable {n : ℕ} {φ ψ : Augmented Z M → ℝ}

theorem ν_mono (h : ∀ t, t.length = n → φ t ≤ ψ t) : P.ν n φ ≤ P.ν n ψ := by
  induction n generalizing φ ψ with
  | zero => exact h [] rfl
  | succ n ih => exact ih fun t ht => sum_le_sum fun m _ => Law.ex_mono _ fun τ => h _ (by simpa)

theorem ν_congr (h : ∀ t, t.length = n → φ t = ψ t) : P.ν n φ = P.ν n ψ :=
  le_antisymm (P.ν_mono fun t ht => (h t ht).le) (P.ν_mono fun t ht => (h t ht).ge)

theorem ν_add : (P.ν n fun t => φ t + ψ t) = P.ν n φ + P.ν n ψ := by
  induction n generalizing φ ψ with
  | zero => rfl
  | succ n ih => simp only [ν, Law.ex_add, sum_add_distrib, ih]

theorem ν_const_mul (c : ℝ) : (P.ν n fun t => c * φ t) = c * P.ν n φ := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih => simp only [ν, Law.ex_const_mul, ← mul_sum, ih]

theorem ν_succ_state (f : State P → ℝ) : (P.ν (n + 1) fun t => f (P.state t)) =
    P.ν n fun t => ∑ m, ((P.state t).phase m).lazily.ex fun τ => f ((P.state t).advance m τ) := by
  simp only [ν, state_snoc]

end Setting
end SemiHonest.Short
