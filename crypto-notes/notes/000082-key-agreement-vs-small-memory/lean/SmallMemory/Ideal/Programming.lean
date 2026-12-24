import SmallMemory.Ideal.ValidInputs
import Shared.Probability.Part

/-!
# Moving the secrets from the transcript into the oracle (Section 6.2)

Eve reads the transcript for free, so we want it to be independent of Bob's secrets. We therefore choose the ciphertexts and the key
first, and define the hash afterwards to make them come out right. This gives the same experiment.
-/

noncomputable section
namespace SmallMemory
open Function
variable {n h : ℕ}

/-- The rows of all the tables. -/
abbrev AllRows (n h : ℕ) := Σ t : Fin (h + 1), Rows n h t

abbrev Ciphertexts (n h : ℕ) := AllRows n h → Output n

/-- The transcript with the given messages of Alice and ciphertexts of Bob. -/
def Transcript.ofParts (m : Messages n h) (c : Ciphertexts n h) : Transcript n h where
  offsets t v := m.offsets (t + 1) v
  tables t v i := c ⟨t, v, i⟩
  names := m.2

/-- `H_σ`: the function `J`, overwritten at the valid inputs so that the ciphertexts are `c` and the key is `K`. -/
def programmed (S : Secrets n h) (m : Messages n h) (c : Ciphertexts n h) (J : Hash n) (K : Output n) : Hash n :=
  extend (fun ρ : AllRows n h => S.inputOf m ρ.1 ρ.2) (c - fun ρ => S.content ρ.1 ρ.2.1 ρ.2.2) (update J (S.rootInput m.2) K)

theorem programmed_elsewhere {S : Secrets n h} {m : Messages n h} (c : Ciphertexts n h) (J : Hash n) (K : Output n) {x : Input n}
    (other : ∀ t ≤ h, ∀ ρ, S.inputOf m t ρ ≠ x) : programmed S m c J K x = update J (S.rootInput m.2) K x :=
  extend_apply' _ _ _ fun ⟨ρ, e⟩ => other ρ.1 ρ.1.is_le ρ.2 e

variable (hn : 40 ≤ n) (hh : 20 * h ≤ n) (S : Secrets n h)
include hn hh

theorem validInputs_injective (m : Messages n h) : Injective fun ρ : AllRows n h => S.inputOf m ρ.1 ρ.2 := by
  rintro ⟨s, ρ⟩ ⟨t, σ⟩ e
  obtain rfl : s = t := Fin.ext (not_not.1 fun ne => S.inputOf_ne hn hh m s.is_le t.is_le ne ρ σ e)
  obtain rfl : ρ = σ := S.inputOf_injective hn hh m s.is_le e
  rfl

theorem programmed_inputOf (m : Messages n h) (c : Ciphertexts n h) (J : Hash n) (K : Output n) (t : Fin (h + 1))
    (ρ : Rows n h t) : programmed S m c J K (S.inputOf m t ρ) = c ⟨t, ρ⟩ - S.content t ρ.1 ρ.2 :=
  (validInputs_injective hn hh S m).extend_apply _ _ ⟨t, ρ⟩

/-- With the programmed hash, the parties produce the chosen ciphertexts and the chosen key. -/
theorem outcome_programmed (choices : Choices n h) (c : Ciphertexts n h) (J : Hash n) (K : Output n) :
    outcome (programmed S (aliceMessages S choices) c J K) S choices = ⟨.ofParts (aliceMessages S choices) c, K, K⟩ := by
  set m := aliceMessages S choices
  set H := programmed S m c J K
  have names : (fun v : Fin n => (held H S choices h v).1) = m.2 :=
    funext fun v => congrArg Prod.fst (held_eq H S choices le_rfl v)
  have key : (outcome H S choices).bobKey = K := by
    simp only [outcome, names]
    exact (programmed_elsewhere c J K fun t ht => S.inputOf_ne_rootInput hn hh m ht).trans (update_self _ _ _)
  have transcript : (outcome H S choices).transcript = .ofParts m c := by
    simp only [outcome, Transcript.ofParts, names, Transcript.mk.injEq, and_true]
    refine ⟨funext₂ fun t v => (offsets_aliceMessages H S choices t.2 v.2).symm, funext₃ fun t v i => ?_⟩
    rw [← offsets_aliceMessages H S choices t.is_le v.2]
    exact eq_sub_iff_add_eq.1 (programmed_inputOf hn hh S m c J K t (v, i))
  show Outcome.mk (outcome H S choices).transcript (outcome H S choices).aliceKey (outcome H S choices).bobKey = _
  rw [aliceKey_eq_bobKey, key, transcript]

/-- If the ciphertexts, the key and `J` are uniform, then so is the programmed hash. -/
theorem ex_programmed (m : Messages n h) (F : Hash n → ℝ) :
    (unif (Hash n)).ex F =
      (unif (Hash n)).ex fun J => (unif (Ciphertexts n h)).ex fun c => (unif (Output n)).ex fun K => F (programmed S m c J K) := by
  rw [← ex_unif_comp (law_extend (validInputs_injective hn hh S m)) F, ex_unif_pair,
    ← ex_unif_comp (law_update (K := fun _ => Output n) (S.rootInput m.2)), ex_unif_pair]
  refine Law.ex_congr _ fun J => (Law.ex_comm _ _ _).trans ?_
  exact (ex_unif_equiv (Equiv.subRight fun ρ : AllRows n h => S.content ρ.1 ρ.2.1 ρ.2.2) _).symm

/-- **The ideal experiment, with the transcript chosen before the hash.** -/
theorem ex_ideal (F : Hash n → Transcript n h → Output n → ℝ) :
    ((unif (Hash n)).ex fun H => (ideal n h H).ex fun o => F H o.transcript o.aliceKey) =
      (unif (IdealSecrets n h)).ex fun ω => (unif (Choices n h)).ex fun choices =>
        let m := aliceMessages ω.secrets choices
        (unif (Hash n)).ex fun J => (unif (Ciphertexts n h)).ex fun c => (unif (Output n)).ex fun K =>
          F (programmed ω.secrets m c J K) (.ofParts m c) K := by
  simp only [ideal, Law.bind_eq, Law.pure_eq, Law.ex_bind, Law.ex_pure]
  refine (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun ω => (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun choices => ?_))
  rw [ex_programmed hn hh ω.secrets (aliceMessages ω.secrets choices)]
  simp only [outcome_programmed hn hh]

end SmallMemory
