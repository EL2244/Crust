import WorstCaseLpn.Labels.Clean
import WorstCaseLpn.Masks.Circuit
import WorstCaseLpn.Shares.Recovery

/-! # Labels from shares (Section 3.1, and Step 2 of Section 8.3)

Draw a uniform share for every wire of a circuit of votes. The shares of the inputs are the key. The circuit, the matrices of its
gates and the message are public. From these and the key, the evaluator gets the shares of the outputs, whose coordinates are, up
to noise, the active labels. No seed, mask or secret takes part in this. They appear only in the proof that the key is hidden. -/

noncomputable section
namespace WorstCaseLpn.Labels
open Complexity Cryptography Shares

/-- The circuit, the blocks and the message. -/
abbrev Garbled (I K : Type) (B N : ℕ) (Slot : Type) : Type := MaskCircuit I K B N Slot × Blocks N B × (Ballot K B N → F2)

/-- The shares, heavy noise for the message and the labels, and some more noise for the active labels. -/
abbrev Coins (I K : Type) (B N : ℕ) (Slot : Type) : Type :=
  (Wire I B → Str N) × (Ballot K B N ⊕ Place I N Slot → F2) × (Place I N Slot → F2)

variable {I K Slot Λ : Type} [Fintype I] [Fintype K] [Fintype Slot] [Fintype Λ] {B N L : ℕ} {β γ : ℝ}

def key (Φ : Wire I B → Str N) : I × Fin N → F2 := fun v => Φ (.inl v.1) v.2

/-- The paper's `Φ[ι]`: at the place `ι = ((o, i), s)`, the coordinate `i` of the share of the output. -/
def output (C : MaskCircuit I K B N Slot) (Φ : Wire I B → Str N) : Place I N Slot → F2 := fun ι => share Φ (C.2 ι) ι.1.2

variable (I K Slot B N) in
def coins (β γ : ℝ) : Law (Coins I K B N Slot) := (unif _).prod ((noise _ γ).prod (noise _ β))

/-- The public string, the key and the noisy active labels. -/
def garble (β γ : ℝ) (C : MaskCircuit I K B N Slot) (M : Blocks N B) :
    Law (Garbled I K B N Slot × (I × Fin N → F2) × (Place I N Slot → F2)) :=
  (coins I K Slot B N β γ).map fun (Φ, ν, e) => ((C, M, message C.1 M Φ + ν ∘ Sum.inl), key Φ, output C Φ + ν ∘ Sum.inr + e)

/-- What the key computes. -/
def evaluate : Garbled I K B N Slot × (I × Fin N → F2) → Place I N Slot → F2 :=
  fun ((C, M, msg), c) => output C (recover C.1 M msg fun o i => c (o, i))

/-- With enough voters, every majority is right, and the key computes its labels up to the noise. -/
theorem evaluate_is_mostly_right (β0 : 0 ≤ β) (β1 : β ≤ 1) (γ0 : 0 ≤ γ) (γ1 : γ ≤ 1) {C : MaskCircuit I K B N (Λ × K)}
    {M : Blocks N B} (acyclic : Acyclic C.1) (invertible : ∀ g, IsUnit (M g)) :
    (garble β γ C M).pr (¬MostlyRight evaluate ·) ≤
      (Fintype.card (Fin B × Fin N) + Fintype.card ((I × Fin N) × Λ)) * Real.exp (-((γ * β) ^ 2 * Fintype.card K / 2)) := by
  let errors := (noise (Ballot K B N ⊕ Place I N (Λ × K)) γ).prod (noise (Place I N (Λ × K)) β)
  have gate (j : Fin B × Fin N) : (errors.map fun q t => q.1 (.inl (j, t))) = noise K γ := by
    simp only [errors, Law.prod, Law.bind_map, Law.map_map, Law.map_const]
    exact noise_comp (f := fun t : K => Sum.inl (j, t)) fun _ _ => by simp
  have label (p : (I × Fin N) × Λ) : (errors.map fun q t => q.1 (.inr (p.1, p.2, t)) + q.2 (p.1, p.2, t)) = noise K (γ * β) := by
    rw [← noise_add γ0 γ1 β0 β1,
      ← noise_comp (β := γ) (f := fun t : K => Sum.inr (α := Ballot K B N) (p.1, p.2, t)) fun _ _ => by simp,
      ← noise_comp (β := β) (f := fun t : K => (p.1, p.2, t)) fun _ _ => by simp]
    rfl
  have gates := errors.pr_exists_le_card_mul_const (E := fun j q => ¬Minority fun t => q.1 (.inl (j, t)))
    (p := Real.exp (-((γ * β) ^ 2 * Fintype.card K / 2))) fun j =>
      (gate j ▸ pr_not_minority γ0 γ1).trans (by gcongr; exact mul_le_of_le_one_right γ0 β1)
  have labels := errors.pr_exists_le_card_mul_const
    (E := fun (p : (I × Fin N) × Λ) q => ¬Minority fun t => q.1 (.inr (p.1, p.2, t)) + q.2 (p.1, p.2, t)) fun p =>
      (label p ▸ pr_not_minority (mul_nonneg γ0 β0) ((mul_le_of_le_one_right γ0 β1).trans γ1) :)
  rw [garble, coins, Law.pr_map, Law.pr_prod, add_mul]
  refine Law.ex_le_const _ fun Φ => (errors.pr_le_add fun ⟨ν, e⟩ wrong => ?_).trans (add_le_add gates labels)
  by_contra outvoted
  simp only [not_or, not_exists, not_not] at outvoted
  refine wrong fun v l => ?_
  simpa only [evaluate, key, recovery (ν := ν ∘ Sum.inl) acyclic invertible outvoted.1, Pi.add_apply, Function.comp_apply,
    add_assoc _ _ (e _), LinearBits.add_add_cancel_middle] using outvoted.2 (v, l)

/-- `L` is a bound on all the parameters. -/
structure Fits (I K : Type) [Fintype I] [Fintype K] (B N : ℕ) (Slot : Type) [Fintype Slot] (L : ℕ) : Prop where
  two : 2 ≤ L
  inputs : Fintype.card I ≤ L
  voters : Fintype.card K ≤ L
  gates : B ≤ L
  unknowns : N ≤ L
  slots : Fintype.card Slot ≤ L

/-- Bounds an expression in the parameters and in lengths of strings by a power of `L`. -/
scoped macro "size_bound " fits:term : tactic => `(tactic| (
  have ⟨two, _, _, _, _, _⟩ := $fits
  try simp only [len_prod, len_fun, len_matrix, len_F2, Fintype.card_prod, Fintype.card_sum, Fintype.card_option,
    Fintype.card_fin, ZMod.card]
  monomial_bound two))

theorem hasCirc_evaluate (fits : Fits I K B N Slot L) :
    HasCirc (evaluate : Garbled I K B N Slot × (I × Fin N → F2) → Place I N Slot → F2) (L ^ 28) := by
  have input : IsProj fun q : Garbled I K B N Slot × (I × Fin N → F2) => q := .id
  have shares := hasCirc_recover fits.two fits.inputs fits.voters fits.gates fits.unknowns input.fst.fst.fst.hasCirc
    input.fst.snd.fst.hasCirc input.fst.snd.snd.hasCirc (input := fun q o i => q.2 (o, i)) (IsProj.hasCirc (by fun_prop))
  have outputs (ι : Place I N Slot) := hasCirc_sum_mul (s := 0) (hasCirc_apply (hasCirc_apply input.fst.fst.snd.hasCirc ι))
    fun o => hasCirc_apply (hasCirc_apply shares o) ι.1.2
  exact (HasCirc.pi_const outputs).mono (by size_bound fits)

end WorstCaseLpn.Labels
