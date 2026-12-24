import WorstCaseLpn.Background.Reductions
import WorstCaseLpn.Blocks.Basic
import WorstCaseLpn.Shares.Simulation
import WorstCaseLpn.Votes.Circuit
import Shared.Cryptography.Noise.Elimination

/-! # The evaluator (Lemma 7.3)

For every voter, the message has noisy equations for the difference between its share and that of its gate. Whoever holds the
shares of the voters thus gets many noisy copies of the same equations for the gate's share, removes the noise by majority, and
solves. -/

noncomputable section
namespace WorstCaseLpn.Shares
open Complexity Cryptography Finset Matrix

/-- The places of the message: an equation of a gate's block, and a voter. -/
abbrev Ballot (K : Type) (B N : ℕ) : Type := (Fin B × Fin N) × K

variable {I K : Type} [Fintype I] [Fintype K] {B N : ℕ}

section
variable (C : VoteCircuit I K B) (M : Blocks N B)

/-- **Equation (7.1),** without the noise. -/
def message (Φ : Wire I B → Str N) : Ballot K B N → F2 :=
  fun p => (M (some p.1.1) *ᵥ (Φ (.inr p.1.1) + share Φ (C p.1.1 p.2))) p.1.2

variable (msg : Ballot K B N → F2) (input : I → Str N)

/-- The share of the gate `g`, from the shares `Φ` of the earlier wires. -/
def tally (Φ : Wire I B → Str N) (g : Fin B) : Str N :=
  Noise.generalizedInverse (M (some g)) *ᵥ fun i => majority fun t => msg ((g, i), t) + (M (some g) *ᵥ share Φ (C g t)) i

/-- After `n + 1` rounds, the shares of the inputs and of the first `n` gates are right. -/
def rounds : ℕ → Wire I B → Str N
  | 0 => 0
  | n + 1 => Sum.elim input (tally C M msg (rounds n))

/-- The evaluator's shares of all wires. -/
def recover : Wire I B → Str N := rounds C M msg input (B + 1)

variable {C M} {ν : Ballot K B N → F2}

/-- A gate's share depends only on those of the earlier wires. -/
private theorem tally_congr (acyclic : Acyclic C) (msg : Ballot K B N → F2) {Φ Φ' : Wire I B → Str N} {g : Fin B}
    (inputs : ∀ o, Φ' (.inl o) = Φ (.inl o)) (earlier : ∀ g' < g, Φ' (.inr g') = Φ (.inr g')) :
    tally C M msg Φ' g = tally C M msg Φ g := by
  have voter (t : K) : share Φ' (C g t) = share Φ (C g t) := funext fun i => sum_congr rfl <| by
    rintro (o | g') -
    · simp [inputs]
    · rcases lt_or_ge g' g with before | after
      exacts [by simp [earlier g' before], by simp [acyclic g t g' after]]
  simp only [tally, voter]

theorem tally_message (acyclic : Acyclic C) (invertible : ∀ g, IsUnit (M g)) (outvoted : ∀ j, Minority fun t => ν (j, t))
    {Φ Φ' : Wire I B → Str N} {g : Fin B} (inputs : ∀ o, Φ' (.inl o) = Φ (.inl o))
    (earlier : ∀ g' < g, Φ' (.inr g') = Φ (.inr g')) : tally C M (message C M Φ + ν) Φ' g = Φ (.inr g) := by
  have copy (i : Fin N) (t : K) : (message C M Φ + ν) ((g, i), t) + (M (some g) *ᵥ share Φ (C g t)) i =
      (M (some g) *ᵥ Φ (.inr g)) i + ν ((g, i), t) := by
    simp only [message, mulVec_add, Pi.add_apply]
    rw [add_right_comm, LinearBits.add_add_cancel_right]
  rw [tally_congr acyclic _ inputs earlier]
  simp only [tally, copy, (outvoted _).majority_eq]
  exact Noise.generalizedInverse_mulVec (fun s zero => mulVec_injective_of_isUnit (invertible g) (by rw [zero, mulVec_zero])) _

/-- Each round settles one more gate, so further rounds change nothing, whatever the message. -/
theorem rounds_eq_recover (acyclic : Acyclic C) (msg : Ballot K B N → F2) (input : I → Str N) {n : ℕ} (more : B ≤ n) :
    rounds C M msg input (n + 1) = recover C M msg input := by
  have inputs (a : ℕ) (o : I) : rounds C M msg input (a + 1) (.inl o) = input o := rfl
  have gates (a : ℕ) (g : Fin B) : rounds C M msg input (a + 1) (.inr g) = tally C M msg (rounds C M msg input a) g := rfl
  have settled (k : ℕ) : ∀ g : Fin B, g < k → ∀ a b, k ≤ a → k ≤ b →
      rounds C M msg input (a + 1) (.inr g) = rounds C M msg input (b + 1) (.inr g) := by
    induction k with
    | zero => omega
    | succ k ih =>
      intro g _ a b ha hb
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one.2 (k.succ_pos.trans_le ha)
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one.2 (k.succ_pos.trans_le hb)
      exact (gates _ g).trans <| (tally_congr acyclic msg (fun o => (inputs a o).trans (inputs b o).symm)
        fun g' _ => ih g' (by omega) a b (by omega) (by omega)).trans (gates _ g).symm
  funext o
  rcases o with o | g
  exacts [(inputs n o).trans (inputs B o).symm, settled B g g.2 n B more le_rfl]

/-- **Lemma 7.3.** From the shares of the inputs and the message, the evaluator gets the shares of all wires. -/
theorem recovery (acyclic : Acyclic C) (invertible : ∀ g, IsUnit (M g)) (outvoted : ∀ j, Minority fun t => ν (j, t))
    (Φ : Wire I B → Str N) : recover C M (message C M Φ + ν) (fun o => Φ (.inl o)) = Φ := by
  have gates (n : ℕ) :
      ∀ g : Fin B, g < n → rounds C M (message C M Φ + ν) (fun o => Φ (.inl o)) (n + 1) (.inr g) = Φ (.inr g) := by
    induction n with
    | zero => omega
    | succ n ih => exact fun g _ => tally_message acyclic invertible outvoted (fun _ => rfl) fun g' _ => ih g' (by omega)
  funext o
  rcases o with o | g
  exacts [rfl, gates B g g.2]

end

/-! ## The size of the evaluator

Its arguments are among the inputs `X` of a circuit, and `L` is a bound on all the parameters. -/

variable {X : Type} [Bits X] {C : X → VoteCircuit I K B} {M : X → Blocks N B} {msg : X → Ballot K B N → F2} {L : ℕ}
  (two : 2 ≤ L) (hI : Fintype.card I ≤ L) (hK : Fintype.card K ≤ L) (hB : B ≤ L) (hN : N ≤ L)
  (hC : HasCirc C 0) (hM : HasCirc M 0) (hmsg : HasCirc msg 0)
include two hI hK hB hN hC hM hmsg

theorem hasCirc_tally {Φ : X → Wire I B → Str N} (hΦ : HasCirc Φ 0) (g : Fin B) (i : Fin N) :
    HasCirc (fun x => tally (C x) (M x) (msg x) (Φ x) g i) (L ^ 12) := by
  have block := hasCirc_apply hM (some g)
  have inverse := (Noise.hasCirc_generalizedInverse (ι := Fin N) (κ := Fin N) (n := L) ringCirc_F2
    (IsProj.id.op (fun a _ => a⁻¹) IsProj.id) (by simpa) (by simpa)).comp block
  have voter (t : K) (l : Fin N) :=
    hasCirc_sum_mul (hasCirc_apply (hasCirc_apply (hasCirc_apply hC g) t)) fun o => hasCirc_apply (hasCirc_apply hΦ o) l
  have copy (j : Fin N) (t : K) := (hasCirc_apply hmsg ((g, j), t)).op (· + ·) (hasCirc_sum_mul (hasCirc_entry block j) (voter t))
  refine (hasCirc_sum_mul (hasCirc_entry inverse i) fun j => hasCirc_majority_of (copy j) hK).mono ?_
  simp only [Fintype.card_sum, Fintype.card_fin]
  monomial_bound two

theorem hasCirc_recover {input : X → I → Str N} (hinput : HasCirc input 0) :
    HasCirc (fun x => recover (C x) (M x) (msg x) (input x)) (L ^ 20) := by
  have old : IsProj fun x : X × (Wire I B → Str N) => x.1 := IsProj.id.fst
  have round : HasCirc (fun x : X × (Wire I B → Str N) => Sum.elim (input x.1) (tally (C x.1) (M x.1) (msg x.1) x.2))
      (Fintype.card (Wire I B) * (Fintype.card (Fin N) * L ^ 12)) := .pi_const fun
    | .inl o => ((hasCirc_apply hinput o).comp_proj old).mono (Nat.zero_le _)
    | .inr g => .pi_const
      (hasCirc_tally two hI hK hB hN (hC.comp_proj old) (hM.comp_proj old) (hmsg.comp_proj old) IsProj.id.snd.hasCirc g)
  refine (HasCirc.iterate (t := 0) (n := B + 1) (st := fun n x => rounds (C x) (M x) (msg x) (input x) n) (IsProj.const 0).hasCirc
    (fun _ _ => round) fun _ _ _ => rfl).mono ?_
  simp only [Fintype.card_sum, Fintype.card_fin]
  monomial_bound two

end WorstCaseLpn.Shares
