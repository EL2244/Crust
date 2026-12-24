import Foundations.Prob.Hiding
import ThreeXors.PublicKeys.Encryption.SchemesAndEncapsulations

/-! # Sharing a message among several schemes

Each scheme encrypts a uniform bit, and the sum of these bits is a one-time pad for the message. The result is correct
if all the schemes are, and it hides the message if one of them does. -/

noncomputable section
namespace LearningDnf.Juntas
open Pke Finset
open Pke.Cca (System)

variable {ι Ω PK R C : Type} [Fintype ι]

def combine (E : ι → System Ω PK R F2 C) : System (ι → Ω) (ι → PK) ((ι → F2) × (ι → R)) F2 (F2 × (ι → C)) where
  key ω i := (E i).key (ω i)
  enc key μ r := (μ + ∑ i, r.1 i, fun i => (E i).enc (key i) (r.1 i) (r.2 i))
  dec ω c := (1, c.1 + ∑ i, ((E i).dec (ω i) (c.2 i)).2)

variable [Finite Ω] [Nonempty Ω]

theorem combine_correct {E : ι → System Ω PK R F2 C} {δ : ℝ} (h : ∀ i, (E i).Correct δ) :
    (combine E).Correct (Fintype.card ι * δ) := by
  let Bad (i : ι) (ω : Ω) := ∃ m r, (E i).dec ω ((E i).enc ((E i).key ω) m r) ≠ (1, m)
  have rare (i : ι) : ((unif (ι → Ω)).pr fun ω => Bad i (ω i)) ≤ δ := by
    rw [← pr_law (fun ω : ι → Ω => ω i) (Bad i), law_apply]
    exact h i
  refine le_trans (Law.pr_mono _ fun ω ⟨μ, r, wrong⟩ => ?_) (Law.pr_exists_le_card_mul_const _ rare)
  by_contra good
  simp only [Bad, not_exists, not_not] at good
  exact wrong (by simp only [combine, good, add_add_cancel_right])

variable [Finite R] [Nonempty R] [Bits PK] [Bits C] {s : ℕ} {ε : ℝ}

/-- What an eavesdropper sees: the public key and an encryption of μ. -/
def view (E : System Ω PK R F2 C) (μ : F2) (p : Ω × R) : PK × C := (E.key p.1, E.enc (E.key p.1) μ p.2)

/-- Security against chosen plaintexts. -/
def Hides (E : System Ω PK R F2 C) (s : ℕ) (ε : ℝ) : Prop := law (view E 0) ≈[s, ε] law (view E 1)

/-- An eavesdropper is a chosen-ciphertext attacker who asks no questions. -/
theorem hides_of_secure [DecidableEq C] [Nonempty C] {E : System Ω PK R F2 C} (h : E.Secure s ε) : Hides E s ε := by
  have silent {α β : Type} [Bits α] [Bits β] {A : α → β} (circuit : HasCirc A s) : QueryCirc (fun (_ : C → F2 × F2) => A) s :=
    ⟨circuit.oracleCirc, fun _ _ _ => Classical.arbitrary C, fun _ => (IsProj.const _).hasCirc.oracleCirc, fun _ _ _ _ => rfl⟩
  intro test circuit
  rw [pr_law, pr_law]
  exact h PK (fun _ key => (fun b => if b = 0 then 0 else 1, key)) (fun _ => test)
    (silent ((IsProj.const _).prodMk .id).hasCirc) (silent circuit)

theorem combine_hides {E : ι → System Ω PK R F2 C} {i₀ : ι} (h : Hides (E i₀) s ε) : Hides (combine E) s ε := by
  classical
  let assemble (u : ι → F2) (v : ι → PK × C) : (ι → PK) × F2 × (ι → C) := (fun i => (v i).1, ∑ i, u i, fun i => (v i).2)
  -- Add the message to the bit of scheme i₀. Then it occurs nowhere else.
  have move (μ : F2) : law (view (combine E) μ) = law fun p : (ι → F2) × (ι → Ω × R) =>
      assemble p.1 fun i => view (E i) (p.1 i + if i = i₀ then μ else 0) (p.2 i) := by
    let redraw : (ι → F2) × (ι → Ω × R) ≃ (ι → Ω) × (ι → F2) × (ι → R) :=
      ⟨fun p => (fun i => (p.2 i).1, fun i => p.1 i + if i = i₀ then μ else 0, fun i => (p.2 i).2),
        fun p => (fun i => p.2.1 i + if i = i₀ then μ else 0, fun i => (p.1 i, p.2.2 i)),
        fun p => by simp only [add_add_cancel_right], fun p => by simp only [add_add_cancel_right]⟩
    refine (law_equiv redraw _).symm.trans (law_congr fun p => Prod.ext rfl (Prod.ext ?_ rfl))
    show μ + ∑ i, (p.1 i + if i = i₀ then μ else 0) = ∑ i, p.1 i
    rw [sum_add_distrib, sum_ite_eq' univ i₀, ite_eq_left (mem_univ _), add_comm, add_add_cancel_right]
  rw [Hides, move, move]
  refine Indist.law_prod fun u => ?_
  have each (i : ι) : law (view (E i) (u i + if i = i₀ then 0 else 0)) ≈[s, if i = i₀ then ε else 0]
      law (view (E i) (u i + if i = i₀ then 1 else 0)) := by
    by_cases same : i = i₀
    · simp only [same, ite_true]
      rcases F2.eq_zero_or_one (u i₀) with bit | bit <;> rw [bit]
      exacts [h, Indist.symm h]
    · simpa only [ite_eq_right same] using Indist.refl _
  exact ((Indist.pi each).map_proj (f := assemble u) (by fun_prop)).mono le_rfl (by simp)

end LearningDnf.Juntas
