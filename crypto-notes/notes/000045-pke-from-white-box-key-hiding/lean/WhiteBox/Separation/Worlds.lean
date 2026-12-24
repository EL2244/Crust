import WhiteBox.Separation.Oracle

/-!
# The two random oracles

First `H` is drawn, which gives `Γ`. Then the helper draws its answers, which may depend on all of `Γ`. Part (a) of Theorem
8.2 holds for every helper whose answers are insensitive to small changes of `Γ`.

Both oracles are random only up to a length `N`, so that all distributions are finite. The bounds hold for all large `N`, and
`Background/Limit` then gives one pair of oracles.
-/

noncomputable section
namespace WhiteBox.Separation
open Complexity Cryptography Filter

variable {Cell : Type}

/-- The oracle `Γ`, and the helper's answers, which are a table of bits in each of its cells. Such pairs carry the product
topology. -/
abbrev Oracles (Cell : Type) : Type := Answers × (Cell → Oracle)

theorem isLocallyConstant_answer (q : Query BitString) : IsLocallyConstant fun w : Oracles Cell => w.1 q :=
  (IsLocallyConstant.iff_continuous _).2 (by fun_prop)

theorem isLocallyConstant_cell (c : Cell) (z : BitString) : IsLocallyConstant fun w : Oracles Cell => w.2 c z :=
  (IsLocallyConstant.iff_continuous _).2 (by fun_prop)

variable [Coded Cell]

/-- A helper fills each of its cells, independently, with a random table of bits. The distribution may also depend on the
number `N` that says how much of `H` is random. -/
structure Helper (Cell : Type) [Coded Cell] where
  answer : ℕ → Cell → Answers → Law Oracle
  insensitive : ∃ K : Cell → ℕ, PBound enc K ∧ ∀ N c, Insensitive (answer N c) (K c)

open Classical in
/-- A machine asks for one bit of the table in one cell. -/
def breakOracle (B : Cell → Oracle) : Oracle := fun z => ∃ x : Cell × BitString, encode x = z ∧ B x.1 x.2

@[simp] theorem breakOracle_encode {B : Cell → Oracle} {c : Cell} {z : BitString} :
    breakOracle B (encode (c, z)) = B c z := by
  simp [breakOracle, encode_injective.eq_iff]

namespace Helper
variable (h : Helper Cell) {N : ℕ} {Γ : Answers}

/-- The contents of the cells whose codes have length at most `N`. The others are left empty. -/
def law (N : ℕ) (Γ : Answers) : Law (Cell → Oracle) := piOn (upToLength Cell N) (h.answer N · Γ) fun _ => false

theorem ex_law {c : Cell} {ψ : Oracle → ℝ} (short : codeLength c ≤ N) :
    ((h.law N Γ).ex fun B => ψ (B c)) = (h.answer N c Γ).ex ψ :=
  congrArg (·.ex ψ) (piOn_map_of_mem (μ := (h.answer N · Γ)) (mem_upToLength.2 short))

/-- The expectation over both oracles. -/
def mean (N : ℕ) (φ : Answers → (Cell → Oracle) → ℝ) : ℝ := (hashLaw N).ex fun H => (h.law N (gamma H)).ex (φ (gamma H))

/-- The distribution of both oracles. -/
def world (N : ℕ) : Law (Oracles Cell) := (hashLaw N).bind fun H => (h.law N (gamma H)).map (gamma H, ·)

theorem mean_eq_world (φ : Answers → (Cell → Oracle) → ℝ) : h.mean N φ = (h.world N).ex fun w => φ w.1 w.2 := rfl

theorem mean_eq_values (φ : Answers → (Cell → Oracle) → ℝ) :
    h.mean N φ = ((hashLaw N).map values).ex fun V => (h.law N (answersOf (triple V))).ex (φ (answersOf (triple V))) := by
  simp only [mean, gamma_eq, Law.ex_map]

theorem mean_ex {α : Type} (μ : Law α) (φ : Answers → (Cell → Oracle) → α → ℝ) :
    (h.mean N fun Γ B => μ.ex (φ Γ B)) = μ.ex fun a => h.mean N fun Γ B => φ Γ B a :=
  (h.world N).ex_comm μ fun w => φ w.1 w.2

/-- The quantity `φ t` depends on finitely many answers of the oracles, and its expectation is negligible. -/
structure NegligibleOnAverage (φ : ℕ → Answers → (Cell → Oracle) → ℝ) : Prop where
  isLocallyConstant : ∀ t, IsLocallyConstant fun w : Oracles Cell => φ t w.1 w.2
  small : ∃ ε, Negligible ε ∧ ∀ t, ∀ᶠ N in atTop, (h.mean N fun Γ B => |φ t Γ B|) ≤ ε t

/-- Countably many such quantities are all negligible for one pair of oracles. -/
theorem exists_negligible {I : Type} [Countable I] (φ : I → ℕ → Answers → (Cell → Oracle) → ℝ) :
    ∃ H B, ∀ i, h.NegligibleOnAverage (φ i) → Negligible fun t => φ i t (gamma H) B := by
  have continuous : Continuous gamma := continuous_pi fun q =>
    (isLocallyConstant_run (expand q) fun x => (IsLocallyConstant.iff_continuous _).2 (continuous_apply x)).continuous
  obtain ⟨⟨H, B⟩, good⟩ := exists_forall_negligible (I := {i // h.NegligibleOnAverage (φ i)})
    (fun N => (hashLaw N).bind fun H => (h.law N (gamma H)).map (H, ·)) (fun i t w => φ i t (gamma w.1) w.2)
    (fun i t => (i.2.isLocallyConstant t).continuous.comp (continuous.prodMap continuous_id)) fun i => i.2.small
  exact ⟨H, B, fun i hi => good ⟨i, hi⟩⟩

end Helper
end WhiteBox.Separation
