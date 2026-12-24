import TweakableRounds.Sampling.Forward

/-!
# Collision patterns (Section 8.1)

A pattern records one collision in each of the `r` rounds. The query `j`, running backward, supplies those above a round `c`. A
query `d`, running forward, supplies those below `c`. The type of the pattern says how the two are linked in round `c`.
-/

noncomputable section
namespace TweakableRounds
open Finset Equiv Setting

/-- The types of Table 2. For the last two, `forward` says whether the left entry of `d` is a forward or an adapted entry. -/
inductive PatternType
  /-- Type 1: `d` is `j` or one of its partners, and `j` collides once more, with `e`. -/
  | collides
  /-- Types 2a and 2f: `e`, which is `j` or one of its partners, falls into a left entry of `d`. -/
  | falls (forward : Bool)
  /-- Types 3a and 3f: a new query `e` shares one block with `j`, and falls into a left entry of `d` with another. -/
  | bridges (forward : Bool)
  deriving DecidableEq, Fintype

/-- Whether the pattern uses a forward entry of `d`, in which case `d` is not followed backward. -/
def PatternType.forward : PatternType → Bool
  | collides => false
  | falls forward | bridges forward => forward

/-- Definition 8.1. -/
structure Pattern (τ : Setting) where
  j : τ.ι
  c : ℕ
  /-- The query π(i) with which `j` collides in a round `i > c`. -/
  partner : ℕ → τ.ι
  type : PatternType
  (d e : τ.ι)
  /-- The rounds in which `j` restarts. -/
  I : Finset ℕ
  /-- The other queries that start from a uniform state, and not from their ciphertext. -/
  Λ : Finset τ.ι

variable {τ : Setting}

namespace Setting

/-- The inverse S-box of round `i` that has the attacker's entries, and elsewhere the values of the function `f i`. -/
def lookup (τ : Setting) (f : ℕ → τ.X → τ.X) (i : ℕ) (b : τ.X) : τ.X := if b ∈ τ.asked i then (τ.Q i).symm b else f i b

/-- Independent uniform functions, one for each round. -/
def functions (τ : Setting) : Law (ℕ → τ.X → τ.X) := independent (Icc 1 τ.r) fun _ => unif _

/-- The condition Collᵢ(ℓ, ℓ') on the states `v`. A query collides with itself if it is not fresh for the attacker's entries. -/
def Collide (τ : Setting) (v : τ.ι → ℕ → τ.State) (i : ℕ) (ℓ ℓ' : τ.ι) : Prop :=
  if ℓ = ℓ' then ¬Fresh (τ.asked i) (v ℓ i) else Hits (blocks (v ℓ' i)) (v ℓ i) ∧ (τ.t ℓ, v ℓ i) ≠ (τ.t ℓ', v ℓ' i)

end Setting

namespace Pattern

variable (P : Pattern τ)

/-- `j` and its partners. -/
def J₀ : Finset τ.ι := insert P.j ((Ioc P.c τ.r).image P.partner)

/-- The queries that are followed backward to round `c`. -/
def J : Finset τ.ι := if P.type.forward then insert P.e P.J₀ else insert P.d (insert P.e P.J₀)

/-- The restrictions of Table 2, with `d ≠ e` required for the types 2f and 3f as well. -/
def Restriction : Prop :=
  match P.type with
  | .collides => P.d ∈ P.J₀
  | .falls _ => P.e ∈ P.J₀ ∧ P.d ≠ P.e
  | .bridges _ => P.e ∉ P.J₀ ∧ P.d ≠ P.e ∧ P.e ∈ P.Λ

/-- The conditions of Definition 8.1. -/
structure Valid : Prop where
  one_le_c : 1 ≤ P.c
  c_le : P.c ≤ τ.r
  partner_eq : ∀ i, i ∉ Ioc P.c τ.r → P.partner i = P.j
  I_subset : P.I ⊆ Icc P.c τ.r
  Λ_subset : P.Λ ⊆ P.J.erase P.j
  restriction : P.Restriction

/-- The round s(ℓ) from which `ℓ` is followed. For `ℓ ∈ Λ` it is the highest round in which the pattern uses `ℓ`. -/
def start (ℓ : τ.ι) : ℕ := if ℓ ∈ P.Λ then max P.c ({i ∈ Ioc P.c τ.r | P.partner i = ℓ}.sup id) else τ.r

/-- The set Γ of the places where a run starts from a uniform state. -/
def Restarts (ℓ : τ.ι) (i : ℕ) : Prop := ℓ = P.j ∧ i ∈ P.I ∨ ℓ ∈ P.Λ ∧ i = P.start ℓ

instance (ℓ : τ.ι) (i : ℕ) : Decidable (P.Restarts ℓ i) := Classical.dec _

/-- Definition 8.2: the state of `ℓ` in round `i`, when it runs backward through the functions `f` and restarts from `ω`. -/
def assignment (T : τ.Layers) (f : ℕ → τ.X → τ.X) (ω : τ.ι × ℕ → τ.State) (ℓ : τ.ι) (i : ℕ) : τ.State :=
  if P.Restarts ℓ i then ω (ℓ, i)
  else (T i (τ.t ℓ)).symm (if i < τ.r then τ.lookup f (i + 1) ∘ assignment T f ω ℓ (i + 1) else τ.y ℓ)
termination_by τ.r - i

/-- The set `D` of the outputs of the forward entries of `d` in round `c`. -/
def forwardEntries (T : τ.Layers) (S : τ.SBoxes) : Finset τ.X := blocks (τ.output T S P.d P.c) \ τ.asked P.c

/-- The condition in round `c`, from Table 2. -/
def Link (T : τ.Layers) (S : τ.SBoxes) (v : τ.ι → ℕ → τ.State) : Prop :=
  match P.type with
  | .collides => τ.Collide v P.c P.j P.e
  | .falls false => τ.Collide v P.c P.e P.d
  | .falls true => Hits (P.forwardEntries T S) (v P.e P.c)
  | .bridges forward => ∃ a a', a ≠ a' ∧ v P.e P.c a ∈ blocks (v P.j P.c) ∧
      v P.e P.c a' ∈ if forward then P.forwardEntries T S else blocks (v P.d P.c)

/-- Definition 8.3: the forward phase with `T` and `S`, and the backward states `v`, have all `r` collisions. -/
structure Solution (T : τ.Layers) (S : τ.SBoxes) (v : τ.ι → ℕ → τ.State) : Prop where
  below : P.d ∈ τ.active T S (P.c - 1)
  link : P.Link T S v
  above : ∀ i, P.c < i → i ≤ τ.r → τ.Collide v i P.j (P.partner i)

/-- The probability that the random assignment is a solution, given the forward phase. -/
def chance (T : τ.Layers) (S : τ.SBoxes) : ℝ :=
  τ.functions.ex fun f => τ.restarts.pr fun ω => P.Solution T S (P.assignment T f ω)

/-- The states `v` and `v'` are the same wherever the pattern follows a query. -/
def Same (v v' : τ.ι → ℕ → τ.State) : Prop := ∀ ℓ ∈ P.J, ∀ i, P.c ≤ i → i ≤ P.start ℓ → v' ℓ i = v ℓ i

/-! ## Basic facts -/

variable {P} {ℓ : τ.ι} {i : ℕ}

theorem mem_J₀ : ℓ ∈ P.J₀ ↔ ℓ = P.j ∨ ∃ i, P.c < i ∧ i ≤ τ.r ∧ P.partner i = ℓ := by simp [J₀, and_assoc]

theorem mem_J : ℓ ∈ P.J ↔ ℓ ∈ P.J₀ ∨ ℓ = P.e ∨ P.type.forward = false ∧ ℓ = P.d := by
  rw [J]
  split_ifs <;> simp only [mem_insert] <;> grind

theorem card_J₀_le : #P.J₀ ≤ τ.r - P.c + 1 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans (by simp)))

theorem card_J_le : #P.J ≤ τ.r - P.c + 3 := by
  have := P.card_J₀_le
  have := card_insert_le P.e P.J₀
  have := card_insert_le P.d (insert P.e P.J₀)
  rw [J]
  split_ifs <;> omega

theorem j_mem_J : P.j ∈ P.J := mem_J.2 (.inl (mem_J₀.2 (.inl rfl)))

theorem le_start_partner (lt : P.c < i) (le : i ≤ τ.r) : i ≤ P.start (P.partner i) := by
  rw [start]
  split_ifs
  exacts [le_max_of_le_right (le_sup (f := id) (by simp [lt, le])), le]

/-- A query in `Λ` starts in round `c`, or in a round where it is the partner. -/
theorem start_cases (hℓ : ℓ ∈ P.Λ) : P.start ℓ = P.c ∨ P.c < P.start ℓ ∧ P.start ℓ ≤ τ.r ∧ P.partner (P.start ℓ) = ℓ := by
  rw [start, ite_eq_left hℓ]
  rcases eq_empty_or_nonempty {i ∈ Ioc P.c τ.r | P.partner i = ℓ} with none | some
  · simp [none]
  · obtain ⟨i, hi, e⟩ := exists_mem_eq_sup _ some id
    simp only [mem_filter, mem_Ioc] at hi
    rw [e, id, max_eq_right hi.1.1.le]
    exact .inr ⟨hi.1.1, hi.1.2, hi.2⟩

namespace Valid

theorem j_notMem (valid : P.Valid) : P.j ∉ P.Λ := fun h => notMem_erase _ _ (valid.Λ_subset h)

theorem start_j (valid : P.Valid) : P.start P.j = τ.r := ite_eq_right valid.j_notMem

theorem c_le_start (valid : P.Valid) (ℓ : τ.ι) : P.c ≤ P.start ℓ := by
  rw [start]
  split_ifs
  exacts [le_max_left _ _, valid.c_le]

theorem start_le (valid : P.Valid) (ℓ : τ.ι) : P.start ℓ ≤ τ.r := by
  by_cases hℓ : ℓ ∈ P.Λ
  · exact (start_cases hℓ).elim (fun e => e.trans_le valid.c_le) fun h => h.2.1
  · exact (ite_eq_right hℓ).le

end Valid

/-- Only the states that are followed matter. -/
theorem Solution.of_same {T : τ.Layers} {S : τ.SBoxes} {v v' : τ.ι → ℕ → τ.State} (solution : P.Solution T S v)
    (valid : P.Valid) (same : P.Same v v') : P.Solution T S v' where
  below := solution.below
  link := by
    have at_c {ℓ} (hℓ : ℓ ∈ P.J) := same ℓ hℓ P.c le_rfl (valid.c_le_start ℓ)
    have d (h : P.type.forward = false) := at_c (mem_J.2 (.inr (.inr ⟨h, rfl⟩)))
    have link := solution.link
    rcases e : P.type with _ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      simpa [Link, Collide, e, at_c j_mem_J, at_c (mem_J.2 (.inr (.inl rfl))), d, PatternType.forward] using link
  above i lt le := by
    simpa only [Collide, same _ j_mem_J i lt.le (valid.start_j ▸ le),
      same _ (mem_J.2 (.inl (mem_J₀.2 (.inr ⟨i, lt, le, rfl⟩)))) i lt.le (le_start_partner lt le)] using solution.above i lt le

end Pattern
end TweakableRounds
