import WorstCaseLpn.Votes.Gates
import WorstCaseLpn.Votes.Program

/-! # Running a branching program with votes (Lemma 6.2, "The transition")

The large votes do not multiply two arbitrary wires. They multiply by one bit of the seed, and they need the products of the
other factor with all the input wires. This is enough to run a branching program. For each state, we keep the products of the
input wires with the test whether the program is in that state. These are the paper's wires `V`. A step multiplies them by the
bit that it reads, and takes sums. -/

noncomputable section
namespace WorstCaseLpn.Votes
open Complexity Cryptography Finset

variable {X W I K Y Y' Ω : Type} [Bits X] [Fintype K] {r m n : ℕ} {encode : W → I → F2} {h : X × W → Y}

/-- The products of `g` with the input wires. -/
def products (encode : W → I → F2) (g : X × W → F2) : Set (X × W → F2) := Set.range fun o x => g x * encode x.2 o

/-- The value `h` costs `n` votes. From the products of any `g` with the input wires, so many votes lead to the same products
with every test of `h` as a further factor. -/
def Costs (K : Type) [Fintype K] (r : ℕ) (encode : W → I → F2) (h : X × W → Y) (n : ℕ) : Prop :=
  ∀ g, Yields K r (products encode g) n (⋃ test : Y → F2, products encode fun x => g x * test (h x))

namespace Costs

theorem mono (costs : Costs K r encode h m) (more : m ≤ n) : Costs K r encode h n := fun g => (costs g).more_votes more

theorem comp (costs : Costs K r encode h n) (φ : Y → Y') : Costs K r encode (fun x => φ (h x)) n := fun g =>
  (costs g).fewer_results (Set.iUnion_subset fun test _ mem => Set.mem_iUnion.2 ⟨fun y => test (φ y), mem⟩)

theorem const (y : Y) : Costs K r encode (fun _ : X × W => y) n := fun g => .sums <| Set.iUnion_subset fun test =>
  Set.range_subset_iff.2 fun o => mem_span_of_sum (fun _ : Unit => test y) _ (fun _ => ⟨o, rfl⟩) fun x => by
    rw [Fintype.sum_unique]
    ring

/-- To multiply by a public bit, let it switch a vote whose voters are all the same wire. -/
theorem public_bit [Fintype I] (pos : 0 < r) (i : Idx X) : Costs K r encode (fun x : X × W => bit i x.1) (Fintype.card I) := by
  intro g
  have switched (o : I) : Yields K r (products encode g) 1 {fun x => bit i x.1 * (g x * encode x.2 o)} :=
    .vote (bit i) (fun _ x => g x * encode x.2 o) (IsProj.id.bit i) (fun _ => ⟨o, rfl⟩) fun _ => by simpa using pos
  have old_and_new := (Yields.of_subset (n := 0) subset_rfl).union (.iUnion switched)
  refine (old_and_new.more_votes (by simp)).then_sums (Set.iUnion_subset fun test => Set.range_subset_iff.2 fun o => ?_)
  -- Every test of one bit is affine.
  refine mem_span_of_sum ![test 0, test 0 + test 1] ![fun x => g x * encode x.2 o, fun x => bit i x.1 * (g x * encode x.2 o)]
    (Fin.forall_fin_two.2 ⟨.inl ⟨o, rfl⟩, .inr (Set.mem_iUnion.2 ⟨o, rfl⟩)⟩) fun x => ?_
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, F2.apply_eq test (bit i x.1)]
  ring

/-- **The transition.** The value `h` is evaluated once for each state that the program could be in. -/
theorem pair [Fintype Ω] {state : X × W → Ω} (first : Costs K r encode state m) (second : Costs K r encode h n) :
    Costs K r encode (fun x => (state x, h x)) (m + Fintype.card Ω * n) := by
  classical
  intro g
  have branch (π : Ω) := (second fun x => g x * if state x = π then 1 else 0).more_wires
    (Set.subset_iUnion (fun test : Ω → F2 => products encode fun x => g x * test (state x)) (if · = π then 1 else 0))
  refine ((first g).trans (.iUnion branch)).then_sums (Set.iUnion_subset fun test => Set.range_subset_iff.2 fun o => ?_)
  -- A test of the pair is the sum, over the states `π`, of a test of `h` in the branch of `π`.
  exact mem_span_of_sum (fun _ : Ω => 1) _
    (fun π => Set.mem_iUnion.2 ⟨π, Set.mem_iUnion.2 ⟨fun y => test (π, y), o, rfl⟩⟩) fun x => by simp

/-- A branching program costs its length times its width times the cost of what a step reads. -/
theorem run [Fintype Ω] {Λ : ℕ} (start : Ω) (step : Fin Λ → Ω → Y → Ω) {read : Fin Λ → X × W → Y}
    (reads : ∀ j, Costs K r encode (read j) n) :
    Costs K r encode (fun x => Fin.foldl Λ (fun state j => step j state (read j x)) start) (Λ * (Fintype.card Ω * n)) := by
  induction Λ with
  | zero => simpa only [Fin.foldl_zero] using const start
  | succ Λ ih =>
    simp only [Fin.foldl_succ_last, add_one_mul Λ]
    exact ((ih (fun j => step j.castSucc) fun j => reads j.castSucc).pair (reads (Fin.last Λ))).comp
      fun p => step (Fin.last Λ) p.1 p.2

/-- If every bit costs `n` votes, then a program costs its size times `n`. -/
theorem program [Bits W] {f : X × W → F2} {size : ℕ} (program : HasProgram f size)
    (bits : ∀ i : Idx (X × W), Costs K r encode (bit i) n) : Costs K r encode f (size * n) := by
  induction program with
  | bit i => exact (bits i).mono (one_mul n).ge
  | run start step accept _ small reads =>
    refine ((run start step reads).comp accept).mono ?_
    simpa only [Fintype.card_fin, mul_assoc] using Nat.mul_le_mul_right n small

end Costs

/-- Lemma 6.2 holds for every encoding in which the bits of the seed are cheap. -/
theorem compiles_of_seed_bits [Fintype I] {cost : ℕ} {encode : Str n → I → F2} (pos : 0 < r) (short : Fintype.card I ≤ cost)
    (nonzero : ∀ w, ∃ o, encode w o = 1)
    (seed_bits : ∀ (X : Type) [Bits X] p, Costs K r encode (fun x : X × Str n => x.2 p) cost) : Compiles I K r n cost := by
  refine ⟨encode, nonzero, fun X _ m size B Z programs enough => ?_⟩
  have bits : ∀ i : Idx (X × Str n), Costs K r encode (bit i) cost
    | .inl i => (Costs.public_bit pos i).mono short
    | .inr i => seed_bits X i.1
  have votes := (Yields.iUnion fun s => Costs.program (programs s) bits 1).more_votes (n := B)
    (by simpa only [Fintype.card_fin, mul_assoc] using enough)
  have circuit := votes.add_gates pos (.inputs (encode := encode)) (by simp [products])
  rw [zero_add] at circuit
  obtain ⟨C, gates, wiring, acyclic, unanimous, wires⟩ := circuit
  choose out value using fun o s => wires _ (.inr (Set.mem_iUnion.2 ⟨s, Set.mem_iUnion.2 ⟨id, o, rfl⟩⟩))
  exact ⟨C, out, wiring, fun χ => ⟨acyclic χ, fun w =>
    ⟨gates (χ, w), unanimous (χ, w), fun o s => (value o s (χ, w)).trans (by simp [mul_comm])⟩⟩⟩

end WorstCaseLpn.Votes
