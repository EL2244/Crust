import NashFromLpn.Search.Codes
import Shared.Probability.Basic

/-!
# Using a solver in a reduction

A reduction writes down an instance, runs the solver on it, and takes what it needs from the answer. The first and the last of
these steps take polynomial time, so all three fit into one circuit.
-/

noncomputable section
namespace NashFromLpn
open Complexity Cryptography

variable {X : Type} [Coded X] {Y : X → Type} [∀ x, Coded (Y x)]

namespace HardToSolve
variable {Solves : ∀ x, Y x → Prop} {μ : Law X} {S S' : ℕ} {ε ε' : ℝ}

theorem mono (hard : HardToSolve Solves μ S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : HardToSolve Solves μ S' ε' := by
  intro n A small
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hS
  have free : IsProj fun u : Fin S' → Bool => Fin.append u fun _ : Fin k => false := IsProj.id.append (.const _)
  refine (μ.pr_mono fun x ⟨y, solves, begins⟩ => ⟨y, solves, ?_⟩).trans ((hard n _ ((free.comp_circ small).mono hS)).trans hε)
  rw [List.ofFn_fin_append]
  exact begins.trans (List.prefix_append ..)

/-- An event is rare if a small circuit writes down a solution whenever it happens. -/
theorem pr_le (hard : HardToSolve Solves μ S ε) {n : ℕ} {A : (Fin n → Bool) → Fin S → Bool} (small : HasCirc A S) {E : X → Prop}
    (writes : ∀ x ∈ μ.support, E x → ∃ y, Solves x y ∧ codeLength y ≤ S ∧ A (padded n x) = padded S y) : μ.pr E ≤ ε := by
  refine (μ.pr_mono_support fun x possible happens => ?_).trans (hard n A small)
  obtain ⟨y, solves, fits, eq⟩ := writes x possible happens
  exact ⟨y, solves, eq ▸ prefix_padded fits⟩

end HardToSolve

variable {α : Type} {e : α → Tree} {V W : α → Type} [∀ a, Bits (V a)] [∀ a, Coded (V a)] [∀ a, Coded (Idx (V a))]
  [∀ a, Bits (W a)] [∀ a, Coded (W a)] [∀ a, Coded (Idx (W a))] [∀ a, AddCommGroup (W a)] [∀ a, LinearBits (W a)]

/-- Let `f` make an instance out of a string `v`, and let `g` take a string out of an answer. Then every solver gives a circuit,
larger only by a polynomial, that reads `v` and applies `g` to the solver's answer. -/
theorem exists_solver_circuit {f : ∀ a, V a → X} {g : ∀ a v, Y (f a v) → W a} (hV : PSpace e V) (hW : PSpace e W)
    (hf : PTime (ext e V) fun p => f p.1 p.2) (hg : PTime (ext (ext e V) fun p => Y (f p.1 p.2)) fun q => g q.1.1 q.1.2 q.2) :
    ∃ (B : α → ℕ) (c : ℕ), PBound e B ∧ ∀ a n S (A : (Fin n → Bool) → Fin S → Bool), HasCirc A S →
      ∃ C : V a → W a, HasCirc C ((B a + S) ^ c) ∧ ∀ v y, encode y <+: List.ofFn (A (padded n (f a v))) → C v = g a v y := by
  obtain ⟨s, hs, -, writing⟩ := exists_writing_circuit (input := fun _ v => v) (output := f) hV hf
  -- The last step is given `v` and `S` bits that begin with the code of an answer.
  let Case (p : Σ _ : α, ℕ) := Σ i : V p.1 × (Fin p.2 → Bool), {y : Y (f p.1 i.1) // encode y <+: List.ofFn i.2}
  have input : PTime (told (ext e fun _ => ℕ) fun p (ω : Case p) => ω.1) fun q => q.2.1 := PTree.self.snd
  obtain ⟨t, ht, reading⟩ := exists_promise_circuit (e := ext e fun _ => ℕ) (input := fun p (ω : Case p) => ω.1)
    (output := fun p ω => g p.1 ω.1.1 ω.2.1) ((hV.pull _ ptree_ext).prod (.arrow (.fin .var) (.const Bool))) (hW.pull _ ptree_ext)
    (hg.pull (fun q : Σ p, Case p => ⟨⟨q.1.1, q.2.1.1⟩, q.2.2.1⟩)
      ((PTree.self.fst.fst.node input.fst).node (ptime_of_prefix input.snd fun q => q.2.2.2)))
  have bound : PTime (fun p : Σ _ : α, ℕ => enc ((e p.1).size + 2 + p.2)) fun p => (e p.1).size + 2 + p.2 := PTree.self
  obtain ⟨c, le⟩ := (((PTime.var.pbound.add (hs.pull _ ptree_ext)).add ht).pull_of_size id <|
    (bound.pbound.add bound.pbound).of_le fun p => by simp only [ext, Tree.size, size_enc_nat, id]; omega).exists_le_pow
      fun _ => by omega
  refine ⟨_, c, PBound.size.add (.const 2), fun a n S A small => ?_⟩
  obtain ⟨write, small_write, writes⟩ := writing a n
  obtain ⟨read, small_read, reads⟩ := reading ⟨a, S⟩
  refine ⟨fun v => read (v, A (write v)), ((small.comp small_write).share small_read).mono (le ⟨a, S⟩), fun v y begins => ?_⟩
  exact (congrArg (fun u => read (v, A u)) (writes v)).trans (reads ⟨(v, _), y, begins⟩)

end NashFromLpn
