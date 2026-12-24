import CliqueCounting.Model
import Shared.Complexity.WordRAM.Fast.Machine
import Shared.LinearAlgebra.GrowthTactic

/-!
# The second model: time on a word RAM

The entries of the tables are integers. The shared library's rules for running time see to it that they have `O(log n)` bits.
-/

namespace CliqueCounting

open Complexity Complexity.WordRAM Finset
open scoped Classical

variable {α : ℝ}

/-- A word RAM with an input from `Input n`, and time `n ^ α` up to logarithmic factors. -/
def Model.wordRAM (α : ℝ) (Input : ℕ → Type) [∀ n, Stored (Input n)] : Model α fun n => Input n → ℤ where
  Has f := Lookup (fun a : Σ n, Input n => time α a.1) fun a i => f a.1 i a.2
  has_one := .const (.const 1)
  has_op o hf hg := (hf.pair hg).map fun h => by
    cases o
    exacts [h.fst.addInt h.snd, h.fst.subInt h.snd, h.fst.mulInt h.snd]
  has_rearranged {_ _ _ _ _ φ} hf hφ := (hf.option.comp hφ.weaken).map fun h =>
    (h.optionGetD (.const 0)).congr fun _ => by dsimp only; cases φ _ _ <;> rfl
  has_sum hI hJ rows entries h :=
    have within {N : ℕ → ℕ} (h : IsBigOPow (fun n => N n) α) : Within (fun a : Σ n, Input n => time α a.1) fun a => N a.1 :=
      fun k => (h.within k).imp fun _ h a B admits => h a.1 B ⟨admits.two, admits.fits.1, admits.time⟩
    (h.intSum hI.weaken hJ.weaken (within rows) (within entries)).congr fun _ _ => Finset.sum_apply ..

theorem Model.wordRAM_has {Input I : ℕ → Type} [∀ n, Stored (Input n)] [∀ n, Stored (I n)] {f : ∀ n, I n → Input n → ℤ} :
    (wordRAM α Input).Has f ↔ Lookup (fun a : Σ n, Input n => time α a.1) fun a i => f a.1 i a.2 := .rfl

/-! ## Graphs as inputs -/

noncomputable instance {n : ℕ} : Stored (SimpleGraph (Fin n)) := .comap graphInput

/-- The word RAM whose input is a graph. -/
noncomputable abbrev onGraphs (α : ℝ) := Model.wordRAM α fun n => SimpleGraph (Fin n)

theorem length_graphInput {n : ℕ} (G : SimpleGraph (Fin n)) : (graphInput G).length = n * n + 1 := by
  simp [graphInput, Function.comp_def, List.sum_ofFn]

private theorem input_le_time (hα : 2 ≤ α) (n : ℕ) : n * n + 1 ≤ time α n := by
  obtain rfl | pos := n.eq_zero_or_pos
  · exact Nat.succ_pos _
  have := (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 pos) hα).trans (Nat.le_ceil _)
  rw [Real.rpow_two, sq] at this
  exact Nat.succ_le_succ (by exact_mod_cast this)

private theorem time_le_pow (hα : 0 < α) {n B : ℕ} (lt : n + 1 < B) : time α n ≤ B ^ ⌈α⌉₊ := by
  refine lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.pow_lt_pow_left lt (Nat.ceil_pos.2 hα).ne')
  calc (n : ℝ) ^ α ≤ (n + 1 : ℝ) ^ α := by gcongr; simp
    _ ≤ _ := by simpa using Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left n.cast_nonneg) (Nat.le_ceil α)

theorem getElem?_graphInput {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (graphInput G)[u * n + v.val + 1]? = some (G.adjMatrix ℕ u v) := by
  have entry (u v : Fin n) (lt) : finProdFinEquiv.symm (⟨u * n + v, lt⟩ : Fin (n * n)) = (u, v) :=
    finProdFinEquiv.symm_apply_eq.2 (Fin.ext (by simp [mul_comm, add_comm]))
  have rows := List.ofFn_mul fun t : Fin (n * n) => G.adjMatrix ℕ (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  simp only [entry] at rows
  rw [graphInput, List.getElem?_cons_succ, ← rows, List.getElem?_ofFn, dite_eq_left (by nlinarith [u.2, v.2]), entry]

theorem scale_graphInput {n : ℕ} (G : SimpleGraph (Fin n)) : scale (graphInput G) = n * n + 1 := by
  refine le_antisymm (scale_le_iff.2 ⟨(length_graphInput G).le, ?_⟩) (length_graphInput G ▸ length_le_scale _)
  have := Nat.le_mul_self n
  simp only [graphInput, List.mem_cons, List.mem_flatten, List.mem_ofFn]
  rintro _ (rfl | ⟨_, ⟨u, rfl⟩, mem⟩)
  · omega
  · obtain ⟨v, rfl⟩ := List.mem_ofFn.1 mem
    rw [G.adjMatrix_apply]
    split_ifs <;> omega

/-- The machine has the adjacency matrix. -/
theorem has_adjMatrix (hα : 2 ≤ α) : (onGraphs α).Has₂ fun _ u v G => G.adjMatrix ℤ u v := by
  have input : Lookup (fun a : Σ n, SimpleGraph (Fin n) => time α a.1) fun a (i : ℕ) => (graphInput a.2)[i]? :=
    .of_array (Fast.index (l := fun a : Σ n, SimpleGraph (Fin n) => graphInput a.2) Fast.var.same fun a =>
      (length_graphInput _).trans_le (input_le_time hα _)).snd
  have position : Lookup (fun a : Σ n, SimpleGraph (Fin n) => time α a.1) fun a (p : Fin a.1 × Fin a.1) => p.1 * a.1 + p.2.val + 1 :=
    (Lookup.self.pair (.const Fast.self.sigmaFst)).map fun h =>
      ((h.fst.fst.finVal.mulNat h.snd).addNat h.fst.snd.finVal).addNat (.const 1)
  refine Model.wordRAM_has.2 ((input.comp position).map fun h => ?_)
  refine (h.optionGetD (.const 0)).intCast.congr fun _ => ?_
  simp [getElem?_graphInput]

/-- The answer is found in time `n ^ α`, up to logarithmic factors. -/
def NearlyInTime (answer : ∀ n, SimpleGraph (Fin n) → ℕ) (α : ℝ) : Prop :=
  Fast (fun a : Σ n, SimpleGraph (Fin n) => time α a.1) fun a => answer a.1 a.2

private structure Input where
  n : ℕ
  graph : SimpleGraph (Fin n)

/-- **From the model to a machine.** Any larger exponent absorbs the logarithmic factors. -/
theorem NearlyInTime.inTime {answer : ∀ n, SimpleGraph (Fin n) → ℕ} {β : ℝ} (h : NearlyInTime answer α) (hα : 2 ≤ α) (lt : α < β) :
    InTime answer β := by
  let _ : Stored Input := .comap fun a => graphInput a.graph
  have input : Fast (fun a : Input => time α a.n) fun a => graphInput a.graph := Fast.self.same
  have reads (a : Input) := (length_graphInput a.graph).trans_le (input_le_time hα a.n)
  have polynomial (a : Input) : time α a.n ≤ (scale (graphInput a.graph) + 2) ^ ⌈α⌉₊ :=
    time_le_pow (by linarith) (by have := Nat.le_mul_self a.n; rw [scale_graphInput]; omega)
  obtain ⟨M, c, outputs⟩ := Fast.exists_machine (input := fun a : Input => graphInput a.graph)
    ((Fast.comp h (Fast.sigmaMk (δ := fun _ n => SimpleGraph (Fin n)) (f := fun a : Input => a.n) (g := fun a => a.graph)
      (input.head (ne := nofun)) Fast.self.same) fun _ => le_rfl).cons .nil)
    reads (fun a => (Nat.le_add_left 1 _).trans (input_le_time hα a.n)) ⟨_, polynomial⟩
  refine ⟨M, fun n => (time α n + 1) * ((n * n + 1 + 2).log2 + 1) ^ c, ?_,
    fun n G => by simpa only [scale_graphInput] using outputs ⟨n, G⟩⟩
  obtain ⟨ε, hε, rfl⟩ : ∃ ε, 0 < ε ∧ β = α + ε := ⟨β - α, sub_pos.2 lt, by ring⟩
  have one := IsBigOPow.const 1 (zero_le_two.trans hα)
  exact (((IsBigOPow.ceil (by linarith)).add one).add one).mul (by unfold IsBigOPow; growth)

end CliqueCounting
