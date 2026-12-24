import OneHardCode.Ring.Pass
import OneHardCode.Ring.Graphs
import OneHardCode.Ring.Experiments

/-!
# The open chain

Every link is the value of its own pad, plus a combination of the public list that is chosen by the pads of a later node. So the
links look uniform: go through them in order, and each pad is unused when its turn comes. Yet for every key, few links add up to
the mask of the first node plus the output of the program.

The link `(a, k, v, d)` belongs to the node `a` of a program, to step `k` of a pass, to the *version* `v` of the segment that this
step reads, and to the column `d` of a sparse matrix. Like the entries of the public list `Λ`, it is a family. Its member `(e, d')`
serves the edge `e` of the node, and the coordinate `d'` of the next node's stack.

The paper's chain has one pass for each step of the decryption, and a third index for the state. Here each edge of the program has
its own pass, so that the state is the set of active nodes.
-/

noncomputable section
namespace OneHardCode.Planting
open Complexity Cryptography Fintype

variable {P K α D V : Type} [AddCommGroup P] [Fintype α] [Fintype D] [AddCommGroup V] [Module F2 V]
  {g s u size cost : ℕ} {ε : ℝ}

/-- An order in which a pass reads the key, `s` bits at a time. It is a palindrome, because a pass turns its stack over. -/
structure Segments (K : Type) (g s : ℕ) where
  place : Fin g → Fin s → K
  pos : 0 < g
  palindrome : ∀ k, place k.rev = place k
  covers : ∀ i, ∃ k j, place k j = i

/-- Segment `k` of the key. -/
def Segments.read (R : Segments K g s) (k : Fin g) (key : K → F2) : Str s := fun j => key (R.place k j)

/-- There and back again. -/
def Segments.thereAndBack (pos : 0 < g) : Segments (Fin (g * s)) (2 * g) s where
  place k j := finProdFinEquiv (⟨min k (2 * g - 1 - k), by omega⟩, j)
  pos := by omega
  palindrome k := funext fun j => congrArg (fun k => finProdFinEquiv (k, j)) (Fin.ext (by simp only [Fin.val_rev]; omega))
  covers i := by
    obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective i
    exact ⟨⟨k, by omega⟩, j, congrArg (fun k => finProdFinEquiv (k, j)) (Fin.ext (by dsimp only; omega))⟩

/-- The label of an edge is a product of one factor for each segment. -/
theorem Literal.exists_factors {f : P × (K → F2) → F2} (h : Literal f) (R : Segments K g s) :
    ∃ factor : Fin g → Str s → P → F2, (∀ k v, Affine (factor k v)) ∧
      ∀ p key, ∏ k, factor k (R.read k key) p = f (p, key) := by
  cases h with
  | @data a h => exact ⟨fun k _ p => if k = ⟨0, R.pos⟩ then a p else 1, by affine, by simp⟩
  | key i =>
    obtain ⟨k₀, j, rfl⟩ := R.covers i
    exact ⟨fun k v _ => if k = k₀ then v j else 1, fun _ _ => .const _, by simp [Segments.read]⟩

omit [Module F2 V] in
/-- Pads on one public list hide shifts that are chosen by later pads. -/
theorem pseudorandom_shifted [Finite V] {ι Ω L : Type} [Fintype ι] [AddCommGroup L] {list : Law L} {pad : Law Ω}
    {value : L → Ω → V} (h : Pseudorandom ε (list.prod pad) (fun p => p.1) fun p => value p.1 p.2)
    (linear : ∀ ω, Affine fun Λ => value Λ ω) (level : ι → ℕ) (shift : (ι → Ω) → ι → L → V) (affine : ∀ F i, Affine (shift F i))
    (later : ∀ i F F', (∀ j, level i < level j → F j = F' j) → shift F i = shift F' i) :
    Pseudorandom (card ι * ε) (list.prod (pad.iid ι)) (fun p => p.1) fun p i => value p.1 (p.2 i) + shift p.2 i p.1 := by
  classical
  refine .chain level fun i => ?_
  rw [Law.iid, ← Law.pi_resample_one _ i]
  refine .bind_right _ fun F _ => ?_
  have others : Affine fun Λ => (Λ, fun j => if j ≠ i ∧ level i ≤ level j then value Λ (F j) + shift F j Λ else 0) := by affine
  refine (h.add (fun p => shift F i p.1) (fun _ => rfl) ((affine F i).comap Prod.fst) (others.comap Prod.fst)).of_eq ?_
  nest
  refine list.bind_congr fun Λ => pad.map_congr fun ω => ?_
  have same (j) (le : level i ≤ level j) : shift (Function.update F i ω) j = shift F j :=
    later _ _ _ fun k lt => Function.update_of_ne (by rintro rfl; omega) _ _
  simp +contextual [same]

/-! ## The links -/

namespace Chain
variable {F : P × (K → F2) → α → F2} (G : Graph F size cost) (R : Segments K g s) (d₀ : D)
  (Λ : D → Bool × D → V) (pads : G.Node × Fin g × Str s × D → (D → F2) × (Bool × D → V)) (out : α → V)

/-- The factor of the label of an edge that step `k` contributes, if its segment is `v`. -/
def factor (a : G.Node) (e : Bool) (k : Fin g) (v : Str s) : P → F2 := ((G.literal a e).exists_factors R).choose k v

theorem factor_affine (a e k v) : Affine (factor G R a e k v) := ((G.literal a e).exists_factors R).choose_spec.1 k v

theorem prod_factor (a e p key) : ∏ k, factor G R a e k (R.read k key) p = G.label a e (p, key) :=
  ((G.literal a e).exists_factors R).choose_spec.2 p key

/-- The matrix that a node puts on its stack if segment `k` is `v`. Its columns are the secrets of pads. -/
def matrix (n : G.Node ⊕ α) (k : Fin g) (v : Str s) : D → D → F2 := n.elim (fun a d => (pads (a, k, v, d)).1) fun _ => unit

/-- The stack of a node, or of an output, on this key. -/
def stackOf (key : K → F2) (n : G.Node ⊕ α) : D → F2 := stack (fun k => matrix G pads n k (R.read k key)) d₀

/-- What the stack of a node, or of an output, selects from. -/
def table (n : G.Node ⊕ α) (d : D) : V := n.elim (fun _ => ∑ e, Λ d (e, d₀)) out

/-- The mask of a node, or of an output. -/
def mask (key : K → F2) (n : G.Node ⊕ α) : V := codeword (table G d₀ Λ out n) (stackOf G R d₀ pads key n)

/-- What the two stacks select from, after `k` steps of the pass along the edge `e` of the node `a`. -/
def between (g : ℕ) (a : G.Node) (e : Bool) (k : ℕ) (d d' : D) : V :=
  if k < g then Λ d (e, d') else table G d₀ Λ out (G.next a e) d'

/-- The part of a link that belongs to the next node. -/
def handOver (p : P) : G.Node × Fin g × Str s × D → Bool × D → V := fun (a, k, v, d) (e, d') =>
  factor G R a e k.rev v p • codeword (between G d₀ Λ out g a e (k + 1) d) (matrix G pads (G.next a e) k.rev v d')

/-- **The links.** They depend on the public data `p` of the program, but not on its key. -/
def link (p : P) (i : G.Node × Fin g × Str s × D) : Bool × D → V :=
  codeword Λ (pads i).1 + (pads i).2 + handOver G R d₀ Λ pads out p i

theorem link_affine (i q) : Affine fun p => link G R d₀ Λ pads out p i q :=
  .add (.const _) ((factor_affine G R i.1 q.1 _ _).additive (· • _) fun _ _ => add_smul _ _ _)

/-! ## The short relation -/

section
variable {A : Set V} (pos : 0 < u) (short : ∀ i, Sparse u (pads i).1 ∧ ∀ q, SumOf A u ((pads i).2 q)) (p : P)
  (links : ∀ i q, link G R d₀ Λ pads out p i q ∈ A) (key : K → F2)
include pos short links

/-- The pass along an edge exchanges that edge's part of the mask for the next mask if the edge is open, and for zero if not. -/
theorem pass_along_edge (a : G.Node) (e : Bool) : SumOf A (g * (u ^ g * (1 + u)))
    (codeword (fun d => Λ d (e, d₀)) (stackOf G R d₀ pads key (.inl a)) +
      G.label a e (p, key) • mask G R d₀ Λ pads out key (G.next a e)) := by
  have sparse (n k v d) : Sparse u (matrix G pads n k v d) := by
    cases n
    exacts [(short _).1, (sparse_unit d).mono pos]
  refine (pass pos (between G d₀ Λ out g a e) (fun k => sparse (.inl a) k (R.read k key))
    (fun k d => (sparse (G.next a e) k (R.read k key) d).smul (factor G R a e k (R.read k key) p))
    (fun k d d' => ?_) d₀).congr ?_
  · -- Step `k` is the version of the link that the key selects, without its noise.
    refine ((SumOf.of_mem (links (a, k, R.read k key, d) (e, d'))).add ((short (a, k, R.read k key, d)).2 (e, d'))).congr ?_
    have same : R.read k.rev key = R.read k key := by unfold Segments.read; rw [R.palindrome]
    have here (d) : between G d₀ Λ out g a e k d d' = Λ d (e, d') := ite_eq_left k.2
    simp only [link, handOver, Pi.add_apply, codeword_at Λ, same, here, codeword_smul]
    exact (add_right_comm _ _ _).trans (congrArg (· + _) (add_add_cancel_right _ _))
  · rw [stack_smul, prod_factor, codeword_smul]
    unfold between
    simp only [R.pos, lt_irrefl, ite_true, ite_false, mask, stackOf]

/-- For every key, few links add up to the first mask plus the output of the program, up to noise. -/
theorem sum_of_links : SumOf A (cost * (2 * (g * (u ^ g * (1 + u)))))
    (mask G R d₀ Λ pads out key (.inl G.start) + codeword out (F (p, key))) := by
  have outputs (o) : mask G R d₀ Λ pads out key (.inr o) = out o := by simp [mask, stackOf, matrix, stack_identity, table]
  have telescopes := G.telescopes (p, key) V (mask G R d₀ Λ pads out key)
  simp only [outputs] at telescopes
  refine ((G.sparse (p, key)).combination fun a =>
    (SumOf.sum_univ (pass_along_edge G R d₀ Λ pads out pos short p links key a)).congr ?_).congr telescopes
  rw [Finset.sum_add_distrib]
  exact congrArg (· + _) (Finset.sum_comm.trans (Finset.sum_congr rfl fun d _ => Finset.smul_sum.symm))

end

/-! ## The links look uniform -/

/-- What a link hands over is chosen by the pads of later nodes, so its own pad hides it. -/
theorem pseudorandom [Finite V] {list : Law (D → Bool × D → V)} {pad : Law ((D → F2) × (Bool × D → V))}
    (h : Pseudorandom ε (list.prod pad) (fun x => x.1) fun x => codeword x.1 x.2.1 + x.2.2)
    (out : (D → Bool × D → V) → α → V) (affine : ∀ o, Affine fun Λ => out Λ o) (p : P) :
    Pseudorandom (card (G.Node × Fin g × Str s × D) * ε) (list.prod (pad.iid _)) (fun x => x.1)
      fun x => link G R d₀ x.1 x.2 (out x.1) p := by
  refine pseudorandom_shifted (value := fun Λ (F : (D → F2) × (Bool × D → V)) => codeword Λ F.1 + F.2) h (by affine)
    (fun i => G.rank i.1) (fun pads i Λ => handOver G R d₀ Λ pads (out Λ) p i) (fun pads i => ?_) fun i pads pads' same => ?_
  · have tables (n d) : Affine fun Λ => table G d₀ Λ (out Λ) n d := by
      cases n
      exacts [by simp only [table, Sum.elim_inl]; affine, affine _]
    unfold handOver between
    dsimp only
    affine
  · funext Λ q
    have : matrix G pads (G.next i.1 q.1) = matrix G pads' (G.next i.1 q.1) := by
      rcases next : G.next i.1 q.1 with b | o
      exacts [by funext k v d; exact congrArg Prod.fst (same (b, k, v, d) (G.acyclic _ _ _ next)), rfl]
    simp only [handOver, this]

end Chain
end OneHardCode.Planting
