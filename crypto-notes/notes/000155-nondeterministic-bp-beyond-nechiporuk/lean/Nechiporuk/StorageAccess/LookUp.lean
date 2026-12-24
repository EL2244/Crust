import Nechiporuk.Constructions.Trees
import Nechiporuk.Definitions.Functions

/-!
# Looking up bits of the table (Sections 6.2 and 6.3)

The paper builds networks that read a pair (u, v) directly, and then replaces each edge that reads it by a tree on the
address (Lemma 6.2). Here the same trees are put in from the start: a bit of the selected pair can be read at a cost of 4m.

Throughout, `u` is split into parts `p` and `q`. Out-trees read `p`, in-trees read `q`, and the edges between their leaves
read the table.
-/

noncomputable section

namespace Nechiporuk.Storage

open Finset

variable {b : ℕ}

/-- An input of the table look-up. -/
abbrev Input (b : ℕ) := StorageWord b × Fin b → Bool

/-- One word of an input. -/
def word (w : StorageWord b) (x : Input b) : Word b := fun i => x (w, i)

/-- The first word of the selected pair. -/
def u (x : Input b) : Word b := word (.u (word .address x)) x

/-- The second word of the selected pair. -/
def v (x : Input b) : Word b := word (.v (word .address x)) x

/-- T(u) and `v` agree in bit `i`. -/
abbrev Agrees (x : Input b) (i : Fin b) : Prop := x (.table (u x), i) = v x i

theorem storageAccess_iff {x : Input b} : storageAccess b x ↔ ∀ i, Agrees x i := funext_iff

/-- The number of accepting paths that should remain when the first `n` bits have been checked. -/
def remaining (x : Input b) (n : ℕ) : ℕ := if ∀ i : Fin b, n ≤ i → Agrees x i then 1 else 0

open Classical in
theorem remaining_zero (x : Input b) : remaining x 0 = if storageAccess b x then 1 else 0 := by
  simp [remaining, storageAccess_iff]

theorem remaining_last (x : Input b) : remaining x b = 1 := ite_eq_left fun i h => absurd i.2 h.not_gt

theorem remaining_step (x : Input b) (i : Fin b) : remaining x i = if Agrees x i then remaining x (i + 1) else 0 := by
  rw [remaining, remaining, ← ite_and]
  refine if_congr ⟨fun h => ⟨h i le_rfl, fun j lt => h j (by omega)⟩, fun h j le => ?_⟩ rfl rfl
  exact le.eq_or_lt.elim (fun eq => Fin.ext eq ▸ h.1) (h.2 j)

/-! ## Reading the selected pair -/

/-- The cost of reading one bit of the selected pair. -/
def bitCost (b : ℕ) : ℕ := 4 * 2 ^ b

/-- **Lemma 6.2.** Read the address, and then a bit of the word that it selects. -/
theorem readable_selected (w : Word b → StorageWord b) (i : Fin b) :
    Readable (fun x => word (w (word .address x)) x i) (bitCost b) :=
  ((Readable.word (u := word .address) fun _ => .bit _).bind fun j => .bit (w j, i)).mono (by simp [bitCost]; omega)

/-- A word can be read in two parts. -/
theorem exists_split {ι : Type} {a c n cost : ℕ} (sum : a + c = n) {w : (ι → Bool) → Word n}
    (readable : ∀ i, Readable (w · i) cost) :
    ∃ (p : (ι → Bool) → Word a) (q : (ι → Bool) → Word c) (join : Word a → Word c → Word n),
      (∀ i, Readable (p · i) cost) ∧ (∀ i, Readable (q · i) cost) ∧ ∀ x, join (p x) (q x) = w x := by
  subst sum
  exact ⟨fun x i => w x (i.castAdd c), fun x i => w x (i.natAdd a), Fin.append, fun _ => readable _, fun _ => readable _,
    fun _ => Fin.append_castAdd_natAdd⟩

/-! ## Two families of trees, with the table between them -/

/-- There is an in-tree on `q` for each `r : R`, which leads on to `next r`. There is an out-tree on `p` and one more bit,
the expected one, for each `l : L`. Each `s : S` joins the leaves of the trees `left s` and `right s`, and the edge between
the leaves `p'` and `q'` compares the variable `entry s p' q'` with the expected bit. -/
theorem builds_lookUp {ι β L R S : Type} [Fintype L] [DecidableEq L] [Fintype R] [Fintype S] {a c cost : ℕ}
    {p : (ι → Bool) → Word a} {q : (ι → Bool) → Word c} {expected : L → (ι → Bool) → Bool}
    (hp : ∀ i, Readable (p · i) cost) (hq : ∀ i, Readable (q · i) cost) (readable : ∀ l, Readable (expected l) cost)
    (left : S → L) (right : S → R) (entry : S → Word a → Word c → ι)
    {A : Set (Counts ι β)} {next : R → Counts ι β} (mem : ∀ r, next r ∈ A) :
    Builds A
      (Set.range fun l x => ∑ s with left s = l, if x (entry s (p x) (q x)) = expected l x then next (right s) x else 0)
      (cost * (Fintype.card R * 2 ^ c + 3 * (Fintype.card L * 2 ^ a)) + 2 * Fintype.card S * 2 ^ (a + c)) := by
  let check (s : S) (σ : Bool) (p' : Word a) : Counts ι β := fun x =>
    if x (entry s p' (q x)) = σ then next (right s) x else 0
  have tableEdges : Builds A (Set.range fun i : S × Bool × Word a => check i.1 i.2.1 i.2.2) _ :=
    ((Readable.word hq).inTrees mem).trans <| .range fun (s, σ, p') =>
      (Builds.tests (entry s p') (fun _ => σ) fun q' =>
        Set.mem_iUnion_of_mem (right s) (Set.mem_range_self q')).congr fun x => by
          rw [Fintype.sum_eq_single (q x) fun q' ne => by simp [ne.symm]]
          simp [check]
  have leaves := tableEdges.trans <| .range fun i : L × Bool × Word a =>
    .sum fun s : ({s | left s = i.1} : Finset S) => Set.mem_range_self (s.1, i.2)
  have outTrees := leaves.trans <| .range fun l =>
    ((readable l).bind fun σ => (Readable.word hp).map (σ, ·)).outTree _ fun i => Set.mem_range_self (l, i)
  convert outTrees.mono ?_ using 2
  · exact funext₂ fun l x => (sum_coe_sort _ _).symm
  · have : Fintype.card L * cost * 1 ≤ Fintype.card L * cost * 2 ^ a := Nat.mul_le_mul_left _ Nat.one_le_two_pow
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_add]
    linarith

/-! ## The two branching programs -/

open Classical in
/-- **The program for Theorem 6.1(a).** The bits are compared one after another, each by trees of its own. -/
theorem exists_series {a c : ℕ} (sum : a + c = b) :
    ∃ G : Network _, G.Acyclic ∧ G.size ≤ b * (bitCost b * (2 ^ c + 3 * 2 ^ a) + 2 * 2 ^ b) ∧
      ∀ x, G.pathCount x = if storageAccess b x then 1 else 0 := by
  obtain ⟨p, q, join, hp, hq, joins⟩ := exists_split sum (w := u) (readable_selected .u)
  generalize stageCost : bitCost b * (2 ^ c + 3 * 2 ^ a) + 2 * 2 ^ b = cost
  have stage (i : Fin b) : Builds {fun x (_ : Unit) => remaining (b := b) x (i + 1)} {fun x _ => remaining x i} cost := by
    have trees := builds_lookUp hp hq (expected := fun _ : Unit => (v · i)) (fun _ => readable_selected .v i) id id
      (fun _ p' q' => (.table (join p' q'), i)) fun _ => Set.mem_singleton fun x (_ : Unit) => remaining x (i + 1)
    refine ((trees.trans (.of_mem (Set.mem_range_self ()))).mono (by simp [← stageCost, sum])).congr fun x => ?_
    ext
    simp [joins, remaining_step x i, ite_apply]
  have stages (k n : ℕ) (h : n + k = b) : Builds {1} {fun x (_ : Unit) => remaining (b := b) x n} (k * cost) := by
    induction k generalizing n with
    | zero =>
      obtain rfl : n = b := h
      exact ((Builds.of_mem (Set.mem_singleton 1)).mono (Nat.zero_le _)).congr fun x =>
        funext fun _ => (remaining_last x).symm
    | succ k ih => exact ((ih (n + 1) (by omega)).trans (stage ⟨n, by omega⟩)).mono (Nat.succ_mul _ _).ge
  simpa only [remaining_zero] using (stages b 0 (zero_add b)).exists_program

/-- **The program for Theorem 6.1(b).** It guesses a bit in which T(u) and `v` differ, so one in-tree serves all the bits. -/
theorem exists_parallel {a c : ℕ} (sum : a + c = b) :
    ∃ G : Network _, G.Acyclic ∧ G.size ≤ bitCost b * (2 ^ c + 3 * (b * 2 ^ a)) + 2 * b * 2 ^ b ∧
      ∀ x, G.Accepts x ↔ ¬ storageAccess b x := by
  obtain ⟨p, q, join, hp, hq, joins⟩ := exists_split sum (w := u) (readable_selected .u)
  have trees := builds_lookUp hp hq (expected := fun i x => !v x i) (fun i => (readable_selected .v i).map not) id
    (fun _ => ()) (fun i p' q' => (.table (join p' q'), i)) fun _ => Set.mem_singleton (1 : Counts _ Unit)
  obtain ⟨G, acyclic, size, count⟩ := (trees.trans (.sum Set.mem_range_self)).exists_program
  refine ⟨G, acyclic, by simpa [sum] using size, fun x => ?_⟩
  rw [G.accepts_iff_pathCount_ne_zero (G.acyclic_subgraph acyclic x), count, storageAccess_iff]
  simp [joins, sum_filter, ite_apply, Bool.eq_not]

end Nechiporuk.Storage
