import Shared.Complexity.Bits.Binary
import Shared.Complexity.Classes.OracleClasses
import Shared.Complexity.PolyTime.Calculus.MoreLists
import Shared.Cryptography.Pseudorandom.Functions

/-!
# The function of Goldreich, Goldwasser and Micali, and its punctured keys

A key `k` gives the seed `ggm G k p` to every node `p` of a binary tree. The function and its punctured keys are defined here
for any assignment of seeds to nodes, since the proof of security replaces some of the seeds by random ones.
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Finset

variable {lam d ℓ : ℕ}

/-- A seed for each node of the tree. -/
abbrev Seeds (lam : ℕ) : Type := List F2 → Str lam

/-- A function from `d` bits to `ℓ` seeds. -/
abbrev Values (lam d ℓ : ℕ) : Type := Str d → Fin ℓ → Str lam

/-- Leaf number `j` below the node `x`. -/
def leaf (x : Str d) (j : Fin ℓ) : List F2 := List.ofFn x ++ List.ofFn (bin (ℓ.log2 + 1) j)

/-- The function `F_k` is `values (ggm G k)`. It maps `x` to the seeds of `ℓ` leaves below `x`. -/
def values (tree : Seeds lam) : Values lam d ℓ := fun x j => tree (leaf x j)

/-- The nodes on the paths from the root to the points of `S`. -/
def paths (S : Finset (Str d)) : Finset (List F2) := S.biUnion fun x => (List.ofFn x).inits.toFinset

/-- The nodes of depth at most `d` that branch off these paths. If `S` is empty, this is the root. -/
def branches (S : Finset (Str d)) : Finset (List F2) :=
  {p ∈ insert [] ((paths S).biUnion fun p => {p ++ [0], p ++ [1]}) | p.length ≤ d ∧ p ∉ paths S}

/-- A list of nodes, each with its seed. -/
abbrev Punctured (lam : ℕ) : Type := List (List F2 × Str lam)

/-- The punctured key `k{S}` is `puncture (ggm G k) S`. -/
def puncture (tree : Seeds lam) (S : Finset (Str d)) : Punctured lam := (sorted (branches S)).map fun p => (p, tree p)

/-- The seeds that grow from those of a punctured key. -/
def regrow (G : Str lam → Str lam × Str lam) (key : Punctured lam) : Seeds lam := fun p =>
  (key.find? fun entry => entry.1 <+: p).elim 0 fun entry => ggm G entry.2 (p.drop entry.1.length)

theorem mem_paths {S : Finset (Str d)} {p : List F2} : p ∈ paths S ↔ ∃ x ∈ S, p <+: List.ofFn x := by simp [paths]

/-- The path to a point outside `S` leaves the paths to `S` somewhere. -/
theorem exists_branch {S : Finset (Str d)} {x : Str d} (h : x ∉ S) : ∃ p ∈ branches S, p <+: List.ofFn x := by
  by_contra! never
  have stays (i : ℕ) (hi : i ≤ d) : (List.ofFn x).take i ∈ paths S := by
    induction i with
    | zero => exact by_contra fun off => never [] (mem_filter.2 ⟨mem_insert_self .., Nat.zero_le _, off⟩) List.nil_prefix
    | succ i ih =>
      refine by_contra fun off => never _ (mem_filter.2 ⟨mem_insert_of_mem ?_, by simp, off⟩) (List.take_prefix ..)
      refine mem_biUnion.2 ⟨_, ih (by omega), ?_⟩
      rw [List.take_succ_eq_append_getElem (by simpa using hi), List.getElem_ofFn]
      rcases F2.eq_zero_or_one (x ⟨i, hi⟩) with eq | eq <;> simp [eq]
  obtain ⟨y, mem, same⟩ := mem_paths.1 (stays d le_rfl)
  rw [List.take_of_length_le (by simp)] at same
  exact h (List.ofFn_injective (same.eq_of_length (by simp)) ▸ mem)

/-- A punctured key computes the function outside `S`. -/
theorem values_regrow (G : Str lam → Str lam × Str lam) (k : Str lam) {S : Finset (Str d)} {x : Str d} (h : x ∉ S) :
    values (ℓ := ℓ) (regrow G (puncture (ggm G k) S)) x = values (ggm G k) x := by
  funext j
  simp only [values, regrow]
  cases found : (puncture (ggm G k) S).find? fun entry => entry.1 <+: leaf x j with
  | none =>
    obtain ⟨p, mem, above⟩ := exists_branch h
    exact absurd (decide_eq_true (above.trans (List.prefix_append ..)))
      (List.find?_eq_none.1 found (p, ggm G k p) (List.mem_map.2 ⟨p, mem_sorted.2 mem, rfl⟩))
  | some entry =>
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
    obtain ⟨rest, eq⟩ : p <+: leaf x j := by simpa using List.find?_some found
    simp [← eq, ggm_append]

/-- A string of fewer than `n` bits, padded with `10…0`. -/
def pad (n : ℕ) (p : List F2) : Str n := fun i => (p ++ [1]).getD i 0

theorem pad_injective {n : ℕ} {p q : List F2} (hp : p.length < n) (hq : q.length < n) (h : pad n p = pad n q) : p = q := by
  have le {p q : List F2} (hq : q.length < n) (h : pad n p = pad n q) : q.length ≤ p.length := by
    by_contra! lt
    have last := congrFun h ⟨_, hq⟩
    simp only [pad, List.getD_eq_getElem?_getD] at last
    rw [List.getElem?_eq_none (by simpa using lt)] at last
    simp at last
  refine List.ext_getElem ((le hp h.symm).antisymm (le hq h)) fun i hi hi' => ?_
  simpa [pad, List.getElem?_append_left, hi, hi'] using congrFun h ⟨i, hi.trans hp⟩

/-! ## Running times

`OTime e f O` is the shared library's polynomial time with an oracle. Here the oracle returns single bits of seeds. -/

/-- The oracle that returns bit `i` of the seed at the node `p`. -/
def seedOracle (tree : Seeds lam) (q : List F2 × ℕ) : F2 := orZero (tree q.1) q.2

section Time
variable {α : Type} {e : α → Tree} {lam d ℓ : α → ℕ} {tree : ∀ a, Seeds (lam a)} {G : ∀ lam, Str lam → Str lam × Str lam}

/-- A table is computed entry by entry. -/
private theorem otime_table {β : α → Type} [∀ a, Coded (β a)] {n : α → ℕ} {f : ∀ a, Fin (n a) → β a}
    {O : α → List F2 × ℕ → F2} {default : ∀ a, β a} (hn : PTime e n) (hdefault : PTime e default)
    (hf : OTime (ext e fun a => Fin (n a)) (fun p => f p.1 p.2) fun p => O p.1) : OTime e f O :=
  ((OTime.map hn.finRange hf).apply fun a l (i : Fin (n a)) => l.getD i (default a)).congr fun a => by simp

private theorem otime_seed {p : α → List F2} (hlam : PTime e lam) (hp : PTime e p) :
    OTime e (fun a => tree a (p a)) fun a => seedOracle (tree a) :=
  otime_table hlam (.const 0) <|
    (OTime.ask (q := fun v : Σ a, Fin (lam a) => (p v.1, v.2.val)) (by ptime)).congr fun v => by simp [seedOracle, orZero]

theorem otime_values {x : ∀ a, Str (d a)} (hlam : PTime e lam) (hd : PTime e d) (hℓ : PTime e ℓ) (hx : PTime e x) :
    OTime e (fun a => values (ℓ := ℓ a) (tree a) (x a)) fun a => seedOracle (tree a) :=
  otime_table (default := fun _ _ => 0) hℓ (by ptime)
    (otime_seed (tree := fun v : Σ a, Fin (ℓ a) => tree v.1) (p := fun v => leaf (x v.1) v.2) hlam.weaken
      (by unfold leaf; ptime))

theorem otime_puncture {S : ∀ a, Finset (Str (d a))} (hlam : PTime e lam) (hd : PTime e d) (hS : PTime e S) :
    OTime e (fun a => puncture (tree a) (S a)) fun a => seedOracle (tree a) := by
  have inits (p : List F2) : p.inits = (List.range (p.length + 1)).map (p.take ·) := List.ext_getElem (by simp) (by simp)
  have onPaths : PTime e fun a => paths (S a) := by simp only [paths, inits]; ptime
  exact OTime.map (l := fun a => sorted (branches (S a))) (f := fun a p => (p, tree a p)) (by unfold branches; ptime)
    (PTime.var.oTime.pair (otime_seed (tree := fun v : Σ _ : α, List F2 => tree v.1) hlam.weaken PTime.var))

/-- The holder of the key needs no oracle. -/
theorem ptime_of_key {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, β a} {k : ∀ a, Str (lam a)} (hG : Efficient G)
    (hlam : PTime e lam) (hk : PTime e k) (h : OTime e f fun a => seedOracle (ggm (G (lam a)) (k a))) : PTime e f :=
  h.ptime (by unfold seedOracle; ptime [ptime_ggm hG])

/-- Nor does the holder of a punctured key. -/
theorem ptime_of_punctured {β : α → Type} [∀ a, Coded (β a)] {f : ∀ a, β a} {key : ∀ a, Punctured (lam a)} (hG : Efficient G)
    (hlam : PTime e lam) (hkey : PTime e key) (h : OTime e f fun a => seedOracle (regrow (G (lam a)) (key a))) :
    PTime e f := h.ptime (by unfold seedOracle regrow; ptime [ptime_ggm hG])

end Time
end PermutablePRP
