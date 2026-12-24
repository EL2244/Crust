import PathHiding.Encryption.Correctness

/-!
# What the simulators are told

To simulate every program along the sender's path, one needs only its sibling states and its output there. We call these
data the *trace*. This file shows how little the trace says about the value of key `j` at the sender's `j`-th word.

That value enters the trace in one place, the string that the sender takes from step `j` (`trace_eq`). There the true tag is
a one-time pad, so the string is independent of the true block (`masked_independent`). The only exception is a rare
coincidence (`Collides`).
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography

variable {N : ℕ}

/-- What the attacker sees besides the public key: the target, and the last key punctured at its ciphertext. -/
abbrev Shown (N : ℕ) : Type := Tag N × (Fin (3 * N * N) → Str N)

/-- The keys at the siblings in Start, the sibling states and the output of each Step, and what is shown. -/
abbrev Trace (N : ℕ) : Type :=
  (Fin (3 * N) → Str N) × (∀ i : Fin (3 * N), (Fin (stepDepth N i) → StepState N) × (F2 → Tag N)) × Shown N

/-- The key `k_j[p]`, for each `j` and each word `p`. -/
abbrev KeyTrees (N : ℕ) : Type := Fin (3 * N + 1) → List F2 → Str N

/-- The trace of a sender who goes from `x` to `t`, if step `i` outputs `out i c m` for the bit `c` at the word `m`. -/
def trace (key : KeyTrees N) (out : Fin (3 * N) → F2 → List F2 → Tag N) (x : Secret N) (t : Tag N) : Trace N :=
  (fun n => key 0 (sibling x n),
    fun i =>
      let m := overlap x t.1 i
      (fun n => (fun c => key i.castSucc (c :: sibling m n), key i.succ (sibling m n)), fun c => out i c (List.ofFn m)),
    t, fun n => key (Fin.last _) (sibling (Scheme.lastWord t.1) n))

/-- Erases the first `i` blocks. -/
def trim (i : ℕ) (τ : Tag N) : Tag N := (fun l => if l.val < i then 0 else τ.1 l, τ.2)

namespace Generators
variable (G : Generators N)

def keyTrees (k : Keys N) : KeyTrees N := fun j => G.tree.walk (k j)

/-- The true outputs of the steps. -/
def outputs (key : KeyTrees N) (i : Fin (3 * N)) (c : F2) (m : List F2) : Tag N :=
  let a := key i.castSucc (c :: m)
  G.tag i a + (Pi.single i (G.block a), 0) + G.tag (i + 1) (key i.succ (m ++ List.ofFn (G.block a)))

def trueTrace (k : Keys N) : Secret N → Tag N → Trace N := trace (G.keyTrees k) (G.outputs (G.keyTrees k))

/-- The trace with `u` as the string that the sender takes from step `j`. -/
def traceWith (key : KeyTrees N) (j : Fin (3 * N + 1)) (u : Tag N) (x : Secret N) (t : Tag N) : Trace N :=
  trace key (fun i c m => if i.castSucc = j ∧ c = x i then u else G.outputs key i c m) x t

/-- Block `j - 1` of `y` is one of the two blocks that step `j - 1` really outputs. -/
def Collides (key : KeyTrees N) (x : Secret N) (j : Fin (3 * N + 1)) (y : Blocks N) : Prop :=
  ∃ (i : Fin (3 * N)) (c : F2), i.succ = j ∧ G.block (key i.castSucc (c :: List.ofFn (overlap x y i))) = y i

/-- **Apart from one output, the trace uses key `j` only at words that branch off the sender's word.** -/
theorem trace_eq {key key' : KeyTrees N} {j : Fin (3 * N + 1)} {u t : Tag N} {x : Secret N}
    (agree : ∀ l p, (l = j → Differ p (word x t.1 l)) → key' l p = key l p) (fresh : ¬G.Collides key x j t.1)
    (taken : ∀ i : Fin (3 * N), i.castSucc = j → u = G.outputs key i (x i) (List.ofFn (overlap x t.1 i))) :
    G.traceWith key' j u x t = trace key (G.outputs key) x t := by
  -- Key `j` is the old key of step `j`, and the new key of step `j - 1`.
  have old (i : Fin (3 * N)) (c : F2) (p : List F2)
      (h : i.castSucc = j → c = x i → Differ p (List.ofFn (overlap x t.1 i))) :
      key' i.castSucc (c :: p) = key i.castSucc (c :: p) :=
    agree _ _ fun eq => by rw [Fin.val_castSucc, word_eq_cons]; exact h eq
  have new (i : Fin (3 * N)) (p : List F2)
      (h : i.succ = j → Differ p (List.ofFn (overlap x t.1 i) ++ List.ofFn (t.1 i))) : key' i.succ p = key i.succ p :=
    agree _ _ fun eq => by rw [Fin.val_succ, word_succ]; exact h eq
  have first (n : Fin (3 * N)) : key' 0 (sibling x n) = key 0 (sibling x n) :=
    agree _ _ fun _ => by rw [Fin.val_zero, word_zero]; exact (branchesOff_sibling x n).differ
  have last (n : Fin (3 * N * N)) :
      key' (Fin.last _) (sibling (Scheme.lastWord t.1) n) = key (Fin.last _) (sibling (Scheme.lastWord t.1) n) :=
    agree _ _ fun _ => by rw [Fin.val_last, word_last]; exact (branchesOff_sibling _ n).differ
  have output (i : Fin (3 * N)) (c : F2) :
      (if i.castSucc = j ∧ c = x i then u else G.outputs key' i c (List.ofFn (overlap x t.1 i))) =
        G.outputs key i c (List.ofFn (overlap x t.1 i)) := by
    split_ifs with h
    · rw [taken i h.1, h.2]
    · simp only [outputs, old i c _ fun eq bit => (h ⟨eq, bit⟩).elim]
      rw [new i _ fun eq => (branchesOff_of_ne fun same => fresh ⟨i, c, eq, same⟩).differ.append_left _]
  exact Prod.ext (funext first) <| Prod.ext (funext fun i => Prod.ext (funext fun n => Prod.ext
    (funext fun c => old i c _ fun _ _ => (branchesOff_sibling _ n).differ)
    (new i _ fun _ => (branchesOff_sibling _ n).differ_append _)) (funext (output i))) (Prod.ext rfl (funext last))

/-- A uniform block misses two given ones, except with probability at most `2 / 2 ^ N`. -/
theorem pr_collides (key : KeyTrees N) (x : Secret N) (j : Fin (3 * N + 1)) :
    ((unif (Tag N)).pr fun t => G.Collides key x j t.1) ≤ 2 * (1 / 2 ^ N) := by
  rw [pr_unif_fst (G.Collides key x j)]
  induction j using Fin.cases with
  | zero =>
    refine (Law.pr_mono _ (E' := fun _ => False) fun _ ⟨i, _, eq, _⟩ => i.succ_ne_zero eq).trans ?_
    rw [Law.pr_false]
    positivity
  | succ i =>
    rw [unif_pi fun _ : Fin (3 * N) => Str N, Law.pr_pi_update _ i]
    refine Law.ex_le_const _ fun y => ?_
    have same (β : Str N) : SameBefore i (Function.update y i β) y :=
      fun l lt => Function.update_of_ne (Fin.ne_of_val_ne lt.ne) _ _
    calc _ ≤ (unif (Str N)).pr fun β => ∃ c : F2, β = G.block (key i.castSucc (c :: List.ofFn (overlap x y i))) :=
          Law.pr_mono _ fun β ⟨i', c, eq, hit⟩ => ⟨c, by
            rw [Fin.succ_inj.1 eq, (same β).overlap x, Function.update_self] at hit
            exact hit.symm⟩
      _ ≤ Fintype.card F2 * (1 / 2 ^ N) := Law.pr_exists_le_card_mul_const _ fun c => by rw [pr_unif_eq, card_strings]
      _ = _ := by simp

variable (k : Keys N) (x : Secret N)

/-- The block `β` at step `i`, together with the true tag of the word that it leads to. -/
def news (y : Blocks N) (i : Fin (3 * N)) (β : Str N) : Tag N :=
  (Pi.single i β, 0) + G.tag (i + 1) (G.tree.walk (G.tree.walk (k i.succ) (List.ofFn (overlap x y i))) (List.ofFn β))

/-- The string that the sender takes from step `j`, if key `j` has the value `v` at his word. The last key has no step. -/
def masked (y : Blocks N) (j : ℕ) (v : LeafValue N) : Tag N :=
  if h : j < 3 * N then trim j v.1 + G.news k x y ⟨j, h⟩ v.2 else 0

theorem trim_add_news (y : Blocks N) (i : Fin (3 * N)) (τ : Tag N) (β : Str N) :
    trim i τ + G.news k x y i β = trim i (τ + G.news k x y i β) := by
  refine Prod.ext (funext fun l => ?_) rfl
  by_cases lt : l.val < i.val
  · simp only [trim, news, tag, Prod.fst_add, Pi.add_apply, ite_eq_left lt, ite_eq_left (Nat.lt_add_right 1 lt),
      Pi.single_eq_of_ne (Fin.ne_of_val_ne lt.ne), add_zero]
  · simp only [trim, Prod.fst_add, Pi.add_apply, ite_eq_right lt]

/-- **The true tag is a one-time pad.** For a uniform value `v`, the string taken from step `j` is independent of the true
part `j`, which may therefore come from a fresh value `w`. -/
theorem masked_independent {Z : Type} (F : Tag N → Tag N → Z) (j : ℕ) (t : Tag N) :
    (law fun v : LeafValue N => F (G.masked k x t.1 j v) (setPart j v t)) =
      (unif (LeafValue N)).bind fun w => law fun v : LeafValue N => F (G.masked k x t.1 j v) (setPart j w t) := by
  by_cases h : j < 3 * N
  · obtain ⟨part, eq⟩ : ∃ part : Str N → Tag N, ∀ v, setPart j v t = part v.2 :=
      ⟨fun β => setPart j (0, β) t, fun v => by simp only [setPart, ite_eq_right h.ne]⟩
    have pad (Φ : Tag N → Str N → Z) : (law fun v : LeafValue N => Φ (G.masked k x t.1 j v) v.2) =
        (unif (Str N)).bind fun β => law fun τ : Tag N => Φ (trim j τ) β := by
      rw [law_prod']
      refine congrArg (unif (Str N)).bind (funext fun β => ?_)
      rw [← law_comp (law_add_right (G.news k x t.1 ⟨j, h⟩ β)) fun τ => Φ (trim j τ) β]
      exact law_congr fun τ => congrArg (Φ · β) ((dite_eq_left h).trans (G.trim_add_news k x t.1 ⟨j, h⟩ τ β))
    simp only [eq]
    rw [pad fun u β => F u (part β), funext fun w : LeafValue N => pad fun u _ => F u (part w.2),
      unif_prod (Ξ := Tag N) (Ω := Str N)]
    simp only [Law.bind_bind, Law.map_bind, Law.bind_const]
  · simp only [masked, dite_eq_right h, law_const, Law.bind_pure_comp, unif_map]

end Generators
end PathHiding
