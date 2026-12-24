import PathHiding.Encryption.Words

/-!
# The first tag steers the sender (Section 4.1)

For any target, which is a ciphertext and a session key, a sender who starts from `firstTag` ends at that target
(`run_firstTag`). If the target consists of the true blocks and the true last tag, then this first tag is the true tag of
his secret (`firstTag_of_truthful`).

A target has `3 N + 1` parts: the blocks, and then the session key. Key number `j` determines the true value of part `j`.
-/

noncomputable section
namespace PathHiding
open Complexity Cryptography

variable {N : ℕ}

theorem foldl_eq_of_steps {α : Type} {n : ℕ} (f : α → Fin n → α) (R : ℕ → α) (h : ∀ i : Fin n, f (R i) i = R (i + 1)) :
    Fin.foldl n f (R 0) = R n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, ih (fun a i => f a i.castSucc) fun i => h i.castSucc]
    exact h (Fin.last n)

/-- A value of the pseudorandom function: a tag and a block. -/
abbrev LeafValue (N : ℕ) : Type := Tag N × Str N

/-- Replaces part `j` of the target `t` by the block of `v` or, for the last part, by its tag. -/
def setPart (j : ℕ) (v : LeafValue N) (t : Tag N) : Tag N :=
  (fun l => if l.val = j then v.2 else t.1 l, if j = 3 * N then v.1.2 else t.2)

theorem sameBefore_setPart (j : ℕ) (v : LeafValue N) (t : Tag N) : SameBefore j (setPart j v t).1 t.1 :=
  fun _ lt => ite_eq_right lt.ne

namespace Generators
variable (G : Generators N) (k : Keys N) (x : Secret N)

/-! ## Running the chain backwards -/

/-- The string that the sender takes from step `i`, if his blocks so far are those of `y`. -/
def taken (y : Blocks N) (i : Fin (3 * N)) : Tag N := (G.step i).value (G.stepRoot k i) (overlap x y i) (x i)

theorem taken_eq (y : Blocks N) (i : Fin (3 * N)) : G.taken k x y i =
    G.link i (G.tree.walk (k i.castSucc) (word x y i)) (G.tree.walk (k i.succ) (List.ofFn (overlap x y i))) := by
  rw [taken, TreeProgram.value, walk_step, word_eq_cons]
  rfl

/-- A step leaves the earlier blocks alone. -/
theorem taken_before (y : Blocks N) {i l : Fin (3 * N)} (lt : l.val < i.val) : (G.taken k x y i).1 l = 0 := by
  simp only [taken_eq, link, tag, Prod.fst_add, Pi.add_apply, ite_eq_left lt, ite_eq_left (Nat.lt_add_right 1 lt),
    Pi.single_eq_of_ne (Fin.ne_of_val_ne lt.ne), add_zero]

/-- **From `firstTag`, the steps lead to the target.** -/
theorem run_firstTag (target : Tag N) :
    Fin.foldl (3 * N) (fun (t : Tag N) i => t + G.taken k x t.1 i) (G.firstTag k target x) = target := by
  -- the register after `n` steps
  let R (n : ℕ) : Tag N := target + ∑ i : Fin (3 * N), if n ≤ i.val then G.taken k x target.1 i else 0
  have blocks (n : ℕ) : SameBefore n (R n).1 target.1 := fun l lt => by
    simp only [R, Prod.fst_add, Pi.add_apply, Prod.fst_sum, Finset.sum_apply]
    rw [Finset.sum_eq_zero fun i _ => ?_, add_zero]
    split_ifs with le
    exacts [G.taken_before k x _ (lt.trans_le le), rfl]
  have step (i : Fin (3 * N)) : R i + G.taken k x (R i).1 i = R (i + 1) := by
    have split (l : Fin (3 * N)) (u : Tag N) :
        (if i.val ≤ l.val then u else 0) = (if i.val + 1 ≤ l.val then u else 0) + if l = i then u else 0 := by
      simp only [Fin.ext_iff]
      split_ifs <;> first | omega | simp only [add_zero, zero_add]
    rw [taken, (blocks i).overlap x, ← taken]
    simp only [R, split, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [add_assoc, LinearBits.add_add_cancel_right]
  have first : R 0 = G.firstTag k target x := by simp only [R, Nat.zero_le, ite_true, firstTag, taken]
  have last : R (3 * N) = target := by
    simp only [R, fun i : Fin (3 * N) => Nat.not_le.2 i.2, ite_false, Finset.sum_const_zero, add_zero]
  rw [← first, foldl_eq_of_steps _ R step, last]

/-! ## True parts -/

/-- The value of key number `j` at the word that the sender holds after `j` steps on his way to `t`. -/
def trueValue (j : Fin (3 * N + 1)) (t : Tag N) : LeafValue N := G.tree.value (k j) (wordLeaf x t.1 j)

theorem trueValue_eq (j : Fin (3 * N + 1)) (t : Tag N) :
    G.trueValue k x j t = G.leaf (G.tree.walk (k j) (word x t.1 j)) := by
  rw [← ofFn_wordLeaf]
  rfl

/-- Every part of the target is true. -/
structure Truthful (t : Tag N) : Prop where
  blocks (i : Fin (3 * N)) : t.1 i = (G.trueValue k x i.castSucc t).2
  key : t.2 = (G.trueValue k x (Fin.last _) t).1.2

/-- **The true tag leads to the true target** (equation 9.2), because the sum of the steps telescopes. -/
theorem firstTag_of_truthful {t : Tag N} (h : G.Truthful k x t) :
    G.firstTag k t x = G.tag 0 (G.tree.walk (k 0) (List.ofFn x)) := by
  let T (j : Fin (3 * N + 1)) : Tag N := G.tag j (G.tree.walk (k j) (word x t.1 j))
  have step (i : Fin (3 * N)) : G.taken k x t.1 i = T i.castSucc + (Pi.single i (t.1 i), 0) + T i.succ := by
    have same : G.block (G.tree.walk (k i.castSucc) (word x t.1 i)) = t.1 i := by rw [h.blocks, trueValue_eq]; rfl
    rw [taken_eq, link, same, ← TreeProgram.walk_append, ← word_succ]
    rfl
  have last : T (Fin.last _) = (0, t.2) := Prod.ext (funext fun l => ite_eq_left l.2) (by rw [h.key, trueValue_eq]; rfl)
  have blocks : ∑ i, ((Pi.single i (t.1 i), 0) : Tag N) = (t.1, 0) :=
    Prod.ext (Prod.fst_sum.trans (Finset.univ_sum_single t.1)) (Prod.snd_sum.trans Finset.sum_const_zero)
  have telescope : ∑ i : Fin (3 * N), T i.castSucc = T 0 + ∑ i : Fin (3 * N), T i.succ + (0, t.2) := by
    rw [← Fin.sum_univ_succ, Fin.sum_univ_castSucc T, last, LinearBits.add_add_cancel_right]
  have parts : ((0, t.2) : Tag N) + (t.1, 0) = t := Prod.ext (zero_add _) (add_zero _)
  calc G.firstTag k t x = t + ∑ i, G.taken k x t.1 i := rfl
    _ = T 0 := by
      simp only [step, Finset.sum_add_distrib, blocks, telescope]
      rw [add_assoc _ ((0, t.2) : Tag N), parts, add_right_comm _ t, LinearBits.add_add_cancel_right, ← add_assoc,
        LinearBits.add_add_cancel_middle]
    _ = _ := congrArg (fun p => G.tag 0 (G.tree.walk (k 0) p)) (word_zero x t.1)

/-- Keeps the first `j` parts of `t`, and makes the others true, one after another. -/
def complete (j : ℕ) (t : Tag N) : Tag N :=
  if h : j < 3 * N + 1 then complete (j + 1) (setPart j (G.trueValue k x ⟨j, h⟩ t) t) else t
termination_by 3 * N + 1 - j

theorem complete_succ (j : Fin (3 * N + 1)) (t : Tag N) :
    G.complete k x j t = G.complete k x (j + 1) (setPart j (G.trueValue k x j t) t) := by
  rw [complete, dite_eq_left j.2]

theorem complete_end {j : ℕ} (le : 3 * N + 1 ≤ j) (t : Tag N) : G.complete k x j t = t := by
  rw [complete, dite_eq_right (Nat.not_lt.2 le)]

theorem sameBefore_complete (j : ℕ) (t : Tag N) : SameBefore j (G.complete k x j t).1 t.1 := by
  fun_induction G.complete k x j t with
  | case1 j t _ ih => exact fun l lt => (ih l (Nat.lt_add_right 1 lt)).trans (sameBefore_setPart j _ t l lt)
  | case2 => exact fun _ _ => rfl

/-- The earlier keys play no part. -/
theorem complete_congr {k' : Keys N} (j : ℕ) (t : Tag N) (same : ∀ l : Fin (3 * N + 1), j ≤ l.val → k' l = k l) :
    G.complete k' x j t = G.complete k x j t := by
  fun_induction G.complete k x j t with
  | case1 j t lt ih =>
    rw [← ih fun l le => same l (by omega), G.complete_succ k' x ⟨j, lt⟩, trueValue, trueValue, same _ le_rfl]
  | case2 j t ge => exact G.complete_end k' x (Nat.not_lt.1 ge) t

theorem truthful_complete (t : Tag N) : G.Truthful k x (G.complete k x 0 t) := by
  have stage (j : Fin (3 * N + 1)) : ∃ t', G.complete k x 0 t = G.complete k x j t' := by
    induction j using Fin.induction with
    | zero => exact ⟨t, by rw [Fin.val_zero]⟩
    | succ i ih => exact ih.elim fun t' h => ⟨_, h.trans (G.complete_succ k x i.castSucc t')⟩
  have same (j : Fin (3 * N + 1)) (t' : Tag N) : G.trueValue k x j (G.complete k x j t') = G.trueValue k x j t' := by
    rw [trueValue_eq, trueValue_eq, (G.sameBefore_complete k x j t').word x]
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨t', h⟩ := stage i.castSucc
    rw [h, same, complete_succ]
    exact (G.sameBefore_complete k x _ _ i i.val.lt_succ_self).trans (ite_eq_left rfl)
  · obtain ⟨t', h⟩ := stage (Fin.last _)
    rw [h, same, complete_succ, Fin.val_last, G.complete_end k x le_rfl]
    exact ite_eq_left rfl

end Generators
end PathHiding
