import ThreeXors.PublicKeys.KeyEncapsulation.ChainOfPrograms
import Foundations.Math.Fold

/-! # Names, blocks and tags

These are the identities behind the chain of programs. They say how each name arises from the one before, what the
states and outputs of Start (`head`) and Step (`link`) are, and what a punctured key computes. In particular, running
the chain backwards from the true blocks and the true last tag gives the true first tag (`explain_post`). -/

open scoped Classical

noncomputable section

namespace Pke.Path

variable {n ρ s a : ℕ} {Ks : Type}

/-! ## Words -/

theorem flat_injective : Function.Injective (flat : Blocks a s → _) := (blocks a s).symm.injective

/-- As a list of bits, a name is the concatenation of its blocks. -/
private theorem ofFn_flat (m : Blocks a s) : List.ofFn (flat m) = (List.ofFn fun i => List.ofFn (m i)).flatten := by
  rw [List.ofFn_mul]
  refine congrArg (fun f => (List.ofFn f).flatten) (funext fun i => congrArg List.ofFn (funext fun j => ?_))
  rw [← congrFun₂ ((blocks a s).apply_symm_apply m) i j]
  exact congrArg (flat m) (Fin.ext (by simp [Nat.add_comm, Nat.mul_comm]))

theorem ofFn_flat_cons (y : V s) (m : Blocks a s) :
    List.ofFn (flat (Fin.cons y m : Blocks (a + 1) s)) = List.ofFn y ++ List.ofFn (flat m) := by
  simp only [ofFn_flat, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons]

theorem ofFn_flat_snoc (m : Blocks a s) (y : V s) :
    List.ofFn (flat (Fin.snoc m y : Blocks (a + 1) s)) = List.ofFn (flat m) ++ List.ofFn y := by
  simp only [ofFn_flat, List.ofFn_succ_last, Fin.snoc_castSucc, Fin.snoc_last, List.flatten_concat]

theorem block_injective (pos : 0 < s) : Function.Injective (block s) :=
  fun _ _ h => congrFun h ⟨0, pos⟩

/-- A word branches off the path to `z` exactly when the two have a common prefix that is followed by different bits. -/
private theorem leaves_iff {d : ℕ} {p : List F2} {z : V d} :
    Leaves p z ↔ ∃ u b v q, List.ofFn z = u ++ b :: v ∧ p = u ++ (b + 1) :: q := by
  constructor
  · rintro ⟨i, q, rfl⟩
    have lt : i.1 < (List.ofFn z).length := by simp
    refine ⟨(List.ofFn z).take i, z i, (List.ofFn z).drop (i + 1), q, ?_, by simp [leave]⟩
    rw [show z i = (List.ofFn z)[i.1] by simp, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
  · rintro ⟨u, b, v, q, hz, rfl⟩
    have lt : u.length < d := by simpa using (congrArg List.length hz).ge.trans_lt' (by simp)
    have letter : z ⟨u.length, lt⟩ = b := by simpa [lt] using congrArg (·[u.length]?) hz
    exact ⟨⟨u.length, lt⟩, q, by simp [leave, hz, letter]⟩

/-- If a word branches off a name without its first block, then it branches off the whole name after any block is put in
front. So the co-path of the current key suffices to simulate Step. -/
theorem leaves_cons (y y' : V s) (m : Blocks a s) (l : Fin (a * s)) :
    Leaves (List.ofFn y' ++ leave (flat m) l) (flat (Fin.cons y m : Blocks (a + 1) s)) := by
  rw [leaves_iff, ofFn_flat_cons]
  by_cases h : y' = y
  · obtain ⟨u, b, v, q, hz, hp⟩ := leaves_iff.1 (leaves_leave (flat m) l)
    exact ⟨List.ofFn y ++ u, b, v, q, by rw [hz, List.append_assoc], by rw [h, hp, List.append_assoc]⟩
  · obtain ⟨u, b, v, q, hz, hp⟩ := leaves_iff.1 (leaves_ofFn h)
    exact ⟨u, b, v ++ _, q ++ _, by rw [hz, List.append_assoc, List.cons_append],
      by rw [hp, List.append_assoc, List.cons_append]⟩

/-- If a word branches off a name without its last block, then it branches off the whole name. So the co-path of the
next key suffices to simulate Step. -/
theorem leaves_snoc (m : Blocks a s) (y : V s) (l : Fin (a * s)) :
    Leaves (leave (flat m) l) (flat (Fin.snoc m y : Blocks (a + 1) s)) := by
  obtain ⟨u, b, v, q, hz, hp⟩ := leaves_iff.1 (leaves_leave (flat m) l)
  exact leaves_iff.2 ⟨u, b, v ++ _, q, by rw [ofFn_flat_snoc, hz, List.append_assoc, List.cons_append], hp⟩

/-! ## Facts about names -/

/-- A name begins with what is left of the first name. -/
private theorem name_of_lt (z y : Blocks a s) {i : Fin (a + 1)} {l : Fin a} (h : i.1 + l.1 < a) :
    name z y i l = z ⟨i + l, h⟩ :=
  Fin.append_left z y ⟨i + l, h⟩

/-- A name ends with the blocks that have been appended so far. -/
private theorem name_of_eq (z y : Blocks a s) {i : Fin (a + 1)} {l l' : Fin a} (h : i.1 + l.1 = a + l'.1) :
    name z y i l = y l' :=
  (congrArg (Fin.append z y) (Fin.ext h)).trans (Fin.append_right z y l')

theorem name_zero (z y : Blocks a s) : name z y 0 = z :=
  funext fun l => (name_of_lt z y (by simp)).trans (by simp)

/-- After all steps, nothing is left of the first name. -/
theorem name_last (z y : Blocks a s) : name z y (Fin.last a) = y :=
  funext fun _ => name_of_eq z y rfl

/-- A step drops the first block and appends a new one. -/
theorem name_succ (z y : Blocks (ρ + 1) s) (i : Fin (ρ + 1)) :
    name z y i.succ = Fin.snoc (Fin.tail (name z y i.castSucc)) (y i) := by
  funext l
  induction l using Fin.lastCases with
  | last => rw [Fin.snoc_last]; exact name_of_eq z y (by simp; omega)
  | cast l => rw [Fin.snoc_castSucc]; exact congrArg (Fin.append z y) (Fin.ext (by simp; omega))

/-- Name number `i` depends only on the first `i` of the appended blocks. -/
theorem name_congr (z : Blocks a s) {y y' : Blocks a s} {i : Fin (a + 1)} (h : ∀ l : Fin a, l.1 < i.1 → y l = y' l) :
    name z y i = name z y' i := by
  funext l
  by_cases lt : i.1 + l.1 < a
  · rw [name_of_lt z y lt, name_of_lt z y' lt]
  · have eq : i.1 + l.1 = a + (⟨i + l - a, by omega⟩ : Fin a).1 := by simp only; omega
    rw [name_of_eq z y eq, name_of_eq z y' eq, h _ (by simp only; omega)]

/-- Changing a block that has not been appended yet does not change the name. -/
theorem name_update (z y : Blocks a s) (w : V s) {l : Fin a} {i : Fin (a + 1)} (h : i.1 ≤ l.1) :
    name z (Function.update y l w) i = name z y i :=
  name_congr z fun _ hl => Function.update_of_ne (Fin.ne_of_lt (hl.trans_le h)) ..

/-- Name number `i` begins with block `i` of the first name. -/
theorem cons_tail_name (z y : Blocks (ρ + 1) s) (i : Fin (ρ + 1)) :
    Fin.cons (z i) (Fin.tail (name z y i.castSucc)) = name z y i.castSucc := by
  rw [show z i = name z y i.castSucc 0 from (name_of_lt z y (i := i.castSucc) (l := 0) i.2).symm, Fin.cons_self_tail]

section Complete
variable {φ φ' : Fin (ρ + 2) → Blocks (ρ + 1) s → Tag ρ s Ks × V s} {j : ℕ} {z y y' : Blocks (ρ + 1) s}

/-- The recurrence for the blocks: from position `j` on, each is the value of its key at the name formed from the
earlier ones. -/
private theorem complete_apply (i : Fin (ρ + 1)) : complete φ j z y i =
    if j ≤ i.1 then (φ i.castSucc (name z (complete φ j z y) i.castSucc)).2 else y i := by
  -- After `k` steps, the positions `j` to `k - 1` hold values of the keys, and all other blocks are as before.
  have all := finRange_foldl_induction (a := y)
    (f := fun y i => if i.1 < j then y else Function.update y i (φ i.castSucc (name z y i.castSucc)).2)
    (fun k w => ∀ i : Fin (ρ + 1), w i =
      if j ≤ i.1 ∧ i.1 < k.1 then (φ i.castSucc (name z w i.castSucc)).2 else y i) (by simp) fun k w hw i => ?_
  · simpa only [Fin.val_last, i.2, and_true] using! all i
  rw [Fin.val_succ]
  rw [Fin.val_castSucc] at hw
  by_cases given : k.1 < j
  · rw [ite_eq_left given, hw i]
    exact if_congr (by omega) rfl rfl
  rw [ite_eq_right given]
  rcases lt_trichotomy i k with lt | rfl | gt
  · rw [Function.update_of_ne lt.ne, name_update z w _ (i := i.castSucc) lt.le, hw i]
    exact if_congr (by omega) rfl rfl
  · rw [Function.update_self, name_update z w _ (i := i.castSucc) le_rfl, ite_eq_left (by omega)]
  · rw [Function.update_of_ne gt.ne', hw i, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The blocks before position `j` are the given ones. -/
theorem complete_of_lt {i : Fin (ρ + 1)} (h : i.1 < j) : complete φ j z y i = y i := by
  rw [complete_apply, ite_eq_right h.not_ge]

/-- From position `j` on, each block is the value of its key at its name. -/
theorem complete_of_le {i : Fin (ρ + 1)} (h : j ≤ i.1) :
    complete φ j z y i = (φ i.castSucc (name z (complete φ j z y) i.castSucc)).2 := by
  rw [complete_apply, ite_eq_left h]

/-- The blocks are uniquely determined by these two properties. -/
theorem eq_complete (lt : ∀ i : Fin (ρ + 1), i.1 < j → y' i = y i)
    (le : ∀ i : Fin (ρ + 1), j ≤ i.1 → y' i = (φ i.castSucc (name z y' i.castSucc)).2) : y' = complete φ j z y := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases lt_or_ge i.1 j with h | h
    · rw [lt i h, complete_of_lt h]
    · rw [le i h, complete_of_le h, name_congr z (i := i.castSucc) ih]

/-- The names up to number `j` contain only given blocks. -/
theorem name_complete {i : Fin (ρ + 2)} (h : i.1 ≤ j) : name z (complete φ j z y) i = name z y i :=
  name_congr z fun _ hl => complete_of_lt (hl.trans_le h)

/-- The blocks do not depend on the first `j` keys. -/
theorem complete_congr (h : ∀ i : Fin (ρ + 2), j ≤ i.1 → φ i = φ' i) : complete φ j z y = complete φ' j z y :=
  eq_complete (fun _ => complete_of_lt) fun i hi => h i.castSucc hi ▸ complete_of_le hi

/-- We may compute block `j` first and treat it as given. This relates two consecutive hybrids. -/
theorem complete_eq_succ (j : Fin (ρ + 1)) :
    complete φ j z y = complete φ (j + 1) z (Function.update y j (φ j.castSucc (name z y j.castSucc)).2) := by
  refine eq_complete (fun i hi => ?_) fun i hi => complete_of_le (Nat.le_of_succ_le hi)
  rcases (Fin.le_def.2 (Nat.le_of_lt_succ hi)).eq_or_lt with rfl | lt
  · rw [complete_of_le le_rfl, name_complete (i := i.castSucc) (j := i) le_rfl, Function.update_self]
  · rw [complete_of_lt lt, Function.update_of_ne lt.ne]

end Complete

variable [AddCommGroup Ks]

/-- If block `i` is the true one, then the masked string for name `i` holds this block and the tag of name `i + 1`. -/
theorem post_name {φ φ' : Blocks (ρ + 1) s → Tag ρ s Ks × V s} {z y : Blocks (ρ + 1) s} {i : Fin (ρ + 1)}
    (h : y i = (φ (name z y i.castSucc)).2) :
    post φ φ' (name z y i.castSucc) = (φ (name z y i.castSucc)).1 + pack (y i) (φ' (name z y i.succ)).1 := by
  rw [post, ← h, ← name_succ]

/-- A right fold whose steps lead from `t (i + 1)` to `t i` ends in `t 0`. -/
private theorem foldr_finRange_eq {α : Type} {m : ℕ} {f : Fin m → α → α} (t : Fin (m + 1) → α)
    (h : ∀ i, f i (t i.succ) = t i.castSucc) : (List.finRange m).foldr f (t (Fin.last m)) = t 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
    exact (congrArg (f 0) (ih (fun i => t i.succ) fun i => h i.succ)).trans (h 0)

/-- Running the chain backwards from the true blocks and the true last tag gives the true first tag. -/
theorem explain_post [Bits Ks] [LinearBits Ks] {φ : Fin (ρ + 2) → Blocks (ρ + 1) s → Tag ρ s Ks × V s}
    {z y : Blocks (ρ + 1) s} (h : ∀ i, y i = (φ i.castSucc (name z y i.castSucc)).2) :
    explain (fun i => post (φ i.castSucc) (φ i.succ) (name z y i.castSucc)) y (φ (Fin.last _) y).1 = (φ 0 z).1 := by
  have := foldr_finRange_eq (f := fun i t => post (φ i.castSucc) (φ i.succ) (name z y i.castSucc) + pack (y i) t)
    (fun i => (φ i (name z y i)).1) fun i => by rw [post_name (h i), LinearBits.add_add_cancel_right]
  rwa [name_last, name_zero] at this

/-! ## Programs -/

namespace Generators
variable (G : Generators n ρ s Ks)

/-- Step walks down the trees of its three nodes at once. -/
private theorem link_node (a : LinkState n) (p : List F2) :
    G.link.node a p = (fun β => G.tree.node (a.1 β) p, G.tree.node a.2 p) := by
  induction p generalizing a with
  | nil => rfl
  | cons b p ih => exact ih _

/-- The state of Step after reading `p`, in terms of its two keys. -/
private theorem link_node_root (k k' : V n) (p : List F2) : G.link.node (G.linkRoot k k') p =
    (fun β => G.tree.node k (List.ofFn (block s β) ++ p), G.tree.node k' p) :=
  (G.link_node _ p).trans (Prod.ext (funext fun _ => (G.tree.node_append ..).symm) rfl)

/-- Step outputs the masked string of the name that has the first block `β` and then the blocks `m`. -/
theorem link_value (k k' : V n) (m : Blocks ρ s) (β : F2) :
    G.link.value (G.linkRoot k k') (flat m) β = post (G.prf k) (G.prf k') (Fin.cons (block s β) m) := by
  have next (y : V s) : G.prf k' (Fin.snoc m y) = G.tree.value (G.tree.node k' (List.ofFn (flat m))) y := by
    rw [prf, Program.value, ofFn_flat_snoc, Program.node_append, Program.value]
  rw [Program.value, link_node_root, post, Fin.tail_cons, next, prf, Program.value, ofFn_flat_cons]
  rfl

/-- The co-path of Step consists of nodes of its two keys. -/
theorem link_leaving (k k' : V n) (z : V (ρ * s)) (l : Fin (ρ * s)) : G.link.leaving (G.linkRoot k k') z l =
    (fun β => G.tree.node k (List.ofFn (block s β) ++ leave z l), G.tree.node k' (leave z l)) :=
  G.link_node_root k k' _

/-- Start records the bits that it reads, and walks down the trees of its two keys. -/
private theorem head_node (a : HeadState n ρ s Ks) (p : List F2) :
    G.head.node a p = (p.foldl shiftIn a.1, G.tree.node a.2.1 p, G.seeds.node a.2.2.1 p, a.2.2.2) := by
  induction p generalizing a with
  | nil => rfl
  | cons b p ih => exact ih _

/-- The co-path of Start is made from the co-paths of its two keys. -/
theorem head_leaving (k : V n) (ω : V n × Hash n ρ s × Hidden n ρ s Ks) (z : V ((ρ + 1) * s)) :
    G.head.leaving (0, k, ω) z =
      fun l => ((leave z l).foldl shiftIn 0, G.tree.leaving k z l, G.seeds.leaving ω.1 z l, ω.2) :=
  funext fun _ => G.head_node _ _

/-- Start outputs the tag of the name `z`, unless the seed for `z` opens the hidden branch. -/
theorem head_value (k : V n) (ω : V n × Hash n ρ s × Hidden n ρ s Ks) (z : Blocks (ρ + 1) s) :
    G.head.value (0, k, ω) (flat z) =
      let v := ω.2.2 + G.long (G.seeds.value ω.1 (flat z) + linearHash ω.2.1 (flat z))
      if v.1 = 0 then G.pay v.2 z else (G.prf k z).1 := by
  rw [Program.value, head_node, foldl_shiftIn]
  simp only [head, flat, LinearEquiv.apply_symm_apply]
  rfl

end Generators

/-! ## Puncturing of keys -/

namespace Parts
variable {R₀ E₀ R₁ E₁ : Type} {S : Parts n ρ s Ks R₀ E₀ R₁ E₁} {ν ν' : Blocks (ρ + 1) s}
  {L : Fin ((ρ + 1) * s) → V n}

/-- A key that is not punctured computes its usual function. -/
theorem cutPrf_whole (k : V n) : S.cutPrf (whole k) = S.prf k :=
  funext fun _ => S.tree.value_whole ..

/-- At the name where it is punctured, a key returns the value `o` that is stored with it. -/
theorem cutPrf_cut_self (o : Tag ρ s Ks × V s) : S.cutPrf (cut (flat ν) L o) ν = o := S.tree.value_cut_self ..

/-- At other names, the stored value plays no part. -/
theorem cutPrf_cut_congr (o o' : Tag ρ s Ks × V s) (ne : ν' ≠ ν) :
    S.cutPrf (cut (flat ν) L o) ν' = S.cutPrf (cut (flat ν) L o') ν' :=
  congrArg (S.tree.punctured _).out (S.tree.node_cut_congr L o o' (leaves_ofFn (flat_injective.ne ne)))

/-- A punctured key agrees with the original key at all other names. -/
theorem cutPrf_cut_leaving (k : V n) (o : Tag ρ s Ks × V s) (ne : ν' ≠ ν) :
    S.cutPrf (cut (flat ν) (S.tree.leaving k (flat ν)) o) ν' = S.prf k ν' :=
  S.tree.value_cut_leaving k o (flat_injective.ne ne)

end Parts

end Pke.Path
