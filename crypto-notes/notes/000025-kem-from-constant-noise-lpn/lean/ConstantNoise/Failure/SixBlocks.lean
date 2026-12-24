import ConstantNoise.Failure.Classes
import ConstantNoise.Failure.Levels
import ConstantNoise.Failure.SortedBlocks

/-!
# Six blocks

If the message is not a candidate, then the blocks that are not leading, sorted by their true scores, are *lost*: they
show a profile, and unless only three remain, one of them has a wrong symbol above all their true ones. The sum of
`Tables.lean` bounds the probability of this for one choice and order of the blocks, and a union bound does the rest.
-/

noncomputable section
namespace ConstantNoise.Failure
open Finset Real

namespace Certificate
variable (C : Certificate) (extra : ℕ)

/-- The blocks of the scheme, with the ranges of the certificate. -/
def blocks : Blocks SharedNoise Block where
  noise := sharedNoise
  typical := Typical
  count := extra + 3
  block E := blockLaw (syndromeNoise E)
  N := C.edges.length + 1
  range b := rangeOf C.edges (signSum b.1)
  range_lt _ := Nat.lt_succ_of_le (rangeOf_le (.inl (entry_length _)))

/-- No true score wraps around. The block at the position `star` has a wrong symbol that reaches the range `top`. -/
def role (star : Option (Fin (extra + 3))) (top : ℕ) (i : Fin (extra + 3)) : Role Block where
  classOf b := b.classOf (kindAt extra i)
  also b := signSum b.1 < 13654 ∧ (star = some i → b.WrongReaches (entry C.edges top))
  table := C.tableAt extra star i
  unit := (if star = some i then value (2 ^ 30 * reach C.edges top) else 1) / one ^ 2

/-- These blocks, in this order, are lost. -/
structure Lost (x : Fin (extra + 3) → Block) : Prop where
  sorted : Monotone fun i => rangeOf C.edges (signSum (x i).1)
  noWrap : ∀ i, signSum (x i).1 < 13654
  shows : Shows (repeatLast C.profiles) (List.ofFn fun i => (x i).classOf (kindAt extra i))
  wrong : extra ≠ 0 → ∃ i, (x i).WrongReaches (entry C.edges (rangeOf C.edges (signSum (x 0).1)))

variable {extra}

/-- A block has its true score by its error pattern, and then its class by its inner code. -/
theorem pr_block_le {ν : Law (Str 64)} {G : Block → Prop} {First : Pattern → Prop} {p q : ℝ} (q0 : 0 ≤ q)
    (first : (errorPattern ν).pr First ≤ p) (second : ∀ e ℓ, G (e, ℓ) → First e ∧ ((unif _).pr fun ℓ => G (e, ℓ)) ≤ q) :
    (blockLaw ν).pr G ≤ p * q := by
  classical
  refine le_trans ?_ (mul_le_mul_of_nonneg_right first q0)
  rw [blockLaw, Law.pr_prod, Law.pr_eq _ First, ← Law.ex_mul_const]
  refine Law.ex_mono _ fun e => ?_
  by_cases possible : ∃ ℓ, G (e, ℓ)
  · obtain ⟨holds, bound⟩ := possible.elim (second e)
    rwa [ite_eq_left holds, one_mul]
  · rw [Law.pr_eq_zero _ (not_exists.1 possible)]
    split_ifs <;> positivity

/-- The tables bound the joint probability of a range and a class. -/
theorem fits (le : extra ≤ 3) (star : Option (Fin (extra + 3))) (top : ℕ) (i : Fin (extra + 3)) :
    (C.blocks extra).Fits (C.role extra star top i) := by
  have high0 := value_nonneg (2 ^ 30 * reach C.edges top)
  refine ⟨div_nonneg (by split_ifs; exacts [high0, zero_le_one]) (sq_nonneg _), fun _ => classOf_lt _, fun j _ => ?_⟩
  obtain ⟨Λ, tame, inRange⟩ := pr_range (m := extra + 3) (by omega) C.edges j
  refine ⟨Λ, tame, fun E typical c => ?_⟩
  have hj : j < C.edges.length + 1 := ‹_›
  dsimp only [blocks, role, tableAt]
  split_ifs with starred <;> rw [table, entry_map_range _ hj]
  · refine (pr_block_le (mul_nonneg high0 (value_nonneg (classTail (starredBound (reach C.edges j)) (kindAt extra i) c)))
      (inRange E typical) ?_).trans_eq (by simp only [value, Nat.cast_mul]; ring)
    rintro e _ ⟨⟨rfl, noWrap, -⟩, -⟩
    exact ⟨rfl, (Law.pr_mono _ fun ℓ h => ⟨h.1.2.2 starred, h.2⟩).trans (pr_classTail (edge_le_level C.edges_le noWrap)
      (pr_exists_wrong (pr_reaches e _ top)) (fun R t => pr_starredBound (pr_reaches e _ _) R t (pr_reaches e _ top)) _ c)⟩
  · refine (pr_block_le (mul_nonneg zero_le_one (value_nonneg (classTail (rivalsBound (reach C.edges j)) (kindAt extra i) c)))
      (inRange E typical) ?_).trans_eq (by simp only [value, Nat.cast_mul]; ring)
    rintro e _ ⟨⟨rfl, noWrap, -⟩, -⟩
    exact ⟨rfl, (Law.pr_mono _ fun ℓ h => ⟨trivial, h.2⟩).trans (pr_classTail (edge_le_level C.edges_le noWrap)
      (Law.pr_le_one _ fun _ => True) (fun R t => (Law.pr_mono _ fun _ => And.right).trans
        ((fewRivals_rivalsBound (pr_reaches e _ _) R t).pr_le.trans (one_mul _).ge)) _ c)⟩

/-- The paper's Ψ. The high wrong symbol is either ignored or sought in each block in turn, whichever is better. -/
theorem mean_atRange (le : extra ≤ 3) {j : ℕ} (hj : j < C.edges.length + 1) :
    (C.blocks extra).Mean (extra + 3)
      (fun E => ((blockLaw (syndromeNoise E)).iid _).pr fun x => rangeOf C.edges (signSum (x 0).1) = j ∧ C.Lost extra x)
      (value (C.atRange extra j) / ((one ^ 2) ^ (extra + 3) : ℕ)) := by
  have sums (star) : (C.blocks extra).Mean (extra + 3)
      (fun E => (((C.blocks extra).block E).iid _).pr fun x =>
        (C.blocks extra).range (x 0) = j ∧ (C.blocks extra).Sorted (C.role extra star j) (repeatLast C.profiles) x)
      ((∏ i, (C.role extra star j i).unit) * entry (C.weights extra star) j) :=
    C.weights_eq extra star ▸ (C.blocks extra).mean_first (r := extra + 2) (C.fits le star j) hj (repeatLast C.profiles)
  have plain := (sums none).mono (v := value (one * entry (C.weights extra none) j) / ((one ^ 2) ^ (extra + 3) : ℕ))
    (g := fun E => ((blockLaw (syndromeNoise E)).iid _).pr fun x => rangeOf C.edges (signSum (x 0).1) = j ∧ C.Lost extra x)
    (fun E _ => Law.pr_mono _ fun x ⟨first, lost⟩ => ⟨first, lost.sorted, fun i => ⟨lost.noWrap i, nofun⟩, lost.shows⟩)
    (by simp [role, value, one_pos'.ne', div_eq_inv_mul])
  simp only [atRange, min_def]
  split_ifs with three
  · exact plain
  · exact plain
  refine (MeanAtMost.sum univ fun i _ => sums (some i)).mono (fun E _ => ?_) (le_of_eq ?_)
  · refine le_trans (Law.pr_mono _ ?_) (Law.pr_exists_le _ _)
    rintro x ⟨first, lost⟩
    obtain ⟨star, wrong⟩ := lost.wrong three
    exact ⟨star, first, lost.sorted, fun i => ⟨lost.noWrap i, fun e => Option.some.inj e ▸ first ▸ wrong⟩, lost.shows⟩
  · simp only [role, prod_div_distrib, Option.some.injEq, prod_ite_eq, mem_univ, ite_true, prod_const, card_univ,
      Fintype.card_fin, ← mul_sum, List.sum_ofFn]
    generalize 2 ^ 30 * reach C.edges j = high
    simp only [value, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]
    ring

/-- The sum over the range of the best remaining block. -/
theorem mean_lost (le : extra ≤ 3) :
    (C.blocks extra).Mean (extra + 3) (fun E => ((blockLaw (syndromeNoise E)).iid _).pr (C.Lost extra))
      (value (C.total extra) / ((one ^ 2) ^ (extra + 3) : ℕ)) := by
  refine (MeanAtMost.sum (range (C.edges.length + 1)) fun j hj => C.mean_atRange le (mem_range.1 hj)).mono
    (fun E _ => (Law.pr_mono _ fun x lost => ?_).trans (Law.pr_exists_mem_le _ _ _)) ?_
  · exact ⟨_, mem_range.2 ((C.blocks extra).range_lt (x 0)), rfl, lost⟩
  · rw [← sum_div, ← value_sum, total]

variable (extra) in
/-- Some `extra + 3` of the six blocks are lost, in some order. -/
def SomeLost (x : Fin 6 → Block) : Prop := ∃ e : Fin (extra + 3) ↪ Fin 6, C.Lost extra fun i => x (e i)

end Certificate

/-- The shared noise and the six blocks. -/
def sixBlocks : Law (SharedNoise × (Fin 6 → Block)) :=
  sharedNoise.bind fun E => ((blockLaw (syndromeNoise E)).iid (Fin 6)).map fun x => (E, x)

/-- The paper's lemma on six blocks: Ω bounds the probability that some blocks are lost. -/
theorem Certificate.pr_someLost (C : Certificate) {extra : ℕ} (le : extra ≤ 3) :
    (sixBlocks.pr fun p => Typical p.1 ∧ C.SomeLost extra p.2) ≤ value (C.bound extra) := by
  classical
  have total := (MeanAtMost.sum (univ : Finset (Fin (extra + 3) ↪ Fin 6)) fun _ _ => C.mean_lost le).ex_le
  rw [sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
    ← value_mul] at total
  rw [sixBlocks, Law.pr_bind]
  refine le_trans (Law.ex_mono _ fun E => ?_) (total.trans (div_le_value_divUp _ _))
  rw [Law.pr_map]
  split_ifs with typical
  · refine (Law.pr_mono _ fun _ => And.right).trans ((Law.pr_exists_le _ _).trans (sum_le_sum fun e _ => ?_))
    rw [Law.iid, Law.iid, ← Law.pi_map_comp (fun _ => blockLaw (syndromeNoise E)) e.injective, Law.pr_map]
  · exact (Law.pr_eq_zero _ fun _ h => typical h.1).le

/-- A rejected tuple shows a profile. -/
theorem Certificate.shows (C : Certificate) {c : List ℕ} {c₄ c₅ : ℕ} (complete : C.complete c.length = true)
    (small : ∀ x ∈ c ++ [c₄, c₅], x < 33) (rejected : ¬ Accepted c c₄ c₅) : Shows C.profiles (c ++ [c₄, c₅]) :=
  shows_of_covers (by rw [List.length_append]; exact complete) small (by simpa using rejected)

/-- If the message is not a candidate and no true score wraps around, then some blocks are lost. -/
theorem Defeats.someLost {x : Fin 6 → Block} (h : Defeats x) (noWrap : ∀ g, signSum (x g).1 < 13654) :
    ∃ extra ≤ 3, ∀ C : Certificate, C.complete extra = true → C.SomeLost extra x := by
  obtain ⟨v, no⟩ := h
  obtain ⟨extra, le, e, injective, sorted, rejected, wrong⟩ := not_candidate no fun g => (signSum (x g).1 + 1).toNat
  refine ⟨extra, le, fun C complete => ⟨⟨e, injective⟩, fun i j le => ?_, fun i => noWrap _, ?_, fun some => ?_⟩⟩
  · have order := sorted le
    have range := rangeOf_spec C.edges (signSum (x (e j)).1)
    simp only [Function.comp_apply, Function.Embedding.coeFn_mk] at order ⊢
    exact rangeOf_le (by omega)
  · obtain ⟨actual, hactual⟩ : ∃ actual, classIn (fun g => (x g).levels (v g)) v = actual := ⟨_, rfl⟩
    have bounded (kind g) : actual kind g ≤ (x g).classOf kind := hactual ▸ classOf_mono (((x g).fewAhead _).rank_le_bound kind)
    have small (kind g) : actual kind g < 33 := (bounded kind g).trans_lt (classOf_lt _)
    rw [hactual] at rejected
    refine Shows.mono (cs := List.ofFn fun i => actual (kindAt extra i) (e i)) ?_
      (List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by rw [List.get_ofFn, List.get_ofFn]; exact bounded _ _⟩)
    have shape : (List.ofFn fun i => actual (kindAt extra i) (e i)) =
        (List.ofFn fun i : Fin extra => actual .global (e (i.castAdd 3))) ++ [actual (lastKind extra) (e (Fin.natAdd extra 0))] ++
          [actual (lastKind extra) (e (Fin.natAdd extra 1)), actual (lastKind extra) (e (Fin.natAdd extra 2))] := by
      rw [List.ofFn_add, List.append_assoc]
      congr 1
      · exact congrArg List.ofFn (funext fun i => by rw [kindAt, ite_eq_left (by exact i.2)]; rfl)
      · simp [kindAt]
    rw [shape]
    refine Shows.repeatLast ?_
    rw [List.append_assoc]
    refine C.shows (by rwa [List.length_ofFn]) (by simp [or_imp, forall_and, small]) ?_
    rw [min_def]
    split_ifs
    exacts [rejected 1 (by decide), rejected 2 (by decide)]
  · obtain ⟨j, u, ne, above⟩ := wrong (Nat.pos_of_ne_zero some)
    refine ⟨j, v (e j) + u, ZModModule.sub_eq_add (v (e j)) u ▸ sub_ne_zero.2 ne.symm, ?_⟩
    exact (edge_le_level C.edges_le (noWrap (e 0))).trans ((Block.levels_self _ _).ge.trans (above 0))

end ConstantNoise.Failure
