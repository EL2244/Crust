import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.TableOfQueries
/-!
# Every link of the chain is needed

To hash a message as the sender does, the attacker needs the sum of the `n` shares of its chain. Either she
has asked for all `n` steps, or she names the sum although she has not yet asked for some step `j`.

The second case is rare. Add a string `t` to the share of step `j`. All 2^208 hash functions that arise in
this way are equally likely, and look the same to her until she asks for that step or names the right sum.
Each of her queries is right for at most one `t`.

So she reaches the ends of hardly more than one chain for every `n` queries
(`mean_hits_le_mean_queries`). The theorem concerns any list of queries with the property `FewEarlyHits`.
The run that is answered from the table has it (`fewEarlyHits_queriesOfRun`).
-/
noncomputable section
namespace ShannonKEM.Transform
open Classical Sum
variable {lm n j : ℕ} {H H' : Hash lm} {q : HashInput lm → Bit} {I K C ι : Type}
  {p r stop : (HashInput lm → Bit) → Prop}

/-! ## Lists of queries -/

/-- The list has a query in `p`, with no query in `stop` before it. -/
def OccursBefore (p stop : (HashInput lm → Bit) → Prop) : List (HashInput lm → Bit) → Prop
  | [] => False
  | q :: l => p q ∨ ¬ stop q ∧ OccursBefore p stop l

/-- The number of the queries in `p`, as a rational number. -/
def countQueries (p : (HashInput lm → Bit) → Prop) : List (HashInput lm → Bit) → ℚ
  | [] => 0
  | q :: l => ind (p q) + countQueries p l

theorem countQueries_nonneg : ∀ l, 0 ≤ countQueries p l
  | [] => le_rfl
  | _ :: l => add_nonneg (ind_nonneg _) (countQueries_nonneg l)

theorem ind_occursBefore_le : ∀ l, ind (OccursBefore p stop l) ≤ countQueries p l
  | [] => (ind_neg id).le
  | _ :: l => (ind_or (Or.imp_right And.right)).trans (add_le_add le_rfl (ind_occursBefore_le l))

theorem occursBefore_mono (larger : ∀ q, p q → r q) : ∀ l, OccursBefore p stop l → OccursBefore r stop l
  | [], h => h
  | _ :: l, h => h.imp (larger _) (And.imp_right (occursBefore_mono larger l))

/-- A query in `p` comes before any in `stop`, unless there is one in `stop`. -/
theorem occursBefore_or_stopped :
    ∀ l, OccursBefore p NoEvent l → OccursBefore p stop l ∨ OccursBefore stop NoEvent l
  | [] => .inl
  | q :: l => by
    have ih := occursBefore_or_stopped l
    simp only [OccursBefore, NoEvent] at ih ⊢
    tauto

/-- Disjoint parts of `r` receive no more queries than `r` does. -/
theorem sum_countQueries_le [Fintype I] (p : I → (HashInput lm → Bit) → Prop)
    (disjoint : ∀ q i k, p i q → p k q → i = k) (inside : ∀ q i, p i q → r q) :
    ∀ l, ∑ i, countQueries (p i) l ≤ countQueries r l
  | [] => (Fintype.sum_eq_zero _ fun _ => rfl).le
  | q :: l => Finset.sum_add_distrib.trans_le <|
    add_le_add (sum_ind_le_of_unique (disjoint q) (inside q)) (sum_countQueries_le p disjoint inside l)

/-! ## Shifting one share

A *point* `x` consists of a seed, a salt and a message. Each has a chain of its own. -/

variable (x : Bytes40 × (SaltAndMessage lm → Bit))

/-- The query has the seed, the salt and the message `x`. -/
def ConcernsPoint (q : HashInput lm → Bit) : Prop := seedField q = x.1 ∧ q ∘ inr = x.2

/-- A hit: the renamed query `q` asks for the sender's randomness for `x`, with the right sum. -/
def EndsChain (q : HashInput lm → Bit) : Prop :=
  ConcernsPoint x q ∧ HasUse 5 q ∧ clearSum (q ∘ inl) = q ∘ inl

/-- The query asks for step `j` of the chain of `x`, with any link. -/
def AsksStep (j : ℕ) (q : HashInput lm → Bit) : Prop :=
  ConcernsPoint x q ∧ ((q ∘ inl) ∘ inl) ∘ inl = prefixBits 6 j

/-- Add `t` to the share in every answer for step `j`. -/
def shiftShare (j : ℕ) (t : Fin 208 → Bit) (H : Hash lm) : Hash lm :=
  fun q i => H q i + if AsksStep x j q ∧ 208 ≤ i.1 then bitAt t (i - 208) else 0

/-- The same change, for a renamed hash function. It moves the right sum by `t`. -/
def shiftedHash (n j : ℕ) (t : Fin 208 → Bit) (H : Hash lm) : Hash lm :=
  unchained n (shiftShare x j t (unchained n H))

variable {x} {t t' : Fin 208 → Bit}

theorem endsChain_streamLabel {a k} {w : SaltAndMessage lm → Bit} :
    EndsChain (a, w) (Sum.elim (streamLabel 5 k a) w) :=
  ⟨⟨rfl, rfl⟩, (hasUse_hashInput (v := fun _ => 0) (by decide)).2 rfl, clearSum_streamLabel⟩

theorem hasUse_of_asksStep (step : AsksStep x j q) : HasUse 6 q := fun i =>
  (congrFun step.2 _).trans
    ((hasUse_hashInput (a := x.1) (v := chainField q) (w := x.2) (by decide)).2 rfl i)

theorem concernsPoint_addChainSum : ConcernsPoint x (addChainSum n H q) ↔ ConcernsPoint x q := by
  unfold addChainSum; split <;> exact .rfl

theorem asksStep_addChainSum : AsksStep x j (addChainSum n H q) ↔ AsksStep x j q := by
  unfold addChainSum; split <;> exact .rfl

theorem shiftShare_of_not_asksStep (other : ¬ AsksStep x j q) : shiftShare x j t H q = H q := by
  funext i
  simp [shiftShare, other]

/-- A shift is its own inverse, so it keeps the hash function uniform. -/
theorem shiftedHash_shiftedHash : shiftedHash x n j t (shiftedHash x n j t H) = H := by
  have twice (G : Hash lm) : shiftShare x j t (shiftShare x j t G) = G :=
    funext₂ fun _ _ => CharTwo.add_cancel_right _ _
  rw [shiftedHash, shiftedHash, unchained_unchained, twice, unchained_unchained]

/-- It commutes with any change at inputs whose use is neither 5 nor 6. -/
theorem shiftedHash_replaceOn (elsewhere : ∀ q, p q → ¬ HasUse 5 q ∧ ¬ HasUse 6 q) (H1 H : Hash lm) :
    shiftedHash x n j t (replaceOn p H1 H) = replaceOn p H1 (shiftedHash x n j t H) := by
  rw [shiftedHash, shiftedHash, unchained_replaceOn elsewhere,
    ← unchained_replaceOn elsewhere H1 (shiftShare x j t _)]
  refine congrArg _ (funext₂ fun q i => ?_)
  by_cases replaced : p q
  · have other : ¬ AsksStep x j q := fun step => (elsewhere q replaced).2 (hasUse_of_asksStep step)
    simp [shiftShare, replaceOn, replaced, other]
  · simp [shiftShare, replaceOn, replaced]

theorem shiftedHash_extend {e : I → HashInput lm → Bit}
    (elsewhere : ∀ i, ¬ HasUse 5 (e i) ∧ ¬ HasUse 6 (e i)) (H : Hash lm) (y) :
    shiftedHash x n j t (Function.extend e y H) = Function.extend e y (shiftedHash x n j t H) := by
  rw [extend_eq_replaceOn, extend_eq_replaceOn e (shiftedHash x n j t H)]
  exact shiftedHash_replaceOn (fun _ ⟨i, hi⟩ => hi ▸ elsewhere i) _ _

/-- Unless the attacker asks for step `j`, her answer does not depend on the shift. -/
theorem shiftedHash_answer (other : ¬ AsksStep x j q) :
    shiftedHash x n j t H (addChainSum n (shiftedHash x n j t H) q) = unchained n H q := by
  rw [shiftedHash, addChainSum_unchained, unchained_addChainSum, shiftShare_of_not_asksStep other]

theorem shiftedHash_of_other_use (notCoins : ¬ HasUse 5 q) (notStep : ¬ HasUse 6 q) :
    shiftedHash x n j t H q = H q := by
  rw [shiftedHash, unchained_of_not_hasUse notCoins,
    shiftShare_of_not_asksStep (mt hasUse_of_asksStep notStep), unchained_of_not_hasUse notCoins]

/-- The chains of the other points keep their sums. -/
theorem addChainSum_shiftedHash (other : ¬ (ConcernsPoint x q ∧ HasUse 5 q)) :
    addChainSum n (shiftedHash x n j t H) q = addChainSum n H q := by
  rw [shiftedHash, addChainSum_unchained, addChainSum, addChainSum]
  split_ifs with use
  · have steps (k v) : shiftShare x j t (unchained n H) (hashInput 6 k (seedField q) v (q ∘ inr)) =
        H (hashInput 6 k (seedField q) v (q ∘ inr)) :=
      (shiftShare_of_not_asksStep (q := hashInput 6 k (seedField q) v (q ∘ inr))
        fun step => other ⟨step.1, use⟩).trans
        (unchained_of_step ((hasUse_hashInput (d := 6) (by decide)).2 rfl))
    rw [(link_chainSum_congr n fun k _ => steps k _).2]
  · rfl

theorem shiftedHash_of_other_point (other : ¬ ConcernsPoint x q) : shiftedHash x n j t H q = H q := by
  have renamed : ¬ ConcernsPoint x (addChainSum n H q) := mt concernsPoint_addChainSum.1 other
  have answer := shiftedHash_answer (n := n) (t := t) (H := H) (j := j) (mt And.left renamed)
  rwa [addChainSum_shiftedHash (mt And.left renamed), addChainSum_addChainSum,
    unchained_addChainSum] at answer

/-- The shift leaves the next link as it is, ... -/
theorem piece_shiftShare_link : piece 0 (shiftShare x j t H q) = piece 0 (H q) := by
  funext i
  refine ite_congr rfl (fun inside => ?_) fun _ => rfl
  simp [bitAt, shiftShare, not_le.2 inside]

/-- ... and adds `t` to the share. -/
theorem piece_shiftShare_share (step : AsksStep x j q) (i : Fin 256) :
    piece 208 (shiftShare x j t H q) i = piece 208 (H q) i + padShare t i := by
  by_cases inside : i.1 < 208
  · simp [piece, padShare, bitAt, shiftShare, step, inside, show 208 + i.1 < 1088 by omega]
  · simp [piece, padShare, bitAt, inside]

/-- So the chain has the same links, and after step `j` its sum has moved by `t`. -/
theorem link_chainSum_shiftShare (hj : j < 2 ^ 56) : ∀ k, k ≤ 2 ^ 56 →
    link (shiftShare x j t H) x.1 x.2 k = link H x.1 x.2 k ∧
      chainSum (shiftShare x j t H) x.1 x.2 k =
        fun i => chainSum H x.1 x.2 k i + if j < k then padShare t i else 0
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, short => by
    obtain ⟨links, sums⟩ := link_chainSum_shiftShare hj k (by omega)
    rw [link, link, chainSum, chainSum, links, sums]
    refine ⟨piece_shiftShare_link, funext fun i => ?_⟩
    obtain rfl | other := eq_or_ne j k
    · rw [piece_shiftShare_share (q := hashInput 6 j x.1 _ x.2) ⟨⟨rfl, rfl⟩, rfl⟩]
      simp [add_assoc]
    · rw [shiftShare_of_not_asksStep (j := j) (q := hashInput 6 k x.1 _ x.2) fun step =>
        other (prefixBits_inj (d := 6) (d' := 6) (j := k) (by decide) (by omega) hj step.2).2.symm]
      simp only [show j < k + 1 ↔ j < k by omega]
      exact add_right_comm ..

/-- One query has the right sum for at most one shift. -/
theorem shift_unique (hj : j < n) (hn : n < 2 ^ 56)
    (right : EndsChain x (addChainSum n (shiftedHash x n j t H) q))
    (right' : EndsChain x (addChainSum n (shiftedHash x n j t' H) q)) : t = t' := by
  have value {t} (right : EndsChain x (addChainSum n (shiftedHash x n j t H) q)) (i : Fin 208) :
      chainField q ⟨i, by omega⟩ + (chainSum (unchained n H) x.1 x.2 n ⟨i, by omega⟩ + t i) = 0 := by
    obtain ⟨seed, point⟩ := concernsPoint_addChainSum.1 right.1
    have zero := clearSum_eq_self_iff.1 right.2.2 ⟨i, by omega⟩ i.2
    rw [shiftedHash, addChainSum_unchained, addChainSum, ite_eq_left (hasUse_addChainSum.1 right.2.1), seed,
      point, (link_chainSum_shiftShare (by omega) n (by omega)).2] at zero
    simpa only [withChainField, Function.comp, Sum.elim_inl, Sum.elim_inr, ite_eq_left hj, padShare, bitAt,
      dite_eq_left i.2] using zero
  exact funext fun i => add_left_cancel (add_left_cancel ((value right i).trans (value right' i).symm))

/-- Under all other shifts it has the same effect on the table. -/
theorem recordQuery_shiftedHash {lg b} (wrong : ¬ EndsChain x (addChainSum n (shiftedHash x n j t H) q))
    (wrong' : ¬ EndsChain x (addChainSum n (shiftedHash x n j t' H) q)) :
    recordQuery lg (addChainSum n (shiftedHash x n j t H) q) b =
      recordQuery lg (addChainSum n (shiftedHash x n j t' H) q) b := by
  by_cases attempt : ConcernsPoint x q ∧ HasUse 5 q
  · have ends {G} (right : clearSum (addChainSum n G q ∘ inl) = addChainSum n G q ∘ inl) :
        EndsChain x (addChainSum n G q) :=
      ⟨concernsPoint_addChainSum.2 attempt.1, hasUse_addChainSum.2 attempt.2, right⟩
    rw [recordQuery, recordQuery, ite_eq_right (mt ends wrong), ite_eq_right (mt ends wrong'), clearSum_addChainSum,
      clearSum_addChainSum, addChainSum_other_fields.2, addChainSum_other_fields.2]
  · rw [addChainSum_shiftedHash attempt, addChainSum_shiftedHash attempt]

/-! ## Hits that come before a step -/

/-- Let `L t` be the attacker's queries under the shift `t`, and let `A` be the shifts that she has not yet
ruled out. The number of these with a hit before step `j` is at most twice the mean number of her queries
about `x`. -/
def FewEarlyHits (x : Bytes40 × (SaltAndMessage lm → Bit)) (j : ℕ) (A : (Fin 208 → Bit) → Prop)
    (L : (Fin 208 → Bit) → List (HashInput lm → Bit)) : Prop :=
  (∑ t, ind (A t)) * (∑ t, ind (A t ∧ OccursBefore (EndsChain x) (AsksStep x j) (L t))) ≤
    2 * (∑ t, ind (A t) * countQueries (ConcernsPoint x) (L t))

variable {A : (Fin 208 → Bit) → Prop} {L L' : (Fin 208 → Bit) → List (HashInput lm → Bit)}
attribute [local irreducible] avg

theorem FewEarlyHits.of_no_hit (never : ∀ t, A t → ¬ OccursBefore (EndsChain x) (AsksStep x j) (L t)) :
    FewEarlyHits x j A L := by
  rw [FewEarlyHits, Fintype.sum_eq_zero (fun t => ind (A t ∧ _)) fun t => ind_neg (not_and.2 (never t)),
    mul_zero]
  exact mul_nonneg zero_le_two
    (Finset.sum_nonneg fun _ _ => mul_nonneg (ind_nonneg _) (countQueries_nonneg _))

theorem FewEarlyHits.congr (same : ∀ t, A t → L t = L' t) (few : FewEarlyHits x j A L') :
    FewEarlyHits x j A L := by
  have early (t) : A t ∧ OccursBefore (EndsChain x) (AsksStep x j) (L t) ↔
      A t ∧ OccursBefore (EndsChain x) (AsksStep x j) (L' t) :=
    and_congr_right fun h => by rw [same t h]
  have queries (t) : ind (A t) * countQueries (ConcernsPoint x) (L t) =
      ind (A t) * countQueries (ConcernsPoint x) (L' t) := by
    by_cases h : A t
    · rw [same t h]
    · rw [ind_neg h, zero_mul, zero_mul]
  simpa only [FewEarlyHits, early, queries] using few

/-- One more query `y t` at the start, which is a hit for at most one shift. That shift is ruled out
afterwards, and the query is counted for all of them. -/
theorem FewEarlyHits.cons (y : (Fin 208 → Bit) → HashInput lm → Bit) {c : Prop}
    (unique : ∀ t t', EndsChain x (y t) → EndsChain x (y t') → t = t')
    (concerns : ∀ t, ConcernsPoint x (y t) ↔ c)
    (few : FewEarlyHits x j (fun t => A t ∧ ¬ EndsChain x (y t)) L) :
    FewEarlyHits x j A fun t => y t :: L t := by
  have arithmetic {shifts remaining now early later queries queries' : ℚ}
      (ih : remaining * later ≤ 2 * queries') (hshifts : shifts = remaining + now) (once : now ≤ ind c)
      (hearly : early ≤ now + later) (hqueries : shifts * ind c + queries' ≤ queries)
      (hlater : later ≤ remaining) (hs : 0 ≤ shifts) (hn : 0 ≤ now) : shifts * early ≤ 2 * queries := by
    subst hshifts
    linarith [mul_le_mul_of_nonneg_left hearly hs, mul_le_mul_of_nonneg_left hlater hn,
      mul_le_mul_of_nonneg_left once hs, mul_self_nonneg now]
  have once := sum_ind_le_of_unique (a := fun t => A t ∧ EndsChain x (y t))
    (fun _ _ h h' => unique _ _ h.2 h'.2) fun t h => (concerns t).1 h.2.1
  have nonneg (E : (Fin 208 → Bit) → Prop) : 0 ≤ ∑ t, ind (E t) :=
    Finset.sum_nonneg fun _ _ => ind_nonneg _
  unfold FewEarlyHits at few ⊢
  refine arithmetic few ?shifts once ?early ?queries
    (Finset.sum_le_sum fun t _ => ind_le And.left) (nonneg _) (nonneg _)
  case shifts =>
    rw [← Finset.sum_add_distrib]
    refine Fintype.sum_congr _ _ fun t => ?_
    rw [ind_and, ind_and, ind_not]
    ring
  case early =>
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ind_or fun ⟨possible, early⟩ => ?_
    by_cases now : EndsChain x (y t)
    · exact .inl ⟨possible, now⟩
    · exact .inr ⟨⟨possible, now⟩, (early.resolve_left now).2⟩
  case queries =>
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [countQueries, ind_congr (concerns t), mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (ind_le And.left) (countQueries_nonneg _))

/-- The step of the induction over a run. The attacker hashes `q`, and then makes the queries `k b lg`, where
`b` is the answer and `lg` the new table. -/
theorem FewEarlyHits.hash_query {nm : K → LabelPosition → Bit} (hj : j < n) (hn : n < 2 ^ 56)
    (k : Block → QueryTable lm → (Fin 208 → Bit) → List (HashInput lm → Bit)) {lg}
    (noHit : EntriesSatisfy nm (fun q _ => ¬ EndsChain x q) lg)
    (ih : ∀ b lg A, EntriesSatisfy nm (fun q _ => ¬ EndsChain x q) lg → FewEarlyHits x j A (k b lg)) :
    FewEarlyHits x j A fun t => addChainSum n (shiftedHash x n j t H) q ::
      k (shiftedHash x n j t H (addChainSum n (shiftedHash x n j t H) q))
        (recordQuery lg (addChainSum n (shiftedHash x n j t H) q)
          (shiftedHash x n j t H (addChainSum n (shiftedHash x n j t H) q))) t := by
  by_cases step : AsksStep x j q
  · -- She asks for step `j`, so no later hit is early.
    refine .of_no_hit fun t _ early => early.elim (fun now => ?_) fun later => ?_
    · exact not_hasUse_five (hasUse_of_asksStep step) (hasUse_addChainSum.1 now.2.1)
    · exact later.1 (asksStep_addChainSum.2 step)
  -- Otherwise all shifts without a hit give her the same answer and the same table.
  refine .cons _ (fun _ _ => shift_unique hj hn) (fun _ => concernsPoint_addChainSum) ?_
  by_cases missed : ∃ t, ¬ EndsChain x (addChainSum n (shiftedHash x n j t H) q)
  · obtain ⟨t, wrong⟩ := missed
    refine (ih (unchained n H q) _ _ (noHit.after_query (b := unchained n H q) wrong)).congr
      fun t' remains => ?_
    rw [shiftedHash_answer step, recordQuery_shiftedHash remains.2 wrong]
  · exact .of_no_hit fun t remains => absurd ⟨t, remains.2⟩ missed

/-! ## The theorem -/

set_option exponentiation.threshold 1000

/-- A hit comes before one of the `n` steps, or else the list has `n` queries about the point. -/
theorem ind_hit_le (hn : 0 < n ∧ n < 2 ^ 56) (l : List (HashInput lm → Bit)) :
    ind (OccursBefore (EndsChain x) NoEvent l) ≤
      ∑ j : Fin n, ind (OccursBefore (EndsChain x) (AsksStep x j) l) +
        1 / n * countQueries (ConcernsPoint x) l := by
  let allSteps := ∀ j : Fin n, OccursBefore (AsksStep x j) NoEvent l
  have either (h : OccursBefore (EndsChain x) NoEvent l) :
      (∃ j : Fin n, OccursBefore (EndsChain x) (AsksStep x j) l) ∨ allSteps :=
    or_iff_not_imp_left.2 fun never j => (occursBefore_or_stopped l h).resolve_left fun h => never ⟨j, h⟩
  refine (ind_or either).trans (add_le_add (ind_exists_le_sum _) ?_)
  rw [one_div, le_inv_mul_iff₀ (Nat.cast_pos.2 hn.1)]
  calc n * ind allSteps = ∑ _ : Fin n, ind allSteps := by simp
    _ ≤ ∑ j : Fin n, countQueries (AsksStep x j) l :=
      Finset.sum_le_sum fun j _ => (ind_le fun h : allSteps => h j).trans (ind_occursBefore_le l)
    _ ≤ countQueries (ConcernsPoint x) l := by
      refine sum_countQueries_le (r := ConcernsPoint x) (fun j : Fin n => AsksStep x j)
        (fun q j k hj hk => Fin.ext ?_) (fun _ _ => And.left) l
      exact (prefixBits_inj (by decide) (by omega) (by omega) (hj.2.symm.trans hk.2)).2

/-- A hit before step `j` has probability at most 2^-207 for each query about the point. The means may be
weighted by any `W` that does not depend on the shift. -/
theorem mean_early_hit_le (L : Hash lm → List (HashInput lm → Bit))
    (few : ∀ H, FewEarlyHits x j (fun _ => True) fun t => L (shiftedHash x n j t H))
    (W : Hash lm → ℚ) (nonneg : ∀ H, 0 ≤ W H) (invariant : ∀ t H, W (shiftedHash x n j t H) = W H) :
    (avg fun H => ind (OccursBefore (EndsChain x) (AsksStep x j) (L H)) * W H) ≤
      1 / 2 ^ 207 * avg fun H => countQueries (ConcernsPoint x) (L H) * W H := by
  have overShifts (f : Hash lm → ℚ) :
      (avg fun H => f H * W H) = avg fun H => (avg fun t => f (shiftedHash x n j t H)) * W H := by
    simp only [← avg_mul']
    rw [avg_comm, ← avg_const (α := Fin 208 → Bit) (avg fun H => f H * W H)]
    refine avg_congr fun t => ?_
    rw [← avg_inv (shiftedHash x n j t) _ (fun _ => shiftedHash_shiftedHash)
      (fun _ => shiftedHash_shiftedHash) fun H => f H * W H]
    simp only [invariant]
  rw [overShifts, overShifts fun H => countQueries _ _, ← avg_mul]
  refine avg_le fun H => ?_
  have bound := few H
  simp only [FewEarlyHits, true_and, ind_pos trivial, one_mul, ← cast_card_eq_sum, cast_card_bits] at bound
  rw [avg_def, avg_def, cast_card_bits, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (nonneg H)
  linarith only [bound]

/-- The theorem for one point. -/
theorem mean_hit_le (hn : 0 < n ∧ n < 2 ^ 56) (L : Hash lm → List (HashInput lm → Bit))
    (few : ∀ j, j < n → ∀ H, FewEarlyHits x j (fun _ => True) fun t => L (shiftedHash x n j t H))
    (W : Hash lm → ℚ) (nonneg : ∀ H, 0 ≤ W H) (invariant : ∀ j t H, W (shiftedHash x n j t H) = W H) :
    (avg fun H => ind (OccursBefore (EndsChain x) NoEvent (L H)) * W H) ≤
      (1 / n + n / 2 ^ 207) * avg fun H => countQueries (ConcernsPoint x) (L H) * W H := by
  have early := Finset.sum_le_sum (s := .univ) fun (j : Fin n) _ =>
    mean_early_hit_le L (few j j.2) W nonneg (invariant j)
  rw [sum_const_eq_mul_card, Nat.card_fin] at early
  refine (avg_le fun H => mul_le_mul_of_nonneg_right (ind_hit_le hn (L H)) (nonneg H)).trans ?_
  simp only [add_mul, Finset.sum_mul, mul_assoc, avg_add, avg_sum, avg_mul (1 / n)]
  linarith only [early]

/-- **Every link is needed.** Among different points `x i`, the mean number of those in `use` that are hit is
at most `θ`, which is about `1 / n`, times the mean number of queries about them. The means may be weighted
by any `W` that depends neither on the chains nor on the sender's randomness. -/
theorem mean_hits_le_mean_queries [Fintype I] {θ : ℚ} (hn : 0 < n ∧ n < 2 ^ 56)
    (hθ : (1 : ℚ) / n + n / 2 ^ 207 ≤ θ)
    (x : I → Bytes40 × (SaltAndMessage lm → Bit)) (use : I → Prop) (distinct : ∀ i k, x i = x k → i = k)
    (L : Hash lm → List (HashInput lm → Bit))
    (few : ∀ i, use i → ∀ j, j < n → ∀ H,
      FewEarlyHits (x i) j (fun _ => True) fun t => L (shiftedHash (x i) n j t H))
    (counted : ∀ q i, ConcernsPoint (x i) q → r q)
    (W : Hash lm → ℚ) (nonneg : ∀ H, 0 ≤ W H)
    (invariant : ∀ H H', (∀ q, ¬ HasUse 5 q → ¬ HasUse 6 q → H' q = H q) → W H' = W H) :
    (avg fun H => (∑ i, ind (use i ∧ OccursBefore (EndsChain (x i)) NoEvent (L H))) * W H) ≤
      θ * avg fun H => countQueries r (L H) * W H := by
  have θ_nonneg : 0 ≤ θ := le_trans (by positivity) hθ
  have onePoint (i) : (avg fun H => ind (use i ∧ OccursBefore (EndsChain (x i)) NoEvent (L H)) * W H) ≤
      θ * avg fun H => countQueries (ConcernsPoint (x i)) (L H) * W H := by
    have queries : 0 ≤ avg fun H => countQueries (ConcernsPoint (x i)) (L H) * W H :=
      avg_nonneg fun H => mul_nonneg (countQueries_nonneg _) (nonneg H)
    by_cases used : use i
    · simp only [used, true_and]
      exact (mean_hit_le hn L (few i used) W nonneg fun _ _ _ =>
        invariant _ _ fun _ => shiftedHash_of_other_use).trans (mul_le_mul_of_nonneg_right hθ queries)
    · simp only [used, false_and, ind_neg id, zero_mul, avg_const]
      exact mul_nonneg θ_nonneg queries
  -- A query concerns at most one of the points.
  have total (H) : ∑ i, countQueries (ConcernsPoint (x i)) (L H) ≤ countQueries r (L H) :=
    sum_countQueries_le (fun i => ConcernsPoint (x i))
      (fun _ _ _ h h' => distinct _ _ (Prod.ext (h.1.symm.trans h'.1) (h.2.symm.trans h'.2))) counted _
  calc _ ≤ θ * avg fun H => (∑ i, countQueries (ConcernsPoint (x i)) (L H)) * W H := by
        simp only [Finset.sum_mul, avg_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => onePoint i
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (avg_le fun H => mul_le_mul_of_nonneg_right (total H) (nonneg H)) θ_nonneg

/-! ## The run that is answered from the table -/

section
variable (ρ : (HashInput lm → Bit) → HashInput lm → Bit) (nm : K → LabelPosition → Bit)
  (En : K → (SaltAndMessage lm → Bit) → HeaderPosition ⊕ C → Bit) (H : Hash lm)

/-- The hash queries of that run, each read through `ρ`. -/
def queriesOfRun : {ι : Type} → InnerAttacker lm K (HeaderPosition ⊕ C) ι → (ι → Bit) → Memory →
    QueryTable lm → List (HashInput lm → Bit)
  | _, .out _, _, _, _ => []
  | _, .gate op i j M, x, m, lg => queriesOfRun M (fun o => o.elim (op (x i) (x j)) x) m lg
  | _, .load r address _ M, x, m, lg =>
    queriesOfRun M (Sum.elim (fun i => (m (r, address.map x)).getD i 0) x) m lg
  | _, .store r address word M, x, m, lg =>
    queriesOfRun M x (fun p => if p = (r, address.map x) then word.map x else m p) lg
  | _, .hash σ M, x, m, lg =>
    ρ (x ∘ σ) ::
      queriesOfRun M (Sum.elim (H (ρ (x ∘ σ))) x) m (recordQuery lg (ρ (x ∘ σ)) (H (ρ (x ∘ σ))))
  | _, .dec k σ M, x, m, lg => queriesOfRun M (Sum.elim (answerFromTable nm En lg k (x ∘ σ)) x) m lg

variable {ρ nm En H}

theorem runReaches_iff_occursBefore (M : InnerAttacker lm K (HeaderPosition ⊕ C) ι) : ∀ x m lg,
    RunReaches ρ nm En H p stop NoEvent NoEvent M x m lg ↔
      OccursBefore p stop (queriesOfRun ρ nm En H M x m lg) := by
  induction M with
  | out _ => exact fun _ _ _ => .rfl
  | gate _ _ _ _ ih | load _ _ _ _ ih | store _ _ _ _ ih => exact fun _ _ _ => ih _ _ _
  | hash _ _ ih => exact fun _ _ _ => or_congr .rfl (and_congr .rfl (ih _ _ _))
  | dec _ _ _ ih => exact fun _ _ _ => (or_iff_right id).trans (ih _ _ _)

/-- Each hash query costs `h`. -/
theorem countQueries_le_cost {h d : ℕ} (M : InnerAttacker lm K (HeaderPosition ⊕ C) ι) :
    ∀ x m lg, h * countQueries p (queriesOfRun ρ nm En H M x m lg) ≤ M.cost h d := by
  induction M with
  | out _ => simp [queriesOfRun, countQueries]
  | gate _ _ _ _ ih | load _ _ _ _ ih | store _ _ _ _ ih | dec _ _ _ ih =>
    exact fun _ _ _ => (ih _ _ _).trans (Nat.cast_le.2 (Nat.le_add_right ..))
  | hash σ M ih =>
    intro x m lg
    rw [queriesOfRun, countQueries, InnerAttacker.cost, Nat.cast_add, mul_add, add_comm]
    exact add_le_add (ih _ _ _) (mul_le_of_le_one_right h.cast_nonneg (ind_le_one _))

/-- The run has few early hits, since the shift changes only the encryption of `x`, and the table does not
use that before a hit. -/
theorem fewEarlyHits_queriesOfRun (hj : j < n) (hn : n < 2 ^ 56)
    {En' : (Fin 208 → Bit) → K → (SaltAndMessage lm → Bit) → HeaderPosition ⊕ C → Bit}
    (same : ∀ t k m, ¬ EndsChain x (Sum.elim (nm k) m) → En' t k m = En k m)
    (M : InnerAttacker lm K (HeaderPosition ⊕ C) ι) :
    ∀ y m lg A, EntriesSatisfy nm (fun q _ => ¬ EndsChain x q) lg → FewEarlyHits x j A fun t =>
      queriesOfRun (addChainSum n (shiftedHash x n j t H)) nm (En' t) (shiftedHash x n j t H) M y m lg := by
  induction M with
  | out _ => exact fun _ _ _ _ _ => .of_no_hit fun _ _ => id
  | gate _ _ _ _ ih | load _ _ _ _ ih | store _ _ _ _ ih => exact fun _ _ _ _ noHit => ih _ _ _ _ noHit
  | hash σ M ih =>
    intro y m lg A noHit
    exact .hash_query hj hn
      (fun b lg t => queriesOfRun (addChainSum n (shiftedHash x n j t H)) nm (En' t)
        (shiftedHash x n j t H) M (Sum.elim b y) m lg)
      noHit fun b lg A => ih _ _ _ _
  | dec k σ M ih =>
    intro y m lg A noHit
    refine (ih (Sum.elim (answerFromTable nm En lg k (y ∘ σ)) y) m lg A noHit).congr fun t _ => ?_
    rw [queriesOfRun, answerFromTable_congr (same t) noHit]

end

/-- The masks depend neither on the chains nor on the sender's randomness. -/
theorem mask_stream_congr (same : ∀ q, ¬ HasUse 5 q → ¬ HasUse 6 q → H' q = H q) :
    hashStream H' 2 = hashStream H 2 := by
  funext n a w j
  exact hashStream_congr_of_lt same (d := 2) (by decide) ..

/-- A shift does not change the encryption of any other point. -/
theorem encryptWith_shiftedHash (P : Encryption lm) (a pk w)
    (other : ¬ EndsChain x (Sum.elim (streamLabel 5 0 a) w)) :
    P.encryptWith (shiftedHash x n j t H) a pk (P.directCoins (shiftedHash x n j t H) a w) w =
      P.encryptWith H a pk (P.directCoins H a w) w := by
  obtain ⟨-, -, encrypt, -⟩ := public_parts_congr (P := P) (H := H) (H' := shiftedHash x n j t H)
    fun _ => shiftedHash_of_other_use
  rw [encrypt]
  exact congrArg (P.encryptWith H a pk · w) <| funext fun k =>
    shiftedHash_of_other_point fun concerns => other ⟨concerns, endsChain_streamLabel.2⟩

end ShannonKEM.Transform
