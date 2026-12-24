import Nechiporuk.StorageAccess.LookUp

/-!
# A network with cycles (Section 6.4)

The path compares each bit between one out-tree and one in-tree, and then goes back for the next bit. The first `ℓ` bits
`μ` of `u` say which pairs of trees it uses. These pairs form an *induced* matching, so a path that enters the out-tree for
one bit cannot leave through the in-tree for another.

The paper finds its matchings greedily in the Sylvester graph. Here they are explicit. The two sides of our graph have very
different sizes, which is made up for by splitting the rest of `u` unevenly.
-/

noncomputable section

namespace Nechiporuk.Storage

open Finset Function

variable {b ℓ : ℕ}

/-! ## Induced matchings

The `b` bits are divided into four groups of at most `ℓ`, and `place i` is the group of bit `i` and its position there. -/

variable (place : Fin b ↪ Fin 4 × Fin ℓ)

/-- The out-tree for bit `i` in the matching `μ` knows `i` and one bit of `μ`. -/
def left (μ : Word ℓ) (i : Fin b) : Fin b × Bool := (i, μ (place i).2)

/-- The in-tree knows the group of `i`, and `μ` with that bit flipped. -/
def right (μ : Word ℓ) (i : Fin b) : Fin 4 × Word ℓ := ((place i).1, fun k => μ k ^^ (k = (place i).2))

/-- **Lemma 6.3.** The matchings are induced and edge-disjoint: the only edges between vertices of the matching `μ` are its
own. -/
theorem induced {μ μ' : Word ℓ} {i i' j : Fin b} (hl : left place μ' i' = left place μ i)
    (hr : right place μ' i' = right place μ j) : μ' = μ ∧ i' = i ∧ j = i := by
  obtain ⟨rfl, bit⟩ := Prod.mk.inj hl
  obtain ⟨group, flipped⟩ := Prod.mk.inj hr
  have position : (place i').2 = (place j).2 := by
    by_contra ne
    simpa [bit, ne] using congrFun flipped (place i').2
  obtain rfl := place.injective (Prod.ext group position)
  exact ⟨funext fun k => by simpa using congrFun flipped k, rfl, rfl⟩

theorem right_injective (μ : Word ℓ) : Injective (right place μ) := fun _ _ h => (induced place rfl h).2.2.symm

/-! ## The network

Before its cycles are closed, the exits of the network are the sink and the roots of the in-trees. -/

variable (μ : Input b → Word ℓ) (address : Word ℓ → Input b → Word b)

/-- What the root of an out-tree computes. `address μ' x` is `u` with `μ'` in place of its first bits. -/
def outRoot (l : Fin b × Bool) : Counts (StorageWord b × Fin b) (Option (Fin 4 × Word ℓ)) := fun x =>
  ∑ s : Word ℓ × Fin b with left place s.1 s.2 = l,
    if x (.table (address s.1 x), s.2) = v x l.1 then exit (some (right place s.1 s.2)) x else 0

/-- When `n` bits have been compared, go to the out-tree for the next, or to the sink. -/
def stage (n : Fin (b + 1)) : Counts (StorageWord b × Fin b) (Option (Fin 4 × Word ℓ)) :=
  n.lastCases (exit none) fun i x => outRoot place address (left place (μ x) i) x

/-- The connecting paths from the root of an in-tree. They read `μ` to learn which bit has just been compared. -/
def back (r : Fin 4 × Word ℓ) : Counts (StorageWord b × Fin b) (Option (Fin 4 × Word ℓ)) := fun x =>
  ∑ i : Fin b, if right place (μ x) i = r then stage place μ address i.succ x else 0

variable {place μ address} {x : Input b}

theorem back_right (i : Fin b) : back place μ address (right place (μ x) i) x = stage place μ address i.succ x := by
  simp [back, (right_injective place _).eq_iff]

theorem back_eq_zero {r : Fin 4 × Word ℓ} (h : ¬ ∃ i, right place (μ x) i = r) : back place μ address r x = 0 :=
  sum_eq_zero fun i _ => ite_eq_right fun eq => h ⟨i, eq⟩

theorem stage_none (i : Fin b) : stage place μ address i.castSucc x none = 0 := by
  simp [stage, outRoot, exit, ite_apply]

/-- Among the in-trees of its own matching, the stage for bit `i` reaches only the one for `i`, and only if the bit
agrees. -/
theorem stage_right (correct : address (μ x) x = u x) (i j : Fin b) :
    stage place μ address i.castSucc x (right place (μ x) j) = if j = i ∧ Agrees x i then 1 else 0 := by
  simp only [stage, Fin.lastCases_castSucc, outRoot, Finset.sum_apply, ite_apply, exit, Option.some.injEq, Pi.zero_apply]
  rw [sum_eq_single_of_mem (μ x, i) (by simp) fun s hs ne => ?_]
  · simp [correct, left, (right_injective place _).eq_iff, ← ite_and, and_comm]
  · have other : right place (μ x) j ≠ right place s.1 s.2 := fun eq =>
      have same := induced place (mem_filter.1 hs).2 eq.symm
      ne (Prod.ext same.1 same.2.1)
    simp [other]

variable (place) in
/-- A function on the exits, with given values at the sink and at the in-trees of the matching `μ`, and zero elsewhere. -/
def onExits (μ : Word ℓ) (atSink : ℕ) (atTree : Fin b → ℕ) (r : Option (Fin 4 × Word ℓ)) : ℕ :=
  r.elim atSink (extend (right place μ) atTree 0)

theorem onExits_right {μ : Word ℓ} {n : ℕ} {g : Fin b → ℕ} (i : Fin b) : onExits place μ n g (right place μ i) = g i :=
  (right_injective place μ).extend_apply ..

/-- An exit is the sink, or is in the matching, or plays no part. -/
theorem exit_cases (place : Fin b ↪ Fin 4 × Fin ℓ) (μ : Word ℓ) (r : Option (Fin 4 × Word ℓ)) :
    r = none ∨ (∃ i, r = right place μ i) ∨ ∀ n g, onExits place μ n g r = 0 := by
  obtain _ | r := r
  · exact .inl rfl
  · exact .inr (or_iff_not_imp_left.2 fun h _ _ => extend_apply' _ _ _ fun ⟨i, eq⟩ => h ⟨i, eq ▸ rfl⟩)

/-- Going back always leads to a later bit, so there is no consistent cycle. -/
theorem back_lowers (correct : address (μ x) x = u x) (r : Fin 4 × Word ℓ) (r' : Option (Fin 4 × Word ℓ))
    (reaches : back place μ address r x r' ≠ 0) :
    onExits place (μ x) 0 (b - ·) r' < onExits place (μ x) 0 (b - ·) r := by
  obtain ⟨i, rfl⟩ := not_not.1 (mt back_eq_zero fun zero => reaches (congrFun zero r'))
  rw [back_right] at reaches
  rw [onExits_right]
  obtain rfl | ⟨j, rfl⟩ | zero := exit_cases place (μ x) r'
  · exact Nat.sub_pos_of_lt i.2
  · obtain ⟨k, next⟩ | last := i.succ.eq_castSucc_or_eq_last
    · rw [next, stage_right correct] at reaches
      obtain ⟨rfl, -⟩ : j = k ∧ Agrees x k := by simpa using reaches
      have : i.val + 1 = j := congrArg Fin.val next
      rw [onExits_right]
      omega
    · simp [last, stage, exit] at reaches
  · exact (zero _ _).trans_lt (Nat.sub_pos_of_lt i.2)

/-- If the right number of accepting paths starts at each exit, then the right number starts at each stage. -/
theorem sum_stage (correct : address (μ x) x = u x) (n : Fin (b + 1)) :
    ∑ r, stage place μ address n x r * onExits place (μ x) 1 (fun i => remaining x (i + 1)) r = remaining x n := by
  obtain ⟨i, rfl⟩ | rfl := n.eq_castSucc_or_eq_last
  · rw [Fintype.sum_eq_single (some (right place (μ x) i)) fun r ne => ?_]
    · simp [stage_right correct, onExits_right, remaining_step x i]
    obtain rfl | ⟨j, rfl⟩ | zero := exit_cases place (μ x) r
    · rw [stage_none, zero_mul]
    · rw [stage_right correct, ite_eq_right fun h => ne (by rw [h.1]), zero_mul]
    · rw [zero, mul_zero]
  · simp [stage, exit, onExits, remaining_last]

open Classical in
/-- **Lemma 6.4.** The network has no cycle at any input, and one accepting path for each accepted input. -/
theorem exists_cyclic {a c : ℕ} (sum : ℓ + (a + c) = b) (groups : b ≤ 4 * ℓ) :
    ∃ G : Network _, G.size ≤ bitCost b * (4 * 2 ^ (ℓ + c) + 6 * (b * 2 ^ a) + (b + 1) + b * 2 ^ ℓ) + 2 * b * 2 ^ b ∧
      ∀ x, (G.subgraph x).Acyclic ∧ G.pathCount x = if storageAccess b x then 1 else 0 := by
  obtain ⟨place⟩ : Nonempty (Fin b ↪ Fin 4 × Fin ℓ) := Embedding.nonempty_of_card_le (by simpa using groups)
  obtain ⟨μ, rest, join, hμ, hrest, joins⟩ := exists_split sum (w := u) (readable_selected .u)
  obtain ⟨p, q, join', hp, hq, joins'⟩ := exists_split rfl hrest
  let address (μ' : Word ℓ) (x : Input b) := join μ' (join' (p x) (q x))
  have correct (x) : address (μ x) x = u x := by simp only [address, joins', joins]
  have trees : Builds (Set.range exit) (Set.range (outRoot place address)) _ :=
    builds_lookUp (S := Word ℓ × Fin b) hp hq (fun l : Fin b × Bool => readable_selected .v l.1)
      (fun s => left place s.1 s.2) (fun s => right place s.1 s.2) (fun s p' q' => (.table (join s.1 (join' p' q')), s.2))
      fun r => Set.mem_range_self (some r)
  have stages : Builds (Set.range exit) (Set.range (stage place μ address)) _ :=
    (trees.union (.of_subset subset_rfl)).trans <| .range (s := bitCost b) fun n => by
      obtain ⟨i, rfl⟩ | rfl := n.eq_castSucc_or_eq_last
      · rw [stage, Fin.lastCases_castSucc]
        exact (hμ (place i).2).outTree (fun σ => outRoot place address (i, σ)) fun _ => .inl ⟨_, rfl⟩
      · rw [stage, Fin.lastCases_last]
        exact (Builds.of_mem (.inr ⟨none, rfl⟩)).mono (Nat.zero_le _)
  have connections : Builds (Set.range (stage place μ address)) (Set.range (back place μ address)) _ :=
    (Builds.iUnion fun i => ((Readable.word hμ).map (right place · i)).inTree (Set.mem_range_self i.succ)).trans <|
      .range fun r => (Builds.sum fun i => Set.mem_iUnion_of_mem i (Set.mem_range_self r)).congr fun _ =>
        sum_congr rfl fun _ _ => by congr
  obtain ⟨G, size, behaviour⟩ := (stages.trans ((Builds.of_mem (Set.mem_range_self 0)).union connections)).exists_network
  refine ⟨G, size.trans ?_, fun x => ?_⟩
  · rw [show 2 ^ b = 2 ^ (ℓ + (a + c)) by rw [sum]]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_add, sum_const, card_univ,
      smul_eq_mul]
    linarith
  · rw [← remaining_zero, ← Fin.val_zero (b + 1), ← sum_stage (place := place) (correct x)]
    refine behaviour x _ _ (back_lowers (correct x)) rfl fun r => ?_
    by_cases used : ∃ i, right place (μ x) i = r
    · obtain ⟨i, rfl⟩ := used
      rw [back_right, sum_stage (correct x), onExits_right, Fin.val_succ]
    · simp [back_eq_zero used, onExits, extend_apply' _ _ _ used]

end Nechiporuk.Storage
