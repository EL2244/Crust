import ThreeXors.Pads.Tree.ShapeOfTree

/-! # Unused and compatible segments

Lemma 18.15. An inner node has `h + 1` unused segments in its tier (`exists_unused`). A path leaves at most `h` segments
unused in each tier that it has passed, and two paths part ways on at most one segment. So if there are enough tiers and
segments, then each zone has a segment that is compatible with any `ka` given nodes (`exists_compatible`). -/

open scoped Classical

noncomputable section

namespace Pke.Keys.Shape

open Finset

variable {τ : Shape}

/-- A segment in a lower tier has a smaller rank. -/
theorem rank_lt_of_block_lt {φ φ' : τ.Floor} (h : φ.1 < φ'.1) : τ.rank φ < τ.rank φ' :=
  calc τ.rank φ < (φ.1 + 1) * (τ.steps + τ.h) := by
        rw [add_one_mul]
        exact Nat.add_lt_add_left φ.2.2 _
    _ ≤ φ'.1 * (τ.steps + τ.h) := Nat.mul_le_mul_right _ h
    _ ≤ τ.rank φ' := Nat.le_add_right _ _

/-- How many segments of the tier `b` a path uses. If there are `q` tiers above `b`, then it uses one for each of its
steps number `q * steps, …, (q + 1) * steps - 1`. -/
theorem Valid.card_used {l : List τ.Step} (hl : τ.Valid l) {b : Fin (2 * τ.half)} {q : ℕ}
    (hb : b + q + 1 = 2 * τ.half) : #{i | (b, i) ∈ l.map Sigma.fst} = min τ.steps (l.length - q * τ.steps) := by
  induction hl with
  | nil => simp
  | @cons s l _ new block ih =>
    have lo := Nat.div_mul_le_self l.length τ.steps
    have hi := Nat.lt_div_mul_add (a := l.length) τ.steps_pos
    rw [List.length_cons]
    by_cases e : s.1.1 = b
    -- A step in the tier b uses one more of its segments.
    · obtain rfl : q = l.length / τ.steps := by omega
      have : univ.filter (fun i => (b, i) ∈ (s :: l).map Sigma.fst) =
          insert s.1.2 (univ.filter fun i => (b, i) ∈ l.map Sigma.fst) := by
        ext i
        simp [← e, Prod.ext_iff]
      rw [this, card_insert_of_notMem (by simpa only [mem_filter_univ, ← e] using new), ih]
      omega
    -- Any other step comes before or after all the steps in this tier.
    · have : univ.filter (fun i => (b, i) ∈ (s :: l).map Sigma.fst) =
          univ.filter fun i => (b, i) ∈ l.map Sigma.fst := by
        ext i
        simp [Ne.symm e, Prod.ext_iff]
      rw [this, ih]
      rcases lt_or_gt_of_ne (show q ≠ l.length / τ.steps from fun h => e (Fin.ext (by omega))) with h | h
      all_goals
        have := Nat.mul_le_mul_right τ.steps (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this
        omega

/-- How many segments of a tier a path leaves unused. -/
theorem Valid.card_unused {l : List τ.Step} (hl : τ.Valid l) {b : Fin (2 * τ.half)} {q : ℕ}
    (hb : b + q + 1 = 2 * τ.half) :
    min τ.steps (l.length - q * τ.steps) + #{i | (b, i) ∉ l.map Sigma.fst} = τ.steps + τ.h := by
  rw [← hl.card_used hb, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

/-- An inner node has `h + 1` unused segments in its own tier, here listed by increasing rank (Lemma 18.15(a)). -/
theorem exists_unused (ν : τ.Node) (hν : ν.1.length < 2 * τ.half * τ.steps) :
    ∃ (b : Fin (2 * τ.half)) (G : Fin (τ.h + 1) → Fin (τ.steps + τ.h)), StrictMono G ∧
      b + ν.1.length / τ.steps + 1 = 2 * τ.half ∧ ∀ i, (b, G i) ∉ ν.1.map Sigma.fst := by
  obtain ⟨b, hb⟩ : ∃ b : Fin (2 * τ.half), b + ν.1.length / τ.steps + 1 = 2 * τ.half :=
    have hq := (Nat.div_lt_iff_lt_mul τ.steps_pos).2 hν
    ⟨Fin.rev ⟨_, hq⟩, Nat.sub_add_cancel hq⟩
  have card := ν.2.card_unused hb
  have hi := Nat.lt_div_mul_add (a := ν.1.length) τ.steps_pos
  have pos := τ.steps_pos
  have le : τ.h + 1 ≤ #{i | (b, i) ∉ ν.1.map Sigma.fst} := by omega
  exact ⟨b, orderEmbOfCardLe _ le, OrderEmbedding.strictMono _, hb,
    fun i => (mem_filter.1 (orderEmbOfCardLe_mem _ le i)).2⟩

/-- A node leaves at most `h` segments unused in each tier that it has passed. -/
theorem card_unused_le (ν : τ.Node) (b : Fin (2 * τ.half)) (hb : 2 * τ.half < b + ν.1.length / τ.steps + 1) :
    #{i | (b, i) ∉ ν.1.map Sigma.fst} ≤ τ.h := by
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt b.2
  have card := ν.2.card_unused hq.symm
  have := (Nat.le_div_iff_mul_le τ.steps_pos).1 (show q + 1 ≤ ν.1.length / τ.steps by omega)
  rw [Nat.succ_mul] at this
  omega

/-- If a path uses a segment, then at some node it takes a step on that segment. -/
theorem exists_takes {ν : τ.Node} {φ : τ.Floor} (h : φ ∈ ν.1.map Sigma.fst) : ∃ μ T, Takes ν μ ⟨φ, T⟩ := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
  obtain ⟨l₁, l₂, e⟩ := List.append_of_mem hs
  have suffix : s :: l₂ <:+ ν.1 := ⟨l₁, e.symm⟩
  exact ⟨⟨l₂, ν.2.suffix ((List.suffix_cons s l₂).trans suffix)⟩, s.2, suffix⟩

/-- If two paths both pass through `μ₂`, their steps agree at every node of smaller depth. -/
theorem Takes.eq_of_length_lt {ν ν' μ₁ μ₂ : τ.Node} {s₁ s₁' s₂ s₂' : τ.Step} (h₁ : Takes ν μ₁ s₁)
    (h₁' : Takes ν' μ₁ s₁') (h₂ : Takes ν μ₂ s₂) (h₂' : Takes ν' μ₂ s₂') (lt : μ₁.1.length < μ₂.1.length) :
    s₁ = s₁' :=
  have e := List.suffix_of_suffix_length_le h₁ ((List.suffix_cons ..).trans h₂) lt
  have e' := List.suffix_of_suffix_length_le h₁' ((List.suffix_cons ..).trans h₂') lt
  List.head_eq_of_cons_eq ((List.suffix_of_suffix_length_le e e' le_rfl).eq_of_length rfl)

/-- There is at most one node at which two paths take different steps. -/
theorem fork_unique {ν ν' μ₁ μ₂ : τ.Node} {s₁ s₁' s₂ s₂' : τ.Step} (h₁ : Takes ν μ₁ s₁) (h₁' : Takes ν' μ₁ s₁')
    (h₂ : Takes ν μ₂ s₂) (h₂' : Takes ν' μ₂ s₂') (ne₁ : s₁ ≠ s₁') (ne₂ : s₂ ≠ s₂') : μ₁ = μ₂ ∧ s₁ = s₂ := by
  have len : μ₁.1.length = μ₂.1.length :=
    le_antisymm (not_lt.1 (mt (h₂.eq_of_length_lt h₂' h₁ h₁') ne₂)) (not_lt.1 (mt (h₁.eq_of_length_lt h₁' h₂ h₂') ne₁))
  have e := (List.suffix_of_suffix_length_le h₁ h₂ (by simp [len])).eq_of_length (by simp [len])
  exact ⟨Subtype.ext (List.tail_eq_of_cons_eq e), List.head_eq_of_cons_eq e⟩

/-- The paths to `ν` and `ν'` part ways on the segment `φ`: at a common node both step on it, and they pick different
columns. -/
def Fork (ν ν' : τ.Node) (φ : τ.Floor) : Prop := ∃ μ T T', T ≠ T' ∧ Takes ν μ ⟨φ, T⟩ ∧ Takes ν' μ ⟨φ, T'⟩

/-- Two paths part ways on at most one segment. -/
theorem Fork.unique {ν ν' : τ.Node} {φ₁ φ₂ : τ.Floor} (h₁ : Fork ν ν' φ₁) (h₂ : Fork ν ν' φ₂) : φ₁ = φ₂ := by
  obtain ⟨μ₁, T₁, T₁', ne₁, h₁, h₁'⟩ := h₁
  obtain ⟨μ₂, T₂, T₂', ne₂, h₂, h₂'⟩ := h₂
  exact congrArg Sigma.fst (fork_unique h₁ h₁' h₂ h₂' (sigma_mk_injective.ne ne₁) (sigma_mk_injective.ne ne₂)).2

/-- The segment `φ` is compatible with the nodes in `N`. One can fix a single step on `φ` at each of at most `#N` nodes,
so that every node of `N` takes one of these steps or has not reached the tier of `φ`. -/
def Compatible (N : Finset τ.Node) (φ : τ.Floor) : Prop :=
  ∃ (W : Finset τ.Node) (T : τ.Node → {T : Finset (Fin (τ.cols φ)) // #T = τ.t}), #W ≤ #N ∧
    ∀ ν ∈ N, Below φ ν ∨ ∃ μ ∈ W, Takes ν μ ⟨φ, T μ⟩

/-- The paper's definition of compatibility implies ours: each node uses the segment or has not reached it, and no two
of them part ways on it. -/
theorem compatible_of_not_fork {N : Finset τ.Node} {φ : τ.Floor}
    (used : ∀ ν ∈ N, Below φ ν ∨ φ ∈ ν.1.map Sigma.fst) (fork : ∀ ν ∈ N, ∀ ν' ∈ N, ¬Fork ν ν' φ) :
    Compatible N φ := by
  classical
  have : Nonempty {T : Finset (Fin (τ.cols φ)) // #T = τ.t} :=
    have ⟨T, _, hT⟩ := exists_subset_card_eq (s := univ) ((τ.t_le φ).trans_eq (card_fin _).symm)
    ⟨⟨T, hT⟩⟩
  have : Nonempty τ.Node := ⟨⟨[], .nil⟩⟩
  choose! node hnode using fun ν => exists_takes (ν := ν) (φ := φ)
  choose! T hT using fun (μ : τ.Node) (h : ∃ T, ∃ ν ∈ N, Takes ν μ ⟨φ, T⟩) => h
  refine ⟨N.image node, T, card_image_le, fun ν hν => (used ν hν).imp_right fun h => ?_⟩
  obtain ⟨T', h'⟩ := hnode ν h
  obtain ⟨ν', hν', h''⟩ := hT _ ⟨T', ν, hν, h'⟩
  obtain rfl := not_ne_iff.1 fun ne => fork ν hν ν' hν' ⟨_, _, _, ne, h', h''⟩
  exact ⟨node ν, mem_image_of_mem _ hν, h'⟩

/-- Each zone has a tier that is not the tier of any of the given nodes. -/
theorem exists_tier_without_node {N : Finset τ.Node} (hN : #N < τ.half) (low : Prop) :
    ∃ b : Fin (2 * τ.half), (b < τ.half ↔ low) ∧ ∀ ν ∈ N, b + ν.1.length / τ.steps + 1 ≠ 2 * τ.half := by
  obtain ⟨o, ho⟩ : ∃ o, o = 0 ∧ low ∨ o = τ.half ∧ ¬low := by
    by_cases h : low <;> simp [h]
  obtain ⟨b, hb, new⟩ := exists_mem_notMem_of_card_lt_card (t := Ico o (o + τ.half))
    (s := N.image fun ν => 2 * τ.half - 1 - ν.1.length / τ.steps) (card_image_le.trans_lt (by simpa using hN))
  rw [mem_Ico] at hb
  refine ⟨⟨b, by omega⟩, by grind, fun ν hν e => new (mem_image.2 ⟨ν, hν, ?_⟩)⟩
  simp only at e
  omega

/-- Lemma 18.15(b): each zone has a segment that is compatible with `ka` given nodes. In a tier that is not the tier of
any of them, at most `ka * h` segments are ruled out as unused, and at most `ka ^ 2` because two paths part ways
there. -/
theorem exists_compatible {ka : ℕ} (blocks : ka < τ.half) (floors : ka * τ.h + ka ^ 2 < τ.steps + τ.h)
    {N : Finset τ.Node} (hN : #N ≤ ka) (low : Prop) : ∃ φ : τ.Floor, (φ.1 < τ.half ↔ low) ∧ Compatible N φ := by
  classical
  -- Take a tier that is not the tier of any of the nodes.
  obtain ⟨b, zone, hb⟩ := exists_tier_without_node (hN.trans_lt blocks) low
  -- Count its segments that a node has passed without using, and those on which two nodes part ways.
  let above : Finset τ.Node := {ν ∈ N | 2 * τ.half < b + ν.1.length / τ.steps + 1}
  let unused := above.biUnion fun ν => {i | (b, i) ∉ ν.1.map Sigma.fst}
  let forks := (N ×ˢ N).biUnion fun p => {i | Fork p.1 p.2 (b, i)}
  have card_unused : #unused ≤ ka * τ.h :=
    (card_biUnion_le_card_mul _ _ _ fun ν hν => card_unused_le ν b (mem_filter.1 hν).2).trans
      (Nat.mul_le_mul_right _ ((card_filter_le ..).trans hN))
  have card_forks : #forks ≤ ka ^ 2 := by
    refine (card_biUnion_le_card_mul _ _ 1 fun p _ => card_le_one.2 fun i hi j hj => ?_).trans ?_
    · exact congrArg Prod.snd ((mem_filter.1 hi).2.unique (mem_filter.1 hj).2)
    · rw [card_product, mul_one, sq]
      exact Nat.mul_le_mul hN hN
  -- Some segment is of neither kind.
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := unused ∪ forks) (t := univ)
    ((card_union_le ..).trans_lt (by rw [card_fin]; omega))
  refine ⟨(b, i), zone, compatible_of_not_fork (fun ν hν => ?_) fun ν hν ν' hν' h => hi (mem_union_right _ ?_)⟩
  · refine (lt_or_gt_of_ne (hb ν hν)).imp_right fun h => by_contra fun new => hi (mem_union_left _ ?_)
    exact mem_biUnion.2 ⟨ν, mem_filter.2 ⟨hν, h⟩, (mem_filter_univ i).2 new⟩
  · exact mem_biUnion.2 ⟨(ν, ν'), mk_mem_product hν hν', (mem_filter_univ i).2 h⟩

end Pke.Keys.Shape
