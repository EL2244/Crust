import ConcreteGap.Protocol.Correctness
import ConcreteGap.Protocol.UniformOrder
import ConcreteGap.Protocol.SpareCoins

/-!
# The conversation is uniformly random

Let Bob's orders be exactly uniform. The four kinds of message depend on four independent parts of the secrets, and for
each kind a given list of messages has at most its share of the probability. The reason is always that no secret is
disclosed twice.
-/

noncomputable section
namespace ConcreteGap.Layout
open Complexity Finset Classical

variable {L : Layout}

theorem stage_lt (v : L.visits) : v.1.1 < L.K := (mem_visits.1 v.2).1

theorem bucket_lt (v : L.visits) : v.1.2 < L.buckets v.1.1 := (mem_visits.1 v.2).2

/-- The bucket of a visit. -/
def bucketOf (v : L.visits) : L.allBuckets := ⟨(L.word v.1.1, v.1.2), mem_filter.2 ⟨mem_product.2
  ⟨mem_image_of_mem _ (mem_range.2 (stage_lt v)), mem_range.2 ((bucket_lt v).trans_le (Nat.div_le_self _ _))⟩, bucket_lt v⟩⟩

theorem Valid.switchAt_mem (valid : L.Valid) {j β n : ℕ} (hj : j < L.K) (hβ : β < L.buckets j) (hn : n < L.depth j)
    (v : Talk) : (L.switchAt j β v n).1 ∈ L.switches := by
  have run := valid.descend_lt hj hβ hn.le v
  refine mem_filter.2 ⟨mem_product.2 ⟨mem_biUnion.2 ⟨j, mem_range.2 hj, mem_image.2 ⟨n, mem_range.2 hn, rfl⟩⟩,
    mem_range.2 (run.trans_le (Nat.div_le_self _ _))⟩, ?_⟩
  have length : ((L.word j).drop (n + 1)).length + 1 = L.depth j - n := by rw [List.length_drop, ← depth]; omega
  rwa [← length] at run

variable (c : Conversation)

/-- What is said in the visit `v`. -/
abbrev talkOf (v : L.visits) : Talk := c v.1.1 v.1.2

/-- The visit `v` is regular. -/
abbrev IsRegular (v : L.visits) : Prop := L.Regular c v.1.1 v.1.2 (talkOf c v)

/-- The tiles that are known before the visit `v`. -/
abbrev tilesBefore (v : L.visits) : List (Point L.a) := L.knownTiles c (L.word v.1.1) v.1.2 v.1.1

theorem tile_mem_tilesBefore {v w : L.visits} (ne : w ≠ v) (earlier : w.1.1 ≤ v.1.1) (regular : IsRegular c w)
    (same : bucketOf w = bucketOf v) : L.tile (talkOf c w) ∈ tilesBefore c v := by
  obtain ⟨word, bucket⟩ := Prod.mk.inj (Subtype.mk.inj same)
  rw [tilesBefore, ← word, ← bucket]
  exact Regular.tile_mem regular (earlier.lt_of_ne fun stage => ne (Subtype.ext (Prod.ext stage bucket)))

/-- Bob's orders and spare tiles fit the conversation. -/
def TilesFit (r : (L.allBuckets → OrderData L.a) × (L.visits → Point L.a)) : Prop :=
  ∀ v, (IsRegular c v →
      (r.1 (bucketOf v)).toEquiv (L.position (talkOf c v)) = L.tile (talkOf c v) ∧ r.2 v ∉ tilesBefore c v) ∧
    (¬IsRegular c v → r.2 v = L.tile (talkOf c v))

/-- Bob's order stores the spare tile if it is exchanged with the tile that he named. -/
theorem pr_tilesFit : (unif _).pr (L.TilesFit c) ≤ 1 / (Fintype.card (Point L.a) : ℝ) ^ Fintype.card L.visits := by
  refine pr_messages_le (fun v : L.visits => v.1.1) (IsRegular c) bucketOf
    (fun v (o : OrderData L.a) x => o.toEquiv (L.position (talkOf c v)) = L.tile (talkOf c v) ∧ x ∉ tilesBefore c v)
    (fun v => L.tile (talkOf c v)) fun v regular => ?_
  have swaps (x) : ∃ τ : Point L.a → Point L.a, IsAffineMap τ ∧ τ.Involutive ∧ (∀ y ∈ tilesBefore c v, τ y = y) ∧
      (x ∉ tilesBefore c v → τ (L.tile (talkOf c v)) = x) := by
    by_cases known : x ∈ tilesBefore c v
    · exact ⟨id, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun h => (h known).elim⟩
    · obtain ⟨τ, affine, involutive, fixes, maps⟩ := (L.isFlat_knownTiles _ _ _ _).exists_swap
        (Regular.tile_notMem regular) known
      exact ⟨τ, affine, involutive, fixes, fun _ => maps⟩
  choose τ affine involutive fixes maps using swaps
  choose store composed using fun x (o : OrderData L.a) => OrderData.exists_eq (f := fun z => τ x (o.toEquiv z))
    (fun _ _ _ => by simp only [o.isAffineMap _, affine x _]) ((involutive x).injective.comp o.toEquiv.injective)
  refine ⟨store, fun o => o.toEquiv (L.position (talkOf c v)), fun x o o' same => ?_, fun o x told =>
    ⟨?_, fun w ne earlier regular' same x' told' => ⟨?_, told'.2⟩⟩⟩
  · exact OrderData.ext fun z => (involutive x).injective (by rw [← composed, same, composed])
  · simp only [composed, told.1, maps x told.2]
  · rw [composed, told'.1, fixes x _ (tile_mem_tilesBefore c ne earlier regular' same)]

variable (L) in
/-- A bit of a label that Alice reports. -/
abbrev LabelSlot : Type := Σ v : L.visits, Fin (L.label v.1.1).length

/-- Alice's labels and spare bits fit the conversation. -/
def LabelsFit (valid : L.Valid) (r : (L.allBuckets × Fin 2 → Point L.a × F2) × (L.LabelSlot → F2)) : Prop :=
  ∀ i : L.LabelSlot,
    let form := r.1 (bucketOf i.1, i.2.castLE (valid.label_short _ (stage_lt i.1)))
    (IsRegular c i.1 → form.1 ⬝ᵥ L.tile (talkOf c i.1) + form.2 = L.reported (talkOf c i.1) i.2) ∧
      (¬IsRegular c i.1 → r.2 i = L.reported (talkOf c i.1) i.2)

/-- Alice's affine form stores the spare bit in its value at the new tile. -/
theorem pr_labelsFit (valid : L.Valid) :
    (unif _).pr (LabelsFit c valid) ≤ 1 / (Fintype.card F2 : ℝ) ^ Fintype.card L.LabelSlot := by
  refine pr_messages_le (fun i : L.LabelSlot => i.1.1.1) (fun i => IsRegular c i.1)
    (fun i => (bucketOf i.1, i.2.castLE (valid.label_short _ (stage_lt i.1))))
    (fun i (form : Point L.a × F2) _ => form.1 ⬝ᵥ L.tile (talkOf c i.1) + form.2 = L.reported (talkOf c i.1) i.2)
    (fun i => L.reported (talkOf c i.1) i.2) ?_
  rintro ⟨v, l⟩ regular
  obtain ⟨φ, b, zero, one⟩ := (L.isFlat_knownTiles _ _ _ _).exists_form (Regular.tile_notMem regular)
  refine ⟨fun x form => (form.1 + x • φ, form.2 + x * b),
    fun form => form.1 ⬝ᵥ L.tile (talkOf c v) + form.2 - L.reported (talkOf c v) l,
    fun x f g same => by simpa [Prod.ext_iff] using same, fun form x told => ⟨?_, ?_⟩⟩
  · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    linear_combination told + x * one
  · rintro ⟨w, l'⟩ ne earlier regular' same - told'
    obtain ⟨bucket, place⟩ := Prod.mk.inj same
    have ne' : w ≠ v := by rintro rfl; exact ne (by rw [show l' = l from Fin.ext (Fin.mk.inj place)])
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
    linear_combination told' + x * zero _ (tile_mem_tilesBefore c ne' earlier regular' bucket)

variable (L) in
/-- A turn that a party announces. -/
abbrev TurnSlot : Type := Σ v : L.visits, Fin (L.depth v.1.1)

/-- The switch that a turn is about. -/
def switchOf (valid : L.Valid) (i : L.TurnSlot) : L.switches × Point L.a :=
  (⟨_, valid.switchAt_mem (stage_lt i.1) (bucket_lt i.1) i.2.2 (talkOf c i.1)⟩, L.tile (talkOf c i.1))

/-- The settings and spare bits of `X` fit the conversation. -/
def TurnsFit (valid : L.Valid) (X : Party) (r : (L.switches × Point L.a → F2) × (L.TurnSlot → F2)) : Prop :=
  ∀ i : L.TurnSlot,
    (L.Discloses c i.1.1.1 i.1.1.2 (talkOf c i.1) i.2 →
      r.1 (switchOf c valid i) + (L.word i.1.1.1).getD i.2 0 = L.turn i.1.1.1 (talkOf c i.1) X i.2) ∧
    (¬L.Discloses c i.1.1.1 i.1.1.2 (talkOf c i.1) i.2 → r.2 i = L.turn i.1.1.1 (talkOf c i.1) X i.2)

/-- A setting stores the spare bit, since no other message is about it. -/
theorem pr_turnsFit (valid : L.Valid) (X : Party) :
    (unif _).pr (TurnsFit c valid X) ≤ 1 / (Fintype.card F2 : ℝ) ^ Fintype.card L.TurnSlot := by
  refine pr_messages_le (fun i : L.TurnSlot => i.1.1.1) (fun i => L.Discloses c i.1.1.1 i.1.1.2 (talkOf c i.1) i.2)
    (switchOf c valid) (fun i b _ => b + (L.word i.1.1.1).getD i.2 0 = L.turn i.1.1.1 (talkOf c i.1) X i.2)
    (fun i => L.turn i.1.1.1 (talkOf c i.1) X i.2) ?_
  rintro ⟨⟨⟨j, β⟩, hv⟩, n, hn⟩ discloses
  refine ⟨fun x b => b + x, fun b => b + (L.word j).getD n 0 - L.turn j (c j β) X n, fun x => add_left_injective x,
    fun b x told => ⟨by dsimp only [talkOf] at told ⊢; linear_combination told, ?_⟩⟩
  rintro ⟨⟨⟨k, γ⟩, hw⟩, n', hn'⟩ ne earlier discloses' same
  have switch : L.switchAt k γ (c k γ) n' = L.switchAt j β (c j β) n :=
    congrArg (fun s : L.switches × Point L.a => (s.1.1, s.2)) same
  exfalso
  rcases (show k ≤ j from earlier).lt_or_eq with lt | rfl
  · exact discloses.2 n le_rfl ⟨k, lt, γ, (mem_visits.1 hw).2, n', hn', discloses'.1, switch⟩
  · obtain rfl : n' = n := by
      have := congrArg (·.1.1.length) switch
      simp only [switchAt, List.length_drop, depth] at this hn hn'
      omega
    obtain rfl : γ = β :=
      (descend_div_self n').symm.trans ((congrArg (·.1.2 / 2 ^ n') switch).trans (descend_div_self n'))
    exact ne rfl

theorem secrets_order_affine {O : Type} (order : O → OrderData L.a) (r : L.Choices O) (y : List F2) (β : ℕ) :
    IsAffineMap ((L.secrets (fun o => (order o).toEquiv) r).order y β) := by
  simp only [secrets, continued]
  split
  exacts [OrderData.isAffineMap _, fun _ _ _ => rfl]

variable {c} in
/-- The rules put separate conditions on the four independent parts of the secrets. -/
theorem IsConversationOf.fits {r : L.Choices (OrderData L.a)} (talk : L.IsConversationOf c (L.secrets OrderData.toEquiv r))
    (valid : L.Valid) : r.1 = (fun v => L.position (talkOf c v)) ∧ L.TilesFit c r.2.1 ∧ LabelsFit c valid r.2.2.1 ∧
      ∀ X, TurnsFit c valid X (r.2.2.2 X) := by
  have follows (v : L.visits) := talk _ (stage_lt v) _ (bucket_lt v)
  have bucket (v : L.visits) : (L.word v.1.1, v.1.2) ∈ L.allBuckets := (bucketOf v).2
  refine ⟨funext fun v => ((follows v).position.trans (continued_val _ _ v)).symm, fun v => ?_, fun ⟨v, l⟩ => ?_,
    fun X ⟨v, n⟩ => ?_⟩
  · have regular := talk.regular_iff (secrets_order_affine id r) (stage_lt v) (bucket_lt v)
    have tile := (follows v).tile
    simp only [secrets, continued_of_mem _ _ (bucket v), continued_val _ _ v] at regular tile
    refine ⟨fun h => ⟨(tile.trans (ite_eq_left (regular.1 h))).symm, fun known => ?_⟩,
      fun h => (tile.trans (ite_eq_right (mt regular.2 h))).symm⟩
    obtain ⟨w, hw, same⟩ := List.mem_map.1 known
    exact (regular.1 h w hw).2 same
  · refine ⟨fun h => .symm (((follows v).label l l.2).trans ((ite_eq_left h).trans ?_)),
      fun h => .symm (((follows v).label l l.2).trans ((ite_eq_right h).trans ?_))⟩
    · simp only [secrets, continued_of_mem _ _ (bucket v)]
      exact pad_of_lt _ _
    · simp only [secrets, continued_val _ _ v, pad_val]
  · refine ⟨fun h => .symm (((follows v).turn X n n.2).trans ((ite_eq_left h).trans ?_)),
      fun h => .symm (((follows v).turn X n n.2).trans ((ite_eq_right h).trans ?_))⟩
    · simp only [secrets, continued_of_mem _ _ (valid.switchAt_mem (stage_lt v) (bucket_lt v) n.2 _)]
      rfl
    · simp only [secrets, continued_val _ _ v, pad_val]

set_option synthInstance.maxSize 512 in
/-- No conversation has more than its share of the probability. -/
theorem pr_isConversationOf_le (valid : L.Valid) :
    (unif (L.Choices (OrderData L.a))).pr (fun r => L.IsConversationOf c (L.secrets OrderData.toEquiv r)) ≤
      1 / Fintype.card L.Messages := by
  have both {A B : Type} [Finite A] [Nonempty A] [Finite B] [Nonempty B] {E : A → Prop} {F : B → Prop} {x y : ℝ}
      (hE : (unif A).pr E ≤ x) (hF : (unif B).pr F ≤ y) : (unif (A × B)).pr (fun r => E r.1 ∧ F r.2) ≤ x * y := by
    rw [← unif_prod_unif, Law.pr_prod_and]
    exact mul_le_mul hE hF (Law.pr_nonneg _ _) ((Law.pr_nonneg _ _).trans hE)
  have turns : (unif (Party → _)).pr (fun r => ∀ X, TurnsFit c valid X (r X)) ≤
      1 / (Fintype.card F2 : ℝ) ^ Fintype.card L.TurnSlot * (1 / (Fintype.card F2 : ℝ) ^ Fintype.card L.TurnSlot) := by
    rw [unif_pi, Law.pr_pi_forall, Fintype.prod_bool]
    exact mul_le_mul (pr_turnsFit c valid _) (pr_turnsFit c valid _) (Law.pr_nonneg _ _) (by positivity)
  have all := both (pr_unif_eq fun v : L.visits => L.position (talkOf c v)).le
    (both (pr_tilesFit (L := L) c) (both (pr_labelsFit c valid) turns))
  refine ((Law.pr_mono _ fun r talk => talk.fits valid).trans all).trans_eq ?_
  have messages : Fintype.card L.Messages = 2 ^ (2 * L.a * Fintype.card L.visits + Fintype.card L.LabelSlot +
      2 * Fintype.card L.TurnSlot) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, prod_pow_eq_pow_sum, Fintype.card_sigma]
    simp only [talkLength, sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul]
    ring
  rw [messages]
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, one_div_mul_one_div]
  congr 1
  push_cast
  ring

variable (L) in
/-- What parties with the secrets `s` say. -/
def conversation (s : Secrets L.a) : L.Messages := (exists_conversation s).choose

theorem isConversationOf_conversation (s : Secrets L.a) : L.IsConversationOf (L.said (L.conversation s)) s :=
  (exists_conversation s).choose_spec

/-- **With uniform orders, the conversation is exactly uniform.** -/
theorem Valid.law_conversation (valid : L.Valid) :
    (law fun r : L.Choices (OrderData L.a) => L.conversation (L.secrets OrderData.toEquiv r)) = unif _ := by
  refine Law.ext_mass fun m => (sum_eq_sum_iff_of_le fun m _ => ?_).1 (by rw [Law.sum_mass, Law.sum_mass]) m (mem_univ m)
  rw [mass_unif]
  exact (Law.pr_mono (unif _) fun r (same : L.conversation _ = m) => same ▸ isConversationOf_conversation _).trans
    (pr_isConversationOf_le (L.said m) valid)

/-- With the orders that Bob can draw from coins, it is nearly uniform. -/
theorem Valid.close_conversation (valid : L.Valid) (W : ℕ) :
    Close (#L.allBuckets * (L.a / 2 ^ W))
      (law fun r : L.Choices (OrderCoins L.a W) => L.conversation (L.secrets (fun o => (drawOrder o).toEquiv) r))
      (unif _) := by
  have orders := (close_drawOrder L.a W).iid L.allBuckets
  rw [← unif_fun, Law.iid, ← law_pi_eq_pi] at orders
  have all := (Close.refl (law fun r : L.visits → Point L.a => r)).prod
    ((orders.prod (Close.refl (law fun r : L.visits → Point L.a => r))).prod (Close.refl (law fun r :
      ((L.allBuckets × Fin 2 → Point L.a × F2) × (L.LabelSlot → F2)) ×
        (Party → (L.switches × Point L.a → F2) × (L.TurnSlot → F2)) => r)))
  rw [← law_id (Ω := L.allBuckets → OrderData L.a)] at all
  simp only [← law_pair] at all
  rw [← valid.law_conversation]
  exact (all.map fun r => L.conversation (L.secrets OrderData.toEquiv r)).mono (by simp)

end ConcreteGap.Layout
