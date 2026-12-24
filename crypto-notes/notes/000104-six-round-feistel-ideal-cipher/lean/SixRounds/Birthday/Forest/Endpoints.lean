import SixRounds.Birthday.Forest.Chains

/-!
# Every set of long chains has enough endpoints

The paper allots endpoints to chains, once to follow a cascade of completions along a forest and once to count the completions.
Here both arguments take the form of Hall's condition: any set of long chains has at least as many different endpoints as
its members *demand*. This file shows how a regular move preserves such a condition, and that it preserves the forest.

The forest consists of the *very long* chains: those that have length at least five, as in the paper, and also the shorter ones that
pass through a cipher query.
-/

noncomputable section
namespace SixRounds.Birthday.Network
open Classical Finset

variable {r : ℕ} {K Tag W X : Type} (net : Network r K Tag W X)

/-- The endpoints of a set of chains. -/
def endpoints (S : Finset (Chain r K X)) := S.biUnion fun c => univ.image (net.endpoint c)

/-- The number of endpoints that a chain has in `C`. -/
def hits (C : Finset (Point r Tag W)) (c : Chain r K X) : ℕ := sides fun d => net.endpoint c d ∈ C.image .inl

/-- Every set of chains has as many endpoints outside `C` as its members demand, up to a shortfall of `b`. -/
def Enough (chains : Finset (Chain r K X)) (demand : Chain r K X → ℕ) (b : ℤ) (C : Finset (Point r Tag W)) : Prop :=
  ∀ S ⊆ chains, ((∑ c ∈ S, demand c : ℕ) : ℤ) ≤ (net.endpoints S \ C.image .inl).card + b

/-- The very long chains form a forest: any set of them has a leaf. -/
def Forest (chains : Finset (Chain r K X)) : Prop :=
  ∀ S ⊆ chains, (∀ c ∈ S, c.VeryLong) → S.Nonempty →
    ∃ c ∈ S, ∃ d, ∀ c' ∈ S, ∀ e, net.endpoint c' e = net.endpoint c d → c' = c ∧ e = d

variable {net} {old new S S' E : Finset (Chain r K X)} {C : Finset (Point r Tag W)} {c c' z : Chain r K X}
  {w w' : Chain r K X → ℕ} {b b' : ℤ} {fresh : Bool → Prop}

theorem mem_endpoints {p} : p ∈ net.endpoints S ↔ ∃ c ∈ S, ∃ d, net.endpoint c d = p := by
  simp only [endpoints, mem_biUnion, mem_image, mem_univ, true_and]

theorem endpoints_mono (h : S ⊆ S') : net.endpoints S ⊆ net.endpoints S' := biUnion_subset_biUnion_of_subset_left _ h

/-! ## Extended chains -/

theorem Extended.hits_le (h : net.Extended C fresh c c') : net.hits C c ≤ sides fresh :=
  sides_mono fun d hit => ((h.2 d).resolve_left fun k => k.1 hit).2.1

theorem Extended.length_le (h : net.Extended C fresh c c') : c'.length ≤ c.length + net.hits C c := by
  rw [Chain.length, Chain.length, h.1]
  rcases h.2 true with ⟨a, e⟩ | ⟨a, -, e⟩ <;> rcases h.2 false with ⟨a', e'⟩ | ⟨a', -, e'⟩ <;>
    simp only [hits, sides, a, a', ← e, ← e', ite_true, ite_false] <;> omega

theorem Extended.eq (h : net.Extended C fresh c c') (none : net.hits C c = 0) : c' = c :=
  Chain.ext h.1 <| funext fun d => (h.2 d).elim (·.2) fun k => by rw [hits, sides_eq _ d, ite_eq_left k.1] at none; omega

theorem Extended.ahead_le (h : net.Extended C fresh c c') (d : Bool) : ahead d (c'.last d) ≤ ahead d (c.last d) :=
  (h.2 d).elim (fun k => k.2 ▸ le_rfl) fun k => by omega

/-! ## Giving up endpoints -/

theorem Enough.mono (h : net.Enough old w b C) (le : b ≤ b') : net.Enough old w b' C := fun S hS => by
  have := h S hS; omega

/-- Any points can be given up, at one unit of shortfall each. -/
theorem Enough.give_up (h : net.Enough old w b ∅) (C : Finset (Point r Tag W)) : net.Enough old w (b + C.card) C := by
  intro S hS
  have := h S hS
  rw [image_empty, sdiff_empty] at this
  have := le_card_sdiff (C.image .inl) (net.endpoints S)
  have := card_image_le (s := C) (f := Sum.inl (β := Bool × Vertex r K X))
  omega

/-- A chain that demands both its endpoints can give them up at no loss to the others. -/
theorem Enough.give_up_own (h : net.Enough old w b ∅) (hz : z ∈ old) (own : ∀ p ∈ C, ∃ d, net.endpoint z d = .inl p) {k : ℕ}
    (both : 2 + k ≤ w z) : net.Enough old (fun c => if c = z then w z - k - net.hits C z else w c) (b - k) C := by
  intro S hS
  have big := h (insert z (S.erase z)) (insert_subset hz ((erase_subset ..).trans hS))
  rw [image_empty, sdiff_empty, sum_insert (notMem_erase z S)] at big
  have rest : ∑ c ∈ S.erase z, (if c = z then w z - k - net.hits C z else w c) = ∑ c ∈ S.erase z, w c :=
    sum_congr rfl fun c hc => ite_eq_right (ne_of_mem_erase hc)
  have cover (p : Bool → Prop) (hp : ∀ d, net.endpoint z d ∉ net.endpoints S \ C.image .inl → p d) :
      (net.endpoints (insert z (S.erase z))).card ≤ (net.endpoints S \ C.image .inl).card + sides p := by
    rw [← card_sides]
    refine (card_le_card fun x hx => ?_).trans ((card_union_le _ ((univ.filter p).image (net.endpoint z))).trans
      (Nat.add_le_add_left card_image_le _))
    refine mem_union.2 (or_iff_not_imp_left.2 fun n => ?_)
    obtain ⟨d, rfl⟩ : ∃ d, net.endpoint z d = x := by
      obtain ⟨c, hc, d, e⟩ := mem_endpoints.1 hx
      rcases mem_insert.1 hc with rfl | hc
      · exact ⟨d, e⟩
      obtain ⟨p, hp, rfl⟩ := mem_image.1 (by_contra fun k => n (mem_sdiff.2 ⟨mem_endpoints.2 ⟨c, mem_of_mem_erase hc, d, e⟩, k⟩))
      exact own p hp
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hp d n⟩)
  by_cases mem : z ∈ S
  · have : _ ≤ _ + net.hits C z := cover _ fun d n => by_contra fun k => n (mem_sdiff.2 ⟨mem_endpoints.2 ⟨z, mem, d, rfl⟩, k⟩)
    have : net.hits C z ≤ 2 := sides_le_two _
    rw [← add_sum_erase S _ mem, rest, ite_eq_left rfl]
    omega
  · have := cover (fun _ => True) fun _ _ => trivial
    have := sides_le_two fun _ => True
    rw [erase_eq_of_notMem mem] at *
    rw [rest]
    omega

/-- A single chain has only two endpoints, to keep or to give up. -/
theorem Enough.single (h : net.Enough old w 0 C) (hc : c ∈ old) : w c + net.hits C c ≤ 2 := by
  have one := h {c} (singleton_subset_iff.2 hc)
  have : (net.endpoints {c} \ C.image .inl).card ≤ sides fun d => net.endpoint c d ∉ C.image .inl := by
    rw [← card_sides]
    refine (card_le_card fun x hx => ?_).trans (card_image_le (f := net.endpoint c))
    obtain ⟨c', hc', d, rfl⟩ := mem_endpoints.1 (mem_sdiff.1 hx).1
    obtain rfl := mem_singleton.1 hc'
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, (mem_sdiff.1 hx).2⟩)
  have (p : Bool → Prop) : sides (¬p ·) + sides p = 2 := by unfold sides; grind
  have := this fun d => net.endpoint c d ∈ C.image .inl
  rw [sum_singleton] at one
  unfold hits
  omega

/-! ## Gaining endpoints -/

/-- **A regular move preserves Hall's condition,** if a chain's demand grows by no more than its number of fresh endpoints. -/
theorem Regular.enough (R : net.Regular old new C) (h : net.Enough old w b C)
    (extended : ∀ c ∈ old, net.Extended C (R.fresh (R.child c)) c (R.child c) → w' (R.child c) ≤ w c + net.hits C c)
    (created : ∀ c' ∈ new, c'.wrap = false → (c'.length ≤ 3 + sides (R.fresh c') + if c' ∈ R.exceptional then 1 else 0) →
      w' c' ≤ sides (R.fresh c') + if c' ∈ E then 1 else 0) : net.Enough new w' (b + E.card) ∅ := by
  intro S' hS'
  let S := old.filter fun c => R.child c ∈ S' ∧ net.Extended C (R.fresh (R.child c)) c (R.child c)
  let ends := (S' ×ˢ (univ : Finset Bool)).filter fun p => R.fresh p.1 p.2
  have mem_ends {p} : p ∈ ends ↔ p.1 ∈ S' ∧ R.fresh p.1 p.2 := by simp only [ends, mem_filter, mem_product, mem_univ, and_true]
  have demands : ∑ c' ∈ S', w' c' ≤ ∑ c ∈ S, w c + ends.card + E.card := calc
    _ ≤ ∑ c' ∈ S', ((∑ c ∈ S, if R.child c = c' then w c else 0) + sides (R.fresh c') + if c' ∈ E then 1 else 0) := by
      refine sum_le_sum fun c' hc' => ?_
      obtain ⟨c, hc, rfl, ext⟩ | ⟨wrap, len⟩ := R.origin c' (hS' hc')
      · have := single_le_sum (f := fun a => if R.child a = R.child c then w a else 0) (s := S) (fun _ _ => Nat.zero_le _)
          (mem_filter.2 ⟨hc, hc', ext⟩)
        simp only [ite_true] at this
        have := extended c hc ext
        have := ext.hits_le
        omega
      · have := created c' (hS' hc') wrap len; omega
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, sum_comm, ← card_filter]
      refine add_le_add (add_le_add (sum_le_sum fun c _ => ?_) ?_) (card_le_card fun _ h => (mem_filter.1 h).2)
      · rw [sum_ite_eq]; split_ifs <;> omega
      · rw [card_filter, sum_product]; exact sum_le_sum fun c _ => by rw [← card_sides, card_filter]
  have supply : (net.endpoints S \ C.image .inl).card + ends.card ≤ (net.endpoints S').card := by
    rw [← card_image_of_injOn (s := ends) (f := fun p => net.endpoint p.1 p.2), ← card_union_of_disjoint]
    · refine card_le_card (union_subset (fun x hx => ?_) fun x hx => ?_)
      · obtain ⟨c, hc, d, rfl⟩ := mem_endpoints.1 (mem_sdiff.1 hx).1
        obtain ⟨-, child, ext⟩ := mem_filter.1 hc
        have := ((ext.2 d).resolve_right fun k => (mem_sdiff.1 hx).2 k.1).2
        exact mem_endpoints.2 ⟨_, child, d, by simp only [endpoint, this]⟩
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        exact mem_endpoints.2 ⟨_, (mem_ends.1 hp).1, _, rfl⟩
    · refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨c, hc, d, e⟩ := mem_endpoints.1 (mem_sdiff.1 hx).1
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx'
      exact R.fresh_new _ _ (mem_ends.1 hp).2 c (mem_filter.1 hc).1 d e
    · intro p hp p' hp' e
      obtain ⟨hp, f⟩ := mem_ends.1 hp
      obtain ⟨hp', f'⟩ := mem_ends.1 hp'
      exact Prod.ext_iff.2 (R.exclusive _ (hS' hp') _ (hS' hp) _ _ f' (.inl f) e)
  have := h S (filter_subset ..)
  rw [image_empty, sdiff_empty]
  omega

theorem card_endpoints_erase {d : Bool} (hc : c ∈ S) (own : ∀ c' ∈ S, ∀ e, net.endpoint c' e = net.endpoint c d → c' = c) :
    (net.endpoints (S.erase c)).card < (net.endpoints S).card :=
  card_lt_card ⟨endpoints_mono (erase_subset ..), fun sub =>
    let ⟨c', hc', e, eq⟩ := mem_endpoints.1 (sub (mem_endpoints.2 ⟨c, hc, d, rfl⟩))
    ne_of_mem_erase hc' (own c' (mem_of_mem_erase hc') e eq)⟩

/-- A further chain with a new endpoint brings that one endpoint with it. -/
theorem Enough.insert {d : Bool} {k : ℕ} (h : net.Enough old w b ∅) (sub : new ⊆ insert c old)
    (own : ∀ c' ∈ old, ∀ e, net.endpoint c' e ≠ net.endpoint c d) (le : w c ≤ 1 + k) : net.Enough new w (b + k) ∅ := by
  intro S hS
  have rest := h (S.erase c) (subset_insert_iff.1 (hS.trans sub))
  rw [image_empty, sdiff_empty] at rest ⊢
  by_cases mem : c ∈ S
  · have := card_endpoints_erase (net := net) (d := d) mem fun c' hc' e eq =>
      (mem_insert.1 (sub (hS hc'))).resolve_right fun k => own c' k e eq
    rw [← add_sum_erase S _ mem]
    omega
  · rw [erase_eq_of_notMem mem] at rest; omega

/-! ## The forest -/

/-- **A regular move closes no cycle,** since every very long chain that it changes has an endpoint to itself (compare
Lemma 20.4). -/
theorem Regular.forest (R : net.Regular old new C) (h : net.Forest old) : net.Forest new := by
  intro S hS long ne
  by_cases fresh : ∃ c ∈ S, ∃ d, R.fresh c d
  · obtain ⟨c, hc, d, f⟩ := fresh
    exact ⟨c, hc, d, fun c' hc' e => R.exclusive c (hS hc) c' (hS hc') d e f (.inr (long c' hc'))⟩
  refine h S (fun c' hc' => ?_) long ne
  have none : sides (R.fresh c') = 0 := by rw [sides, ite_eq_right fun f => fresh ⟨_, hc', _, f⟩, ite_eq_right fun f => fresh ⟨_, hc', _, f⟩]
  obtain ⟨c, hc, -, ext⟩ | ⟨wrap, len⟩ := R.origin c' (hS hc')
  · rwa [ext.eq (by have := ext.hits_le; omega)]
  · have := (long c' hc').resolve_left (by simp [wrap])
    split_ifs at len <;> omega

/-- Nor does a further chain with a new endpoint. -/
theorem Forest.insert {d : Bool} (h : net.Forest old) (sub : new ⊆ insert c old)
    (own : ∀ c' ∈ old, ∀ e, net.endpoint c' e ≠ net.endpoint c d) (ne : net.endpoint c (!d) ≠ net.endpoint c d) :
    net.Forest new := by
  intro S hS long some
  by_cases mem : c ∈ S
  · refine ⟨c, mem, d, fun c' hc' e eq => ?_⟩
    obtain rfl := (mem_insert.1 (sub (hS hc'))).resolve_right fun k => own c' k e eq
    exact ⟨rfl, (Bool.eq_or_eq_not e d).resolve_right fun k => ne (k ▸ eq)⟩
  · exact h S (fun c' hc' => (mem_insert.1 (sub (hS hc'))).resolve_left fun k => mem (k ▸ hc')) long some

/-- A nonempty forest has more nodes than edges. -/
theorem Forest.card_lt (h : net.Forest old) (hS : S ⊆ old) (long : ∀ c ∈ S, c.VeryLong) (ne : S.Nonempty) :
    S.card < (net.endpoints S).card := by
  induction S using Finset.strongInduction with | H S ih =>
  obtain ⟨c, hc, d, leaf⟩ := h S hS long ne
  have := card_erase_add_one hc
  rcases (S.erase c).eq_empty_or_nonempty with empty | rest
  · have := one_lt_card.2 ⟨_, mem_endpoints.2 ⟨c, hc, !d, rfl⟩, _, mem_endpoints.2 ⟨c, hc, d, rfl⟩,
      fun e => by simpa using (leaf c hc _ e).2⟩
    have := card_eq_zero.2 empty
    omega
  · have := ih _ (erase_ssubset hc) ((erase_subset ..).trans hS) (fun c h => long c (mem_of_mem_erase h)) rest
    have := card_endpoints_erase hc fun c' hc' e eq => (leaf c' hc' e eq).1
    omega

end SixRounds.Birthday.Network
