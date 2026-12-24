import Vrf.Hash.Graph.Proof.Fresh
/-! # Forests of chains are valid graphs of sizes P, h + 1 and L + h -/
noncomputable section
namespace Vrf.Hash.Graph
open Classical Common Finset HashGraph
variable {X : Type} {L P h d : ℕ} {salted : Bool} {point : Site → List Node → X} {read : Site → Node → Node} {extra : Finset Site}

theorem level_inj {l i l' i'} : level l i = level l' i' ↔ l = l' ∧ i = i' := by cases l <;> cases l' <;> simp [level]
theorem link_level {c j l i} : .link c j = level l i ↔ l = 0 ∧ j = 0 ∧ c = i := by cases l <;> simp [level, and_comm]
theorem fork_level {a b l i} : .fork a b = level l i ↔ l = a + 1 ∧ b = i := by cases l <;> simp [level, eq_comm]
theorem salt_level {l i} : .salt ≠ level l i := by cases l <;> simp [level]
theorem seed_level {l i} : .seed ≠ level l i := by cases l <;> simp [level]
theorem xor_ne (a : ℕ) : a ^^^ 1 ≠ a := by rw [xor_one]; split <;> omega
theorem half (c l : ℕ) : c / 2 ^ (l + 1) = c / 2 ^ l / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
theorem sibling_lt {c l} (hc : c < P * 2 ^ h) (hl : l < h) : (c / 2 ^ l) ^^^ 1 < P * 2 ^ h := by
  obtain ⟨d, rfl⟩ : ∃ d, h = l + 1 + d := ⟨h - l - 1, by omega⟩
  have : c / 2 ^ l < P * 2 ^ d * 2 := Nat.div_lt_of_lt_mul (hc.trans_eq (by ring))
  have : P * 2 ^ d * 2 * 1 ≤ P * 2 ^ d * 2 * 2 ^ l := by gcongr; exact Nat.one_le_two_pow
  have : P * 2 ^ (l + 1 + d) = P * 2 ^ d * 2 * 2 ^ l := by ring
  rw [xor_one]; split <;> omega

local notation "F" => forest (dag L salted point read d) extra P h L
theorem mem_pub {v} : v ∈ (F).pub ↔ (∃ i < P, level h i = v) ∨ v ∈ extra := by simp [forest]
theorem mem_proof {p v} : v ∈ (F).proof p ↔ v = .link p.1 (p.2 + 1) ∨ ∃ l < h, level l ((p.1 / 2 ^ l) ^^^ 1) = v := by
  simp [forest]
theorem mem_redo {p v} : v ∈ (F).redo p ↔ (∃ j ≤ p.2.1, .link p.1 j = v) ∨ ∃ l < h, .fork l (p.1 / 2 ^ (l + 1)) = v := by
  simp [forest, Nat.lt_succ_iff]
theorem path_redo (p) {l} (hl : l ≤ h) : level l (p.1 / 2 ^ l) ∈ (F).redo p := by
  cases l with
  | zero => exact mem_redo.2 (.inl ⟨0, Nat.zero_le _, by simp [level]⟩)
  | succ l => exact mem_redo.2 (.inr ⟨l, hl, rfl⟩)
theorem inputs_fork {l i u} : u ∈ (F).inputs (.fork l i) ↔ u = level l (2 * i) ∨ u = level l (2 * i + 1) := by
  simp [forest, dag]
theorem inputs_link {c j u} (hj : j < L) :
    u ∈ (F).inputs (.link c j) ↔ u = .link c (j + 1) ∨ salted ∧ j = 0 ∧ u = .salt := by
  simp only [forest, dag, if_pos hj]; split_ifs with e <;> simp <;> tauto

variable (h1 : extra ⊆ {.salt}) (h2 : salted → .salt ∈ extra)
include h1
theorem pub_level {v} (m : v ∈ (F).pub) (n : v ≠ .salt) : ∃ i < P, level h i = v :=
  (mem_pub.1 m).resolve_right fun e => n (mem_singleton.1 (h1 e))
theorem leads_path (p) (d : ℕ) {l} (e : l + d = h) : (F).Leads p (level h (p.1 / 2 ^ h)) (level l (p.1 / 2 ^ l)) := by
  induction d generalizing l with
  | zero => subst e; exact .refl
  | succ d ih =>
    refine (ih (l := l + 1) (by omega)).tail ⟨path_redo p (by omega), path_redo p (by omega), fun m => ?_, ?_⟩
    · obtain ⟨_, -, q⟩ := pub_level h1 m salt_level.symm
      have := (level_inj.1 q).1; omega
    · refine inputs_fork.2 ?_
      simp only [level_inj, true_and, half]; omega
theorem leads_link (p) {j} (hj : j ≤ p.2.1) : (F).Leads p (level h (p.1 / 2 ^ h)) (.link p.1 j) := by
  induction j with
  | zero => simpa [level] using leads_path h1 p h (l := 0) (by simp)
  | succ j ih =>
    refine (ih (by omega)).tail ⟨mem_redo.2 (.inl ⟨j, by omega, rfl⟩), mem_redo.2 (.inl ⟨_, hj, rfl⟩), fun m => ?_,
      (inputs_link (by have := p.2.2; omega)).2 (.inl rfl)⟩
    obtain ⟨_, -, q⟩ := pub_level h1 m (by simp)
    simpa using (link_level.1 q.symm).2.1
include h2 in
theorem forest_valid : (F).Valid := fun p => by
  have := p.2.2
  refine ⟨fun v hv => ?_, disjoint_left.2 fun v m m' => ?_, fun v hv => ?_⟩
  · rcases mem_redo.1 hv with ⟨j, hj, rfl⟩ | ⟨l, hl, rfl⟩ <;> refine ⟨by simp [forest, dag], fun u hu => ?_⟩ <;>
      simp only [mem_union]
    · rcases (inputs_link (by omega)).1 hu with rfl | ⟨s, -, rfl⟩
      · rcases hj.eq_or_lt with rfl | l
        exacts [.inl (.inr (mem_proof.2 (.inl rfl))), .inr (mem_redo.2 (.inl ⟨_, l, rfl⟩))]
      · exact .inl (.inl (mem_pub.2 (.inr (h2 s))))
    · have : u = level l (p.1 / 2 ^ l) ∨ u = level l ((p.1 / 2 ^ l) ^^^ 1) := by
        rcases inputs_fork.1 hu with rfl | rfl <;> simp only [level_inj, true_and, half, xor_one] <;> split <;> omega
      rcases this with rfl | rfl
      exacts [.inr (path_redo p hl.le), .inl (.inr (mem_proof.2 (.inr ⟨l, hl, rfl⟩)))]
  · rcases mem_proof.1 m with rfl | ⟨l, hl, rfl⟩ <;> rcases mem_redo.1 m' with ⟨j, hj, e⟩ | ⟨l', hl', e⟩
    · simp at e; omega
    · cases e
    · obtain ⟨rfl, -, e⟩ := link_level.1 e
      exact xor_ne p.1 (by simpa using e.symm)
    · obtain ⟨rfl, e⟩ := fork_level.1 e
      exact xor_ne _ e.symm
  · obtain rfl := mem_singleton.1 hv
    refine ⟨mem_proof.2 (.inl rfl), _, mem_inter.2 ⟨mem_pub.2 (.inl ⟨_, ?_, rfl⟩), path_redo p le_rfl⟩, _,
      leads_link h1 p le_rfl, (inputs_link this).2 (.inl rfl)⟩
    exact Nat.div_lt_of_lt_mul (mul_comm P _ ▸ p.1.2)
omit h1 in
theorem forest_cards (p) : ((F).proof p).card = h + 1 ∧ ((F).redo p).card = p.2 + 1 + h := by
  constructor
  · rw [forest, card_insert_of_notMem (by simp [eq_comm (b := Site.link ..), link_level]),
      card_image_of_injective _ fun _ _ e => (level_inj.1 e).1, card_range]
  · rw [forest, card_union_of_disjoint (by simp [disjoint_left]), card_image_of_injective _ fun _ _ e => by simpa using e,
      card_image_of_injective _ fun _ _ e => (Site.fork.inj e).1, card_range, card_range]
theorem forest_sized : (F).Sized P (h + 1) (L + h) := by
  refine ⟨(card_le_card (t := (range P).image (level h)) fun r m => ?_).trans (card_image_le.trans (card_range P).le),
    fun p => ⟨(forest_cards p).1.le, by have := p.2.2; rw [(forest_cards p).2]; omega⟩⟩
  simp only [roots, mem_filter] at m
  obtain ⟨m, p, q⟩ := m
  simpa using pub_level h1 m fun e => by subst e; simp [mem_redo] at q
omit h1 in
/-- Without the seed and the upper part of a chain, hashing along the graph gives none of them. -/
theorem unknown {A : Set Site} {c j : ℕ} (hs : .seed ∉ A) (hA : ∀ j', j < j' → .link c j' ∉ A) {v}
    (k : (dag L salted point read).Known A v) : v ≠ .seed ∧ ∀ j', j < j' → v ≠ .link c j' := by
  induction k with
  | held m => exact ⟨fun e => hs (e ▸ m), fun j' l e => hA j' l (e ▸ m)⟩
  | hash a _ ih =>
    refine ⟨by simpa [dag] using a, fun j' l e => ?_⟩
    subst e
    by_cases q : j' < L
    · exact (ih (.link c (j' + 1)) (by simp [dag, q])).2 _ (by omega) rfl
    · exact (ih .seed (by simp [dag, q])).1 rfl
theorem link_pub {c j} (l : 0 < j) : .link c j ∉ (F).pub := fun m => by
  obtain ⟨_, -, q⟩ := pub_level h1 m (by simp)
  have := (link_level.1 q.symm).2.1; omega
theorem seed_pub : .seed ∉ (F).pub := fun m => let ⟨_, _, q⟩ := pub_level h1 m (by simp); seed_level q.symm
omit h1 in
theorem link_proof {c j : ℕ} {p} (l : 0 < j) (m : .link c j ∈ (F).proof p) : c = p.1 ∧ j = p.2 + 1 := by
  rcases mem_proof.1 m with e | ⟨_, -, e⟩
  · simpa using e
  · have := (link_level.1 e.symm).2.1; omega
omit h1 in
theorem seed_proof {p} : .seed ∉ (F).proof p := by simp [mem_proof, eq_comm, seed_level]
include h2 in
theorem forest_tight : Tight (forest (dag L salted point read) extra P h L) := by
  refine ⟨forest_valid h1 h2, forest_sized h1, forest_cards, fun p v hv k => ?_⟩
  obtain rfl := mem_singleton.1 hv
  refine (unknown (c := p.1) (j := p.2) ?_ ?_ k).2 _ (Nat.lt_succ_self _) rfl
  · rintro (m | ⟨_, -, m⟩); exacts [seed_pub h1 m, seed_proof m]
  · rintro j l (m | ⟨p', n, m⟩); · exact link_pub h1 (by omega) m
    obtain ⟨e, q⟩ := link_proof (by omega) m
    exact n ⟨Fin.ext e, by rw [Fin.le_def]; omega⟩
omit h1
theorem forests : Forests := fun _ _ _ _ _ =>
  ⟨fun _ => forest_tight (empty_subset _) nofun, fun _ => forest_tight Subset.rfl fun _ => mem_singleton_self _⟩

theorem mem_erased {t v} : v ∈ erased P h L t ↔
    (∃ c < P * 2 ^ h, t / L ≤ c ∧ .link c L = v) ∨ ∃ l < h, ∃ i < P * 2 ^ h, level l i = v := by
  simp [erased, and_assoc]
theorem erasing : Erasing := fun X Msg e P h w N f hf => by
  have f1 t : (f t).1.1 = t / w := (Prod.mk.inj (hf t)).1
  have f2 t : (f t).2.1 = t % w := (Prod.mk.inj (hf t)).2
  refine ⟨⟨⟨fun t => erased P h w t, fun _ j => (Ico ((f j).2.1 + 1) w).image (.link (f j).1), fun t j le => ?_⟩, fun _ => rfl⟩,
    fun i v hv k => ?_⟩
  · have up (a) (l : (f j).2.1 < a) (u : a ≤ w) {A} : Site.link (f j).1 a ∈
        A ∪ erased P h w t ∪ (Ico ((f j).2.1 + 1) w).image (.link (f j).1) := by
      rcases u.eq_or_lt with rfl | u
      · exact mem_union_left _ (mem_union_right _ (mem_erased.2 (.inl ⟨_, (f j).1.2, f1 j ▸ Nat.div_le_div_right le, rfl⟩)))
      · exact mem_union_right _ (mem_image.2 ⟨a, mem_Ico.2 ⟨l, u⟩, rfl⟩)
    refine ⟨fun v hv => ?_, fun v hv => ?_, card_image_le.trans (by simp)⟩
    · obtain ⟨a, m, rfl⟩ := mem_image.1 hv
      rw [mem_Ico] at m
      refine ⟨by simp [comap, chains, forest, dag], fun u hu => ?_⟩
      rcases (inputs_link (P := P) (h := h) (extra := ∅) m.2).1 hu with rfl | ⟨s, -⟩
      exacts [up _ (by omega) m.2, nomatch s]
    · change v ∈ (chains e P h w).proof (f j) at hv
      unfold chains at hv
      rcases mem_proof.1 hv with rfl | ⟨l, hl, rfl⟩
      · exact up _ (Nat.lt_succ_self _) (f j).2.2
      · exact mem_union_left _ (mem_union_right _ (mem_erased.2 (.inr ⟨l, hl, _, sibling_lt (f j).1.2 hl, rfl⟩)))
  · obtain rfl := mem_singleton.1 hv
    have hw : 0 < w := (f i).2.pos
    change (chains e P h w).Known {u | u ∈ (chains e P h w).pub ∨ (∃ j < i, u ∈ (chains e P h w).proof (f j)) ∨ _} _ at k
    unfold chains at k
    refine (unknown (c := (f i).1) (j := (f i).2) ?_ ?_ k).2 _ (Nat.lt_succ_self _) rfl
    · rintro (m | ⟨_, -, m⟩ | ⟨_, -, m⟩)
      exacts [seed_pub (empty_subset _) m, seed_proof m, by simp [mem_erased, eq_comm, seed_level] at m]
    · rintro a l (m | ⟨j, lt, m⟩ | ⟨t, le, m⟩); · exact link_pub (empty_subset _) (by omega) m
      · obtain ⟨e, q⟩ := link_proof (by omega) m
        rw [f1, f1] at e; rw [f2] at l q
        have := Nat.div_add_mod i w; have := Nat.div_add_mod j w
        have : j.1 < i.1 := lt
        rw [e] at *; omega
      · rcases mem_erased.1 m with ⟨c, -, hc, e⟩ | ⟨_, -, _, -, e⟩
        · have := Nat.div_le_div_right (c := w) le
          rw [Nat.add_div_right _ hw, ← f1, ← (Site.link.inj e).1] at this; omega
        · have := (link_level.1 e.symm).2.1; omega
end Vrf.Hash.Graph
