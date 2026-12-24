import Vrf.Hash.Graph.Proof.Survives
import Vrf.Hash.Graph.Witness.Proof
import Vrf.Hash.Secrecy.Witness.Pins
/-! # The page's schemes against thieves and followers -/
noncomputable section
namespace Vrf.Hash.Graph.Witness
open Classical Common Vrf.Core Finset HashGraph

section
variable {V Val Q ι κ A B : Type} {R : Q → Type} {G : HashGraph V Val ι R} {S : System Q R} {key : Finset V}
theorem only_view (f : V → Val) {A B : Finset V} (h : A ⊆ B) : (view f B).only A = view f A := ((has_view f B).mono h).only
/-- A system plays each graph on the same nodes that shows less and exposes more. -/
def transfer {shown : A → Finset V} {exposes} (O : Plays G S key shown exposes) (pub : Finset V) (proof redo reads : κ → Finset V)
    (φ : B → A) (ψ : κ → ι) {shown' : B → Finset V} {exposes' : B → κ → Prop} (due) (h1 : ∀ a, shown' a ⊆ shown (φ a))
    (h2 : ∀ i, G.pub ∪ G.reads (ψ i) ⊆ pub ∪ reads i) (h3 : ∀ a i, exposes (φ a) (ψ i) → exposes' a i) :
    Plays ⟨G.toDag, pub, proof, redo, reads⟩ S key shown' exposes' due where
  act a := O.act (φ a)
  entry i := O.entry (ψ i)
  readKey := O.readKey
  read a r := (O.read _ r).only (shown' a)
  out i w := O.out (ψ i) (w.only (G.pub ∪ G.reads (ψ i)))
  cost := O.cost
  holds g s h := O.holds g s (h.map φ)
  calls _ _ := O.calls ..
  start := O.start
  step g s _ k σ a _ c r m := let ⟨x, y, z⟩ := O.step g s _ k σ (φ a) trivial c r m; ⟨x, y, z ▸ only_view _ (h1 a)⟩
  output g s _ k σ i c := let ⟨y, a, b⟩ := O.output g s _ k σ (ψ i) c; ⟨y, a, by rw [only_view _ (h2 i)]; exact b⟩
  closed h i _ no := by
    simpa only [List.map_map, Function.comp_def] using O.closed (h.map φ) (ψ i) (timely_true _)
        (List.forall_mem_map.2 fun a m x => no a m (h3 a i x))
def limit {shown : A → Finset V} {exposes due} (O : Plays G S key shown exposes due) {ok}
    (l : ∀ h a, due h a → ok (h.map (O.act ·, true)) (O.act a)) : Plays G (strict S ok) key shown exposes due where
  act := O.act
  entry := O.entry
  readKey := O.readKey
  read a r := r.elim (fun _ => none) (O.read a)
  out := O.out
  cost := O.cost
  holds g s h k σ := O.holds g s h k σ.1 ∧ σ.2 = h.map (O.act ·, true)
  calls := O.calls
  start g := Sure.map (O.start g) fun _ ⟨s, a, b⟩ => ⟨s, ⟨a, rfl⟩, b⟩
  step g s h k σ a d c := by
    simp only [if_pos (c.2 ▸ l h a d)]
    exact Sure.map (O.step g s h k σ.1 a d c.1) fun _ ⟨x, y, z⟩ => ⟨⟨x, congrArg (_ :: ·) c.2⟩, y, z⟩
  output g s h k σ i c := O.output g s h k σ.1 i c.1
  closed := O.closed
end
set_option exponentiation.threshold 300 in
theorem thieves (hs : Survives) : Thieves := by
  obtain ⟨f, hf, -⟩ := blocks (N := 1 * 1024 * 2 ^ (11 - 1)) (C := 1 * 2 ^ 10) (L := 1024) (by norm_num)
  let clock : Fin (1 * 1024 * 2 ^ (11 - 1)) →o ℕ := ⟨fun t => t / 1024, fun _ _ l => Nat.div_le_div_right l⟩
  have c t : clock t ≤ 1023 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (t.2.trans_le (by norm_num)))
  obtain ⟨u, p⟩ := hs _ _ e page
  obtain ⟨v, z, K, O, o, a1, a2⟩ := p [] _ f clock fun t => ⟨hf t, rfl⟩
  refine ⟨f, clock, v, z, c, K, O, and_assoc.1 ⟨(and_iff_left_of_imp fun h i w => (h _ ((forward _ _ _ _ _ _ _ _ _ _ _ _ K _ O v z
    (by decide)).2 i _ c)).ne (w.2 (fun _ => inferInstance) _)).2 (hides_of (u 1) ?_), ⟨limit O fun h a d u p q => ?_⟩⟩⟩
  · rw [o]; norm_num [page]
  have e : O.act = moveAct (s := page) f := funext fun | .prove t => (a1 t).2.2.1 | .tick n => a2 n | .steal t => (a1 t).2.2.2
  rw [e] at q ⊢
  cases a <;> cases q
  exact (time_ticks (s := page) f h).trans (d.trans (Prod.mk.inj (hf _)).1.symm)

theorem turns_length {ι E : Type} {earlier : List E} {ρ} {h : List (E ⊕ ι)} {a β} {f : E ⊕ ι → β} (d : inTurn earlier ρ h a) :
    (h.map f).length < earlier.length + ρ := by
  rcases a with a | j
  · have := d.length_le; simp at this ⊢; omega
  · obtain ⟨js, l, d⟩ := d
    have := congrArg List.length d; simp at this ⊢; omega
theorem followed {ι E : Type} [Fintype ι] [LinearOrder ι] {G : Sited ι} {S key earlier} {seen : E → Finset Site} {k T act entry kept ρ δ ε}
    (v : G.Valid) (z : G.Sized 1 k T) (r : ∀ i, (G.reads i).card ≤ ρ) (o : G.Derives (key ∪ union earlier seen) kept)
    (p : G.pub ⊆ key ∪ union earlier seen ∪ kept)
    (F : Follows G S key earlier seen ρ) (a : F.act = act) (b : F.entry = entry) (c : F.cost = 1) (u : Unpredictable S δ ε)
    (h : 2 * ((((kept.card + ρ * T + 1 : ℕ) : ℝ) + (1 : ℕ)) * δ + ε) + (1 : ℕ) / 2 ^ 256 < 1) :
    Followed G S key earlier seen k T act entry kept ρ := by
  refine ⟨v, z, r, o, p, ⟨F, a, b, (and_iff_left_of_imp fun h i w => (h _ (((follower _ _ _ _ _ G S _ _ _ v z _ _ _ _ _ F kept r o p).2
    i).mono ?_ (add_le_add_right (r i) _))).ne (w.2 (fun _ => inferInstance) _)).2
        (hides_of u (by rwa [c]))⟩, ⟨limit F fun _ _ => turns_length⟩⟩
  · simpa using Nat.mul_le_mul_right T (r i)

theorem follows_valid (t n) : (follows t n).Valid ∧ (follows t n).Sized 1 1 n := by
  have inp {a u} (l : a < t + n) : u ∈ (follows t n).inputs (.link 0 a) ↔ u = .link 0 (a + 1) := by
    simp [follows, chains, forest, dag, l]
  refine ⟨fun j => ⟨fun v m => ?_, by simp [follows], fun v m => ?_⟩, (card_le_card (t := {.link 0 t}) fun r m => ?_).trans (by simp),
    fun j => ⟨by simp [follows], card_image_le.trans (by have := j.2; simp; omega)⟩⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 m
    have := j.2; rw [mem_Icc] at ha
    refine ⟨by simp [follows, chains, forest, dag], fun u hu => ?_⟩
    rw [(inp (by omega)).1 hu]; simp [follows]; omega
  · obtain rfl := mem_singleton.1 m
    have := j.2
    refine ⟨m, .link 0 t, by simp [follows], .link 0 (t + j), ?_, (inp (by omega)).2 rfl⟩
    have (a) (l : a ≤ j.1) : (follows t n).Leads j (.link 0 t) (.link 0 (t + a)) := by
      induction a with
      | zero => exact .refl
      | succ a ih => exact (ih (by omega)).tail ⟨by simp [follows]; omega, by simp [follows]; omega, by simp [follows],
          (inp (by omega)).2 rfl⟩
    exact this _ le_rfl
  · simp only [roots, follows, mem_filter, mem_insert, mem_singleton, mem_image, mem_Icc] at m ⊢
    obtain ⟨rfl | rfl, _, a, l, q⟩ := m
    exacts [by cases q; rw [Nat.le_zero.1 l.1], rfl]
theorem branch_valid {m d r} (hd : 0 < d) : (branch (m + d) m r).Valid ∧ (branch (m + d) m r).Sized 1 (m + 1) (1 + m) := by
  have t := (forests _ _ (r + 1) m 1).2 (asBytes 48 16)
  set G := tables (asBytes 48 16) (r + 1) m
  have low {p l i} (h : level l i ∈ G.redo p) : l ≤ m ∧ (l = m → i = p.1 / 2 ^ m) := by
    rcases mem_redo.1 h with ⟨_, -, q⟩ | ⟨_, b, q⟩
    · obtain ⟨rfl, -, q⟩ := link_level.1 q
      exact ⟨Nat.zero_le _, by rintro rfl; simpa using q.symm⟩
    · obtain ⟨rfl, q'⟩ := fork_level.1 q
      exact ⟨b, by rintro rfl; exact q'.symm⟩
  have top (a : Fin (2 ^ m)) : (r * 2 ^ m + a) / 2 ^ m = r := by
    rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt a.2, zero_add]
  have rk l i : G.rank (level l i) = 2 + l := by cases l <;> simp [G, tables, forest, dag, level]; omega
  have salt {p} : Site.salt ∉ G.redo p := by simp [G, tables, mem_redo]
  refine ⟨fun a => ⟨fun v h => ⟨((t.1 _).1 v h).1, fun u hu => ?_⟩, (t.1 _).2.1, fun v h => ?_⟩,
    (card_le_card (t := {level m r}) fun u h => ?_).trans (by simp), fun a => t.2.1.2 _⟩
  · simp only [mem_union] at ⊢
    rcases mem_union.1 (((t.1 _).1 v h).2 u hu) with c | c; swap; · exact .inr c
    refine .inl ((mem_union.1 c).imp_left fun c => ?_)
    rcases mem_pub.1 c with ⟨i, -, rfl⟩ | c; swap; · simp [branch, mem_singleton.1 c]
    have := G.below v _ hu
    have hh : ∀ p, v ∈ G.redo p → G.rank v ≤ 2 + m := fun p h => by
      rcases mem_redo.1 h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [G, tables, forest, dag] <;> omega
    exact absurd (rk .. ▸ this) (not_lt.2 (hh _ h))
  · obtain ⟨p, u, hu, w, l, i⟩ := (t.1 _).2.2 v h
    obtain ⟨j, -, rfl⟩ := pub_level Subset.rfl (mem_inter.1 hu).1 fun q => salt (q ▸ (mem_inter.1 hu).2)
    obtain rfl : j = r := ((low (mem_inter.1 hu).2).2 rfl).trans (top a)
    refine ⟨p, _, mem_inter.2 ⟨by simp [branch], (mem_inter.1 hu).2⟩, w,
      Relation.ReflTransGen.mono (fun x y c => ?_) _ _ l, i⟩
    refine ⟨c.1, c.2.1, fun q => ?_, c.2.2.2⟩
    simp only [branch, mem_insert, mem_singleton] at q
    rcases q with rfl | rfl | rfl
    exacts [c.2.2.1 (mem_inter.1 hu).1, absurd (low c.2.1).1 (by omega), salt c.2.1]
  · simp only [roots, mem_filter] at h
    obtain ⟨q, a, h⟩ := h
    simp only [branch, mem_insert, mem_singleton] at q ⊢
    rcases q with rfl | rfl | rfl
    exacts [rfl, absurd (low h).1 (by omega), (salt h).elim]

set_option exponentiation.threshold 300 in
theorem followers (hs : Serves) : Followers := by
  refine ⟨fun t n hL => ?_, fun m d c f hd hm hf => ?_⟩
  · intro s
    have u := (hs _ _ 1).1 _ e s chained id ⟨Function.injective_id, fun _ _ => id⟩
    rw [show laid e s 1 chained id = ChainTree.users e s 1 from by simp [laid, ChainTree.users, chained]] at u
    let φ (a : Fin t ⊕ Fin n) : Fin (1 * 2 ^ s.h) × Fin s.L := (⟨0, one_pos⟩, a.elim (Fin.castAdd n) (Fin.natAdd t))
    refine followed (follows_valid t n).1 (follows_valid t n).2 (by simp [follows]) nofun (fun v m => ?_)
      (transfer (chainPlays e s []) _ _ _ _ φ (fun j => φ (.inr j)) _ ?_ (fun j => ?_) ?_) rfl rfl rfl u ?_
    · simp only [follows, mem_insert, mem_singleton] at m
      rcases m with rfl | rfl; · simp
      cases t; · simp
      exact mem_union_left _ (mem_union_right _ (mem_unionL.2 ⟨Fin.last _, by simp, by simp⟩))
    · rintro (a | j) <;> simp [φ, chains, forest, follows]
    · simp [φ, s, chains, forest, level, insert_subset_iff]
    · rintro (a | j) i c
      · exact absurd (show t + i.1 ≤ a.1 from c.2) (by omega)
      · exact Nat.le_of_add_le_add_left (show t + i.1 ≤ t + j.1 from c.2)
    · have : (n : ℝ) ≤ 2 ^ 32 ∧ (s.L : ℝ) ≤ 2 ^ 32 := ⟨by norm_cast; omega, by exact_mod_cast hL.2.le⟩
      have : 2 * ((((2 ^ 32 + 1 : ℝ)) + 1) * (2 ^ 32 / 2 ^ 256) + (2 ^ 32 + 2 + 1) ^ 2 / 2 ^ 257) + 1 / 2 ^ 256 < 1 := by norm_num
      refine lt_of_le_of_lt ?_ this
      simp only [show s.h = 0 from rfl, Nat.cast_one, pow_zero, one_mul, mul_one, Nat.cast_add, card_empty, zero_add]
      gcongr <;> tauto
  · intro G
    let φ (a : Unit ⊕ Fin (2 ^ m)) : Fin (1 * 2 ^ (m + d)) × Fin 1 :=
      (a.elim (fun _ => c) fun a => (f a).cast (one_mul _).symm, 0)
    have top (a : Fin (2 ^ m)) : (f a).1 / 2 ^ m = (c / 2 ^ m) ^^^ 1 := by
      rw [hf, add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt a.2, zero_add]
    refine followed (branch_valid hd).1 (branch_valid hd).2 (by simp [branch, comap, tables, forest]) nofun ?_
      (transfer (tablePlays _ (m + d) []) _ _ _ _ φ (fun j => φ (.inr j)) _ ?_ (fun j => ?_) ?_)
      (funext fun | .inl _ | .inr _ => rfl) rfl rfl ((hs _ _ 1).2 _ _ hm (by norm_num)) ?_
    · have : level m ((c / 2 ^ m) ^^^ 1) ∈ G.proof (c, 0) := mem_proof.2 (.inr ⟨m, by omega, rfl⟩)
      simp [branch, insert_subset_iff, union, this, (table_pub _ (m + d)).1, (table_pub _ (m + d)).2, G]
    · rintro (a | j) v h; · exact h
      simp only [Sum.elim_inr, branch, comap, tables, Function.comp, mem_proof, φ, Fin.val_cast, hf] at h ⊢
      exact h.imp_right fun ⟨l, a, q⟩ => ⟨l, by omega, q⟩
    · simp [φ, comap, tables, forest, hf]
    · rintro (a | j) i q <;> have := congrArg Fin.val q.1
      · exact xor_ne _ ((top i).symm.trans (congrArg (· / 2 ^ m) (show (f i).1 = c.1 from this)))
      · simp only [φ, Sum.elim_inr, Fin.val_cast, hf] at this
        exact Fin.le_def.2 (by omega)
    · have : (m : ℝ) ≤ 32 := by norm_cast; omega
      have : 2 * (((1 + 32 + 1 : ℝ) + 1) * (1 / 2 ^ 128) + ((3 * 2 ^ 32 + 2) ^ 2 / 2 ^ 257 + 1 / 2 ^ 129)) + 1 / 2 ^ 256 < 1 := by
        norm_num
      refine lt_of_le_of_lt ?_ this
      simp only [Nat.cast_one, one_mul, one_pow, Nat.cast_add, card_empty, zero_add]
      gcongr; exact one_le_two
set_option exponentiation.threshold 300 in
theorem keeper (hs : Serves) : Keeper := fun m d ρ c f hd hm h0 hρ hf => by
  intro G
  have t := (forests _ _ 1 (m + d) 1).2 (asBytes 48 16)
  obtain ⟨v, z⟩ := laidOut.1 _ _ _ _ _ _ _ (Subtype.val : {a : Fin (2 ^ m) // a.1 ≠ c % 2 ^ m} → _) _ _ _
    (branch_valid (r := c / 2 ^ m) hd).1 (branch_valid hd).2
  let φ (a : Unit ⊕ {a : Fin (2 ^ m) // a.1 ≠ c % 2 ^ m}) : Fin (1 * 2 ^ (m + d)) × Fin 1 :=
    (a.elim (fun _ => c) fun a => (f a).cast (one_mul _).symm, 0)
  refine ⟨fun q => ?_, followed v z (fun _ => (card_singleton _).trans_le h0)
    (by simp only [union, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, singleton_biUnion]; exact (t.1 (c, 0)).1) ?_
    (transfer (tablePlays _ (m + d) []) _ _ _ _ φ (fun j => φ (.inr j)) _ ?_ (fun j => ?_) ?_)
    (funext fun | .inl _ | .inr _ => rfl) rfl rfl ((hs _ _ 1).2 _ _ hm (by norm_num)) ?_⟩
  · rcases mem_union.1 q with q | q
    · rcases mem_pub.1 q with ⟨i, -, q⟩ | q
      exacts [absurd (level_inj.1 q).1 (by omega), salt_level (mem_singleton.1 q).symm]
    · rcases mem_proof.1 q with q | ⟨l, -, q⟩
      · exact absurd (link_level.1 q.symm).2.1 (by simp)
      · obtain ⟨rfl, q⟩ := level_inj.1 q; exact xor_ne _ q
  · have : level m (c / 2 ^ m) ∈ G.redo (c, 0) := path_redo (c, 0) (by omega)
    simp [branch, comap, insert_subset_iff, union, this, (table_pub _ (m + d)).1, (table_pub _ (m + d)).2, G]
  · rintro (a | j) v h; · exact h
    simp only [Sum.elim_inr, branch, comap, tables, Function.comp, mem_proof, φ, Fin.val_cast, hf] at h ⊢
    exact h.imp_right fun ⟨l, a, q⟩ => ⟨l, by omega, q⟩
  · simp [φ, branch, comap, tables, forest, hf]
  · rintro (a | j) i q <;> have := congrArg Fin.val q.1 <;> simp only [φ, Sum.elim_inr, Sum.elim_inl, Fin.val_cast, hf] at this
    · exact i.2 (by have := Nat.div_add_mod' c (2 ^ m); omega)
    · exact Subtype.coe_le_coe.1 (Fin.le_def.2 (by omega))
  · have : (m : ℝ) ≤ 32 ∧ (ρ : ℝ) ≤ 2 ^ 32 ∧ ((G.redo (c, 0)).card : ℝ) ≤ 33 :=
      ⟨by norm_cast; omega, by exact_mod_cast hρ, by have := (t.2.1.2 (c, 0)).2; norm_cast; exact this.trans (by omega)⟩
    have : 2 * (((33 + 2 ^ 32 * (1 + 32) + 1 : ℝ) + 1) * (1 / 2 ^ 128) + ((3 * 2 ^ 32 + 2) ^ 2 / 2 ^ 257 + 1 / 2 ^ 129)) +
        1 / 2 ^ 256 < 1 := by
      norm_num
    refine lt_of_le_of_lt ?_ this
    simp only [Nat.cast_one, one_mul, one_pow, Nat.cast_add, Nat.cast_mul]
    gcongr <;> first | tauto | exact one_le_two
theorem orders : Orders := fun _ _ _ _ _ _ _ l _ => ⟨fun _ => (Secrecy.Witness.opened_users _ _ (fun _ => rfl) ..).trans
    (or_congr_right ⟨fun ⟨x, _, a⟩ => ⟨x.1, x.2, a⟩, fun ⟨_, _, a⟩ => ⟨_, _, a⟩⟩),
  fun _ => ⟨fun ⟨_, s, o⟩ => o.imp (fun ⟨u, a⟩ => ⟨u, s.subset a⟩) fun ⟨u, x, a, b⟩ => ⟨u, x.1, x.2, s.subset a, b⟩,
    fun o => ⟨l, List.suffix_refl l, o.imp_right fun ⟨u, _, _, a⟩ => ⟨u, _, a⟩⟩⟩⟩
end Vrf.Hash.Graph.Witness
