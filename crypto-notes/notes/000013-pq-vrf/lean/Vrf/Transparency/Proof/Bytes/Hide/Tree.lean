import Vrf.Transparency.Proof.Bytes.Hide.Tools
import Vrf.Vole.Proof.Hide.SpreadWhole
/-! # The tree, with the hidden nodes drawn ahead -/
noncomputable section
namespace Vrf.Transparency.Bytes
open Classical Common Vrf.Vole Vrf.Vole.Gadget Function
open Vrf.Math hiding val
open scoped ENNReal
variable {cap : ℕ}

abbrev Seeds := Fin 45056 → Word 128
abbrev Rests (cap : ℕ) := Fin 45056 → Fin (2 ^ cap)
/-- The entries of the nodes p < m in W, for a seed v at each node. -/
def nodesTo (m σ : ℕ) (W : ℕ → Prop) (v : Seeds) (fl : Rests cap) : Tb cap
  | .tree σ' p s => if σ' = σ ∧ p < m ∧ W p ∧ s = (read v p).val then some (lift kidsOf (read v (2 * p), read v (2 * p + 1)) (read fl p)) else none
  | _ => none
theorem nodesTo_ne {m σ W v} {fl : Rests cap} {z} (h : nodesTo m σ W v fl z ≠ none) : ∃ p < m, W p ∧ z = .tree σ p (read v p).val := by
  cases z <;> try exact (h rfl).elim
  obtain ⟨rfl, a, b, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by_contra fun n => h (if_neg n)
  exact ⟨_, a, b, rfl⟩
theorem read_update {β : Type} [Zero β] {n : ℕ} (x : Fin n → β) (i : Fin n) (y : β) (p : ℕ) :
    read (update x i y) p = if p = i then y else read x p := by
  unfold read
  by_cases e : p = i
  · subst e; simp
  · rw [if_neg e]; split
    · exact update_of_ne (fun c => e (congrArg Fin.val c)) ..
    · rfl
theorem tree_ahead (hc : 256 ≤ cap) (σ : ℕ) {W : ℕ → Prop} (hW : ∀ p, W p → 0 < p) (P : Word 128 → Run cap Prop) {T : Tb cap} {D : Pt → Prop}
    (hD : ∀ z, T z ≠ none → D z) (m : ℕ) (hm : m ≤ 22528) : mean (unif (Word 128)) (fun s => sc (law cap) (P s) T) ≤
      mean (unif Seeds) fun v => mean (unif (Rests cap)) fun fl => if ∃ p < m, W p ∧ D (.tree σ p (read v p).val) then 1 else
        sc (law cap) (P (read v 1)) (atop T (nodesTo m σ W v fl)) := by
  induction m with
  | zero =>
    have (v : Seeds) (fl : Rests cap) : nodesTo 0 σ W v fl = fun _ => none := funext fun z => by_contra fun n => by
      obtain ⟨_, a, -⟩ := nodesTo_ne n; omega
    simp only [this, atop_empty, Nat.not_lt_zero, false_and, exists_false, if_false, mean_const]
    rw [mean_unif_update (1 : Fin 45056) fun v : Seeds => sc (law cap) (P (read v 1)) T]
    exact le_mean _ fun v _ => mean_mono _ fun s _ => by rw [read_update, if_pos (by rfl)]
  | succ m ih =>
    refine (ih (by omega)).trans ?_
    by_cases w : W m
    swap
    · have e (p) : (p < m + 1 ∧ W p) ↔ (p < m ∧ W p) := ⟨fun h => ⟨(Nat.le_of_lt_succ h.1).lt_of_ne fun c => w (c ▸ h.2), h.2⟩, fun h => ⟨by omega, h.2⟩⟩
      refine mean_mono _ fun v _ => mean_mono _ fun fl _ => le_of_eq ?_
      simp only [← and_assoc, e]
      congr 3; funext z
      cases z <;> simp only [nodesTo, ← and_assoc (a := _ < _), e]
    have m0 := hW m w
    let a : Fin 45056 := ⟨2 * m, by omega⟩
    let b : Fin 45056 := ⟨2 * m + 1, by omega⟩
    let f : Fin 45056 := ⟨m, by omega⟩
    generalize hF : (fun (v : Seeds) (fl : Rests cap) => if ∃ p < m + 1, W p ∧ D (.tree σ p (read v p).val) then (1 : ℝ≥0∞) else
      sc (law cap) (P (read v 1)) (atop T (nodesTo (m + 1) σ W v fl))) = F
    have re : mean (unif Seeds) (fun v => mean (unif (Rests cap)) (F v)) = mean (unif Seeds) fun v => mean (unif (Rests cap)) fun fl =>
        mean (unif (Word 128 × Word 128)) fun y => mean (unif (Fin (2 ^ cap))) fun r => F (update (update v a y.1) b y.2) (update fl f r) := by
      rw [mean_unif_update b, mean_unif_update a]
      refine congrArg _ (funext fun v => ?_)
      rw [mean_comm (unif (Rests cap)), mean_unif_prod]
      exact congrArg _ (funext fun y => congrArg _ (funext fun y' => mean_unif_update f _))
    refine le_of_le_of_eq (mean_mono _ fun v _ => mean_mono _ fun fl _ => ?_) (re.symm.trans (by rw [← hF]))
    have old (y : Word 128 × Word 128) (p) (h : p < 2 * m) : read (update (update v a y.1) b y.2) p = read v p := by
      rw [read_update, if_neg (by simp only [b]; omega), read_update, if_neg (by simp only [a]; omega)]
    by_cases bad : ∃ p < m + 1, W p ∧ D (.tree σ p (read v p).val)
    · refine le_trans (b := 1) (by split; exacts [le_rfl, sc_le_one ..]) (le_mean _ fun y _ => le_mean _ fun r _ => ?_)
      obtain ⟨p, h, h'⟩ := bad
      rw [← hF]; exact (if_pos ⟨p, h, by rwa [old y p (by omega)]⟩).ge
    rw [if_neg fun ⟨p, h, h'⟩ => bad ⟨p, by omega, h'⟩, sc_early _ _ (z := .tree σ m (read v m).val) (atop_eq_none.2
      ⟨by_contra fun n => bad ⟨m, by omega, w, hD _ n⟩, if_neg (by omega)⟩), law, mean_lift_one (even_kids hc)]
    refine mean_mono _ fun y _ => mean_mono _ fun r _ => le_of_eq ?_
    rw [← hF]
    dsimp only
    rw [if_neg fun ⟨p, h, h'⟩ => bad ⟨p, h, by rwa [old y p (by omega)] at h'⟩, old y 1 (by omega), ← atop_update]
    congr 2; funext z
    by_cases e : z = .tree σ m (read v m).val
    · subst e
      rw [update_self, nodesTo, if_pos ⟨rfl, by omega, w, by rw [old y m (by omega)]⟩, read_update, if_neg (by simp only [b]; omega),
        read_update, if_pos rfl, read_update, if_pos rfl, read_update, if_pos rfl]
    rw [update_of_ne e]
    cases z <;> try rfl
    rename_i σ' p s
    simp only [nodesTo]
    by_cases h : p < m
    · rw [old y p (by omega), old y _ (by omega), old y _ (by omega), read_update fl, if_neg (show ¬ p = m by omega)]
      simp only [h, h.trans m.lt_succ_self]
    · rw [if_neg (by omega), if_neg]
      rintro ⟨rfl, h', -, rfl⟩
      obtain rfl : p = m := by omega
      exact e (by rw [old y p (by omega)])

/-! ## Addresses as numbers -/
abbrev Leaf := Σ i, Idx (G.n i)
def num : ℕ ⊕ Leaf → ℕ := Sum.elim id fun y => leafNode y.1 (index y.2)
theorem num_inl (p) : num (.inl p) = p := rfl
theorem num_inr (y) : num (.inr y) = leafNode y.1 (index y.2) := rfl
theorem num_addr {q} (h0 : 0 < q) (h : q < 45056) : num (heap q).addr = q := by
  rw [heap_eq, Vrf.Batch.AsconBatch.heap]; split
  · exact num_inl q
  · rw [Tr.addr, num_inr, node_name (by omega)]; omega
theorem kids_num (q) (h0 : 0 < q) (h : q < 45056) : ∀ k ∈ (heap q).kids, num k.2.1 = 2 * k.1 ∧ num k.2.2 = 2 * k.1 + 1 ∧ q ≤ k.1 ∧ k.1 < 22528 := by
  fun_induction heap q with
  | case1 p c a b =>
    intro k m
    rcases List.mem_append.1 m with m | m
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨num_addr (by omega) (by omega), num_addr (by omega) (by omega), le_rfl, c.2⟩
      · have := a (by omega) (by omega) k m; omega
    · have := b (by omega) (by omega) k m; omega
  | case2 => nofun
/-- The tree with its root. -/
def tree : Tr ℕ Leaf := .node 1 (heap 2) (heap 3)
theorem kid_num {k} (m : k ∈ tree.kids) : num k.2.1 = 2 * k.1 ∧ num k.2.2 = 2 * k.1 + 1 ∧ 0 < k.1 ∧ k.1 < 22528 := by
  rcases List.mem_append.1 m with m | m
  · rcases List.mem_cons.1 m with rfl | m
    · exact ⟨num_addr (by omega) (by omega), num_addr (by omega) (by omega), by omega, by omega⟩
    · have := kids_num 2 (by omega) (by omega) k m; omega
  · have := kids_num 3 (by omega) (by omega) k m; omega
theorem node_range {p} (m : p ∈ tree.nodes) : 0 < p ∧ p < 22528 := by
  rw [← Tr.kids_keys] at m
  obtain ⟨k, h, rfl⟩ := List.mem_map.1 m
  exact (kid_num h).2.2
theorem nodes_nodup : tree.nodes.Nodup := by
  have k (q) (a : 1 < q) (b : q < 45056) : 1 ∉ (heap q).nodes := fun m => by
    rw [← Tr.kids_keys] at m
    obtain ⟨k, h, e⟩ := List.mem_map.1 m
    have := kids_num q (by omega) b k h; omega
  rw [tree, Tr.nodes, List.cons_append]
  exact List.nodup_cons.2 ⟨fun m => (List.mem_append.1 m).elim (k 2 (by omega) (by omega)) (k 3 (by omega) (by omega)), formed.2.2⟩
theorem leaf_num (y : Leaf) : 22528 ≤ num (.inr y) ∧ num (.inr y) < 45056 := by
  have := index_lt y.2; have : y.1.val < 11 := y.1.2; rw [num_inr, leafNode]; omega
theorem leaf_inj {y y' : Leaf} (e : num (.inr y) = num (.inr y')) : y = y' := by
  obtain ⟨i, j⟩ := y; obtain ⟨i', j'⟩ := y'
  have : i.val < 11 := i.2; have : i'.val < 11 := i'.2
  simp only [num_inr, leafNode] at e
  obtain rfl : i = i' := Fin.ext (by omega)
  rw [numb_injective Fin.val_injective (show index j = index j' by omega)]
def places : List (ℕ ⊕ Leaf) := tree.addr :: tree.under
theorem places_nodup : places.Nodup := (Tr.all_perm tree).nodup_iff.2 <| List.nodup_append.2
  ⟨nodes_nodup.map Sum.inl_injective, formed.1.map Sum.inr_injective, by simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; simp⟩
theorem place_kind {a} (m : a ∈ places) : (∃ p, a = .inl p ∧ 0 < p ∧ p < 22528) ∨ ∃ y, a = .inr y := by
  rcases List.mem_append.1 ((Tr.all_perm tree).subset m) with m | m <;> obtain ⟨p, h, rfl⟩ := List.mem_map.1 m
  exacts [.inl ⟨_, rfl, node_range h⟩, .inr ⟨_, rfl⟩]
theorem num_inj {a b} (ha : a ∈ places) (hb : b ∈ places) (e : num a = num b) : a = b := by
  rcases place_kind ha with ⟨p, rfl, h⟩ | ⟨y, rfl⟩ <;> rcases place_kind hb with ⟨p', rfl, h'⟩ | ⟨y', rfl⟩
  · exact congrArg _ e
  · have := leaf_num y'; rw [num_inl] at e; omega
  · have := leaf_num y; rw [num_inl] at e; omega
  · rw [leaf_inj e]
theorem num_lt {a} (ha : a ∈ places) : num a < 45056 := by
  rcases place_kind ha with ⟨p, rfl, h⟩ | ⟨y, rfl⟩
  · rw [num_inl]; omega
  · exact (leaf_num y).2
variable (c : G.Chal)
abbrev hid (x : Leaf) : Prop := x.2 = part c x.1
theorem not_shut : ¬ ∀ x ∈ (Tr.node 1 (heap 2) (heap 3)).leaves, ¬ hid c x := fun h => h ⟨(0 : Fin 11), part c (0 : Fin 11)⟩ (formed.2.1 _) rfl
theorem cover_eq : tree.cover (hid c) = (heap 2).cover (hid c) ++ (heap 3).cover (hid c) := by rw [tree, Tr.cover, if_neg (not_shut c)]
theorem way_eq : tree.way (hid c) = (1, (heap 2).addr, (heap 3).addr) :: (heap 2).way (hid c) ++ (heap 3).way (hid c) := by
  rw [tree, Tr.way, if_neg (not_shut c)]
/-- The root and the hidden inner nodes. -/
def Way (p : ℕ) : Prop := p ∈ (tree.way (hid c)).map Prod.fst
def coverNo : List ℕ := (tree.cover (hid c)).map num
theorem dark_nodup : (tree.dark (hid c) ++ tree.cover (hid c)).Nodup := by
  obtain ⟨l, p, s⟩ := Tr.dark_cover (hid c) tree
  exact p.nodup_iff.1 (s.nodup places_nodup)
theorem cover_all {a} (m : a ∈ tree.cover (hid c)) : a ∈ places := (Tr.dark_cover (hid c) tree).subset (List.mem_append_right _ m)
theorem dark_all {a} (m : a ∈ tree.dark (hid c)) : a ∈ places := (Tr.dark_cover (hid c) tree).subset (List.mem_append_left _ m)
theorem cover_nodup : (coverNo c).Nodup :=
  (List.nodup_append.1 (dark_nodup c)).2.1.map_on fun _ a _ b => num_inj (cover_all c a) (cover_all c b)
theorem cover_length : (coverNo c).length = Form.seeds c := by
  rw [coverNo, List.length_map, cover_eq, List.length_append, Tr.length_cover, Tr.length_cover]; rfl
theorem cover_range {p} (m : p ∈ coverNo c) : p < 45056 := by
  obtain ⟨a, h, rfl⟩ := List.mem_map.1 m; exact num_lt (cover_all c h)
theorem dark_off {a} (m : a ∈ tree.dark (hid c)) : num a ∉ coverNo c := fun n => by
  obtain ⟨b, n, e⟩ := List.mem_map.1 n
  exact (List.nodup_append.1 (dark_nodup c)).2.2 a m b n (num_inj (dark_all c m) (cover_all c n) e.symm)
theorem Way.range {p} (h : Way c p) : 0 < p ∧ p < 22528 ∧ p ∉ coverNo c := by
  obtain ⟨k, m, rfl⟩ := List.mem_map.1 h
  have := kid_num ((Tr.way_sub (hid c) tree).subset m)
  exact ⟨by omega, by omega, dark_off c (Tr.way_dark _ _ k m)⟩
theorem way_one : Way c 1 := by rw [Way, way_eq]; exact .head _
theorem leaf_off (i) : num (.inr ⟨i, part c i⟩) ∉ coverNo c := dark_off c (Tr.leaf_dark _ tree (formed.2.1 _) rfl)
/-- The opening at the cover, and u elsewhere. -/
def blend (o : List (Word 128)) (u : Seeds) : Seeds := fun p => if p.val ∈ coverNo c then o.getD ((coverNo c).idxOf p.val) 0 else u p
theorem blend_off {o u p} (h : p ∉ coverNo c) : read (blend c o u) p = read u p := by
  unfold read; split
  exacts [if_neg h, rfl]
theorem blend_cover {o : List (Word 128)} (e : o.length = Form.seeds c) (u) : (coverNo c).map (read (blend c o u)) = o := by
  refine List.ext_getElem (by rw [List.length_map, cover_length, e]) fun n a b => ?_
  have m := List.getElem_mem (l := coverNo c) (n := n) (by simpa using a)
  rw [List.getElem_map, read, dif_pos (cover_range c m), blend, if_pos m, (cover_nodup c).idxOf_getElem, List.getD_eq_getElem _ _ b]
theorem mean_blend (φ : Seeds → ℝ≥0∞) : mean (unif Seeds) φ =
    mean (unif (Fin (Form.seeds c) → Word 128)) fun o => mean (unif Seeds) fun u => φ (blend c (List.ofFn o) u) := by
  let e : (Fin (Form.seeds c) → Word 128) × Seeds → (Fin (Form.seeds c) → Word 128) × Seeds := fun y =>
    (fun j => read y.2 ((coverNo c)[j.val]'(j.2.trans_eq (cover_length c).symm)), blend c (List.ofFn y.1) y.2)
  have inv : Involutive e := fun y => by
    refine Prod.ext (funext fun j => ?_) (funext fun p => ?_)
    · have := congrArg (·[j.val]?) (blend_cover c (o := List.ofFn y.1) (by simp) y.2)
      simpa [j.2, cover_length] using this
    · simp only [e, blend]
      split
      · next m =>
        have l := List.idxOf_lt_length_of_mem m
        rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn, ← cover_length]; exact l), List.getElem_ofFn]
        simp only [List.getElem_idxOf, read_at]
      · rfl
  rw [← mean_unif_prod fun y => φ (e y).2]
  refine .trans ?_ (mean_unif_equiv inv.toPerm fun y => φ y.2).symm
  rw [mean_unif_prod]; simp only [mean_const]

variable {c} {σ : Word 128} {g : Full cap} {v : Seeds} {fl : Rests cap}
theorem val_children (hc : 256 ≤ cap) (x : Extends g (nodesTo 22528 σ (Way c) v fl)) {p} (h : Way c p) :
    val g (Form.children σ p (read v p)) = (read v (2 * p), read v (2 * p + 1)) := by
  have := x (.tree σ p (read v p).val) _ (if_pos ⟨rfl, (h.range c).2.1, h, rfl⟩)
  exact (congrArg kidsOf this).trans ((even_kids hc).lift_part ..)
theorem correct (x : Item cap) : x.O.T.Correct (Fits G (heap 2, heap 3) 106) :=
  wholeCorrect G x.T x.z.Pad (Word 128) (Word 256) 8 4 _ _ _ _ _ _ Form.children fun _ _ _ => (Item.brief_children ..).1
section Any
variable {G : Gadget} {Tail Pad Seed Com Salt Z P : Type} {V : Z → Type} [Fintype Tail] [Fintype Pad] [Fintype Seed] [Inhabited Seed] [Fintype Com] [Inhabited Com]
  {dm ln n : ℕ} {t : Tr P (Σ i, Idx (G.n i)) × Tr P (Σ i, Idx (G.n i))} {X : Salt → P → Seed → Prog Z V (Seed × Seed)} {g : (z : Z) → V z}
theorem val_grow (h : Tr.Formed t) {σ} {a : Seed × Seed} {δ i j s} (m : (⟨i, j⟩, s) ∈ val g (t.1.grow (X σ) a.1) ++ val g (t.2.grow (X σ) a.2)) :
    val g ((wholeTree (Tail := Tail) (Pad := Pad) (Com := Com) (dm := dm) (ln := ln) G t n X).grow σ a δ) i j = s := by
  simp only [wholeTree, val_bind, val_pure]
  rw [(Whole.lookup_mem (by simpa [Tr.keys_grow] using h.1)).2 m]; rfl
theorem val_reveal {σ} {a : Seed × Seed} {δ c} (h : t.1.count (fun x => x.2 = part c x.1) + t.2.count (fun x => x.2 = part c x.1) ≤ n) :
    val g ((wholeTree (Tail := Tail) (Pad := Pad) (Com := Com) (dm := dm) (ln := ln) G t n X).reveal σ a δ c) =
      some (val g (t.1.reveal (X σ) (fun x => x.2 = part c x.1) a.1) ++ val g (t.2.reveal (X σ) (fun x => x.2 = part c x.1) a.2)) := by
  simp only [wholeTree, if_neg (not_lt.2 h), val_bind, val_pure]
end Any
theorem opens (hc : 256 ≤ cap) (x : Item cap) (h : Form.seeds c ≤ 106) (e : Extends g (nodesTo 22528 σ (Way c) v fl)) (δ) :
    let s' := val g (x.O.T.grow σ (read v 2, read v 3) δ)
    val g (x.O.T.reveal σ (read v 2, read v 3) δ c) = some ((coverNo c).map (read v)) ∧
    (∃ s ∈ val g (x.O.T.regrow σ c ((coverNo c).map (read v))), ∀ i j, j ≠ part c i → s' i j = s i j) ∧
      ∀ i, s' i (part c i) = read v (num (.inr ⟨i, part c i⟩)) := by
  have k : Tr.Keeps (Form.children σ) g (read v ∘ num) (tree.way (hid c)) := fun k m => by
    have := kid_num ((Tr.way_sub (hid c) tree).subset m)
    simp only [comp, this.1, this.2.1]; exact val_children hc e (List.mem_map_of_mem m)
  obtain ⟨a, -, a''⟩ := Tr.reveal_eq (hid c) (heap 2) fun y m => k y (by rw [way_eq]; exact List.mem_append_left _ (.tail _ m))
  obtain ⟨b, -, b''⟩ := Tr.reveal_eq (hid c) (heap 3) fun y m => k y (by rw [way_eq]; exact List.mem_append_right _ m)
  rw [comp, num_addr (by omega) (by omega)] at a b a'' b''
  have r : val g (x.O.T.reveal σ (read v 2, read v 3) δ c) = some ((coverNo c).map (read v)) := by
    refine (val_reveal h).trans ?_
    exact congrArg some ((congrArg₂ _ a b).trans (by rw [coverNo, List.map_map, cover_eq, List.map_append]))
  obtain ⟨s, hs, hs'⟩ := (correct x).opens g σ _ δ c _ r
  refine ⟨r, ⟨s, hs, fun i j n => (hs' i j n).symm⟩, fun i => ?_⟩
  exact val_grow formed (List.mem_append.2
    ((List.mem_append.1 (formed.2.1 ⟨i, part c i⟩)).imp (a'' ⟨i, part c i⟩ · rfl) (b'' ⟨i, part c i⟩ · rfl)))
theorem regrows (x : Item cap) (σ) (h : Form.seeds c ≤ 106) {o : List (Word 128)} (e : o.length = Form.seeds c) :
    Leaves (·.isSome) (x.O.T.regrow σ c o) := by
  dsimp only [wholeTree]
  rw [if_neg (not_lt.2 (e.trans_le h))]
  refine leaves_bind' (Tr.regrows (hid c) (heap 2) o (e ▸ Nat.le_add_right ..)) ?_
  rintro _ ⟨a, rfl⟩
  refine leaves_bind' (Tr.regrows (hid c) (heap 3) _ (by rw [List.length_drop, e]; exact Nat.le_sub_of_add_le' le_rfl)) ?_
  rintro _ ⟨b, rfl⟩
  exact congrArg Option.isSome (if_pos (by rw [List.drop_drop, List.drop_eq_nil_iff, e]; rfl))
end Vrf.Transparency.Bytes
