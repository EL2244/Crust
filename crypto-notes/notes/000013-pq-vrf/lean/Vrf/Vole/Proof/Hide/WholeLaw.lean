import Vrf.Vole.Proof.Hide.TreeWhole
import Vrf.Vole.Proof.Hide.VeilLean
/-! # The single tree: openings and hidden nodes from one draw -/
noncomputable section
namespace Vrf.Vole.Whole
open Classical Common Function Gadget Vrf.Ahead Tr
open scoped ENNReal
variable (F : Whole)
abbrev Z := Pt (S := F.S) F.R F.X
abbrev V : F.Z → Type := Pt.Ans
abbrev Addr := F.P ⊕ F.Leaf
abbrev I := {p // p ∈ F.tree.1.nodes ++ F.tree.2.nodes} ⊕ F.Leaf
def node (σ : F.z.Salt) (p : F.P) (s : F.Seed) : Prog F.Z F.V (F.Seed × F.Seed) := call (R := F.V) (.node σ p s)
abbrev T : Trees F.S F.V F.z.Salt := wholeTree F.G F.tree F.cap F.node
def emb : F.I → F.Addr := Sum.map Subtype.val id
def all : List F.Addr := (F.tree.1.addr :: F.tree.1.under) ++ (F.tree.2.addr :: F.tree.2.under)
def kids := F.tree.1.kids ++ F.tree.2.kids
variable {F} (c : F.G.Chal)
def cover := F.tree.1.cover (hid c) ++ F.tree.2.cover (hid c)
def dark := F.tree.1.dark (hid c) ++ F.tree.2.dark (hid c)
def way := F.tree.1.way (hid c) ++ F.tree.2.way (hid c)
theorem at_emb (x : F.Rest) (i : F.I) : x.at (F.emb i) = x i := by
  rcases i with ⟨p, h⟩ | i
  · exact dif_pos h
  · rfl
theorem emb_inj : Injective F.emb := Subtype.val_injective.sumMap injective_id
theorem all_perm : F.all.Perm ((F.tree.1.nodes ++ F.tree.2.nodes).map .inl ++ (F.tree.1.leaves ++ F.tree.2.leaves).map .inr) :=
  ((Tr.all_perm _).append (Tr.all_perm _)).trans (Multiset.coe_eq_coe.1 (by simp only [List.map_append, ← Multiset.coe_add]; ac_rfl))
theorem all_nodup : F.all.Nodup := all_perm.nodup_iff.2 <| List.nodup_append.2
  ⟨F.formed.2.2.map Sum.inl_injective, F.formed.1.map Sum.inr_injective, by simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; simp⟩
theorem exists_emb {a} (h : a ∈ F.all) : ∃ i, F.emb i = a := by
  rcases List.mem_append.1 (all_perm.subset h) with h | h <;> obtain ⟨p, m, rfl⟩ := List.mem_map.1 h
  exacts [⟨.inl ⟨p, m⟩, rfl⟩, ⟨.inr p, rfl⟩]
theorem dark_cover : (dark c ++ cover c).Subperm F.all :=
  (List.Perm.subperm (Multiset.coe_eq_coe.1 (by simp only [dark, cover, ← Multiset.coe_add]; ac_rfl))).trans
    ((Tr.dark_cover (hid c) _).append (Tr.dark_cover (hid c) _))
theorem dark_nodup : (dark c ++ cover c).Nodup := by
  obtain ⟨l, p, s⟩ := dark_cover c
  exact p.nodup_iff.1 (s.nodup all_nodup)
theorem length_cover : (cover c).length = size c := by simp [cover, size, Tr.length_cover]
theorem kids_nodup : (F.kids.map Prod.fst).Nodup := by simpa [kids, kids_keys] using F.formed.2.2
theorem way_sub : (way c).Sublist F.kids := (Tr.way_sub ..).append (Tr.way_sub ..)
theorem way_dark {k} (h : k ∈ way c) : .inl k.1 ∈ dark c :=
  List.mem_append.2 ((List.mem_append.1 h).imp (Tr.way_dark _ _ k) (Tr.way_dark _ _ k))
theorem leaf_dark (i) : .inr ⟨i, part c i⟩ ∈ dark c :=
  List.mem_append.2 ((List.mem_append.1 (F.formed.2.1 _)).imp (Tr.leaf_dark _ _ · rfl) (Tr.leaf_dark _ _ · rfl))
theorem lookup_mem {A B : Type} [BEq A] [LawfulBEq A] {l : List (A × B)} (n : (l.map Prod.fst).Nodup) {a b} :
    l.lookup a = some b ↔ (a, b) ∈ l := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨k, v⟩ := y
    rw [List.map_cons, List.nodup_cons] at n
    by_cases e : a = k
    · subst e
      have : (a, b) ∉ l := fun m => n.1 (List.mem_map.2 ⟨_, m, rfl⟩)
      simp [this, eq_comm]
    · have e' : (a == k) = false := by simpa using e
      simp [List.lookup_cons, e', e, ih n.2]
theorem lookup_way {v : F.Addr → F.Seed} {p y} : ((way c).map (answers v)).lookup p = some y ↔ ∃ k ∈ way c, answers v k = (p, y) := by
  rw [lookup_mem (by rw [List.map_map]; exact ((way_sub c).map _).nodup kids_nodup), List.mem_map]

/-- The tops and the hidden entries that a seed at each address gives. -/
def tops (v : F.Addr → F.Seed) := (v F.tree.1.addr, v F.tree.2.addr)
def tab (σ : F.z.Salt) (v : F.Addr → F.Seed) : Tab F.V
  | .node σ' p s => if σ' = σ ∧ s = v (.inl p) then ((way c).map (answers v)).lookup p else none
  | _ => none
theorem tab_way (σ v) {k} (h : k ∈ way c) : tab c σ v (.node σ k.1 (v (.inl k.1))) = some (v k.2.1, v k.2.2) := by
  simp only [tab, and_self, if_true]; exact (lookup_way c).2 ⟨k, h, rfl⟩
theorem tab_ne {σ v z} : tab c σ v z ≠ none ↔ ∃ k ∈ way c, z = .node σ k.1 (v (.inl k.1)) := by
  refine ⟨fun h => ?_, by rintro ⟨k, m, rfl⟩; simp [tab_way c σ v m]⟩
  cases z with
  | node σ' p s =>
    simp only [tab, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    obtain ⟨y, h⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨k, m, e⟩ := (lookup_way c).1 h
    cases e; exact ⟨k, m, rfl⟩
  | _ => exact (h rfl).elim
theorem hidden_eq (σ) {u : F.Rest} {v} (h : ∀ a ∈ dark c, u.at a = v a) : hidden σ c ((cover c).map v) u = (tops v, tab c σ v) := by
  obtain ⟨a, a'⟩ := explain_eq (hid c) F.tree.1 (fun a m => h a (List.mem_append_left _ m)) ((F.tree.2.cover (hid c)).map v)
  obtain ⟨b, b'⟩ := explain_eq (hid c) F.tree.2 (fun a m => h a (List.mem_append_right _ m)) []
  rw [List.append_nil] at b b'
  simp only [hidden, cover, List.map_append, a, a', b, b']
  rw [← List.map_append]
  refine Prod.ext rfl (funext fun z => ?_)
  cases z with
  | node σ' p s =>
    change (if _ then ((way c).map (answers v)).lookup p else none) = if _ then _ else none
    rcases e : ((way c).map (answers v)).lookup p with _ | y
    · simp
    · obtain ⟨k, m, e'⟩ := (lookup_way c).1 e
      cases e'; rw [h _ (way_dark c m)]
  | _ => rfl
theorem exists_seeds {o : List F.Seed} (e : o.length = size c) (u : F.Rest) :
    ∃ v, (cover c).map v = o ∧ ∀ a ∈ dark c, u.at a = v a := by
  obtain ⟨v, h, h'⟩ := exists_fill (List.nodup_append.1 (dark_nodup c)).2.1 u.at (e.trans (length_cover c).symm)
  exact ⟨v, h, fun a m => (h' a fun m' => (List.nodup_append.1 (dark_nodup c)).2.2 a m a m' rfl).symm⟩

def reveal (σ : F.z.Salt) (a : F.Seed × F.Seed) : Prog F.Z F.V (Option (List F.Seed)) := do
  pure (some ((← F.tree.1.reveal (F.node σ) (hid c) a.1) ++ (← F.tree.2.reveal (F.node σ) (hid c) a.2)))
theorem reveal_short (h : size c ≤ F.cap) (σ a δ) : F.T.reveal σ a δ c = reveal c σ a := if_neg (not_lt.2 h)
theorem reveal_eq {σ g v} (h : Keeps (F.node σ) g v (way c)) : val g (reveal c σ (tops v)) = some ((cover c).map v) ∧
    (∀ z, called g (reveal c σ (tops v)) z ↔ ∃ k ∈ way c, z = .node σ k.1 (v (.inl k.1))) ∧
    ∀ δ i, val g (F.T.grow σ (tops v) δ) i (part c i) = v (.inr ⟨i, part c i⟩) := by
  obtain ⟨a, a', a''⟩ := Tr.reveal_eq (hid c) F.tree.1 fun k m => h k (List.mem_append_left _ m)
  obtain ⟨b, b', b''⟩ := Tr.reveal_eq (hid c) F.tree.2 fun k m => h k (List.mem_append_right _ m)
  refine ⟨by simp [reveal, tops, a, b, cover], fun z => ?_, fun δ i => ?_⟩
  · simp only [reveal, tops, called_bind, a', b', called_pure, or_false, way, List.mem_append, or_and_right, exists_or, node, called_call]
  · simp only [T, wholeTree, val_bind, val_pure, tops]
    rw [(lookup_mem (by simpa [keys_grow] using F.formed.1)).2 (List.mem_append.2
      ((List.mem_append.1 (F.formed.2.1 ⟨i, part c i⟩)).imp (a'' ⟨i, part c i⟩ · rfl) (b'' ⟨i, part c i⟩ · rfl)))]; rfl
theorem correct : F.T.Correct (Fits F.G F.tree F.cap) :=
  wholeCorrect F.G F.Tail F.Pad F.Seed F.Com F.dm F.ln _ _ _ _ _ _ F.node fun _ _ _ => noDraw_call _
theorem opens (h : size c ≤ F.cap) (σ δ) (o : List F.Seed) (u g) (e : o.length = size c) (x : Extends g (hidden σ c o u).2) :
    let s' := val g (F.T.grow σ (hidden σ c o u).1 δ)
    val g (F.T.reveal σ (hidden σ c o u).1 δ c) = some o ∧ (∃ s ∈ val g (F.T.regrow σ c o), ∀ i j, j ≠ part c i → s' i j = s i j) ∧
      ∀ i, s' i (part c i) = u (.inr ⟨i, part c i⟩) := by
  obtain ⟨v, rfl, hv⟩ := exists_seeds c e u
  rw [hidden_eq c σ hv] at x ⊢
  obtain ⟨a, -, b⟩ := reveal_eq c (g := g) fun k m => x _ _ (tab_way c σ v m)
  replace a := (congrArg (val g) (reveal_short c h σ (tops v) δ)).trans a
  obtain ⟨s, hs, hs'⟩ := correct.opens g σ _ δ c _ a
  exact ⟨a, ⟨s, hs, fun i j n => (hs' i j n).symm⟩, fun i => (b δ i).trans (hv _ (leaf_dark c i)).symm⟩

/-! ## One draw for all addresses -/
def table (x : F.Rest) : (z : F.Z) → F.V z
  | .node _ p _ => ((F.kids.lookup p).map fun k => (x.at k.1, x.at k.2)).getD default
  | _ => Classical.arbitrary _
def isKid (z : F.Z) : Prop := ∃ σ s, ∃ k ∈ F.kids, z = .node σ k.1 s
def uses : F.Z → Set F.I
  | .node _ p _ => {i | ∃ k ∈ F.kids.lookup p, F.emb i = k.1 ∨ F.emb i = k.2}
  | _ => ∅
theorem lookup_kid {k} (m : k ∈ F.kids) : F.kids.lookup k.1 = some k.2 := (lookup_mem kids_nodup).2 m
theorem table_kid (x : F.Rest) (σ s) {k} (m : k ∈ F.kids) : table x (.node σ k.1 s) = (x.at k.2.1, x.at k.2.2) := by
  simp [table, lookup_kid m]
theorem keeps (x : F.Rest) (σ) : Keeps (F.node σ) (table x) x.at F.kids := fun k m => table_kid x σ (x.at (.inl k.1)) m
theorem under_nodup : F.tree.1.under.Nodup ∧ F.tree.2.under.Nodup ∧ (∀ a ∈ F.tree.1.under, a ∉ F.tree.2.under) ∧
    F.tree.1.addr ≠ F.tree.2.addr ∧ ∀ a ∈ F.tree.1.under ++ F.tree.2.under, a ≠ F.tree.1.addr ∧ a ≠ F.tree.2.addr := by
  have := all_nodup (F := F)
  simp only [all, List.nodup_append, List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons] at this ⊢
  grind
theorem kid_emb {k} (m : k ∈ F.kids) : ∃ i j, i ≠ j ∧ F.emb i = k.2.1 ∧ F.emb j = k.2.2 := by
  have : k.2.1 ∈ F.all ∧ k.2.2 ∈ F.all ∧ k.2.1 ≠ k.2.2 := by
    rcases List.mem_append.1 m with m | m
    · have := kids_under _ k m; have := kids_ne _ under_nodup.1 k m; simp [all, *]
    · have := kids_under _ k m; have := kids_ne _ under_nodup.2.1 k m; simp [all, *]
  obtain ⟨i, hi⟩ := exists_emb this.1; obtain ⟨j, hj⟩ := exists_emb this.2.1
  exact ⟨i, j, fun e => this.2.2 (hi ▸ hj ▸ e ▸ rfl), hi, hj⟩
theorem U_pair {P Y : Type} [Finite P] [Finite Y] [Nonempty Y] {i j : P} (h : i ≠ j) (φ : Y × Y → ℝ≥0∞) :
    (mean (U (P → Y)) fun x => φ (x i, x j)) = mean (U (Y × Y)) φ := by
  rw [U_prod, ← U_update j]
  simp only [update_self, update_of_ne h]
  exact U_eval i fun a => mean (U Y) fun b => φ (a, b)
theorem reads (σ) {t : Tr F.P F.Leaf} (h : t.kids ⊆ F.kids) : Reads F.emb (F.node σ) isKid uses t := fun k m s => by
  obtain ⟨i, -, -, hi, -⟩ := kid_emb (h m)
  exact spots_call ⟨σ, s, k, h m, rfl⟩ ⟨i, by simp [uses, lookup_kid (h m), hi]⟩ (by simp [uses, lookup_kid (h m)])
theorem spots_law {α : Type} {p : Prog F.Z F.V α} {A} (h : Spots isKid uses p A) (φ) :
    mean (lawWith (ro Pt.law) p fun _ => none) φ = mean (U F.Rest) fun x => φ (val (table x) p, noted (table x) p fun _ => none) :=
  h.law Pt.law table (by
    rintro _ x y ⟨σ, s, k, m, rfl⟩ e
    obtain ⟨i, j, -, hi, hj⟩ := kid_emb m
    rw [table_kid x σ s m, table_kid y σ s m, ← hi, ← hj]; simp only [at_emb]
    rw [e i (by simp [uses, lookup_kid m, hi]), e j (by simp [uses, lookup_kid m, hj])]) (by
    rintro _ ⟨σ, s, k, m, rfl⟩
    obtain ⟨i, j, n, hi, hj⟩ := kid_emb m
    refine (ext_mean fun φ => ?_).trans (law_of_U _).symm
    rw [mean_map]; simp only [table_kid _ σ s m, ← hi, ← hj, at_emb]; exact U_pair n φ) (fun _ _ _ _ => rfl) φ
theorem at_mix (l : F.Addr → Prop) (x y : F.Rest) {a} (h : a ∈ F.all) :
    Rest.at ({i | l (F.emb i)}.piecewise y x) a = if l a then y.at a else x.at a := by
  obtain ⟨i, rfl⟩ := exists_emb h
  simp only [at_emb, Set.piecewise]; rfl
/-- A uniform opening beside a draw that is read off the cover is the cover of one draw. -/
theorem open_merge (H : List F.Seed → F.Rest → ℝ≥0∞)
    (h : ∀ (u x : F.Rest), (∀ a ∈ F.all, a ∉ cover c → u.at a = x.at a) → H ((cover c).map x.at) u = H ((cover c).map x.at) x) :
    (mean (U (Fin (size c) → F.Seed)) fun o => mean (U F.Rest) fun u => H (List.ofFn o) u) =
      mean (U F.Rest) fun x => H ((cover c).map x.at) x := by
  have m (a) (h : a ∈ cover c) : a ∈ F.all := (dark_cover c).subset (List.mem_append_right _ h)
  choose pt hpt using fun k : Fin (size c) => exists_emb (m _ (List.getElem_mem (k.2.trans_eq (length_cover c).symm)))
  have inj : Injective pt := fun k k' e => Fin.ext <|
    (List.nodup_append.1 (dark_nodup c)).2.1.getElem_inj_iff.1 ((hpt k).symm.trans (e ▸ hpt k'))
  have e (y : F.Rest) : List.ofFn (y ∘ pt) = (cover c).map y.at :=
    List.ext_getElem (by simp [length_cover]) fun k _ _ => by simp [← at_emb, hpt]
  rw [← U_comp inj, mean_comm]; simp only [e]
  refine U_merge {i | F.emb i ∈ cover c} (fun u y => H ((cover c).map (Rest.at y)) u) fun u y => ?_
  have : (cover c).map (Rest.at y) = (cover c).map (Rest.at ({i | F.emb i ∈ cover c}.piecewise y u)) :=
    List.map_congr_left fun a k => by rw [at_mix (· ∈ cover c) u y (m a k), if_pos k]
  rw [this]; exact h _ _ fun a k n => by rw [at_mix (· ∈ cover c) u y k, if_neg n]
theorem off_cover {u x : F.Rest} (h : ∀ a ∈ F.all, a ∉ cover c → u.at a = x.at a) : ∀ a ∈ dark c, u.at a = x.at a := fun a m =>
  h a ((dark_cover c).subset (List.mem_append_left _ m)) fun m' => (List.nodup_append.1 (dark_nodup c)).2.2 a m a m' rfl
theorem law (σ) : ((unif (F.Seed × F.Seed)).bind fun a => (lawWith (ro Pt.law) (reveal c σ a) fun _ => none).map (a, ·)) =
    (unif (Fin (size c) → F.Seed)).bind fun o => (unif F.Rest).map fun u =>
      ((hidden σ c (List.ofFn o) u).1, some (List.ofFn o), (hidden σ c (List.ofFn o) u).2) := by
  refine ext_mean fun φ => ?_
  have sp (a) : Spots isKid uses (reveal c σ a) _ := spots_bind (spots_reveal _ _ _ (reads σ (List.subset_append_left ..)) under_nodup.1 _)
    (fun _ => spots_map _ (spots_reveal _ _ _ (reads σ (List.subset_append_right ..)) under_nodup.2.1 _))
    (Set.disjoint_left.2 fun i a b => under_nodup.2.2.1 _ a b)
  simp only [mean_bind, mean_map, fun a => spots_law (sp a), ← U_eq]
  rw [open_merge c (fun o u => φ ((hidden σ c o u).1, some o, (hidden σ c o u).2)) fun u x h => by
    rw [hidden_eq c σ (off_cover c h), hidden_eq c σ fun _ _ => rfl]]
  obtain ⟨i, hi⟩ := exists_emb (F := F) (a := F.tree.1.addr) (by simp [all])
  obtain ⟨j, hj⟩ := exists_emb (F := F) (a := F.tree.2.addr) (by simp [all])
  rw [← U_pair (i := i) (j := j) fun e => under_nodup.2.2.2.1 (hi.symm.trans (e ▸ hj))]
  have t (x : F.Rest) : (x i, x j) = tops x.at := by simp [tops, ← hi, ← hj, at_emb]
  simp only [t]
  rw [U_merge {i | F.emb i ∈ F.tree.1.under ++ F.tree.2.under} (fun x y : F.Rest => φ (tops x.at, val (table y) (reveal c σ (tops x.at)),
    noted (table y) (reveal c σ (tops x.at)) fun _ => none)) fun x y => ?_]
  · refine congrArg _ (funext fun x => ?_)
    obtain ⟨a, b, -⟩ := reveal_eq c fun k m => keeps x σ k ((way_sub c).subset m)
    rw [hidden_eq c σ fun _ _ => rfl, a]
    congr 3; funext z
    rw [noted, b, ← tab_ne]
    split
    · next e => obtain ⟨k, m, rfl⟩ := (tab_ne c).1 e; rw [table_kid x σ _ ((way_sub c).subset m)]; exact (tab_way c σ _ m).symm
    · next e => exact (not_not.1 e).symm
  · have e : tops (Rest.at ({i | F.emb i ∈ F.tree.1.under ++ F.tree.2.under}.piecewise y x)) = tops (Rest.at x) := by
      rw [tops, at_mix (· ∈ _) x y (by simp [all]), at_mix (· ∈ _) x y (by simp [all]), if_neg fun m => (under_nodup.2.2.2.2 _ m).1 rfl,
        if_neg fun m => (under_nodup.2.2.2.2 _ m).2 rfl, tops]
    have e' : table ({i | F.emb i ∈ F.tree.1.under ++ F.tree.2.under}.piecewise y x) = table y := funext fun z => by
      cases z with
      | node σ p s =>
        rcases l : F.kids.lookup p with _ | k
        · simp [table, l]
        · have m := (lookup_mem kids_nodup).1 l
          have : k.1 ∈ F.tree.1.under ++ F.tree.2.under ∧ k.2 ∈ F.tree.1.under ++ F.tree.2.under := by
            rcases List.mem_append.1 m with m | m <;> have := kids_under _ _ m <;> simp_all
          have s : F.tree.1.under ++ F.tree.2.under ⊆ F.all := fun a => by simp [all]; tauto
          rw [table_kid _ σ _ m, table_kid _ σ _ m, at_mix (· ∈ _) x y (s this.1), at_mix (· ∈ _) x y (s this.2), if_pos this.1, if_pos this.2]
      | _ => rfl
    rw [e, e']
end Vrf.Vole.Whole
