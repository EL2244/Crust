import Batteries.Data.List.Perm
import Proofs.PressGives
import Proofs.WorldRunContext
/-! Pages and groups as lists of (word, role, note). -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace PrimeDesign.AuthorityProofs
variable {c : Cfg} {E : Env} {C : Ev → Prop} {N : Named} {r : Res} {Bk : List Blk} {P : List Page} {g : Page} {α β : Type}
theorem inj_of_nodup {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | x :: l, h, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (List.mem_map.mpr ⟨b, hb', e.symm⟩) h.1
    · exact absurd (List.mem_map.mpr ⟨a, ha', e⟩) h.1
    · exact inj_of_nodup h.2 ha' hb' e
theorem nodup_of_map (f : α → β) {l : List α} (h : (l.map f).Nodup) : l.Nodup := List.Pairwise.of_map f (fun _ _ h e => h (congrArg f e)) h
theorem perm_sum {l m : List Int} (h : l.Perm m) : l.sum = m.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2
theorem sum_le {l m : List α} (f : α → Nat) (h1 : l.Nodup) (h2 : l ⊆ m) : (l.map f).sum ≤ (m.map f).sum := by
  obtain ⟨k, h3, h4⟩ := List.subperm_of_subset h1 h2
  rw [← (h3.map f).sum_nat]
  clear h3 h2
  induction h4 with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
theorem zip_mem : ∀ {l : List α} {m : List β}, l.length ≤ m.length → ∀ {a}, a ∈ l → ∃ b, (a, b) ∈ l.zip m := fun h a ha => by
  rw [← List.map_fst_zip h] at ha
  obtain ⟨⟨_, b⟩, h1, rfl⟩ := List.mem_map.mp ha; exact ⟨b, h1⟩
theorem zip_mem' {l : List α} {m : List β} (h : m.length ≤ l.length) {b} (hb : b ∈ m) : ∃ a, (a, b) ∈ l.zip m := by
  rw [← List.map_snd_zip h] at hb
  obtain ⟨⟨a, _⟩, h1, rfl⟩ := List.mem_map.mp hb; exact ⟨a, h1⟩
abbrev Tr := Link × Role × Note
def nk (t : W) (k : Role) (o : Note) : Note := if k = .spend then o else o.at t
theorem nk_v {t k o} : (nk t k o).v = o.v := by unfold nk; split <;> rfl
def tri (t : W) (z : Link × Item) : Tr := (z.1, z.2.role, nk t z.2.role z.2.o)
def lt (y : W × Line) : Tr := ((false, y.1), if y.2.spend then .spend else .out, y.2.o)
def pt (g : Page) : List Tr := ((true, g.b.eff.fcw), .fee, g.cap) :: (g.b.eff.rks.zip g.lines).map lt
def sel (k : Role) (l : List Tr) : List Note := (l.filter (·.2.1 = k)).map (·.2.2)
theorem sel_tri {t : W} (k : Role) (Z : List (Link × Item)) : sel k (Z.map (tri t)) = ((Z.map (·.2)).filter (·.role = k)).map (nk t k ·.o) := by
  simp only [sel, List.filter_map, List.map_map]
  exact List.map_congr_left fun z hz => by have : z.2.role = k := of_decide_eq_true (List.mem_filter.mp hz).2; simp only [Function.comp, tri, this]
theorem sel_lt (Y : List (W × Line)) : sel .spend (Y.map lt) = ((Y.map (·.2)).filter (·.spend)).map (·.o) ∧
    sel .out (Y.map lt) = ((Y.map (·.2)).filter (!·.spend)).map (·.o) ∧ sel .fee (Y.map lt) = [] := by
  induction Y with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons y Y ih =>
    simp only [sel] at ih ⊢
    cases h : y.2.spend <;> simp [lt, h, List.filter_cons] <;> simpa [lt] using ih
theorem sel_pt (F : PageF c E C g) : sel .spend (pt g) = g.spent.map (·.1) ∧ sel .out (pt g) = (g.made c).tail.map (·.1) ∧ sel .fee (pt g) = [g.cap] := by
  have := sel_lt (g.b.eff.rks.zip g.lines)
  rw [List.map_snd_zip (Nat.le_of_eq F.rks.len)] at this
  refine ⟨this.1.trans ?_, this.2.1.trans ?_, congrArg (g.cap :: ·) this.2.2⟩
  · simp [Page.spent, Function.comp_def]
  · simp [Page.made, Function.comp_def]
theorem pt_fst (X : Ctx c E C N r Bk P) (hg : g ∈ P) : (pt g).map (·.1) = g.b.eff.links ∧ g.b.eff.links.Nodup := by
  obtain ⟨t, id, ht, ho⟩ := X.txok _ (X.all hg).1
  have h1 := (tx_facts ho).2.2.2.1
  rw [ht] at h1
  simp only [Eff.links, (X.all hg).2, ite_true]
  refine ⟨?_, List.nodup_cons.mpr ⟨by simp, List.pairwise_map.mpr (h1.imp fun h e => ?_)⟩⟩
  · rw [pt, List.map_cons, List.map_map]
    congr 1
    conv => rhs; rw [← List.map_fst_zip (l₂ := g.lines) (Nat.le_of_eq (X.pf hg).rks.len.symm), List.map_map]
    rfl
  · cases e; exact absurd h (BitVec.lt_irrefl _)
theorem has_of (G : Good E C) (F : PageF c E C g) {y : Act} {w : W} (h1 : Ok E C y.rk w) : g.Has w y.spend y.o := fun u hu e => by
  have := act_inj G (F.rks.flip.zip u hu) (e ▸ h1)
  refine ⟨this.1, this.2.1.trans ?_⟩
  cases hs : y.spend
  · exact congrArg y.o.at (F.t.2 (u.2.o, c.ep g.ht) (mem_made.mpr ⟨rfl, .inr ⟨u.2, (List.of_mem_zip hu).2, this.1.trans hs, rfl⟩⟩))
  · rfl
theorem cap_t (F : PageF c E C g) : g.cap.psi = g.t := F.chg'.2.symm.trans (F.t.2 (g.chg, c.ep g.ht) (mem_made.mpr ⟨rfl, .inl rfl⟩))
theorem Lk.has (G : Good E C) (F : PageF c E C g) {Gr y w} (h1 : Lk E C Gr y w) :
    if y.role = .fee then w.2 = g.b.eff.fcw → g.cap = y.o.at g.t ∧ g.fm = y.fm else g.Has w.2 (y.role = .spend) y.o := by
  obtain ⟨_, _, _, _, _, ⟨h2, _, h3, _⟩ | ⟨h2, _, h3⟩⟩ := h1.au
  · rw [if_pos h2]; exact fun e => (fcw_inj G F.fee.2 h1.v F.fcw (e ▸ h3)).imp (cap_t F ▸ ·) (·.2.2)
  · rw [if_neg h2]; exact has_of G F h3
/-- A word that is not fcw is the rk of a line of the item's kind. -/
theorem Lk.line (X : Ctx c E C N r Bk P) (hg : g ∈ P) {Gr y w} (h1 : Lk E C Gr y w) (hw : w ∈ g.b.eff.links) (hf : y.role ≠ .fee) :
    ∃ u, (w.2, u) ∈ g.b.eff.rks.zip g.lines ∧ w.1 = false ∧ u.spend = decide (y.role = .spend) ∧ u.o = nk g.t y.role y.o := by
  have h2 := h1.has X.good (X.pf hg)
  have h3 : w.1 = false := by simpa [hf] using h1.kind
  rw [if_neg hf] at h2
  simp only [Eff.links, (X.all hg).2, ite_true, List.mem_cons, List.mem_map] at hw
  rcases hw with rfl | ⟨a, ha, rfl⟩
  · cases h3
  · obtain ⟨u, hu⟩ := zip_mem (Nat.le_of_eq (X.pf hg).rks.len.symm) ha
    have := h2 _ hu rfl
    exact ⟨u, hu, rfl, this.1, this.2.trans (by simp only [nk, decide_eq_true_eq])⟩
theorem Lk.mem (X : Ctx c E C N r Bk P) (hg : g ∈ P) {Gr y w} (h1 : Lk E C Gr y w) (hw : w ∈ g.b.eff.links) : tri g.t (w, y) ∈ pt g := by
  by_cases hf : y.role = .fee
  · have h2 := h1.has X.good (X.pf hg)
    have h3 := h1.kind.mpr hf
    rw [if_pos hf] at h2
    simp only [Eff.links, (X.all hg).2, ite_true, List.mem_cons, List.mem_map] at hw
    rcases hw with rfl | ⟨a, ha, rfl⟩
    · simp [tri, pt, nk, hf, (h2 rfl).1]
    · cases h3
  · obtain ⟨u, h2, h3, h4, h5⟩ := h1.line X hg hw hf
    refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, h2, ?_⟩)
    obtain ⟨b, w⟩ := w
    cases h3
    simp only [lt, tri, h4, h5]
    cases h : y.role <;> simp_all
theorem pr (X : Ctx c E C N r Bk P) {p : Shown} (hp : p ∈ r.shown) : Pr E C p := let ⟨_, _, _, _, _, _, h⟩ := X.shown p hp; press_ok h
/-- Words and items of a list of presses. -/
def zs (U : List Shown) : List (Link × Item) := U.flatMap fun p => p.words.zip p.grp.items
theorem zs_ok (X : Ctx c E C N r Bk P) (hg : g ∈ P) {U : List Shown} (hn : (U.flatMap (·.words)).Nodup) (hs : ∀ p ∈ U, p ∈ r.shown ∧ p.eff = g.b.eff) :
    (zs U).map (·.2) = U.flatMap (·.grp.items) ∧ ((zs U).map (tri g.t)).Nodup ∧ (zs U).map (tri g.t) ⊆ pt g ∧
      ∀ t ∈ pt g, t.1 ∈ U.flatMap (·.words) ↔ t ∈ (zs U).map (tri g.t) := by
  have e : ((zs U).map (tri g.t)).map (·.1) = U.flatMap (·.words) := by
    rw [List.map_map, zs, List.map_flatMap]
    simp only [List.flatMap_def]
    exact congrArg _ (List.map_congr_left fun p h => List.map_fst_zip (Nat.le_of_eq (pr X (hs p h).1).lk.1.symm))
  have sub : (zs U).map (tri g.t) ⊆ pt g := fun t ht => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
    obtain ⟨p, h, hz⟩ := List.mem_flatMap.mp hz
    exact ((pr X (hs p h).1).lk.2 z hz).mem X hg ((hs p h).2 ▸ (pr X (hs p h).1).sub (List.of_mem_zip hz).1)
  refine ⟨?_, nodup_of_map (·.1) (e ▸ hn), sub, fun t ht => ⟨fun h => ?_, fun h => e ▸ List.mem_map_of_mem h⟩⟩
  · rw [zs, List.map_flatMap]
    simp only [List.flatMap_def]
    exact congrArg _ (List.map_congr_left fun p h => List.map_snd_zip (Nat.le_of_eq (pr X (hs p h).1).lk.1))
  · obtain ⟨u, hu, e'⟩ := List.mem_map.mp (e ▸ h)
    exact inj_of_nodup (f := (·.1)) ((pt_fst X hg).1 ▸ (pt_fst X hg).2) (sub hu) ht e' ▸ hu
theorem zs_one (X : Ctx c E C N r Bk P) (hg : g ∈ P) {p : Shown} (hp : p ∈ r.shown) (he : p.eff = g.b.eff) : let Z := p.words.zip p.grp.items
    Z.map (·.2) = p.grp.items ∧ (Z.map (tri g.t)).Nodup ∧ Z.map (tri g.t) ⊆ pt g ∧ ∀ t ∈ pt g, t.1 ∈ p.words ↔ t ∈ Z.map (tri g.t) := by
  simpa only [zs, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
    zs_ok X hg (U := [p]) (by simpa using (pr X hp).nd) fun q h => List.mem_singleton.mp h ▸ ⟨hp, he⟩
theorem sel_sub {l m : List Tr} (k : Role) (h1 : l.Nodup) (h2 : l ⊆ m) : ∃ u : List Note, u.Perm (sel k l) ∧ u.Sublist (sel k m) :=
  let ⟨u, h3, h4⟩ := List.subperm_of_subset h1 h2; ⟨sel k u, (h3.filter _).map _, (h4.filter _).map _⟩
/-- One group: the page's triples under its words are its own. -/
theorem one_perm (X : Ctx c E C N r Bk P) (hg : g ∈ P) {p : Shown} (hp : p ∈ r.shown) (he : p.eff = g.b.eff) : ∃ l : List Tr,
    ((pt g).filter (·.1 ∈ p.words)).Perm l ∧ ∀ k, sel k l = (p.grp.items.filter (·.role = k)).map (nk g.t k ·.o) := by
  obtain ⟨h1, h2, h3, h4⟩ := zs_one X hg hp he
  refine ⟨_, (List.perm_ext_iff_of_nodup ((nodup_of_map (·.1) ((pt_fst X hg).1 ▸ (pt_fst X hg).2)).sublist List.filter_sublist) h2).mpr fun t => ⟨fun h => ?_, fun h => ?_⟩,
    fun k => by rw [sel_tri, h1]⟩
  · exact (h4 t (List.mem_filter.mp h).1).mp (by simpa using (List.mem_filter.mp h).2)
  · exact List.mem_filter.mpr ⟨h3 h, decide_eq_true ((h4 t (h3 h)).mpr h)⟩
def vs (l : List Note) : Int := ((l.map (·.v)).sum : Nat)
def sgn (t : Tr) : Int := if t.2.1 = .spend then -(t.2.2.v : Int) else t.2.2.v
theorem sgn_sum : ∀ l : List Tr, (l.map sgn).sum = vs (sel .out l) + vs (sel .fee l) - vs (sel .spend l)
  | [] => rfl
  | t :: l => by
    have := sgn_sum l
    simp only [vs, sel] at this ⊢
    cases h : t.2.1 <;> simp [List.filter_cons, h, sgn, this] <;> omega
theorem worth_vs (l : List (Note × Nat)) : worth l = vs (l.map (·.1)) := by simp [worth, vs, Function.comp_def]
theorem sum_vs (l : List Item) : (((l.map (·.o.v)).sum : Nat) : Int) = vs (l.map (·.o)) := by simp [vs, Function.comp_def]
theorem sum_nk {t k} (l : List Item) : vs (l.map (nk t k ·.o)) = (((l.map (·.o.v)).sum : Nat) : Int) := by simp [vs, Function.comp_def, nk_v]
theorem kept_sum : ∀ l : List Item, (l.map (·.kept)).sum + ((l.filter (·.role ≠ .spend)).map fun y => y.o.v - y.kept).sum =
    ((l.filter (·.role = .out)).map (·.o.v)).sum + ((l.filter (·.role = .fee)).map (·.o.v)).sum ∧ (l.map (·.kept)).sum =
    ((l.filter fun y => y.role = .out ∧ y.own ≠ none).map (·.o.v)).sum + ((l.filter (·.role = .fee)).map (·.kept)).sum
  | [] => ⟨rfl, rfl⟩
  | y :: l => by
    have := kept_sum l
    have k : y.kept = if y.own = none then 0 else match y.role with | .spend => 0 | .out => y.o.v | .fee => y.o.v - y.fm := rfl
    cases h : y.role <;> by_cases h' : y.own = none <;> simp only [List.filter_cons, h, h', ne_eq, reduceCtorEq, not_true, not_false_iff, and_true, and_false, false_and,
      decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true, List.map_cons, List.sum_cons] at k this ⊢ <;> omega
theorem sgn_pt (F : PageF c E C g) : ((pt g).map sgn).sum = -g.b.eff.vb := by
  have b := F.bal; have f := F.fee.1
  obtain ⟨h1, h2, h3⟩ := sel_pt F
  have : worth (g.made c) = (g.cap.v - g.b.fee : Nat) + worth (g.made c).tail := F.chg'.1 ▸ worth_cons
  rw [sgn_sum, h1, h2, h3, ← worth_vs, ← worth_vs]
  simp only [vs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
theorem out_nodup (X : Ctx c E C N r Bk P) (hg : g ∈ P) : ((g.made c).tail.map (·.1)).Nodup := by
  have := ((X.pf hg).made_nodup (X.nodup hg)).sublist (List.tail_sublist _)
  simp only [Page.made, List.map_cons, List.tail_cons] at this ⊢
  rw [List.map_map]; simpa [Function.comp_def] using nodup_of_map _ this
end PrimeDesign.AuthorityProofs
