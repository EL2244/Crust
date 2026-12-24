import LinkProofs.LoadTest
import LinkProofs.Apart
import LinkProofs.BlockMatrices
import Proofs.RomRules
import LinkTest.PlanLoading
import LinkProofs.RangesIdentities
/-! Linked. -/
set_option maxRecDepth 8000
namespace PrimeDesign.CircuitLink
attribute [local irreducible] swap
variable {z : Cf} {E : Env} {ns : List Node} {L : List Ev}
def Fr (e : Ev) : Prop := ∃ u l, e = .call u ∧ frame u = some l
theorem fixed_ok (E : Env) : Ok E Fr fixed () := by
  have c : ∀ {t l m}, frame (t, l) = some m → Ok E Fr (h t l) _ := fun e => ok_h.mpr ⟨⟨_, _, rfl, e⟩, rfl⟩
  have v : ∀ n, ∃ w, Ok E Fr (void cf n) w := fun n => by
    induction n with
    | zero => exact ⟨_, c (fr_words rfl)⟩
    | succ n ih => obtain ⟨w, hw⟩ := ih; exact ⟨_, ok_bind.mpr ⟨w, hw, c (fr_words rfl)⟩⟩
  have n : ∀ k, Ok E Fr (name cf k []) _ := fun k =>
    show Ok E Fr (h .ch (.replicate 16 0) >>= fun r => h .list [k.w, num (0 : K).toNat, r]) _ from ok_bind.mpr ⟨_, c (fr_words rfl), c (fr_list ..)⟩
  obtain ⟨w, hw⟩ := v 12
  exact ok_bind.mpr ⟨w, hw, ok_bind.mpr ⟨_, ok_mapM.mpr (.cons (n _) (.cons (n _) (.cons (n _) (.cons (n _) .nil)))), ok_bind.mpr ⟨_, c fr_em, ok_bind.mpr ⟨_, c fr_c0, ok_pure.mpr rfl⟩⟩⟩⟩
def AA (z : Cf) (ns : List Node) (L : List Ev) (t : Tag) (l : List W) (o : W) : Prop := t ∈ tags ∧ Met z ns L (tags.idxOf t) l ∧ o = hx z t l
def CC (z : Cf) (ns : List Node) (L : List Ev) : Ev → Prop
  | .call u => ∃ l, frame u = some l ∧ Met z ns L (tags.idxOf u.1) l | .sig a k m => .sig a k m ∈ L | _ => False
def Ov (z : Cf) (ns : List Node) (L : List Ev) (e : Ev) : Prop := e ∈ L ∨ ∃ u l, e = .call u ∧ frame u = some l ∧ Met z ns L (tags.idxOf u.1) l
theorem cc_ov : ∀ e, CC z ns L e → Ov z ns L e
  | .call u, ⟨l, h⟩ => .inr ⟨u, l, rfl, h⟩ | .sig .., h => .inl h
theorem aa_inj (nc : ¬ Clash z ns L) {t l s m o} (h1 : AA z ns L t l o) (h2 : AA z ns L s m o) : t = s ∧ l = m := by
  have := Prod.mk.inj (Classical.not_not.mp fun e => nc ⟨_, _, h1.2.1, .inr ⟨_, _, h2.2.1, e, h1.2.2.symm.trans h2.2.2⟩⟩)
  exact ⟨(List.idxOf_inj h1.1).mp this.1, this.2⟩
theorem aa_nz (nc : ¬ Clash z ns L) {t l} (h1 : AA z ns L t l 0) : False := nc ⟨_, _, h1.2.1, .inl h1.2.2.symm⟩
theorem cc_good (nc : ¬ Clash z ns L) (fr : Frames z E) : Good E (CC z ns L) where
  inj := fun u v ⟨l, h1, h2⟩ ⟨m, h3, h4⟩ h5 => by
    rw [fr _ _ h1, fr _ _ h3] at h5
    obtain ⟨e, rfl⟩ := aa_inj nc ⟨List.mem_of_mem_tail (apart _ _ h1).1, h2, rfl⟩ ⟨List.mem_of_mem_tail (apart _ _ h3).1, h4, swap_inj h5⟩
    exact Prod.ext e ((apart _ _ h3).2.2.2 _ (e ▸ h1))
  perm := fun _ _ => False.elim
  nz := fun u ⟨l, h1, h2⟩ h3 => by
    rw [fr _ _ h1] at h3
    exact aa_nz nc ⟨List.mem_of_mem_tail (apart _ _ h1).1, h2, (swap_inj (h3.trans swap_zero.symm)).symm⟩
theorem idx_ok {t : Tag} (h : t ∈ tags.tail) : 0 < tags.idxOf t ∧ tags.idxOf t < tags.length := by revert h; cases t <;> decide
theorem pub_val (f : File) (y : Tab) : f.pub.val y = (Node.mk f y).root := by simp only [File.pub, Dv.val, ev_col, Node.root, Node.at]
theorem Node.Holds.sat {n : Node} {ld} (h : n.Holds z BlockMatrix.test ld E) : Sat z n.y n.f := h.1.elim id fun ⟨P, M, e, a, b⟩ => by
  cases z; cases e; exact BlockMatrix.blocks P M _ _ _ a b
theorem chain_ok {apps ht} (ha : ∀ p ∈ apps, Plan.Sound p) (nc : ¬ Clash z ns L) (fr : Frames z E) (h1 : fixed.log E ⊆ L) (h2 : ∀ n ∈ ns, ∀ p ∈ n.sigs, .sig 1 p.1 p.2 ∈ L) :
    ∀ ms, ms ⊆ ns → Tabled z BlockMatrix.test (loadAll apps ht) E ms → ∃ D obs, Ok E (Ov z ns L) (eval cf D) obs ∧
      ∀ n ∈ ms, n.root = 0 ∨ ∃ x : Hd, AA z ns L .hd x.words (n.root) ∧ x.Fit ∧ Deep (AA z ns L) x ∧ x.obj ∈ obs := fun ms => by
  induction ms with
  | nil => exact fun _ _ => ⟨[], [], ok_pure.mpr rfl, by simp⟩
  | cons n ms ih =>
    intro hs ⟨t1, t2, t3⟩
    obtain ⟨D, obs, e, hi⟩ := ih (fun _ h => hs (List.mem_cons_of_mem _ h)) t3
    have hn := hs List.mem_cons_self
    have kid : ∀ x : Hd, ∀ k ∈ n.kids, AA z ns L .hd x.words k → x.Fit ∧ Deep (AA z ns L) x ∧ x.obj ∈ obs := fun x k hk a => by
      rcases t2 k hk with rfl | u
      · exact (aa_nz nc a).elim
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp u
        obtain ⟨x', b, c⟩ := (hi m hm).resolve_left fun e => aa_nz nc (e ▸ a)
        exact words_inj (aa_inj nc b a).2 ▸ c
    by_cases hid : n.root = 0 ∨ n.root ∈ n.kids
    · refine ⟨D, obs, e, List.forall_mem_cons.mpr ⟨hid.elim .inl fun u => (t2 _ u).elim .inl fun u => ?_, hi⟩⟩
      obtain ⟨m, hm, u⟩ := List.mem_map.mp u
      exact u ▸ hi m hm
    suffices ∃ x : Hd, AA z ns L .hd x.words (n.root) ∧ x.Fit ∧ Deep (AA z ns L) x ∧ ∃ D obs', Ok E (Ov z ns L) (eval cf D) obs' ∧ obs ⊆ obs' ∧ x.obj ∈ obs' by
      obtain ⟨x, a, b, c, D, obs', d, e, g⟩ := this
      exact ⟨D, obs', d, List.forall_mem_cons.mpr ⟨.inr ⟨x, a, b, c, g⟩, fun m hm => (hi m hm).imp_right fun ⟨x, a, b, c, g⟩ => ⟨x, a, b, c, e g⟩⟩⟩
    cases n with
    | mk f y =>
      have s : Sat z y f := t1.sat
      obtain ⟨_, ⟨g, hl, hg⟩, hsg⟩ := t1
      have s : Sat z y (f.only (ht f).1) := ⟨s.1, fun r hr => let ⟨_, _, u⟩ := List.mem_flatMap.mp hr; s.2.1 r (List.mem_of_mem_drop (List.mem_of_mem_take u)), s.2.2⟩
      have hl : load apps (base (ht f).2 z (f.only (ht f).1)) (f.only (ht f).1) = some g := (ite_eq_right fun u => hid (by
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at u
        refine u.imp (fun u => ?_) fun u => List.mem_map.mpr ⟨0, List.mem_range.mpr (by show _ < (f.only (ht f).1).kid.length / 4 - 1; omega), ?_⟩
        · exact (pub_val f y).symm.trans ((ed_ok (base_ok s) u).trans val_d0)
        · exact Eq.trans (by simp only [File.root, File.only, Dv.val, ev_col, Node.at]) ((ed_ok (base_ok s) u.2).symm.trans (pub_val f y)))).symm.trans hl
      obtain ⟨X, ⟨o, rfl, hb, hs'⟩, p, hp, h⟩ := load_ok ha hl hg (z := z) ⟨base_ok s, rfl, rfl, rfl⟩
      have met : ∀ {t l}, t ∈ tags.tail → l ≠ [] → l.length ≤ 30 → Spelled X.z y X.nb (tags.idxOf t) l → Met X.z ns L (tags.idxOf t) l :=
        fun a b c d => .inr ⟨_, hn, (idx_ok a).1, (idx_ok a).2, b, c, hb ▸ d⟩
      have R : Raw X y (AA X.z ns L) := ⟨fun a b c d => ⟨List.mem_of_mem_tail a, met a b c d.1, d.2⟩, aa_inj nc, aa_nz nc⟩
      have hd : ∀ {x : Hd} {k}, Cl X y .hd x.words k → AA X.z ns L .hd x.words k := R.cl (by decide) (List.cons_ne_nil _ _) (by simp [Hd.words])
      have w : Wd X y E (CC X.z ns L) := ⟨o, fr, fun u l a b => ⟨l, a, met (apart _ _ a).1 (apart _ _ a).2.1 (apart _ _ a).2.2.1 b⟩,
        ⟨(fixed_ok E).1, fun e he => let ⟨u, l, a, b⟩ := (fixed_ok E).2 e he; a ▸ ⟨l, b, .inl ⟨u, a ▸ h1 he, b, rfl⟩⟩⟩, cc_good nc fr, fun p hp => ⟨h2 _ hn _ (List.mem_map_of_mem (hs' ▸ hp)), hsg _ (List.mem_map_of_mem (hs' ▸ hp))⟩⟩
      obtain ⟨_, _, ⟨x, a, b, c, d⟩, _⟩ := hp X _ y E _ ⟨(· ∈ obs), _⟩ w R (fun i x hi a =>
        have := kid x _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by show _ < (f.only (ht f).1).kid.length / 4 - 1; omega), by simp only [File.root, File.only, Dv.val, ev_col, Node.at]⟩) (hd a); ⟨this.1, this.2.1, .base this.2.2⟩) _ _ h
      exact ⟨x, pub_val f y ▸ hd a, b, c, der_dag cc_ov e d⟩
theorem given {apps ht} (ha : ∀ p ∈ apps, Plan.Sound p) : Given BlockMatrix.test (loadAll apps ht) fun z E ns acc bs N r L => ¬ Clash z ns L ∧
    ∃ D g, Ok E (Ov z ns L) (world cf (histFile cf) acc bs D N) { r with got := g } ∧ Extracted { r with got := g } acc bs ∧ Over z ns L ((eval cf D).log E) := by
  intro z E ns acc bs N r fr hw hT hx L
  refine Classical.or_iff_not_imp_left.mpr fun nc => ⟨nc, ?_⟩
  obtain ⟨D, obs, e, hi⟩ := chain_ok ha nc fr (fun _ h => by simp only [L, List.mem_append]; exact .inl (.inl (.inr h)))
    (fun n hn _ h => by simp only [L, List.mem_append]; exact .inl (.inr (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨n, hn, h⟩)))) ns (fun _ => id) hT
  have hw' : Ok E (Ov z ns L) _ r := ⟨hw, fun _ h => .inl (by simp only [L, List.mem_append]; exact .inl (.inl (.inl h)))⟩
  have hL : ∀ s ∈ r.owed, .call (.hd, [15, s.1, s.2]) ∈ L := fun s hs => List.mem_append_right _ (List.mem_map_of_mem hs)
  clear_value L
  simp only [world, ok_bind, ok_pure] at hw'
  obtain ⟨v, a1, _, _, sh, a2, pk, a3, lk, a4, rfl⟩ := hw'
  refine ⟨D, _, ok_bind.mpr ⟨v, a1, ok_bind.mpr ⟨obs, e, ok_bind.mpr ⟨sh, a2, ok_bind.mpr ⟨pk, a3, ok_bind.mpr ⟨lk, a4, ok_pure.mpr rfl⟩⟩⟩⟩⟩, fun s hs t h1 q h2 h3 => ?_, e.2⟩
  obtain ⟨n, hn, h4⟩ := List.mem_map.mp (hx s hs t h1 q h2 h3)
  have f : frame (.hd, [15, s.1, s.2]) = some (Hd.words ⟨15, 0, 0, 0, 0, swap s.1, swap s.2, 0, 0⟩) := by
    rw [Hd.words, show w4 15 0 0 0 = 15 by decide]; rfl
  rw [fr _ _ f, swap_swap] at h4
  have a : AA z ns L .hd _ (n.root) := ⟨by decide, .inl ⟨_, hL s hs, f, rfl⟩, h4⟩
  obtain ⟨x, b, _, _, c⟩ := (hi n hn).resolve_left fun e => aa_nz nc (e ▸ a)
  cases words_inj (aa_inj nc b a).2
  exact List.mem_filterMap.mpr ⟨_, c, by show some (swap (swap _), swap (swap _)) = _; rw [swap_swap, swap_swap]⟩
theorem linked {apps ht} (ha : ∀ p ∈ apps, Plan.Sound p) : Linked BlockMatrix.test (loadAll apps ht) := ⟨apart, fun z E ns acc bs N r fr hw hT hx => by
  refine (given ha z E ns acc bs N r fr hw hT hx).imp_right ?_
  generalize HAppend.hAppend (α := List Ev) (β := List Ev) _ _ = L
  rintro ⟨nc, D, g, a, b, _⟩
  have G := cc_good nc fr
  have k : ∀ u, Ov z ns L (.call u) → CC z ns L (.call u) ∨ (.call u ∈ L ∧ frame u = none) := fun u h => by
    rcases h with h | ⟨_, l, e, h⟩
    · cases e : frame u
      exacts [.inr ⟨h, rfl⟩, .inl ⟨_, e, .inl ⟨u, h, e, rfl⟩⟩]
    · cases e; exact .inl ⟨l, h⟩
  refine Classical.or_iff_not_imp_left.mpr fun n1 => Classical.or_iff_not_imp_left.mpr fun n2 => ⟨D, g, a.1, b, a.2, fun ⟨u, h1, h2⟩ => ?_⟩
  rcases k u (a.2 _ h1) with c | c
  · rcases h2 with h2 | ⟨v, h3, h4, h5⟩
    · exact G.nz u c h2
    · rcases k v (a.2 _ h3) with d | d
      · exact h4 (G.inj u v c d h5)
      · obtain ⟨l, c1, c2⟩ := c; exact n1 ⟨v, _, l, d.1, d.2, c1, c2, h5.symm⟩
  · rcases h2 with h2 | ⟨v, h3, h4, h5⟩
    · exact n2 ⟨u, c.1, .inl h2⟩
    · rcases k v (a.2 _ h3) with ⟨l, d1, d2⟩ | d
      · exact n1 ⟨u, _, l, c.1, c.2, d1, d2, h5⟩
      · exact n2 ⟨u, c.1, .inr ⟨v, d.1, h4, h5⟩⟩⟩
theorem syFile {c} : SyH c (histFile c) := by constructor <;> dsimp only [histFile] <;> sy_go
theorem tied {ts ld} (hl : Linked ts ld) (hs : Safe histFile) : Tied ts ld := fun z E ns acc bs N r fr hw hT hx => by
  refine (hl.2 z E ns acc bs N r fr hw hT hx).imp_right (Or.imp_right (Or.imp_right fun ⟨D, g, a, b, o, n⟩ => ?_))
  rcases (hs cf E acc bs D N _ (by unfold Cfg.Ok; decide) a b).2 with h | ⟨l, l', h1, h2⟩ | ⟨B, h1, h2, h3⟩
  · exact (n h).elim
  · obtain ⟨_, _, _, ⟨_, o⟩, _⟩ := (sy_world syFile _ _ _ _).out _ _ _ h1
    cases o
  · exact ⟨_, B, o, { h1 with }, { h2 with }, h3.imp (fun ⟨x, y, m, c, d⟩ => ⟨x, y, m, (o _ c).resolve_right (by rintro ⟨_, _, e, _⟩; cases e), d⟩) fun c => by exact { c with }⟩
end PrimeDesign.CircuitLink
#print axioms PrimeDesign.CircuitLink.linked
#print axioms PrimeDesign.CircuitLink.tied
