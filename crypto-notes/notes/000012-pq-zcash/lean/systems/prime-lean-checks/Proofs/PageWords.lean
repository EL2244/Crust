import Proofs.StampGives
import Proofs.AcceptedChain
import Proofs.Ids
/-! One page: its words, filings and spends. -/
namespace PrimeDesign
variable {c : Cfg} {E : Env} {C : Ev → Prop}
/-- w is a word of line y's pair. -/
def Wd (_ : Cfg) (E : Env) (C : Ev → Prop) (y : Line) (w : W) : Prop := ∃ q, Ok E C y.pair q ∧ (w = q.1 ∨ w = q.2)
theorem asc_mem {p : W × W} {w : W} : (w = (asc p).1 ∨ w = (asc p).2) ↔ (w = p.1 ∨ w = p.2) := by
  unfold asc turn; split
  · exact Or.comm
  · rfl
structure PageF (c : Cfg) (E : Env) (C : Ev → Prop) (g : Page) : Prop where
  rks : All2 (fun y w => Ok E C y.toAct.rk w) g.lines g.b.eff.rks
  prs : All2 (fun y p => ∀ w, Wd c E C y w ↔ w = p.1 ∨ w = p.2) g.lines g.b.pairs
  fcw : Ok E C (g.cap.fcw g.au g.em g.fm) g.b.eff.fcw
  chg : Ok E C g.chg.cm g.b.chg
  fee : g.b.fee ≤ g.cap.v ∧ g.cap.v ≤ MAX
  age : ∀ y ∈ g.lines, y.spend → y.e ≤ c.ep g.ht ∧ c.ep g.ht ≤ y.e + 1
  bal : worth g.spent = worth (g.made c) + g.b.eff.vb + g.b.fee
  chg' : g.chg.v = g.cap.v - g.b.fee ∧ g.chg.psi = g.cap.psi
  cg : Hs E C .cg [g.cap.rcm, num g.e] g.chg.rcm ∧ g.e ≤ c.ep g.ht ∧ c.ep g.ht ≤ g.e + 1
  em : g.e ≤ g.em
  fm : g.b.fee ≤ g.fm ∧ g.fm ≤ g.cap.v
  pad : ∀ y ∈ g.b.eff.rks.zip g.lines, y.2.spend ∨ y.2.pad = [y.2.o.rcm, y.2.o.pk, num y.2.o.v, y.1]
  pk : g.chg.pk = g.cap.pk
  t : Ok E C g.b.eff.txid g.t ∧ ∀ x ∈ g.made c, x.1.psi = g.t
theorem page_f {g : Page} (h1 : Ok E C (g.ok c) ()) : PageF c E C g := by
  simp only [Page.ok, Note.change, ok_bind, ok_need, ok_mapM, ok_h, ok_pure] at h1
  obtain ⟨_, h1, qs, h2, _, h3, _, ⟨rc, k1, rfl⟩, _, h4, _, k7, rfl, h5, rfl, k2, rfl, h6, h7, h8, k3, k4, k5, rfl, k8, k6, h9⟩ := h1
  have h0 : g.fm ≤ g.cap.v := let ⟨_, p, _⟩ := ok_bind.mp h3; (ok_need.mp p).2
  refine ⟨h1, (h2.comp (All2.map_eq.mpr h5)).imp fun y p ⟨q, hq, e⟩ w => ?_, h3, h4, ⟨Nat.le_trans h6 h0, h7⟩, fun y hy hs => h8 y hy hs ▸ ⟨k3, k4⟩, h9,
    by rw [k2]; exact ⟨rfl, rfl⟩, ⟨by rw [k2]; exact k1, k3, k4⟩, k5, ⟨h6, h0⟩, k6, by rw [k2], k7, k8⟩
  rw [← asc_mem (p := p), e, asc_mem]
  exact ⟨fun ⟨q', h, h'⟩ => hq.fn h ▸ h', fun h => ⟨q, hq, h⟩⟩
theorem act_wf {y : Act} {w : W} (h1 : Ok E C y.rk w) : y.o.v ≤ MAX := let ⟨_, p, _⟩ := ok_bind.mp h1; ok_need.mp p
/-- rk fixes kind, au, theta and the note, an output's but for psi. -/
theorem act_inj (G : Good E C) {y y' : Act} {w : W} (h1 : Ok E C y.rk w) (h2 : Ok E C y'.rk w) :
    y.spend = y'.spend ∧ (∀ t, y.o.at t = y'.o.at t) ∧ y.au = y'.au ∧ y.theta = y'.theta ∧ (y.spend → y.o = y'.o) := by
  have a1 := act_wf h1; have b1 := act_wf h2
  cases hs : y.spend <;> cases hs' : y'.spend <;>
    simp only [Act.rk, rkIn, rkOut, hs, hs', Bool.false_eq_true, ite_false, ite_true, ok_bind, ok_need, ok_h] at h1 h2
  · obtain ⟨_, _, al, hal, h1⟩ := h1
    obtain ⟨_, _, al', hal', h2⟩ := h2
    have e := (G.hs h1 h2).2
    simp only [List.cons.injEq, and_true] at e
    have e' := (G.hs hal (e.1 ▸ hal')).2
    simp only [List.cons.injEq, and_true] at e'
    exact ⟨rfl, fun t => by simp only [Note.at, e'.2.1, e'.2.2.1, num_max a1 b1 e'.2.2.2], e.2, e'.1, nofun⟩
  · obtain ⟨_, _, al, hal, h1⟩ := h1
    obtain ⟨_, _, _, _, al', hal', h2⟩ := h2
    cases (G.hs hal ((List.cons.inj (G.hs h1 h2).2).1 ▸ hal')).1
  · obtain ⟨_, _, al', hal', h2⟩ := h2
    obtain ⟨_, _, _, _, al, hal, h1⟩ := h1
    cases (G.hs hal ((List.cons.inj (G.hs h1 h2).2).1 ▸ hal')).1
  · obtain ⟨_, _, cm, hcm, al, hal, h1⟩ := h1
    obtain ⟨_, _, cm', hcm', al', hal', h2⟩ := h2
    have e := (G.hs h1 h2).2
    simp only [List.cons.injEq, and_true] at e
    have e' := (G.hs hal (e.1 ▸ hal')).2
    simp only [List.cons.injEq, and_true] at e'
    have k := cm_inj G a1 b1 hcm (e'.2 ▸ hcm')
    exact ⟨rfl, fun _ => by rw [k], e.2, e'.1, fun _ => k⟩
variable {g : Page}
theorem PageF.words (F : PageF c E C g) {w : W} : w ∈ g.b.words ↔ w = g.b.chg ∨ ∃ y ∈ g.lines, Wd c E C y w := by
  simp only [Body.words, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false]
  refine or_congr_right ⟨fun ⟨p, hp, h1⟩ => ?_, fun ⟨y, hy, h1⟩ => ?_⟩
  · obtain ⟨y, hy, h2, _⟩ := F.prs.right p hp; exact ⟨y, hy, (h2 w).mpr h1⟩
  · obtain ⟨p, hp, h2, _⟩ := F.prs.left y hy; exact ⟨p, hp, (h2 w).mp h1⟩
theorem PageF.apart (F : PageF c E C g) (hn : g.b.words.Nodup) :
    (∀ y ∈ g.lines, ¬ Wd c E C y g.b.chg) ∧ g.lines.Pairwise fun y y' => ∀ w, Wd c E C y w → ¬ Wd c E C y' w := by
  obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
  refine ⟨fun y hy hw => ?_, F.prs.flip.pairwise (fun p p' y y' a b d w hw hw' => ?_) (List.pairwise_flatMap.mp h2).2⟩
  · obtain ⟨p, hp, h3, _⟩ := F.prs.left y hy
    exact h1 (List.mem_flatMap.mpr ⟨p, hp, by simpa using (h3 _).mp hw⟩)
  · exact d w (by simpa using (a w).mp hw) w (by simpa using (b w).mp hw') rfl
theorem PageF.pair (F : PageF c E C g) {y : Line} (hy : y ∈ g.lines) : ∃ q, Ok E C y.pair q := by
  obtain ⟨p, _, h1, _⟩ := F.prs.left y hy
  obtain ⟨q, hq, _⟩ := (h1 p.1).mpr (.inl rfl); exact ⟨q, hq⟩
theorem PageF.wf (F : PageF c E C g) {y : Line} (hy : y ∈ g.lines) : y.o.v ≤ MAX :=
  let ⟨_, _, h1, _⟩ := F.rks.left y hy; act_wf h1
theorem pair_spend {y : Line} {q : W × W} (hs : y.spend = true) : Ok E C y.pair q ↔
    ∃ mk, Ok E C (master y.o y.au y.nk) mk ∧ Ok E C (nf mk y.e) q.1 ∧ Ok E C (nf mk (y.e + 1)) q.2 := by
  simp only [Line.pair, hs, ite_true, ok_bind, ok_pure]
  exact ⟨fun ⟨mk, h1, _, h2, _, h3, e⟩ => ⟨mk, h1, e ▸ h2, e ▸ h3⟩, fun ⟨mk, h1, h2, h3⟩ => ⟨mk, h1, _, h2, _, h3, rfl⟩⟩
theorem pair_out {y : Line} {q : W × W} (hs : y.spend = false) (h1 : Ok E C y.pair q) : Ok E C y.o.cm q.1 ∧ Hs E C .pad y.pad q.2 := by
  simp only [Line.pair, hs, Bool.false_eq_true, ite_false, ok_bind, ok_pure, ok_h] at h1
  obtain ⟨_, h1, _, h2, rfl⟩ := h1; exact ⟨h1, h2⟩
/-- What a word of a line is. -/
theorem Wd.kind {y : Line} {w : W} (h1 : Wd c E C y w) : (y.spend = true ∧ ∃ mk f, Ok E C (master y.o y.au y.nk) mk ∧ Hs E C .nf [mk, num f] w) ∨
    (y.spend = false ∧ (Ok E C y.o.cm w ∨ Hs E C .pad y.pad w)) := by
  obtain ⟨q, hq, h1⟩ := h1
  cases hs : y.spend
  · exact .inr ⟨rfl, h1.imp (fun e : w = q.1 => e ▸ (pair_out hs hq).1) fun e : w = q.2 => e ▸ (pair_out hs hq).2⟩
  · obtain ⟨mk, h2, h3, h4⟩ := (pair_spend hs).mp hq
    exact .inl ⟨rfl, mk, h1.elim (fun e => ⟨_, h2, e ▸ ok_h.mp h3⟩) fun e => ⟨_, h2, e ▸ ok_h.mp h4⟩⟩
/-- A spend shows the nullifiers of its epoch and the next. -/
theorem PageF.shows (F : PageF c E C g) {y : Line} (hy : y ∈ g.lines) (hs : y.spend = true) {mk x : W} {f : Nat}
    (h1 : Ok E C (master y.o y.au y.nk) mk) (h2 : y.e ≤ f) (h3 : f ≤ y.e + 1) : (∃ x, Ok E C (nf mk f) x) ∧ (Ok E C (nf mk f) x → Wd c E C y x) := by
  obtain ⟨q, hq⟩ := F.pair hy
  obtain ⟨mk', h4, h5, h6⟩ := (pair_spend hs).mp hq
  cases h1.fn h4
  rcases (by omega : f = y.e ∨ f = y.e + 1) with rfl | rfl
  · exact ⟨⟨_, h5⟩, fun h => ⟨q, hq, .inl (h.fn h5)⟩⟩
  · exact ⟨⟨_, h6⟩, fun h => ⟨q, hq, .inr (h.fn h6)⟩⟩
theorem mem_made {x : Note × Nat} : x ∈ g.made c ↔ x.2 = c.ep g.ht ∧ (x.1 = g.chg ∨ ∃ y ∈ g.lines, y.spend = false ∧ y.o = x.1) := by
  obtain ⟨o, e⟩ := x
  simp only [Page.made, List.mem_map, List.mem_cons, List.mem_filter, Prod.mk.injEq, Bool.not_eq_eq_eq_not, Bool.not_true]
  exact ⟨fun ⟨_, h1, rfl, h0⟩ => ⟨h0.symm, h1.imp id fun ⟨y, h2, h3⟩ => ⟨y, h2.1, h2.2, h3⟩⟩,
    fun ⟨h1, h2⟩ => ⟨o, h2.imp id fun ⟨y, h2, h3, h4⟩ => ⟨y, ⟨h2, h3⟩, h4⟩, rfl, h1.symm⟩⟩
theorem mem_spent {x : Note × Nat} : x ∈ g.spent ↔ ∃ y ∈ g.lines, y.spend = true ∧ (y.o, y.e0) = x := by
  simp only [Page.spent, List.mem_map, List.mem_filter, and_assoc]
theorem PageF.out (F : PageF c E C g) {y : Line} (hy : y ∈ g.lines) (hs : y.spend = false) : ∃ cm, Ok E C y.o.cm cm ∧ Wd c E C y cm :=
  let ⟨q, hq⟩ := F.pair hy; ⟨_, (pair_out hs hq).1, q, hq, .inl rfl⟩
theorem PageF.of_made (F : PageF c E C g) {x : Note × Nat} (hx : x ∈ g.made c) : x.2 = c.ep g.ht ∧ ∃ cm ∈ g.b.words, Ok E C x.1.cm cm := by
  obtain ⟨h1, h2 | ⟨y, hy, hs, h2⟩⟩ := mem_made.mp hx
  · exact ⟨h1, _, F.words.mpr (.inl rfl), h2 ▸ F.chg⟩
  · obtain ⟨cm, h3, h4⟩ := F.out hy hs; exact ⟨h1, cm, F.words.mpr (.inr ⟨y, hy, h4⟩), h2 ▸ h3⟩
theorem PageF.made (F : PageF c E C g) (G : Good E C) {o : Note} {cm : W} (hv : o.v ≤ MAX) (h1 : Ok E C o.cm cm) (h2 : cm ∈ g.b.words) :
    (o, c.ep g.ht) ∈ g.made c := by
  refine mem_made.mpr ⟨rfl, (F.words.mp h2).imp (fun e : cm = g.b.chg => cm_inj G hv (F.chg'.1 ▸ Nat.le_trans (Nat.sub_le _ _) F.fee.2) h1 (e ▸ F.chg)) fun ⟨y, hy, h3⟩ => ?_⟩
  rcases h3.kind with ⟨_, _, _, _, h4⟩ | ⟨hs, h4 | h4⟩
  · cases (G.hs (ok_h.mp h1) h4).1
  · exact ⟨y, hy, hs, cm_inj G (F.wf hy) hv h4 h1⟩
  · cases (G.hs (ok_h.mp h1) h4).1
theorem PageF.made_nodup (F : PageF c E C g) (hn : g.b.words.Nodup) : (g.made c).Nodup := by
  obtain ⟨h1, h2⟩ := F.apart hn
  unfold Page.made List.Nodup
  rw [List.pairwise_map, List.pairwise_cons, List.pairwise_map, List.pairwise_filter]
  refine ⟨fun o ho e => ?_, h2.imp_of_mem fun {y y'} hy hy' d hs hs' e => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ho
    obtain ⟨hy, hs⟩ := List.mem_filter.mp hy
    obtain ⟨cm, h3, h4⟩ := F.out hy (by simpa using hs)
    exact h1 y hy (h3.fn ((Prod.mk.inj e).1 ▸ F.chg) ▸ h4)
  · obtain ⟨cm, h3, h4⟩ := F.out hy (by simpa using hs)
    obtain ⟨cm', h5, h6⟩ := F.out hy' (by simpa using hs')
    exact d cm h4 (h5.fn ((Prod.mk.inj e).1 ▸ h3) ▸ h6)
theorem master_open {o : Note} {ak nk mk : W} (h1 : Ok E C (master o ak nk) mk) : Hs E C .pk [ak, nk] o.pk ∧ ∃ cm, Ok E C o.cm cm ∧ Hs E C .mk [o.rcm, nk, cm] mk := by
  simp only [master, mkey, ok_bind, ok_need, ok_h] at h1
  obtain ⟨_, h1, _, rfl, h2⟩ := h1; exact ⟨h1, h2⟩
/-- One note has one mk, whatever ak and nk; master_inj below shows that mk fixes the note, for values at most MAX. -/
theorem master_fn (G : Good E C) {o : Note} {ak nk ak' nk' mk mk' : W} (h1 : Ok E C (master o ak nk) mk) (h2 : Ok E C (master o ak' nk') mk') : mk = mk' := by
  cases (G.hs (master_open h1).1 (master_open h2).1).2; exact h1.fn h2
theorem master_inj (G : Good E C) {o o' : Note} {ak nk ak' nk' mk : W} (a : o.v ≤ MAX) (b : o'.v ≤ MAX)
    (h1 : Ok E C (master o ak nk) mk) (h2 : Ok E C (master o' ak' nk') mk) : o = o' := by
  obtain ⟨_, cm, h3, h5⟩ := master_open h1
  obtain ⟨_, cm', h3', h5'⟩ := master_open h2
  cases (List.cons.inj (List.cons.inj (G.hs h5 h5').2).2).2
  exact cm_inj G a b h3 h3'
theorem worth_append {l m : List (Note × Nat)} : worth (l ++ m) = worth l + worth m := by simp [worth]
theorem worth_cons {a : Note × Nat} {l : List (Note × Nat)} : worth (a :: l) = a.1.v + worth l := by simp [worth]
theorem worth_nonneg {l : List (Note × Nat)} : 0 ≤ worth l := Int.natCast_nonneg _
theorem worth_le : ∀ {l m : List (Note × Nat)}, l.Nodup → l ⊆ m → worth l ≤ worth m
  | [], _, _, _ => worth_nonneg
  | a :: l, m, h1, h2 => by
    obtain ⟨s, t, rfl⟩ := List.append_of_mem (h2 List.mem_cons_self)
    obtain ⟨h3, h4⟩ := List.nodup_cons.mp h1
    have := worth_le (m := s ++ t) h4 fun x hx => by
      have := h2 (List.mem_cons_of_mem _ hx)
      simp only [List.mem_append, List.mem_cons] at this ⊢
      exact this.imp id fun h => h.elim (fun e => absurd (e ▸ hx) h3) id
    simp only [worth_append, worth_cons] at this ⊢; omega
theorem ep_mono {a b : Nat} (h1 : a ≤ b) : c.ep a ≤ c.ep b := Nat.div_le_div_right h1
end PrimeDesign
