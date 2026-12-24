import Proofs.StepInvariants
import Proofs.Ids
/-! From a bundle object to the page of a covered body. -/
namespace PrimeDesign
variable {c : Cfg} {Hi : Hist} {E : Env} {C : Ev → Prop} {B : List Blk} {At : W → Nat → Nat → Prop}
theorem perm_map_inv {α β : Type} {f : α → β} {l m : List β} (h1 : l.Perm m) : ∀ zs : List α, zs.map f = l → ∃ ys, zs.Perm ys ∧ ys.map f = m := by
  induction h1 with
  | nil => exact fun zs hz => ⟨zs, .refl _, hz⟩
  | cons x _ ih =>
    intro zs hz
    obtain ⟨z, zs, rfl, rfl, hy⟩ := List.map_eq_cons_iff.mp hz
    obtain ⟨ys, h2, rfl⟩ := ih zs hy
    exact ⟨z :: ys, h2.cons z, rfl⟩
  | swap x y l =>
    intro zs hz
    obtain ⟨z, zs, rfl, rfl, hy⟩ := List.map_eq_cons_iff.mp hz
    obtain ⟨z', zs, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hy
    exact ⟨z' :: z :: zs, .swap .., rfl⟩
  | trans _ _ ih ih' =>
    intro zs hz
    obtain ⟨ys, h2, h3⟩ := ih zs hz
    obtain ⟨xs, h4, h5⟩ := ih' ys h3
    exact ⟨xs, h2.trans h4, h5⟩
theorem net_perm {zs ys : List (Line × W)} (h1 : zs.Perm ys) : net zs = net ys := by
  unfold net
  induction h1 with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap x y l => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih ih' => exact ih.trans ih'
theorem asc_turn (b : Bool) (p : W × W) : asc (turn b p) = asc p := by
  obtain ⟨x, y⟩ := p
  cases b
  · rfl
  · by_cases h1 : x < y <;> by_cases h2 : y < x <;> simp only [asc, turn, h1, h2, Prod.swap, ite_true, decide_true, decide_false, Bool.false_eq_true, ite_false]
    · exact absurd h1 (BitVec.lt_asymm h2)
    · cases BitVec.le_antisymm (BitVec.not_lt.mp h1) (BitVec.not_lt.mp h2); rfl
theorem lines_ok (G : Good E C) {a t : W} : ∀ {rks : List W} {pairs : List (W × W)} {zs : List (Line × W)}, pairs.length = rks.length →
    All2 (fun (x : W × W × W) d => Ok E C (dRoot x.1 t (asc x.2)) d) (rks.zip pairs) (zs.map (·.2)) → (∀ z ∈ zs, DRoot c E C B At a z) →
    All2 (fun y r => Ok E C y.rk r ∧ (y.spend ∨ y.o.psi = t ∧ y.pad = [y.o.rcm, y.o.pk, num y.o.v, r])) (zs.map (·.1)) rks ∧
    ∃ ps, Ok E C ((zs.map (·.1)).mapM (·.pair)) ps ∧ pairs.map asc = ps.map asc
  | [], [], [], _, _, _ => ⟨.nil, [], ok_mapM.mpr .nil, rfl⟩
  | [], [], _ :: _, _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h1, _ => by cases h1
  | r :: rks, q :: pairs, z :: zs, hn, h1, h2 => by
    cases h1 with
    | cons h3 h4 =>
    obtain ⟨h5, ps, h6, h7⟩ := lines_ok G (by simpa using hn) h4 fun y hy => h2 y (List.mem_cons_of_mem _ hy)
    obtain ⟨r', p, sw, h8, h9, ⟨_, h10, h11⟩, _⟩ := h2 z List.mem_cons_self
    have e := (G.hs (ok_h.mp h3) (ok_h.mp h10)).2
    simp only [List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, e1, e2⟩ := e
    have e3 : asc q = asc p := by
      have : asc (asc q) = asc (turn sw p) := congrArg asc (Prod.ext e1 e2)
      rw [asc_turn] at this; exact (asc_turn _ q).symm.trans this
    exact ⟨.cons ⟨h8, h11⟩ h5, p :: ps, ok_mapM.mpr (.cons h9 (ok_mapM.mp h6)), by simp only [List.map_cons, e3, h7]⟩
theorem net_worth (k : Nat) : ∀ zs : List (Line × W), (∀ z ∈ zs, z.1.o.v ≤ MAX) →
    net zs = worth (((zs.map (·.1)).filter (·.spend)).map fun y => (y.o, y.e0)) - worth ((((zs.map (·.1)).filter (!·.spend)).map (·.o)).map (·, k)) ∧
    (net zs).natAbs ≤ zs.length * 2 ^ 51
  | [], _ => ⟨rfl, Nat.zero_le _⟩
  | z :: zs, h1 => by
    obtain ⟨h2, h3⟩ := net_worth k zs fun y hy => h1 y (List.mem_cons_of_mem _ hy)
    have h4 := h1 z List.mem_cons_self
    have := max_lt
    have e : net (z :: zs) = z.1.val + net zs := by simp [net]
    rw [e, List.length_cons, Nat.succ_mul]
    cases hs : z.1.spend <;> simp only [Line.val, hs, worth, List.map_cons, List.filter_cons, List.sum_cons, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true] at h2 ⊢ <;> omega
theorem int72 {a b : Int} (ha : a.natAbs < 2 ^ 70) (hb : b.natAbs < 2 ^ 70) (h1 : BitVec.ofInt 72 a = .ofInt 72 b) : a = b := by
  have := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofInt] at this
  omega
theorem aroot_tag (G : Good E C) {m r : W} {x : Link} {t : Tag} {l : List W} (h1 : Ok E C (aRoot m x) r) (h2 : Hs E C t l r) : t = .af ∨ t = .au := by
  have := (G.hs (ok_h.mp h1) h2).1; revert this; cases x.1 <;> simp +contextual [eq_comm]
open Classical in
theorem bun_page (G : Good E C) (hc : c.Ok) {a z A : W} {b : Body} {rs : List W} {ht l e : Nat} (h1 : Bun c E C B At a z A) (h2 : Ok E C (b.roots e) rs)
    (h3 : Ok E C (name c .act (sorted rs)) A) (h4 : At a l e) (hl : l ≤ ht) (he : e < 2 ^ 32) (h5 : e ≤ c.ep ht) (h6 : c.ep ht ≤ e + 1) (hn : b.pairs.length = b.eff.rks.length)
    (hf : b.fee ≤ MAX) : Paged c E C B b ht l := by
  obtain ⟨zs, cap, au, fee, vb, f, as, z1, ⟨fcw, e', n, chg, ⟨em, fm, ⟨fe, fe'⟩, f1⟩, ⟨f0, fn, f2⟩, f3, f4, f5, f6⟩, z2, z3, z4⟩ := h1
  simp only [Body.roots, ok_bind, ok_pure, ok_mapM] at h2
  obtain ⟨m, hm, t, hi, ds, hd, bs, hb, f', hf', g, hg, rfl⟩ := h2
  have p := ((sorted_perm _).symm.trans ((name_op h3).2.1 ▸ z4.mem G hc (name_op h3).1 :))
  have hlen : zs.length ≤ 2 ^ 16 := by
    have := p.length_eq; have := (name_op h3).2.2.2.2; have := (sorted_perm (f' :: g :: ds ++ bs)).length_eq; have := hc.2.2.1
    simp only [List.length_append, List.length_cons, List.length_map] at *; omega
  have zd : ∀ w ∈ zs.map (·.2), ∃ x, Hs E C .dg x w := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw
    obtain ⟨_, _, _, _, _, ⟨_, h7, _⟩, _⟩ := z1 z hz; exact ⟨_, ok_h.mp h7⟩
  have ef : f' = f := by
    rcases List.mem_append.mp (p.subset List.mem_cons_self) with h8 | h8
    · rcases List.mem_cons.mp h8 with h8 | h8
      · exact h8
      · obtain ⟨_, h9⟩ := zd _ h8; cases (G.hs (ok_h.mp hf') h9).1
    · obtain ⟨m', y, h9⟩ := z3.root _ h8; simpa using aroot_tag G h9 (ok_h.mp hf')
  subst ef
  have e1 := (G.hs (ok_h.mp hf') (ok_h.mp f6)).2
  simp only [List.cons.injEq, and_true] at e1
  obtain ⟨rfl, e2, rfl, e3, e4, rfl⟩ := e1
  cases num_inj (by omega) (by omega) e4
  cases num_max hf (Nat.le_trans f3 f4) e2
  cases int_inj (txid_wf hi).1 f5 e3
  have pd : (zs.map (·.2)).Perm ds := by
    have q := (List.Perm.cons_inv p).filter fun w => decide (∃ x, Hs E C .dg x w)
    have n1 : ∀ {m x r}, Ok E C (aRoot m x) r → ¬ ∃ x, Hs E C .dg x r := fun h7 ⟨_, h8⟩ => by simpa using aroot_tag G h7 h8
    have q1 : bs.filter (fun w => decide (∃ x, Hs E C .dg x w)) = [] := List.filter_eq_nil_iff.mpr fun w hw => by
      obtain ⟨_, _, h7⟩ := all2_right hb hw; simpa using n1 h7
    have q2 : as.filter (fun w => decide (∃ x, Hs E C .dg x w)) = [] := List.filter_eq_nil_iff.mpr fun w hw => by
      obtain ⟨_, _, h7⟩ := z3.root w hw; simpa using n1 h7
    have q3 : ds.filter (fun w => decide (∃ x, Hs E C .dg x w)) = ds := List.filter_eq_self.mpr fun w hw => by
      obtain ⟨_, _, h7⟩ := all2_right hd hw; exact decide_eq_true ⟨_, ok_h.mp h7⟩
    have q4 := List.filter_eq_self.mpr fun w hw => decide_eq_true (zd w hw)
    simp only [List.append_eq, List.cons_append, List.filter_append, List.filter_cons, n1 hg, q1, q2, q3, q4, decide_false, Bool.false_eq_true, ite_false,
      List.append_nil] at q
    exact q.symm
  have pa : as.Perm (g :: bs) := (List.perm_append_left_iff ds).mp
    (((pd.symm.append_right _).trans (List.Perm.cons_inv p).symm).trans List.perm_middle.symm)
  obtain ⟨ys, py, rfl⟩ := perm_map_inv pd zs rfl
  have y1 : ∀ z ∈ ys, DRoot c E C B At a z := fun z hz => z1 z (py.symm.subset hz)
  have y2 : ∀ y ∈ ys.map (·.1), y.spend → y.e = e ∧ Src c E C B y l := fun y hy hs => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨_, _, _, _, _, _, h7⟩ := y1 z hz; exact h7 hs l e h4
  obtain ⟨r1, ps, r2, r3⟩ := lines_ok G hn hd y1
  obtain ⟨w1, w2⟩ := net_worth (c.ep ht) ys fun z hz => by
    obtain ⟨_, _, _, h7, _⟩ := y1 z hz
    simp only [Act.rk, ok_bind, ok_need] at h7; obtain ⟨_, h7, _⟩ := h7; exact h7
  have := max_lt
  have := py.length_eq
  have w3 := int72 (by omega) (by omega) (net_perm py ▸ z2)
  refine ⟨⟨ht, b, ys.map (·.1), cap, au, e, n, em, fm, cap.psi⟩, rfl, rfl, ?_, fun y hy hs => (y2 y hy hs).2, m, hm, z3.covered G pa (.cons hg (all2_mapA hb))⟩
  · simp only [Page.ok, ok_bind, ok_need]
    have fn' := fn
    simp only [Note.change, ok_bind, ok_pure] at fn'
    obtain ⟨_, _, rfl⟩ := fn'
    refine ⟨_, ok_mapM.mpr (r1.imp fun _ _ h => h.1), _, r2, _, f1, _, fn, _, f2, _, hi, rfl, r3, rfl, rfl, rfl, fe', f4, fun y hy hs => (y2 y hy hs).1, h5, h6, fe,
      rfl, fun x hx => ?_, fun y hy => (r1.flip.zip y hy).2.imp_right (·.2), ?_⟩
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_cons.mp ho with rfl | ho
      · rfl
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ho
      obtain ⟨_, _, k, _⟩ := r1.left y (List.mem_filter.mp hy).1
      exact (k.2.resolve_left (by simpa using (List.mem_filter.mp hy).2)).1
    simp only [Page.spent, Page.made, worth, List.map_cons, List.sum_cons] at w1 ⊢
    omega
theorem step_ok (c : Cfg) (Hi : Hist) (hc : c.Ok) : StepOK c Hi := by
  intro E C B At Inv G Lw D obs h1 a Y ws w b ht l e h2 h3 h4 h5 h6 hl he h7 h8 h9 h10
  obtain ⟨vs, h11, h12⟩ := eval_inv G hc Lw h1 _ h2
  obtain ⟨A, _, h13, h14⟩ := h12 w (((name_op h3).2.1 ▸ h11.mem G hc (name_op h3).1 :).subset h4)
  simp only [Body.word, ok_bind, ok_h] at h5
  obtain ⟨rs, h15, A', h16, h17⟩ := h5
  cases (G.hs h13 h17).2
  exact bun_page G hc h14 h15 h16 h6 hl he h7 h8 h9 h10
end PrimeDesign
#print axioms PrimeDesign.step_ok
