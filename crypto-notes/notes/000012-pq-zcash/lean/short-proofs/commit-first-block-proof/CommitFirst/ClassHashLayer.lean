import CommitFirst.TagClassLog
import CommitFirst.RandomOracleStep
/-! The hash layer on the log read by classes. -/
set_option autoImplicit false
set_option linter.deprecated false
namespace CommitFirst.ByteVerifier.TagClasses
open TerminalVerifier (F D4)
open SampledLists UniformProbability
variable {lane : ℕ} {ε : ℚ} {α β : Type} {root : D4 → Pos} {S : Tm → Prop}
theorem tgf (a k j i u) : kd (tg a k j i u) = k % 16 ∧ jj (tg a k j i u) = j % 4096 ∧ uu (tg a k j i u) = u % 2 ∧ (tg a k j i u).toNat % 2 = i % 2 := by
  simp only [kd, jj, uu, tg_nat]; omega
variable (lane root) in
def pos : Tm → Pos
  | .leaf => .dead
  | .node z c a l r => let σ := (if z.t = tg lane 1 0 0 0 then root z.cv else pos a).nx lane [(z.l, l), (z.r, r)] c; if cls z.t ≠ s1 ∧ σ.w.length = 0 then .dead else σ
theorem nx_keep : ∀ {σ : Pos}, σ.Safe ε → ∀ b c, (σ.nx lane b c).w.length ≠ 0 → (σ.nx lane b c).Safe ε
  | ⟨[], _, _, _, _⟩, h, _, _, _ => h
  | ⟨_ :: _, _, _, _, _⟩, h, _, _, n => by
    simp only [Pos.nx] at n ⊢; split; · exact h
    rw [if_neg ‹_›, Pos.fin] at n; split at n <;> exact (n rfl).elim
variable (G : ByteVerifier.In → Out) (L : Lg)
def In : OP α → Prop
  | .ret _ => True
  | .ask z k => (z.sq ∨ (z, cel G z) ∈ L) ∧ In (k (G z))
def tw : List Bl → Out → Tm → Tm
  | [], _, a => a | b :: l, o, a => let z := ⟨b.1, o.d, b.2.1, b.2.2⟩; tw l (G z) (.node z (cel G z) a (kid (unf L) z false 0) (kid (unf L) z false 1))
def wn (l : List Bl) : List (D4 × Tm) := l.flatMap fun b => let z := ⟨b.1, iv, b.2.1, b.2.2⟩; [(b.2.1, kid (unf L) z false 0), (b.2.2, kid (unf L) z false 1)]
def nmOf (r : Rs) (m : Ln) (j : ℕ) : Tm := if j < 4 * r.k then tops (unf L) (j % 2) (d4 (pad m (16 * r.k)) (4 * j)) else .leaf
variable {G L}
theorem cel_1 (z) : (cel G z).1 = G z := by rw [cel]; split <;> rfl
theorem log_in : ∀ (p : OP α) (L : Lg), (∀ e ∈ L, e.2 = cel G e.1) → L ⊆ log p G L ∧ In G (log p G L) p
  | .ret _, _, _ => ⟨fun _ => id, trivial⟩
  | .ask z k, L, h => by
    rw [log, In]; split <;> rename_i c
    · have := log_in (k (G z)) L h
      exact ⟨this.1, c.imp_right fun c => have ⟨e, a, b⟩ := List.mem_map.1 c; this.1 (by rw [← b, ← h e a]; exact a), this.2⟩
    · have := log_in (k (G z)) ((z, cel G z) :: L) (List.forall_mem_cons.2 ⟨rfl, h⟩)
      exact ⟨fun _ x => this.1 (.tail _ x), .inr (this.1 (.head _)), this.2⟩
theorem at_in (g : Good S L) {z} (m : (z, cel G z) ∈ L) (f) : unf L (cls z.t) f (G z).d = mk (unf L) (z, cel G z) f := cel_1 (G := G) z ▸ g.unf_eq _ m f
theorem unf_f {κ : Cls} (n : κ.1 ≠ 3) (f d) : ∀ L, unf L κ f d = unf L κ false d
  | [] => rfl
  | e :: L => by
    rw [unf, unf]; split <;> rename_i c; swap; · exact unf_f n f d L
    simp only [mk, kid, show kd e.1.t ≠ 3 from fun y => n (by simp [← c.2, cls, y]), if_false]
def Lk : Cls → List Bl → Prop | _, [] => True | κ, b :: l => (wcv b.1 = κ ∧ kd b.1 ≠ 3 ∧ ¬ sqT b.1) ∧ Lk (cls b.1) l
def lastc : Cls → List Bl → Cls | κ, [] => κ | _, b :: l => lastc (cls b.1) l
theorem lk_map (g : ℕ → Bl) : ∀ n o, (∀ h ≤ o + n, kd (g h).1 ≠ 3 ∧ ¬ sqT (g h).1) → (∀ h < o + n, wcv (g (h + 1)).1 = cls (g h).1) →
    Lk (wcv (g o).1) ((List.range' o (n + 1)).map g) ∧ ∀ κ, lastc κ ((List.range' o (n + 1)).map g) = cls (g (o + n)).1
  | 0, o, a, _ => ⟨⟨⟨rfl, a o le_rfl⟩, trivial⟩, fun _ => rfl⟩
  | n + 1, o, a, b => by
    have := lk_map g n (o + 1) (fun h x => a h (by omega)) fun h x => b h (by omega)
    rw [b o (by omega), Nat.add_right_comm] at this
    exact ⟨⟨⟨rfl, a o (by omega)⟩, this.1⟩, fun κ => this.2 κ⟩
theorem walk_in (g : Good S L) {k : Out → OP β} : ∀ l o κ, Lk κ l → In G L (walk k l o) → In G L (k (wk G l o)) ∧ unf L (lastc κ l) false (wk G l o).d = tw G L l o (unf L κ false o.d)
  | [], _, _, _, h => ⟨h, rfl⟩
  | b :: l, o, _, n, h => by
    have := walk_in g l _ _ n.2 h.2
    rwa [show unf L (cls b.1) false (G _).d = _ from at_in g (h.1.resolve_left fun x => n.1.2.2 x.1) _, mk, par, if_neg n.1.2.1, n.1.1] at this
theorem sqz_in {st} {k : List Out → OP β} : ∀ l a, In G L (sqz st k l a) → In G L (k (a.reverse ++ l.map fun t => G ⟨t, st, fil 0, fil 8⟩))
  | [], _, h => by simpa [sqz] using h
  | t :: l, a, h => by simpa using sqz_in l _ h.2
theorem pos_tw {r l i s P} : ∀ (bl : List Bl) b o a w, (if b.1 = tg lane 1 0 0 0 then root o.d else pos lane root a) = ⟨r :: l, i, s, w, P⟩ → (∀ x ∈ bl, x.1 ≠ tg lane 1 0 0 0) →
    w.length + 2 * bl.length + 2 = 4 * r.k → lastc s1 (b :: bl) = s1 → pos lane root (tw G L (b :: bl) o a) =
      .fin lane r l i s P (w ++ wn L (b :: bl)) (wk G (b :: bl) o, fun t => G ⟨t.1, (wk G (b :: bl) o).d, fil 0, fil 8⟩)
  | [], b, o, a, w, h, _, n, c => by
    simp only [tw, pos, h, Pos.nx]; rw [if_neg fun y => y.1 c, if_neg (by simp at n ⊢; omega), cel, if_pos (show cls b.1 = s1 from c)]; rfl
  | c :: bl, b, o, a, w, h, u, n, y => by
    rw [tw, pos_tw bl c _ _ (w ++ wn L [b]) (by rw [if_neg (u c (.head _))]; simp only [pos, h, Pos.nx]; rw [if_pos (c := _ < _) (by simp at n ⊢; omega), if_neg (by simp)]; rfl)
      (fun x y => u x (.tail _ y)) (by simp [wn] at n ⊢; omega) y]
    simp [wn, wk]
theorem blks_lk (L) (r : Rs) (s m nn) : Lk s1 (r.blks lane s m nn) ∧ lastc s1 (r.blks lane s m nn) = s1 ∧ wn L (r.blks lane s m nn) =
    (List.range (4 * r.k)).map fun j => (d4 (pad m (16 * r.k)) (4 * j), tops (unf L) (j % 2) (d4 (pad m (16 * r.k)) (4 * j))) := by
  have kp := k_pos r
  have := lk_map (fun h => (tg lane 1 (s + h / 2) (if h + 1 = 2 * r.k then nn else 0) (h % 2), d4 (pad m (16 * r.k)) (8 * h), d4 (pad m (16 * r.k)) (8 * h + 4))) (2 * r.k - 1) 0
    (fun h _ => by simp only [tgf, tg_sq]; omega) fun h _ => by simp [wcv, cls, tgf]; omega
  rw [Nat.sub_add_cancel (by omega), ← List.range_eq_range'] at this
  refine ⟨by simpa [wcv, tgf, s1, Rs.blks] using this.1, (this.2 _).trans (by simp [cls, tgf, s1]; omega), ?_⟩
  have := pairs (fun i => (d4 (pad m (16 * r.k)) i, tops (unf L) (i / 4 % 2) (d4 (pad m (16 * r.k)) i))) 0 (2 * r.k)
  simp only [Nat.add_zero, ← mul_assoc, show ∀ h, 8 * h / 4 % 2 = 0 by omega, show ∀ h, (8 * h + 4) / 4 % 2 = 1 by omega, show ∀ h, 4 * h / 4 = h by omega] at this
  refine Eq.trans ?_ this; simp [wn, Rs.blks, List.flatMap_map, kid, tgf, sd]
theorem chain_in (g : Good (fun t => (pos lane root t).Safe ε) L) {k : _ → OP β} : ∀ (l : List (Rs × Ln × ℕ)) s st a i P, In G L (chain lane k l s st a) →
    s + (l.map (·.1.k)).sum ≤ 4096 → (if s = 0 then root st else pos lane root (unf L s1 false st)) = ⟨l.map (·.1), i, s, [], P⟩ → Pos.Safe ε ⟨l.map (·.1), i, s, [], P⟩ →
    ∀ b ∈ chP G lane l s st, In G L (k (some (a.reverse ++ b))) ∧ ∀ τ, (∀ j x, l[j]? = some x → At τ (i + j) (pad x.2.1 x.1.w) (nmOf L x.1 x.2.1) b[j]!.2) → P τ
  | [], _, _, _, _, _, h, _, _, u, _, e => by cases e; exact ⟨by simpa [chain] using h, fun τ _ => u.2 τ⟩
  | ⟨r, m, nn⟩ :: l, s, st, a, i, P, h, n, e, u, b, x => by
    have kp := k_pos r
    simp only [List.map_cons, List.sum_cons] at n e u
    have lk := blks_lk (lane := lane) L r s m nn
    obtain ⟨h, t⟩ := walk_in g _ _ _ lk.1 h
    rw [lk.2.1] at t
    rw [chP] at x; dsimp only at x h t; split at x; swap; · cases x
    rename_i lo; rw [if_pos lo] at h
    replace x := Option.map_eq_some_iff.1 x; obtain ⟨b, x, rfl⟩ := x
    obtain ⟨c, bl, z⟩ := List.exists_cons_of_length_pos (l := r.blks lane s m nn) (by simp [Rs.blks]; omega)
    have z' := z
    rw [Rs.blks, show 2 * r.k = 2 * r.k - 1 + 1 by omega, List.range_succ_eq_map, List.map_cons, List.cons.injEq] at z'
    have q := pos_tw (G := G) (L := L) bl c ⟨st, {}⟩ (unf L s1 false st) [] ((if_congr (by rw [← z'.1, ← UInt64.toNat_inj, tg_nat, tg_nat]; split <;> omega) rfl rfl).trans e)
      (by simp only [← z'.2, List.forall_mem_map, List.mem_range, ne_eq, ← UInt64.toNat_inj, tg_nat]; omega) (by simp [← z'.2]; omega) (z ▸ lk.2.1)
    rw [← z, ← t, Pos.fin, if_pos lo] at q
    have := chain_in g l _ _ _ _ _ (sqz_in _ _ h) (by omega) ((if_neg (by omega)).trans q) (q ▸ g.all dead_safe _ _ _) b x
    refine ⟨by simpa using this.1, fun τ v => this.2 τ (fun j y w => by simpa [Nat.add_assoc, Nat.add_comm 1] using v (j + 1) y w) ?_⟩
    convert v 0 _ rfl using 1
    · simp only [lk.2.2, List.nil_append, List.map_map, Function.comp_def]; exact flat_eq m (by omega) (by omega)
    · funext j; by_cases y : j < 4 * r.k <;> simp [lk.2.2, nmOf, y]
    · exact congrArg _ (List.map_congr_left fun t y => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 y; exact dif_pos (tag_sq (u.1 r (.head _)) _ _))

theorem rdc_tw : ∀ (l : List Bl) o a n v, rdc n a = some v → rdc (n + l.length) (tw G L l o a) = some (v ++ l.flatMap fun b => [b.2.1, b.2.2])
  | [], _, _, _, _, h => by simpa [tw]
  | b :: l, o, a, n, v, h => by rw [tw, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm, rdc_tw l _ _ (n + 1) _ (by rw [rdc, h]; rfl)]; simp
/-- the class of the digest at height h over column x -/
def ch (f : Bool) (id x h : ℕ) : Cls := if h = 0 then lfc f (x % 2) (1 - id / 256) else (3, h % 2, x >>> h % 2, 1 - id / 256)
theorem climb_in (g : Good S L) {k : D4 → OP β} {id x} (f) (i : id = 0 ∨ id = 256 ∨ id = 512) : ∀ l h a, h + l.length < 256 → In G L (climb lane k id x l h a) →
    ∃ b, In G L (k b) ∧ (climb lane k id x l h a).run G = (k b).run G ∧ down x (h + l.length) (unf L (ch f id x (h + l.length)) f b) = down x h (unf L (ch f id x h) f a)
  | [], _, a, _, u => ⟨a, u, rfl, rfl⟩
  | c :: l, h, a, n, u => by
    rw [List.length_cons] at n
    obtain ⟨b, p, q, r⟩ := climb_in g f i l _ _ (by omega) u.2
    refine ⟨b, p, q, ?_⟩
    have t : t0 (node lane id x h a c).t = 1 - id / 256 := by simp only [t0, node, tgf]; omega
    have e : ∀ p, x >>> h % 2 = p → kid (unf L) (node lane id x h a c) f p = unf L (ch f id x h) f (sd (node lane id x h a c) p) := fun p y => by
      rw [kid, t, ch, y]; simp only [node, tgf]; rw [if_neg (by omega), if_pos trivial]
      exact congrArg (unf L · f _) (ite_congr (by rw [eq_iff_iff]; omega) (fun z => by rw [← y, z]; rfl) fun _ => by rw [show ((id + h + 1) % 4096 + 1) % 2 = h % 2 by omega])
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm, r, show ch f id x (h + 1) = cls (node lane id x h a c).t by rw [cls, t]; simp [ch, node, tgf]; omega,
      at_in g (u.1.resolve_left fun y => by simpa [node, tg_sq] using y.1), mk, down]
    have y := Nat.testBit_eq_decide_div_mod_eq (x := x) (i := h); rw [← Nat.shiftRight_eq_div_pow] at y
    split <;> rename_i z
    · rw [e 1 (of_decide_eq_true (y.symm.trans z))]; simp [sd, node, z]
    · rw [e 0 (by rw [y, decide_eq_true_eq] at z; omega)]; simp [sd, node, z]
def lf (w : ℕ) : Bool := max 1 ((w + 3) / 8) % 2 = 1
def okO (o : Opn) : Prop := (o.id = 0 ∧ o.w ≤ 4000 ∨ (o.id = 256 ∨ o.id = 512) ∧ o.w ≤ 40000) ∧ o.path.length < 256
theorem col_lk {o : Opn} (h : okO o) : ∃ κ, Lk κ (colB lane o.id o.x o.w o.col) ∧ lastc κ (colB lane o.id o.x o.w o.col) = ch (lf o.w) o.id o.x 0 := by
  have h := h.1
  rw [colB, lf]; generalize e : max 1 ((o.w + 3) / 8) = n; generalize pad _ _ = m
  have := lk_map (fun h => (tg lane (if h % 2 = 0 ∧ h + 1 = n then 13 else 2) (o.id + h / 2) o.x (h % 2), d4 m (8 * h + 4), d4 m (8 * h + 8))) (n - 1) 0
    (fun h _ => by simp only [tgf, tg_sq]; split <;> omega) fun h _ => by simp only [wcv, cls, t0, tgf]; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega
  rw [Nat.sub_add_cancel (by omega), ← List.range_eq_range'] at this
  exact ⟨_, this.1, (this.2 _).trans (by simp only [cls, t0, tgf, ch, lfc, decide_eq_true_eq]; split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega)⟩
theorem opens_in (g : Good S L) {f : Bool → β} : ∀ l, (∀ o ∈ l, okO o) → In G L (opens lane (fun b => .ret (f b)) l) → (opens lane (fun b => .ret (f b)) l).run G ≠ f false →
    (opens lane (fun b => .ret (f b)) l).run G = f true ∧ ∀ o ∈ l, tb (unf L (ch (lf o.w) o.id o.x o.path.length) (lf o.w) o.top) o.path.length o.w o.x = some (pad o.col o.w)
  | [], _, _, _ => ⟨rfl, nofun⟩
  | o :: l, ok, h, n => by
    have o1 := ok o (.head _); obtain ⟨κ, l1, l2⟩ := col_lk (lane := lane) o1
    obtain ⟨h, t⟩ := walk_in g _ _ _ l1 h
    rw [l2, ← unf_f (f := lf o.w) (by cases lf o.w <;> simp [ch, lfc])] at t
    obtain ⟨b, p, q, r⟩ := climb_in g (lf o.w) (by have := o1.1; omega) _ _ _ (by have := o1.2; omega) h
    rw [opens, leaf, walk_run, q] at n ⊢
    split at p; swap; · rw [if_neg ‹_›] at n; exact (n rfl).elim
    rw [if_pos ‹_›] at n ⊢; subst b
    refine (opens_in g l (fun x y => ok x (.tail _ y)) p n).imp_right fun y => List.forall_mem_cons.2 ⟨?_, y⟩
    obtain ⟨c, bl, z⟩ := List.exists_cons_of_length_pos (l := colB lane o.id o.x o.w o.col) (by simp [colB])
    have y := congrArg List.length z
    have w := congrArg (List.flatMap fun b => [b.2.1, b.2.2]) z
    rw [colB, List.flatMap_map, show List.flatMap _ _ = _ from pairs (d4 _) 4 _] at w
    simp only [colB, List.length_map, List.length_range, List.length_cons] at y
    rw [Nat.zero_add] at r
    rw [tb, r, down, t, z, tw, y, Nat.add_sub_cancel, ← Nat.zero_add bl.length, rdc_tw _ _ _ _ _ rfl, Option.map_some,
      ← flat_eq o.col (w := o.w) (n := 2 * max 1 ((o.w + 3) / 8) + 1) (N := 8 * max 1 ((o.w + 3) / 8) + 4) (by omega) (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
    exact congrArg (fun l => some (flat l o.w)) (List.cons_eq_cons.2 ⟨by simp [d4, pad], w.symm⟩)
/-- the reading of the windows of round i that fits the shape -/
def pk (s : Sh) (i : ℕ) (t : Tm) : Tm := sel (sel (sel t (i = 0)) (lf (lanes (if i = 0 then s.RD else if i = 1 then s.rE else s.rL)))) ((if i = 0 then s.d else s.d2) % 2 = 1)
theorem HB_pk (s : Sh) : ∀ {l i P}, HB ε l i P → HB ε l i fun τ => P (τ.1, fun i j => pk s i (τ.2 i j))
  | [], _, _, h => fun _ => h _
  | _ :: _, i, _, h => fun m nm => (Pr_mono fun _ n k => n ((HB_pk s k).mono fun _ a b => a ⟨b.1, by rw [← b.2.1], b.2.2⟩)).trans (h m fun j => pk s i (nm j))
def raw (s : Sh) (L : Lg) (R : Rec) (a : List (D4 × A)) : Tr := ((ByteVerifier.trOf s L R a).1, fun i => ((msgs s R)[i]?).elim (fun _ => .leaf) fun x => nmOf L x.1 x.2.1)
def trOf (s : Sh) (L : Lg) (R : Rec) (a : List (D4 × A)) : Tr := ((ByteVerifier.trOf s L R a).1, fun i j => pk s i ((raw s L R a).2 i j))
theorem nm_top {s : Sh} {R a i r j} (h : s.rounds[i]? = some r) (l : 4 * j + 4 ≤ r.w) : (trOf s L R a).2 i j = pk s i (tops (unf L) (j % 2) (d4 (trOf s L R a).1.M[i]! (4 * j))) := by
  have := k_pos r
  have k : ∀ (m : Ln) (e), e < 16 * r.k → (pad m (16 * r.k))[e]! = m[e]! := fun m e x => by simp [pad, x, getElem!_def]; cases m[e]? <;> rfl
  simp (disch := omega) [trOf, raw, ByteVerifier.trOf, msgs, h, nmOf, show j < 4 * r.k by omega, d4, k]
/-- sizes that keep the tags of the three trees apart -/
def small (s : Sh) : Prop := 0 < s.d ∧ s.d < 256 ∧ 0 < s.d2 ∧ s.d2 < 256 ∧ s.RD ≤ 4000 ∧ s.rE ≤ 40000 ∧ s.rL ≤ 40000
theorem opd {s : Sh} {R a} (z : small s) (r : range s (trOf s L R a).1 = true)
    (h : ∀ o ∈ ops s R (trOf s L R a).1, tb (unf L (ch (lf o.w) o.id o.x o.path.length) (lf o.w) o.top) o.path.length o.w o.x = some (pad o.col o.w)) : Opd s (trOf s L R a) R.col := by
  simp only [ops, List.forall_mem_append, List.forall_mem_map, List.mem_range, dz, List.length_map, List.length_range, ch, z.1.ne', z.2.2.1.ne', if_false] at h
  have r := rng r
  have y : s.rounds[s.iZ + 1]? = some { w := 4 * s.mt2, n := 2 * s.pL } := by
    rw [Sh.rounds, List.append_assoc, List.append_assoc, List.getElem?_append_right, show s.iZ + 1 - _ = 1 from ?_]; rfl
    all_goals simp [Sh.iZ, Sh.iF, Sh.iC, Sh.iU, Sh.iT, Sh.iH, Sh.iE, Sh.iN]; omega
  have b : ∀ d, (decide (d % 2 = 1)).toNat = d % 2 := fun d => by rcases Nat.mod_two_eq_zero_or_one d with e | e <;> simp [e]
  refine ⟨fun u l => ?_, fun u l => ⟨?_, ?_⟩⟩
  · rw [nm_top (i := 0) rfl (by have := r.1 u l; dsimp only; omega), mul_add, ← h.1.1 u l]; simp [pk, tops, sel_two, b, show ∀ x, (1 + x + 1) % 2 = x % 2 by omega]
  · rw [nm_top (i := 1) rfl (by have := r.2 u l; dsimp only; omega), zero_add, ← h.1.2 u l]; simp [pk, tops, sel_two, b]
  · rw [nm_top y (by have := r.2 u l; dsimp only; omega), zero_add, ← h.2 u l]; simp [pk, tops, sel_two, b, Sh.iZ]
theorem Good.top : ∀ {L}, Good S L → Good (fun _ => True) L
  | [], _ => trivial | _ :: _, g => ⟨g.1.top, g.2.1, g.2.2.1, fun _ => trivial⟩
theorem log_rom (e : 0 ≤ ε) (Adm : D4 → Prop) (img : D4 → Sh) (f : D4 → Tx → Array Ln → ℕ) (P : D4 → Tr → Prop)
    (safe : ∀ c, Adm c → ((img c).lane = lane ∧ small (img c)) ∧ (∀ r ∈ (img c).rounds, r.ok) ∧ ((img c).rounds.map (·.k)).sum ≤ 4096 ∧ HB ε (img c).rounds 0 (P c))
    (W : OP α) {Q : ℕ} (d : W.Dep Q) : Pr (fun G => let L := log W G []
      ¬ (Good (fun _ => True) L ∧ ∀ c R, Adm c → In G L (check (img c) c (f c) R) → (check (img c) c (f c) R).run G = 0 → ∃ a ∈ chP G lane (msgs (img c) R) 0 c, let τ := trOf (img c) L R a
        P c τ ∧ f c τ.1 R.col = 0 ∧ range (img c) τ.1 ∧ Opd (img c) τ R.col)) ≤ Q * (ε + (Q + 5) / 2 / 2 ^ 256) := by
  classical
  let root : D4 → Pos := fun c => if Adm c then ⟨(img c).rounds, 0, 0, [], fun τ => P c (τ.1, fun i j => pk (img c) i (τ.2 i j))⟩ else .dead
  have rs : ∀ c, (root c).Safe ε := fun c => by
    unfold root; split; exacts [⟨(safe c ‹_›).2.1, HB_pk _ (safe c ‹_›).2.2.2⟩, dead_safe]
  have st : ∀ (z : ByteVerifier.In) a, (pos lane root a).Safe ε → (if z.t = tg lane 1 0 0 0 then root z.cv else pos lane root a).Safe ε := fun z a h => by split; exacts [rs _, h]
  refine (Pr_mono fun G n g => n ⟨g.top, fun c R ad i r => ?_⟩).trans (log_good (S := fun t => (pos lane root t).Safe ε) e dead_safe
    (fun z a l r h => (Pr_mono fun c n k => n (by rw [pos]; exact iteInduction (fun _ => dead_safe) fun _ => k)).trans ((st z a h).nx (lane := lane) e [(z.l, l), (z.r, r)]))
    (fun z c a l r n h => by rw [pos]; exact iteInduction (fun _ => dead_safe) fun u => nx_keep (st z a h) _ _ fun y => u ⟨n, y⟩) W d)
  clear n; generalize log W G [] = L at *
  obtain ⟨⟨l, sm⟩, -, n, -⟩ := safe c ad
  have k : root c = ⟨(msgs (img c) R).map (·.1), 0, 0, [], fun τ => P c (τ.1, fun i j => pk (img c) i (τ.2 i j))⟩ := by rw [msgs_fst]; exact if_pos ad
  rw [check, l] at i r; rw [chain_run] at r
  rcases h : chP G lane (msgs (img c) R) 0 c with _ | a <;> rw [h] at r; · cases r
  obtain ⟨u, v⟩ := chain_in g _ _ _ _ 0 _ i (by rw [← msgs_fst _ R, List.map_map] at n; rw [Nat.zero_add]; exact n) k (k ▸ rs c) a h
  simp only [List.reverse_nil, List.nil_append, Option.map_some] at u r
  split at r; swap; · cases r
  rename_i y; replace u := (if_pos y) ▸ u
  have := opens_in g (f := fun ok => if ok then f c _ R.col else 3) _ (by
    simp only [ops, List.forall_mem_append, List.forall_mem_map, okO, dz, List.length_map, List.length_range, lanes]; unfold small at sm; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intros <;> simp <;> omega) u (by rw [r]; simp)
  refine ⟨a, rfl, v (raw _ L R a) fun j x w => ⟨?_, by simp [raw, w], ?_⟩, this.1.symm.trans r, y.2.2, opd sm y.2.2 this.2⟩
  · simp only [raw, ByteVerifier.trOf, Nat.zero_add, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map, w, Option.map_some, Option.getD_some]
    simp only [msgs, List.getElem?_mapIdx, Option.map_eq_some_iff] at w
    obtain ⟨_, -, rfl⟩ := w; exact (pad_pad ..).symm
  · simp only [raw, ByteVerifier.trOf, Nat.zero_add, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map]; cases a[j]? <;> rfl
end CommitFirst.ByteVerifier.TagClasses
#print axioms CommitFirst.ByteVerifier.TagClasses.log_rom
