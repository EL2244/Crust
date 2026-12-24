import Verifier.ProofLayers.HashLogDatabase
/-! Digest trees and the positional forest: what a run opens is in the log, and is unique off collisions. -/
set_option linter.deprecated false
namespace TerminalVerifier
open TowerProofs (Sig pick pick_eq)
variable {B : Lg'}
/-- from the root r, n levels down along the bits of i, lies y -/
inductive Pth (B : Lg') (r : D4) : ℕ → ℕ → D4 → Prop
  | root {i} : Pth B r 0 i r
  | down {n i z c} : Pth B r n (i / 2) c.d → B (z, c) → Pth B r (n + 1) i (if i % 2 = 0 then z.dat.l else z.dat.r)
/-- the blocks of a column at the point x, last first -/
inductive Lf (B : Lg') (x : ℕ) : List Dat → D4 → Prop
  | nil {d} : Lf B x [] d
  | cons {l z c} : Lf B x l z.cv → B (z, c) → z.tag.toNat / 2 ^ 32 = x → Lf B x (z.dat :: l) c.d
theorem Pth.uniq (h : ¬ σ.Col B) {r n i y y'} (a : Pth B r n i y) (b : Pth B r n i y') : y = y' := by
  induction a generalizing y' with
  | root => cases b; rfl
  | down _ m ih => cases b; rename_i m' u; rw [(same h m m' (ih u)).1]
theorem Pth.cl {P r n i y} (a : Pth B r n i y) (h : σ.Named B P () r) : Pth (σ.Reach B P) r n i y ∧ σ.Named B P () y := by
  induction a with
  | root => exact ⟨.root, h⟩
  | down _ m ih => have ⟨u, w⟩ := under m ih.2; exact ⟨.down ih.1 u, w _ (by split <;> simp)⟩
theorem Lf.uniq (h : ¬ σ.Col B) {x x' l l' y y'} (a : Lf B x l y) (b : Lf B x' l' y') (e : y = y') (s : l.length = l'.length) : l = l' ∧ (l ≠ [] → x = x') := by
  induction a generalizing l' y' with
  | nil => cases b; exacts [by simp, by simp at s]
  | cons _ m k ih => cases b with
    | nil => simp at s
    | cons u m' k' => obtain ⟨rfl, rfl⟩ := same h m m' e; exact ⟨by rw [(ih u rfl (by simpa using s)).1], fun _ => k.symm.trans k'⟩
theorem Lf.cl {P x l y} (a : Lf B x l y) (h : σ.Named B P () y) : Lf (σ.Reach B P) x l y := by
  induction a with
  | nil => exact .nil
  | cons _ m k ih => have ⟨u, w⟩ := under m h; exact .cons (ih (w _ (by simp))) u k
theorem Pth.shift {r n i y} (a : Pth B r n i y) (k) : Pth B r n (i + 2 ^ n * k) y := by
  induction a with
  | root => exact .root
  | @down n i _ _ _ m ih => rw [show i % 2 = (i + 2 ^ (n + 1) * k) % 2 by rw [pow_succ', mul_assoc]; omega]; exact .down (by rw [pow_succ', mul_assoc, Nat.add_mul_div_left _ _ two_pos]; exact ih) m
def Dn (B : Lg') (r : D4) (n : ℕ) (y : D4) : Prop := ∃ i < 2 ^ n, Pth B r n i y
def Kid (B : Lg') (e a : D4) : Prop := ∃ z c, B (z, c) ∧ c.d = e ∧ (a = z.dat.l ∨ a = z.dat.r)
theorem Dn.step {r n y w} (a : Dn B r n y) (k : Kid B y w) : Dn B r (n + 1) w := by
  obtain ⟨i, l, a⟩ := a; obtain ⟨z, c, m, rfl, rfl | rfl⟩ := k
  exacts [⟨2 * i, by omega, by simpa using Pth.down (i := 2 * i) (by simpa using a) m⟩,
    ⟨2 * i + 1, by omega, by simpa using Pth.down (i := 2 * i + 1) (by rwa [show (2 * i + 1) / 2 = i by omega]) m⟩]
theorem Dn.trans {r n y m i w} (a : Dn B r n y) (b : Pth B y m i w) : Dn B r (n + m) w := by
  induction b with
  | root => exact a
  | down _ m ih => exact ih.step ⟨_, _, m, rfl, by split <;> simp⟩
theorem top (d) : σ.Named B (fun _ x => x = d) () d := .inl rfl
theorem sub_col (h : ¬ σ.Col B) (d) : ¬ σ.Col (sub B d) := fun x => h (x.mono fun _ => Sig.Reach.mem)
theorem range_all {β} {P : ℕ → β → Prop} {m l} (h : List.Forall₂ P (List.range m) l) (d) : l.length = m ∧ ∀ j < m, P j (l.getD j d) := by
  have e : l.length = m := by simpa using h.length_eq.symm
  refine ⟨e, fun j u => ?_⟩
  simpa [List.getD, e, u] using h.get (i := j) (by simpa) (by omega)
def Top (B : Lg') (h : ℕ) (d : D4) : Prop := ∃ z c, B (z, c) ∧ c.d = d ∧ z.tag.toNat / 256 % 256 = h % 256
theorem tg_nat (y k h j g i) : (tgNode y k h j g i).toNat / 256 % 256 = h % 256 ∧ (tgNode y k h j g i).toNat / 2 ^ 32 = i % 2 ^ 32 := by
  simp only [tgNode, Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
/-- r is the digest tree of p -/
def GT (B : Lg') (p : ByteArray) (r : D4) : Prop := Top B (hgt p.size) r ∧ ∀ i, 96 * i < p.size →
  ∃ g c, B (⟨g, .rd p (96 * i), { l := .rd p (96 * i + 32), r := .rd p (96 * i + 64) }⟩, c) ∧ Pth B r (hgt p.size) i c.d
theorem GT.cl {p r} (a : GT B p r) : GT (sub B r) p r := ⟨have ⟨z, c, m, e, u⟩ := a.1; ⟨z, c, (under m (.inl e)).1, e, u⟩,
  fun i u => have ⟨g, c, m, v⟩ := a.2 i u; have w := v.cl (top r); ⟨g, c, (under m w.2).1, w.1⟩⟩
theorem hgt_lt {n} (h : n < 2 ^ 64) : hgt n < 256 := by
  have := Nat.log2_lt (n := (n - 1) / 96) (k := 64); rw [hgt]; split <;> omega
/-- two strings under one root agree where both have bytes -/
theorem GT.agree (h : ¬ σ.Col B) {p p' r} (a : GT B p r) (b : GT B p' r) (s : p.size < 2 ^ 64) (s' : p'.size < 2 ^ 64) : ∀ i < min p.size p'.size, by8 p i = by8 p' i := fun i u => by
  obtain ⟨⟨_, _, m, e, t⟩, a⟩ := a; obtain ⟨⟨_, _, m', e', t'⟩, b⟩ := b; cases (same h m m' (e.trans e'.symm)).1
  have s : hgt p'.size = hgt p.size := by have := hgt_lt s; have := hgt_lt s'; omega
  obtain ⟨g, c, m, v⟩ := a (i / 96) (by omega); obtain ⟨g', c', m', v'⟩ := b (i / 96) (by omega)
  have := (same h m m' (v.uniq h (s ▸ v'))).1; simp only [D4.rd, In.mk.injEq, Dat.mk.injEq, D4.mk.injEq, add_assoc, Nat.reduceAdd] at this
  rw [show i = 96 * (i / 96) + 8 * (i / 8 % 12) + i % 8 by omega]; refine u64_inj ?_ _ (by omega); have l : i / 8 % 12 < 12 := by omega
  generalize i / 8 % 12 = k at *; generalize u64 = f at this ⊢; casesm* _ ∧ _; interval_cases k <;> assumption
theorem rise_d (k) : ∀ f h t, Mute B (rise k f (h + 1) t) fun r => t.length ≤ 2 ^ f → ∀ i < t.length, Pth B r f i (t.getD i {}) ∧ (Top B h (t.getD i {}) → Top B (h + f) r)
  | 0, _, t => Mute.pure fun u i v => by obtain rfl : i = 0 := by omega
                                         cases t <;> exact ⟨.root, id⟩
  | f + 1, h, t => (Mute.mapM (fun _ => hash_d _ _ _ _ _ _) _).bind fun l x => (rise_d k f _ l).imp fun r y u i v => by
    obtain ⟨e, x⟩ := range_all x {}; simp only [List.size_toArray] at e x
    obtain ⟨g, c, m, w⟩ := x (i / 2) (by omega); have y := y (by omega) (i / 2) (by omega)
    refine ⟨?_, fun _ => by have := y.2 ⟨_, _, m, w, (tg_nat ..).1⟩; rwa [Nat.add_right_comm] at this⟩
    convert Pth.down (w ▸ y.1) m; split <;> simp <;> congr 2 <;> omega
theorem gtree_d (k p) : Mute B (gtree k p) (GT B p) := (Mute.mapM (fun _ => hash_d _ _ _ _ _ _) _).bind fun l x => (rise_d k _ 0 l).imp fun r y => by
  obtain ⟨e, x⟩ := range_all x {}; have y := y (by rw [e, hgt]; split; exacts [by omega, Nat.lt_log2_self])
  exact ⟨have ⟨_, _, m, w⟩ := x 0 (by omega); by simpa using (y 0 (by omega)).2 ⟨_, _, m, w, (tg_nat ..).1⟩,
    fun i v => have ⟨_, c, m, w⟩ := x i (by omega); ⟨_, c, m, w ▸ (y i (by omega)).1⟩⟩
theorem nameTree_d (k p i) : Does B (nameTree k p i) fun l _ => ∃ m : Dat, l = [.nam m] ∧ GT B p m.l ∧ m.r.b = i.toUInt64 % 4294967296 :=
  (gtree_d k p).bind fun _ x => (name_d _ _ _ _).mono fun _ _ ⟨m, a, b, c⟩ => ⟨m, a, b ▸ x, c⟩
theorem leaf_d (x) : ∀ l j o, Mute B (leaf x j o l) fun y => ∀ l0, Lf B (x % 2 ^ 32) l0 o → Lf B (x % 2 ^ 32) (l.reverse ++ l0) y
  | [], _, _ => Mute.pure fun _ => id
  | m :: l, _, _ => (hash_d _ _ _ _ _ _).bind fun _ ⟨_, _, u, e⟩ => (leaf_d x l _ _).imp fun _ y l0 v => by simpa using y _ (e ▸ Lf.cons (by exact v) u (tg_nat ..).2)
def Up (B : Lg') (e a : ℕ × D4) : Prop := e.1 = a.1 / 2 ∧ ∃ z c, B (z, c) ∧ c.d = e.2 ∧ a.2 = if a.1 % 2 = 0 then z.dat.l else z.dat.r
theorem node_d (h x l r) : Mute B (node h x l r) fun e => ∀ a : ℕ × D4, a.1 / 2 = x / 2 → a.2 = (if a.1 % 2 = 0 then l else r) → Up B e a :=
  .map ((hash_d _ _ _ _ _ _).imp fun _ ⟨_, _, u, e⟩ _ v w => ⟨v.symm, _, _, u, e, w⟩)
theorem sib_d (h a) : Mute B (sib h a) (Up B · a) := (getB_d _).bind fun _ _ => by
  dsimp only; split <;> exact (node_d _ _ _ _).imp fun _ y => y a rfl (by simp [*])
theorem up_d (h l) : Mute B (up h l) fun l' => ∀ a ∈ l, ∃ e ∈ l', Up B e a := by
  fun_induction up h l with
  | case1 => exact Mute.pure nofun
  | case2 a => exact (sib_d h a).bind fun _ u => Mute.pure (by simpa)
  | case3 a b l c ih =>
    refine (node_d _ _ _ _).bind fun e u => ih.bind fun l' v => Mute.pure ?_
    simp only [List.forall_mem_cons]
    exact ⟨⟨e, by simp, u a rfl (by simp [c.1])⟩, ⟨e, by simp, u b (by omega) (if_neg (by omega)).symm⟩, fun a m => (v a m).imp fun _ => .imp_left (.tail _)⟩
  | case4 a b l c ih =>
    exact (sib_d h a).bind fun e u => ih.bind fun l' v => Mute.pure (List.forall_mem_cons.2 ⟨⟨e, by simp, u⟩, fun a m => (v a m).imp fun _ => .imp_left (.tail _)⟩)
theorem ups_d : ∀ n h l, Mute B (ups n h l) fun l' => ∀ a ∈ l, ∃ e ∈ l', Pth B e.2 n a.1 a.2
  | 0, _, _ => Mute.pure fun a m => ⟨a, m, .root⟩
  | n + 1, _, l => (up_d _ l).bind fun l1 u => (ups_d n _ l1).imp fun _ v a m =>
    have ⟨e, x, y, _, _, b, c, d⟩ := u a m; (v e x).imp fun _ => .imp_right fun w => d ▸ .down (c ▸ y ▸ w) b
theorem rootOf_d (t lf i) : Mute B (rootOf t lf i) fun r => ∀ a ∈ lf, a.1 / 2 ^ t.d = i → Pth B r t.d a.1 a.2 := (ups_d _ _ _).bind fun l u => by
  have u := fun a m (e : a.1 / 2 ^ t.d = i) => u a (List.mem_filter.2 ⟨m, decide_eq_true e⟩)
  split
  exacts [.map ((getB_d _).imp fun _ _ a m e => by simpa using u a m e), Mute.pure fun a m e => by simpa using u a m e, Mute.throw]
theorem unnat_nat (d : D4) : unnat d.nat = d := by
  have := d.a.toNat_lt; have := d.b.toNat_lt; have := d.c.toNat_lt; have := d.d.toNat_lt; cases d
  simp only [unnat, D4.nat, D4.mk.injEq, ← UInt64.toNat_inj, Nat.toUInt64_eq, UInt64.toNat_ofNat'] at *; omega
theorem grind_d (h z m) : ∀ f t, Mute B (grind h z m f t) fun e => Kid B (unnat e) m.l ∧ Kid B (unnat e) m.r
  | 0, _ => Mute.throw
  | f + 1, _ => (hash_d _ _ _ _ _ _).bind fun d ⟨_, _, u, e⟩ => by
    split; exacts [Mute.pure (by rw [unnat_nat]; exact ⟨⟨_, _, u, e, .inl rfl⟩, _, _, u, e, .inr rfl⟩), grind_d h z m f _]
theorem gap_d (h z s m d) : Mute B (gap h z s m d) fun e => Kid B (unnat e) (unnat d) :=
  (get64_d _).bind fun _ _ => (golomb_d _).bind fun _ _ => (getB_d _).bind fun _ _ => Mute.need.bind fun _ _ => by
    split; exacts [(grind_d _ _ _ _ _).imp fun _ => And.right, (grind_d _ _ _ _ _).imp fun _ => And.left]
theorem gup_d (h z s m) : ∀ l, Mute B (gup h z s m l) fun l' => ∀ a ∈ l, ∃ e ∈ l', Kid B (unnat e) (unnat a)
  | [] => by rw [gup]; exact Mute.pure nofun
  | [d] => by rw [gup]; exact (gap_d _ _ _ _ _).bind fun _ u => Mute.pure (by simpa)
  | d :: e :: l => by
    rw [gup]; refine Mute.bind (P := fun _ => True) (by unfold near; split; exacts [get64_d _, Mute.pure trivial]) fun _ _ => ?_
    split
    · exact (grind_d _ _ _ _ _).bind fun y u => (gup_d h z s m l).bind fun _ v => Mute.pure (List.forall_mem_cons.2
        ⟨⟨y, .head _, u.1⟩, List.forall_mem_cons.2 ⟨⟨y, .head _, u.2⟩, fun a m => (v a m).imp fun _ => .imp_left (.tail _)⟩⟩)
    · exact (gap_d _ _ _ _ _).bind fun y u => (gup_d h z s m (e :: l)).bind fun _ v => Mute.pure (List.forall_mem_cons.2 ⟨⟨y, .head _, u⟩, fun a m => (v a m).imp fun _ => .imp_left (.tail _)⟩)
theorem gups_d (N zb) : ∀ f h l, Mute B (gups N zb f h l) fun l' => ∀ a ∈ l, ∃ e ∈ l', Dn B (unnat e) f (unnat a)
  | 0, _, _ => Mute.pure fun a m => ⟨a, m, 0, one_pos, .root⟩
  | f + 1, _, _ => (gup_d _ _ _ _ _).bind fun l u => (gups_d N zb f _ l).imp fun _ v a m =>
    have ⟨e, x, y⟩ := u a (List.mem_mergeSort.2 m); (v e x).imp fun _ => .imp_right (·.step y)
theorem roots_d (t p lf) : Mute B (roots t p lf) fun rt => rt.length = t.m ∧ ∀ a ∈ lf, a.1 / 2 ^ t.d < t.m → ∃ r ∈ rt, Dn B r t.d a.2 := by
  unfold roots; split
  · refine Mute.need.bind fun _ j => (ups_d _ _ _).bind fun l u => (gups_d _ _ _ _ _).bind fun c v => Mute.need.bind fun _ k =>
      (Mute.mapM (P := fun _ _ => True) (fun _ => .map ((getB_d _).imp fun _ _ => trivial)) _).bind fun w s => Mute.need.bind fun _ _ => Mute.pure ⟨?_, fun a m _ => ?_⟩
    · have := s.length_eq; have := of_decide_eq_true k; simp only [List.length_map, List.length_mergeSort, List.length_append, List.length_range] at *; omega
    obtain ⟨e, x, y⟩ := u a m; obtain ⟨r, x, z⟩ := v _ (List.mem_map_of_mem x); have := of_decide_eq_true j; rw [unnat_nat] at z
    exact ⟨_, List.mem_map_of_mem (List.mem_mergeSort.2 (List.mem_append_left _ x)), by have := z.trans y; rwa [Nat.sub_add_cancel (by omega)] at this⟩
  · refine (Mute.mapM (rootOf_d t lf) _).imp fun rt u => have ⟨s, u⟩ := range_all u {}; ⟨s, fun a m j => ⟨rt.getD (a.1 / 2 ^ t.d) {}, by simp [s, j], ?_⟩⟩
    have := Dn.trans ⟨0, one_pos, .root⟩ (u _ j a m rfl); rwa [zero_add] at this
theorem places_d (n m) : ∀ q a, Mute B (places n m q a) fun l => l.length = q ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, a ≤ x ∧ x < n
  | 0, _ => Mute.pure (by simp)
  | q + 1, a => (golomb_d m).bind fun _ _ => Mute.need.bind fun _ u => (places_d n m q _).bind fun l v => Mute.pure
    ⟨by simp [v.1], .cons (fun x y => (v.2.2 x y).1) v.2.1, List.forall_mem_cons.2 ⟨⟨by omega, of_decide_eq_true u⟩, fun x y => by have := v.2.2 x y; omega⟩⟩
theorem names_d (k h) (i : ℕ → UInt64) : ∀ l : List (D4 × ℕ), Does B (l.forM fun e => name e.1 k h (i e.2)) fun v _ => ∃ ms : List Dat, v = ms.map .nam ∧ ms.map (·.l) = l.map (·.1)
  | [] => (Mute.pure (P := fun _ => True) trivial).mono fun _ _ x => ⟨[], x.1, rfl⟩
  | e :: l => fun _ _ _ _ r => by
    replace r := (name_d _ _ _ _).step r; obtain ⟨_, _, _, rfl, ⟨m, rfl, u, -⟩, r⟩ := r; obtain ⟨x, ms, rfl, v⟩ := names_d k h i l _ _ _ _ r
    exact ⟨x, m :: ms, rfl, by simp [u, v]⟩
theorem bits_lt (b p k) (h : k < 64) : (bits b p k).toNat < 2 ^ k := by
  rw [bits, low, if_pos h, UInt64.toNat_and]; refine Nat.and_lt_two_pow _ ?_
  interval_cases k <;> decide
def Col (L r : ℕ) (c : Array UInt64) : Prop := c.size = r ∧ ∀ v ∈ c, v.toNat < 2 ^ L
theorem planes_inj {L r a b} (h : L ≤ 32) (u : Col L r a) (v : Col L r b) (e : planes L a = planes L b) : a = b := by
  have s : b.size = a.size := v.1.trans u.1.symm
  refine Array.ext s.symm fun i x y => ?_
  have k : ∀ t < (L + 7) / 8, a[i].toNat / 2 ^ (8 * t) % 256 = b[i].toNat / 2 ^ (8 * t) % 256 := fun t w => by
    generalize n : (L + 7) / 8 = N at w
    obtain ⟨m, hm⟩ : ∃ m, m = min 64 (a.size - 64 * (i / 64)) := ⟨_, rfl⟩
    have h1 : i % 64 < m := by omega
    have h2 : i % 64 + m * t < m * N := by nlinarith
    have h3 : i % 64 + m * t < 64 * N := by have : m ≤ 64 := by omega
                                            nlinarith
    have h4 : 64 * N * (i / 64) + (i % 64 + m * t) < N * a.size := by have : 64 * (i / 64) + m ≤ a.size := by omega
                                                                      nlinarith
    have := congrArg (fun p : ByteArray => (p.data[64 * N * (i / 64) + (i % 64 + m * t)]?).map (·.toNat)) e
    have d : 8 * t % 64 = 8 * t := by omega
    simpa [planes, n, s, h4, Nat.mul_add_div (show 0 < 64 * N by omega), Nat.div_eq_of_lt h3, Nat.mod_eq_of_lt h3, ← hm, Nat.add_mul_div_left _ _ (show 0 < m by omega),
      Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, Nat.div_add_mod, x, y, Nat.shiftRight_eq_div_pow, d] using this
  have p := (u.2 _ (Array.getElem_mem x)).trans_le (Nat.pow_le_pow_right two_pos (show L ≤ 8 * ((L + 7) / 8) by omega))
  have q := (v.2 _ (Array.getElem_mem y)).trans_le (Nat.pow_le_pow_right two_pos (show L ≤ 8 * ((L + 7) / 8) by omega))
  have : (L + 7) / 8 ≤ 4 := by omega
  have := k 0; have := k 1; have := k 2; have := k 3; rw [← UInt64.toNat_inj]
  generalize (L + 7) / 8 = N at *; interval_cases N <;> omega
def Slot (d L r : ℕ) (nm : List Nm) (s : ℕ) (c : ℕ × Array UInt64) : Prop :=
  Col L r c.2 ∧ ∃ e ∈ nm[s / 2 ^ d]?, ∃ y, Pth e.2 e.1.l d s y ∧ Lf e.2 c.1 (blocks88 (planes L c.2)).reverse y
/-- the table under the named roots: slot ↦ (point, column) -/
noncomputable def tab (d L r : ℕ) (nm : List Nm) (s : ℕ) : Option (ℕ × Array UInt64) := pick (Slot d L r nm s)
theorem commit_r (h : ¬ σ.Col B) {t : Forest} {L r q c l a c'} (ar : t.ar = 2) (hL : L ≤ 32) (R : Run B (commitFin t L r q) c l a c') :
    c' = c ∧ ∃ y, ∃ ms : List Dat, l = .draw y :: ms.map .nam ∧ a.1.size = q ∧ a.2.size = q ∧ a.1.toList.Pairwise (· < ·) ∧
      ∀ e ∈ a.1.toList.zip a.2.toList, e.1 < t.n ∧ ∃ s < t.n, tab t.d L r (ms.map (nmOf B)) s = some e := by
  have g := of_decide_eq_true R.need.1
  replace R := (chal_d _ _ _).step R.need.2; obtain ⟨_, _, _, rfl, ⟨y, rfl, -⟩, R⟩ := R
  obtain ⟨pos, p, R⟩ := (places_d _ _ _ _).step R
  obtain ⟨col, k, R⟩ := (Mute.mapM (P := fun _ => Col L r) (fun _ => (getS_d r L).imp fun _ ⟨b, e⟩ => e ▸ ⟨by simp, by
    simp only [Array.mem_map]; rintro _ ⟨_, _, rfl⟩; exact bits_lt _ _ _ (by omega)⟩) _).step R
  obtain ⟨lf, f, R⟩ := (Mute.mapM (P := fun e a => a.1 = e.1 ∧ Lf B (e.1 % 2 ^ 32) (blocks88 (planes L e.2)).reverse a.2)
    (fun _ => .map ((leaf_d _ _ _ _).imp fun _ u => ⟨rfl, by simpa using u [] .nil⟩)) _).step R.get
  obtain ⟨rt, ⟨s, u⟩, R⟩ := (roots_d _ _ _).step R.lp
  obtain ⟨_, _, _, rfl, ⟨ms, rfl, v⟩, R9⟩ := (names_d _ _ (fun i => (i * (1 - c.par.ly[c.ly]!.i "gst")).toUInt64) _).step R
  obtain ⟨rfl, rfl, rfl⟩ := R9.pure
  refine ⟨rfl, y, ms, by simp, p.1, k.length_eq.symm.trans p.1, p.2.1, fun e m => ?_⟩
  have n := (p.2.2 _ (List.of_mem_zip m).1).2; have ce := List.forall₂_zip k m
  obtain ⟨a, ma, a1, a2⟩ : ∃ a ∈ lf, a.1 = e.1 ∧ Lf B (e.1 % 2 ^ 32) (blocks88 (planes L e.2)).reverse a.2 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; exact ⟨_, List.getElem_mem _, f.get hi (f.length_eq ▸ hi)⟩
  rw [Nat.mod_eq_of_lt (by omega)] at a2; rw [List.zipIdx_map_fst] at v; subst v; rw [List.length_map] at s
  have N : t.n = 2 ^ t.d * t.m := by rw [Forest.n, ar, mul_comm]
  obtain ⟨_, x, i, li, w⟩ := u a ma (Nat.div_lt_of_lt_mul (by omega)); obtain ⟨_, x2, rfl⟩ := List.mem_map.1 x; obtain ⟨j, lj, rfl⟩ := List.getElem_of_mem x2
  have w := (w.shift j).cl (top _)
  have z : (ms.map (nmOf B))[(i + 2 ^ t.d * j) / 2 ^ t.d]? = some (nmOf B ms[j]) := by simp [Nat.add_mul_div_left, Nat.div_eq_of_lt li, lj]
  refine ⟨n, _, by have := Nat.mul_le_mul_left (2 ^ t.d) (show j + 1 ≤ t.m by omega); rw [mul_add] at this; omega,
    pick_eq ⟨ce, _, z, _, w.1, a2.cl w.2⟩ fun b ⟨cb, _, z', y, w1, w2⟩ => ?_⟩
  cases z.symm.trans z'
  have sz : ∀ {b}, Col L r b → (planes L b).size = (L + 7) / 8 * r := fun x => by simp [planes, ByteArray.size, x.1]
  have := w2.uniq (sub_col h _) (a2.cl w.2) (w1.uniq (sub_col h _) w.1) (by simp [blocks88, sz cb, sz ce])
  exact Prod.ext (this.2 (by simp [blocks88, sz cb]; omega)) (planes_inj hL cb ce (blocks_inj ((sz cb).trans (sz ce).symm) (List.reverse_injective this.1)))
end TerminalVerifier
#print axioms TerminalVerifier.commit_r
