import Proofs.StampGives
import Proofs.AuthInvariant
/-! One invariant a type of object. -/
namespace PrimeDesign
variable (c : Cfg) {Hi : Hist} (E : Env) (C : Ev → Prop) (B : List Blk) (At : W → Nat → Nat → Prop) (Inv : Hi.Ob → Prop)
def Lin (cm mk : W) (e0 e : Nat) (a : W) : Prop := ∀ l e', At a l e' → e = e' ∧ (∃ t, t < l ∧ c.ep t = e0 ∧ Filed B t cm) ∧ Clear c E C B mk e0 e
def DRoot (a : W) (z : Line × W) : Prop := ∃ r p sw, Ok E C z.1.toAct.rk r ∧ Ok E C z.1.pair p ∧
  (∃ t, Ok E C (dRoot r t (turn sw p)) z.2 ∧ (z.1.spend ∨ z.1.o.psi = t ∧ z.1.pad = [z.1.o.rcm, z.1.o.pk, num z.1.o.v, r])) ∧
  (z.1.spend → ∀ l e', At a l e' → z.1.e = e' ∧ Src c E C B z.1 l)
def Line.val (y : Line) : Int := if y.spend then (y.o.v : Int) else -(y.o.v : Int)
def net (zs : List (Line × W)) : Int := (zs.map (·.1.val)).sum
def Fee (cap : Note) (au : W) (fee : Nat) (vb : Int) (f : W) : Prop := ∃ fcw e n chg, (∃ em fm, (e ≤ em ∧ fee ≤ fm) ∧ Ok E C (cap.fcw au em fm) fcw) ∧
  (e < 2 ^ 32 ∧ Ok E C (cap.change fee e) n ∧ Ok E C n.cm chg) ∧
  fee ≤ cap.v ∧ cap.v ≤ MAX ∧ vb.natAbs ≤ MAX ∧ Ok E C (fRoot fcw fee chg vb e cap.psi) f
def BunO (a last : W) (O : List W → Prop) : Prop := ∃ zs cap au fee vb f as, (∀ z ∈ zs, DRoot c E C B At a z) ∧ Fee E C cap au fee vb f ∧
  BitVec.ofInt 72 (net zs) = .ofInt 72 (vb + cap.v) ∧ Done E C last as ∧ O (f :: zs.map (·.2) ++ as)
abbrev Bun (a last A : W) : Prop := BunO c E C B At a last (Opens c E C A)
/-- A header with a set; O says what the set holds. -/
def Con : Obj Hi → (List W → Prop) → Prop
  | .act a n _, O => ∃ zs, (∀ z ∈ zs, DRoot c E C B At a z) ∧ O (zs.map (·.2)) ∧ n = .ofInt 72 (net zs)
  | .bun a last _, O => BunO c E C B At a last O
  | .stamp a _, O => ∃ ws, O ws ∧ ∀ w ∈ ws, ∃ A last, Hs E C .wd [A] w ∧ Bun c E C B At a last A
  | .auths s o _, O => AuthsO E C s o O
  | _, _ => False
def Base : Obj Hi → Prop
  | .hist o => Inv o
  | .seg lo es en hi s => ∃ xs, Ok E C (seq es xs) s ∧ es + xs.length = en ∧ ∀ l e', At hi l e' → e' = en ∧ At lo l es ∧
      ∀ i x, xs[i]? = some x → ∀ t, c.ep t = es + i → ¬ Filed B t x
  | _ => False
inductive RI : W → Prop
  | zero : RI 0
  | leaf {o w} : Base c E C B At Inv o → Ok E C o.leaf w → RI w
  | node {x y t} : RI x → RI y → Hs E C .rn [x, y] t → RI t
def Plain : Obj Hi → Prop
  | .hist o => Inv o
  | .seg lo es en hi s => Base c E C B At Inv (.seg lo es en hi s)
  | .range r => RI c E C B At Inv r
  | .secret cm pk v mk => ∃ psi rcm ak nk, Sec E C ⟨pk, v, psi, rcm⟩ ak nk cm mk
  | .clearHd cm lo es en hi => ∃ o ak nk mk, Sec E C o ak nk cm mk ∧ ∀ l e', At hi l e' → e' = en ∧ At lo l es ∧ Clear c E C B mk es en
  | .liveHd cm e a => ∃ o ak nk e0 mk, Sec E C o ak nk cm mk ∧ Lin c E C B At cm mk e0 e a
  | .sph cm n0 n1 a pk v => ∃ psi rcm ak nk e0 mk e, Sec E C ⟨pk, v, psi, rcm⟩ ak nk cm mk ∧ Lin c E C B At cm mk e0 e a ∧ e < c.emax ∧
      Ok E C (nf mk e) n0 ∧ Ok E C (nf mk (e + 1)) n1
  | .ouh _ _ v => v ≤ MAX
  | .act a n A => ∃ zs, (∀ z ∈ zs, DRoot c E C B At a z) ∧ Opens c E C A (zs.map (·.2)) ∧ n = .ofInt 72 (net zs)
  | .bun a last A => Bun c E C B At a last A
  | .stamp a Y => ∃ ws, Opens c E C Y ws ∧ ∀ w ∈ ws, ∃ A last, Hs E C .wd [A] w ∧ Bun c E C B At a last A
  | .auths s o A => AuthsO E C s o (Opens c E C A)
  | _ => False
def OInv : Obj Hi → Prop
  | .loose o ps => Con c E C B At o (Sums c E C ps)
  | o => Plain c E C B At Inv o
variable {c E C B At Inv}
theorem Sums.split {p l} (h1 : Sums c E C p l) (j : Nat) : ∃ a b, Sums c E C (p.take j) a ∧ Sums c E C (p.drop j) b ∧ (a ++ b).Perm l :=
  Sums.cut ((List.take_append_drop j p).symm ▸ h1)
theorem sum_opens (G : Good E C) (hc : c.Ok) {x : Sets} {a b : W} {l m : List W} {u : Unit} (h1 : Ok E C (x.sum c a b) u) (ha : Opens c E C a l)
    (hb : Opens c E C b m) : Opens c E C x.A (l ++ m) := by
  obtain ⟨p, q⟩ := same_ok G h1
  simp only [lst, List.flatMap_cons, List.flatMap_nil, Part.mem, List.append_nil] at p q
  exact ⟨_, q _ _ (by simp), p.symm.trans ((ha.mem G hc (q _ _ (by simp))).append (hb.mem G hc (q _ _ (by simp))))⟩
theorem add_opens (G : Good E C) (hc : c.Ok) {x : Sets} {a : W} {l ws : List W} {u : Unit} (h1 : Ok E C (x.add c a ws) u) (h0 : 0 ∉ ws) (ha : Opens c E C a l) :
    Opens c E C x.A (ws ++ l) := by
  obtain ⟨p, q⟩ := ((Sums.set ha).append (.words h0)).same G hc h1
  rw [List.flatMap_singleton] at p
  exact ⟨_, q _ _ List.mem_cons_self, p.symm.trans List.perm_append_comm⟩
theorem kid_inv {l : Option (Obj Hi)} {k : Option Hi.Ob} (hl : ∀ x ∈ l, OInv c E C B At Inv x) (h1 : Ok E C (kid l) k) : ∀ x ∈ k, Inv x := by
  unfold kid at h1; split at h1
  · cases ok_pure.mp h1; simp
  · cases ok_pure.mp h1; intro x hx; cases hx; exact hl _ rfl
  · exact (ok_fail.mp h1).elim
theorem DRoot.move {a a' : W} {z : Line × W} (hm : ∀ l e, At a' l e → At a l e) (h1 : DRoot c E C B At a z) : DRoot c E C B At a' z := by
  obtain ⟨r, p, sw, h2, h3, h4, h5⟩ := h1; exact ⟨r, p, sw, h2, h3, h4, fun s l e h6 => h5 s l e (hm l e h6)⟩
theorem Bun.move {a a' z A : W} (hm : ∀ l e, At a' l e → At a l e) (h1 : Bun c E C B At a z A) : Bun c E C B At a' z A := by
  obtain ⟨zs, cap, au, fee, vb, f, as, h2, h3⟩ := h1; exact ⟨zs, cap, au, fee, vb, f, as, fun z hz => (h2 z hz).move hm, h3⟩
theorem all2_get {α β : Type} {R : α → β → Prop} : ∀ {l : List α} {m : List β}, All2 R l m → ∀ (i : Nat) a, l[i]? = some a → ∃ b, m[i]? = some b ∧ R a b
  | _, _, .nil, _, _, h1 => by simp at h1
  | _, _, .cons h1 _, 0, _, h2 => by cases h2; exact ⟨_, rfl, h1⟩
  | _, _, .cons _ h1, i + 1, a, h2 => all2_get h1 i a h2
theorem emax_lt' (c : Cfg) : c.emax < 2 ^ 32 := by
  have : 2 ^ (32 - c.lgE) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.two_pow_pos (32 - c.lgE)
  unfold Cfg.emax; omega
theorem get_append {α : Type} {l m : List α} {i : Nat} {x : α} (h1 : (l ++ m)[i]? = some x) : l[i]? = some x ∨ ∃ j, i = l.length + j ∧ m[j]? = some x := by
  rw [List.getElem?_append] at h1; split at h1
  · exact .inl h1
  · exact .inr ⟨i - l.length, by omega, h1⟩
theorem spend_line {o : Note} {ak nk cm t mk a n0 n1 theta r d : W} {e0 e : Nat} {sw : Bool} (h4 : Sec E C o ak nk cm mk)
    (h5 : Lin c E C B At cm mk e0 e a) (h6 : e < c.emax) (h7 : Ok E C (nf mk e) n0) (h8 : Ok E C (nf mk (e + 1)) n1) (h2 : Ok E C (rkIn theta cm ak) r)
    (h3 : Ok E C (dRoot r t (turn sw (n0, n1))) d) : DRoot c E C B At a (⟨⟨true, o, theta, ak⟩, nk, e0, e, []⟩, d) := by
  refine ⟨r, _, _, ?_, ?_, ⟨t, h3, .inl rfl⟩, fun _ l e' h9 => ⟨(h5 l e' h9).1, h6, cm, mk, h4, (h5 l e' h9).2⟩⟩
  · simp only [Act.rk, ok_bind, ok_need, ite_true]
    exact ⟨(), h4.v, cm, h4.hcm, h2⟩
  · simp only [Line.pair, ite_true, ok_bind, ok_pure]
    exact ⟨mk, h4.master, _, h7, _, h8, rfl⟩
theorem out_line {o : Note} {cm pad a theta au d r : W} {p : List W} {sw : Bool} (h4 : o.v ≤ MAX) (h5 : Ok E C o.cm cm) (h6 : Hs E C .pad p pad)
    (h7 : p = [o.rcm, o.pk, num o.v, r]) (h2 : Ok E C (rkOut theta o.rcm o.pk o.v au) r) (h3 : Ok E C (dRoot r o.psi (turn sw (cm, pad))) d) :
    DRoot c E C B At a (⟨⟨false, o, theta, au⟩, 0, 0, 0, p⟩, d) := by
  refine ⟨r, _, _, ?_, ?_, ⟨_, h3, .inr ⟨rfl, h7⟩⟩, nofun⟩
  · simp only [Act.rk, ok_bind, ok_need, Bool.false_eq_true, ite_false]
    exact ⟨(), h4, h2⟩
  · simp only [Line.pair, Bool.false_eq_true, ite_false, ok_bind, ok_pure, ok_h]
    exact ⟨_, h5, _, h6, rfl⟩
theorem in_act (G : Good E C) {id n0 n1 a pk v theta ak nk t sw d A} {O : List W → Prop} (hl : Plain c E C B At Inv (.sph id n0 n1 a pk v))
    (h1 : Ok E C (dIn theta ak nk t sw id n0 n1 pk) d) (hO : d ≠ 0 → O [d]) : Con c E C B At (.act (Hi := Hi) a (.ofNat 72 v) A) O := by
  simp only [dIn, ok_bind, ok_need, ok_h] at h1
  obtain ⟨_, hp, _, ⟨rfl, _⟩, r, h2, h3⟩ := h1
  obtain ⟨psi, rcm, ak, nk, e0, mk, e, h5, h6, h7, h8, h9⟩ := hl
  cases (G.hs hp h5.pk).2
  exact ⟨[_], List.forall_mem_singleton.mpr (spend_line h5 h6 h7 h8 h9 h2 h3), hO (G.ne0 (ok_h.mp h3)), by simp [net, Line.val]⟩
theorem out_act (G : Good E C) {rcm pk v theta au t sw a d A} {O : List W → Prop} (h5 : v ≤ MAX)
    (h1 : Ok E C (dOut theta au t sw rcm pk v) d) (hO : d ≠ 0 → O [d]) : Con c E C B At (.act (Hi := Hi) a (-.ofNat 72 v) A) O := by
  simp only [dOut, ok_bind, ok_need, ok_h] at h1
  obtain ⟨r, h2, cm, h6, pad, h7, _, _, h3⟩ := h1
  exact ⟨[_], List.forall_mem_singleton.mpr (out_line (o := ⟨_, _, t, _⟩) h5 h6 h7 rfl h2 h3), hO (G.ne0 (ok_h.mp h3)), by simp [net, Line.val, BitVec.ofInt_neg]⟩
theorem fee_bun (G : Good E C) {o au fee vb e em fm n a f A} {O O' : List W → Prop} (hl : Con c E C B At (.act (Hi := Hi) a n A) O)
    (h1 : Ok E C (dFee c o au fee vb e em fm n) f) (hO : 0 ∉ [f] → ∀ l, O l → O' (f :: l)) : BunO c E C B At a 0 O' := by
  have := emax_lt' c
  simp only [dFee, ok_bind, ok_need] at h1
  obtain ⟨n, hn, chg, h2, _, ⟨h3, h4, h5, h6, _, he, hm⟩, fcw, h7, h8⟩ := h1
  obtain ⟨zs, h10, h11, h12⟩ := hl
  have : fm ≤ o.v := by simp only [Note.fcw, ok_bind, ok_need] at h7; obtain ⟨_, k, _⟩ := h7; exact k.2
  exact ⟨zs, _, _, _, _, f, [], h10, ⟨fcw, _, n, chg, ⟨_, _, ⟨hm, h3⟩, h7⟩, ⟨by omega, hn, h2⟩, by omega, h4, h5, h8⟩, h12.symm.trans h6, .nil,
    by simpa using hO (fun m => G.ne0 (ok_h.mp h8) (List.mem_singleton.mp m).symm) _ h11⟩
theorem act_act {a n n' A A' A''} {O O' Q : List W → Prop} (hl : Con c E C B At (.act (Hi := Hi) a n A) O) (hr : Con c E C B At (.act (Hi := Hi) a n' A') O')
    (hO : ∀ l m, O l → O' m → Q (l ++ m)) : Con c E C B At (.act (Hi := Hi) a (n + n') A'') Q := by
  obtain ⟨zs, h3, h4, rfl⟩ := hl
  obtain ⟨zs', h5, h6, rfl⟩ := hr
  exact ⟨zs ++ zs', fun z hz => (List.mem_append.mp hz).elim (h3 z) (h5 z), List.map_append ▸ hO _ _ h4 h6, by simp [net, BitVec.ofInt_add]⟩
theorem bun_auths (G : Good E C) {a last o} {O O' Q : List W → Prop} (hl : BunO c E C B At a last O) (hr : AuthsO E C 0 o O') (hlt : swap last < swap o)
    (hO : ∀ l m, O l → O' m → Q (l ++ m)) : BunO c E C B At a o Q := by
  obtain ⟨zs, cap, au, fee, vb, f, as, h3, h4, h5, h6, h7⟩ := hl
  obtain ⟨l, h8, h9⟩ := h6.join G hr hlt
  exact ⟨zs, cap, au, fee, vb, f, as ++ l, h3, h4, h5, h9, List.append_assoc .. ▸ hO _ _ h7 h8⟩
theorem Con.mono {o : Obj Hi} {O Q : List W → Prop} (h1 : Con c E C B At o O) (hO : ∀ l, O l → Q l) : Con c E C B At o Q := by
  cases o <;> try exact h1
  · obtain ⟨zs, a, b, d⟩ := h1; exact ⟨zs, a, hO _ b, d⟩
  · obtain ⟨zs, cap, au, fee, vb, f, as, h3, h4, h5, h6, h7⟩ := h1; exact ⟨zs, cap, au, fee, vb, f, as, h3, h4, h5, h6, hO _ h7⟩
  · obtain ⟨ws, a, b⟩ := h1; exact ⟨ws, hO _ a, b⟩
  · obtain ⟨v, m, l, rs, a, b, d⟩ := h1; exact ⟨v, m, l, rs, a, hO _ b, d⟩
theorem named_ok {o : Obj Hi} {y} (h1 : Ok E C o.named y) : (OInv c E C B At Inv o → Con c E C B At o (Opens c E C y.2.1)) ∧
    (∀ A, Con c E C B At o (Opens c E C A) → OInv c E C B At Inv (y.2.2 A)) ∧ (y.1 = .wd → ∃ a Y, o = .stamp a Y) := by
  cases o <;> simp only [Obj.named, ok_pure, ok_fail] at h1 <;> subst h1 <;> refine ⟨id, fun _ => id, fun h => ?_⟩ <;> first | exact ⟨_, _, rfl⟩ | cases h
theorem hd_cases {o : Obj Hi} {w} (h1 : Ok E C o.leaf w) : ∃ y : List Nat × List W, (∀ n ∈ y.1, n < 2 ^ 72) ∧ Hs E C .rl (y.1.map num ++ y.2) w ∧
    (OInv c E C B At Inv o ↔ Base c E C B At Inv o) ∧ ((∃ u, o = .hist u ∧ Ok E C (Hi.head u) y) ∨ ∃ a e f b s, o = .seg a e f b s ∧ y = ([8, e, f], [a, b, s])) := by
  cases o <;> simp only [Obj.leaf, ok_bind, ok_need, ok_h, ok_fail, ok_pure, false_and, exists_false] at h1 <;> obtain ⟨y, h2, _, h3, h5⟩ := h1
  · exact ⟨y, h3, h5, .rfl, .inl ⟨_, rfl, h2⟩⟩
  · exact ⟨_, h3, h5, .rfl, .inr ⟨_, _, _, _, _, rfl, h2.symm⟩⟩
theorem hd_inj (G : Good E C) (Lw : Laws c Hi E C B At Inv) {o o' : Obj Hi} {w} (h1 : Ok E C o.leaf w) (h2 : Ok E C o'.leaf w) : o = o' := by
  obtain ⟨y, a1, a2, _, a3⟩ := hd_cases (c := c) (B := B) (At := At) (Inv := Inv) h1
  obtain ⟨y', b1, b2, _, b3⟩ := hd_cases (c := c) (B := B) (At := At) (Inv := Inv) h2
  have e := (G.hs a2 b2).2
  obtain ⟨k1, k2⟩ := head_inj a1 b1 e
  rcases a3 with ⟨u, rfl, a3⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ <;> rcases b3 with ⟨u', rfl, b3⟩ | ⟨_, _, _, _, _, rfl, rfl⟩
  · rw [Lw.head _ _ _ _ a3 b3 a1 b1 e]
  · obtain ⟨k, r, a3, a4⟩ := Lw.kind _ _ a3
    rw [a3] at k1; have := Option.some.inj (k1 nofun nofun); omega
  · obtain ⟨k', r', b3, b4⟩ := Lw.kind _ _ b3
    rw [b3] at k1; have := Option.some.inj (k1 nofun nofun); omega
  · cases k2 rfl; rfl
theorem mark_tag (_ : Laws c Hi E C B At Inv) {o : Obj Hi} {w : W} (h1 : Ok E C o.leaf w) : ∃ t x, Hs E C t x w ∧ t ≠ .rn :=
  let ⟨_, _, h, _⟩ := hd_cases (c := c) (B := B) (At := At) (Inv := Inv) h1; ⟨_, _, h, nofun⟩
theorem mark_base {o : Obj Hi} {w : W} (h1 : Ok E C o.leaf w) : OInv c E C B At Inv o ↔ Base c E C B At Inv o := let ⟨_, _, _, h, _⟩ := hd_cases h1; h
theorem RI.sub (G : Good E C) (Lw : Laws c Hi E C B At Inv) {x y t : W} (k : RI c E C B At Inv t) (h1 : Hs E C .rn [x, y] t) :
    RI c E C B At Inv x ∧ RI c E C B At Inv y := by
  cases k with
  | zero => exact absurd rfl (G.ne0 h1)
  | leaf _ h2 => obtain ⟨_, _, h3, h4⟩ := mark_tag Lw h2; exact absurd (G.hs h3 h1).1 h4
  | node a b h2 => cases (G.hs h1 h2).2; exact ⟨a, b⟩
theorem RI.path (G : Good E C) (Lw : Laws c Hi E C B At Inv) {x j} : ∀ {up : List W} {t}, RI c E C B At Inv t → Ok E C (path .rn x j up) t → RI c E C B At Inv x
  | [], t, k, h1 => ok_pure.mp h1 ▸ k
  | s :: up, t, k, h1 => by
    simp only [PrimeDesign.path, ok_bind, ok_h] at h1
    obtain ⟨w, h2, h3⟩ := h1
    refine RI.path G Lw ?_ h2
    split at h3
    · exact (k.sub G Lw h3).2
    · exact (k.sub G Lw h3).1
theorem RI.opn (G : Good E C) (Lw : Laws c Hi E C B At Inv) {o : Obj Hi} {w : W} (k : RI c E C B At Inv w) (h1 : Ok E C o.leaf w) : OInv c E C B At Inv o := by
  obtain ⟨_, _, h3, h4⟩ := mark_tag Lw h1
  cases k with
  | zero => exact absurd rfl (G.ne0 h3)
  | leaf b h2 => exact (mark_base h1).mpr (hd_inj G Lw h2 h1 ▸ b)
  | node _ _ h2 => exact absurd (G.hs h3 h2).1 h4
end PrimeDesign
