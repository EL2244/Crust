import LatticeNode.Chain
import LatticeNode.Pads
/-! TREE, SEG, NOTE, ACTS, STAMP and the fact-root theorem. -/
set_option linter.deprecated false
namespace LatticeNode
open Polynomial
variable {F : Type} [Field F] {E : Env F}

/-- Side conditions: cn is a non-square; a name is not a node digest (tags differ). -/
structure Hyp (E : Env F) (cn : F) : Prop where
  ns : ¬ IsSquare cn
  name_node : ∀ nm S l, E.Named nm S → ¬ E.Hs .node l nm

def sel4 (b0 b1 : Bool) (c0 c1 c2 c3 : F) : F := if b0 then (if b1 then c3 else c2) else (if b1 then c1 else c0)
/-- a walk from X at side depth k to a leaf word at side depth k' -/
inductive Path (E : Env F) (β : Nat → Bool) (k' : Nat) (nm : F) : Nat → F → Prop
  | stop : Path E β k' nm k' nm
  | down {k X c0 c1 c2 c3} : E.Hs .node [c0, c1, c2, c3] X →
      Path E β k' nm (k + 2) (sel4 (β k) (β (k+1)) c0 c1 c2 c3) → Path E β k' nm k X

def Chain.Leaf (K : Chain E) (cn R : F) (j : Nat) (β : Nat → Bool) (k' : Nat) (p : Prop) (S : F[X]) : Prop :=
  (∀ x, S.eval x = 0 → K.InBase j x K.len) ∧
  (∀ x, K.Simple j x → K.InBase j x K.len → Mt cn x R β k' → p → S.eval x = 0)
def Chain.Good (K : Chain E) (cn R : F) (j d n : Nat) (X : F) : Prop :=
  ∀ β k' nm S, Path E β k' nm d X → E.Named nm S → K.Leaf cn R j β k' (code β d = n) S
def Chain.TG (K : Chain E) (cn R : F) (j d n : Nat) (X Y : F) : Prop :=
  (d % 2 = 1 → K.Good cn R j (d+1) (2*n) X ∧ K.Good cn R j (d+1) (2*n+1) Y) ∧
  (d % 2 = 0 → K.Good cn R j d n X)
/-- output words of Store and TJoin -/
def Comb (E : Env F) (d : Nat) (xl yl xh yh X Y : F) : Prop :=
  (d % 2 = 1 → X = xl ∧ Y = xh) ∧ (d % 2 = 0 → E.Hs .node [xl, yl, xh, yh] X)

/-- the word an arity-1 TJoin writes for the absent side: neither a name nor a node digest -/
def Dead (E : Env F) (z : F) : Prop := (∀ S, ¬ E.Named z S) ∧ ∀ l, ¬ E.Hs .node l z
/-- H_empty (tag x 1) is dead once no name equals it (cross-tag term name/empty) -/
theorem dead_empty {l z} (h : E.Hs (.x 1) l z) (hn : ∀ S, ¬ E.Named z S) : Dead E z :=
  ⟨hn, fun _ h' => by cases (h.inj h').1⟩
theorem Chain.good_zero (K : Chain E) {cn R j d n z} (H : Dead E z) : K.Good cn R j d n z := by
  intro β k' nm S hp hn
  cases hp with
  | stop => exact absurd hn (H.1 S)
  | down h _ => exact absurd h (H.2 _)
theorem Chain.tg_zero (K : Chain E) {cn R j d n z} (H : Dead E z) : K.TG cn R j d n z z :=
  ⟨fun _ => ⟨K.good_zero H, K.good_zero H⟩, fun _ => K.good_zero H⟩
theorem Chain.good_node (K : Chain E) {cn R j d n X c0 c1 c2 c3} (H : Hyp E cn)
    (h : E.Hs .node [c0, c1, c2, c3] X)
    (h0 : K.Good cn R j (d+1+1) (2*(2*n)) c0) (h1 : K.Good cn R j (d+1+1) (2*(2*n)+1) c1)
    (h2 : K.Good cn R j (d+1+1) (2*(2*n+1)) c2) (h3 : K.Good cn R j (d+1+1) (2*(2*n+1)+1) c3) :
    K.Good cn R j d n X := by
  intro β k' nm S hp hn
  cases hp with
  | stop => exact absurd h (H.name_node _ S _ hn)
  | down h' hp =>
    have := (h'.inj h).2
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    have key : ∀ m c, K.Good cn R j (d+1+1) m c → Path E β k' nm (d+2) c →
        (code β d = n → code β (d+1+1) = m) → K.Leaf cn R j β k' (code β d = n) S := by
      intro m c hg hp hi
      have := hg β k' nm S hp hn
      exact ⟨this.1, fun x hs hx hm hc => this.2 x hs hx hm (hi hc)⟩
    cases b0 : β d <;> cases b1 : β (d+1) <;> simp only [sel4, b0, b1] at hp
    · exact key _ _ h0 hp (fun e => by simp [code, e, b0, b1])
    · exact key _ _ h1 hp (fun e => by simp [code, e, b0, b1])
    · exact key _ _ h2 hp (fun e => by simp [code, e, b0, b1])
    · exact key _ _ h3 hp (fun e => by simp [code, e, b0, b1])
theorem Chain.tg_comb (K : Chain E) {cn R j d n xl yl xh yh X Y} (H : Hyp E cn)
    (hl : K.TG cn R j (d+1) (2*n) xl yl) (hh : K.TG cn R j (d+1) (2*n+1) xh yh)
    (hc : Comb E d xl yl xh yh X Y) : K.TG cn R j d n X Y := by
  constructor
  · intro hd
    obtain ⟨rfl, rfl⟩ := hc.1 hd
    exact ⟨hl.2 (by omega), hh.2 (by omega)⟩
  · intro hd
    have a := hl.1 (by omega)
    have b := hh.1 (by omega)
    exact K.good_node H (hc.2 hd) a.1 a.2 b.1 b.2
theorem Chain.good_leaf (K : Chain E) {cn R e a j k d n nm S} (H : Hyp E cn) (hk : K.cl k j)
    (ha : E.Hs .op [e] a) (hn : E.Named nm S) (hc : K.ColAt cn R a (K.side j k) d n S) :
    K.Good cn R j d n nm := by
  intro β k' nm' S' hp hn'
  have hkl := (K.close k j hk).1
  cases hp with
  | down h _ => exact absurd h (H.name_node _ S _ hn)
  | stop =>
    have := E.named_fn _ _ _ hn hn'
    subst this
    obtain ⟨q0, l0, rfl, d0, c0⟩ := hc j k k hk hkl rfl
    have hz : K.rng j 0 q0 = [] := by
      rcases K.sback hk (le_trans l0 hkl) with ⟨_, h⟩ | ⟨_, _, _, _, h, _⟩
      · exact h
      · exact absurd (ha.inj h).1 (by simp)
    have hr : K.rng j 0 k = K.rng j q0 k := by rw [K.rng_app (Nat.zero_le q0) l0, hz]; simp
    constructor
    · intro x hx
      have := lin_root.mp (root_of_dvd d0 hx)
      exact ((K.inBase_iff hkl).mpr (hr ▸ this)).mono hkl
    · intro x hs hx hm hcode
      refine c0 x (fun g => hs ?_) β (hr ▸ (K.inBase_iff hkl).mp (hx.closed hk)) hm hcode
      rw [K.rng_app (Nat.zero_le k) hkl, lin_append, hr]; exact g.mul_right _
theorem Chain.tg_leaf (K : Chain E) {cn R e a j k d n nm S} (H : Hyp E cn) (hk : K.cl k j)
    (ha : E.Hs .op [e] a) (hn : E.Named nm S) (hc : K.ColAt cn R a (K.side j k) d n S) :
    K.TG cn R j d n nm nm :=
  ⟨fun _ => ⟨K.good_leaf H hk ha hn (K.colAt_side (s := false) H.ns hc (Or.inl rfl)),
    K.good_leaf H hk ha hn (K.colAt_side (s := true) H.ns hc (Or.inl rfl))⟩,
   fun _ => K.good_leaf H hk ha hn hc⟩

/-- words: dep, bits, X, Y -/
inductive Tree (E : Env F) (cn e s nx R : F) : F → F → F → F → Prop
  | store {a b bh dep bits P S0 S1 n0 n1 X Y} (d : Nat) : Col E cn e R a b dep bits P → dep = (d : F) → d < 32 →
      SideOf cn P (R + dep) false S0 → SideOf cn P (R + dep) true S1 → E.Named n0 S0 → E.Named n1 S1 →
      E.Hs .op [e] a → E.Hs .ec [s, e, b, bh] nx → Comb E d n0 n0 n1 n1 X Y → Tree E cn e s nx R dep bits X Y
  | join2 {dep bl bh xl yl xh yh X Y} (d π : Nat) : Tree E cn e s nx R dep bl xl yl →
      Tree E cn e s nx R dep bh xh yh → dep - 1 = (d : F) → d < 32 → π < 2^32 →
      bl = 2 * (π : F) → bh = 2 * (π : F) + 1 → Comb E d xl yl xh yh X Y → Tree E cn e s nx R d π X Y
  | joinL {dep bl xl yl X Y z} (d π : Nat) (hz : Dead E z) : Tree E cn e s nx R dep bl xl yl →
      dep - 1 = (d : F) → d < 32 → π < 2^32 → bl = 2 * (π : F) → Comb E d xl yl z z X Y →
      Tree E cn e s nx R d π X Y
  | joinH {dep bh xh yh X Y z} (d π : Nat) (hz : Dead E z) : Tree E cn e s nx R dep bh xh yh →
      dep - 1 = (d : F) → d < 32 → π < 2^32 → bh = 2 * (π : F) + 1 → Comb E d z z xh yh X Y →
      Tree E cn e s nx R d π X Y

def Chain.TreeInv (K : Chain E) (cn e s nx R dep bits X Y : F) : Prop :=
  ∃ d n : Nat, dep = (d : F) ∧ bits = (n : F) ∧ d ≤ 32 ∧ n < 2^d ∧ (∃ l, E.Hs .ec l nx) ∧
    ∀ j k, K.cl k j → nx = K.T (j+1) → s = K.T j ∧ e = (j : F) ∧ K.TG cn R j d n X Y

theorem Chain.TreeInv.read {K : Chain E} {cn e s nx R dep bits X Y} {d m : Nat}
    (h : K.TreeInv cn e s nx R dep bits X Y) (h1 : dep = (d : F)) (hd : d ≤ 32)
    (h2 : bits = (m : F)) (hm : m < 2^34) :
    m < 2^d ∧ (∃ l, E.Hs .ec l nx) ∧
    ∀ j k, K.cl k j → nx = K.T (j+1) → s = K.T j ∧ e = (j : F) ∧ K.TG cn R j d m X Y := by
  obtain ⟨d', n, a1, a2, a3, a4, a5⟩ := h
  have := pow_le32 a3 a4
  have e1 : d' = d := E.cast32 (by omega) (by omega) (a1.symm.trans h1)
  have e2 : n = m := E.cast32 (by omega) (by omega) (a2.symm.trans h2)
  subst e1 e2
  exact ⟨a4, a5⟩

theorem Tree.sound (K : Chain E) {cn e s nx R dep bits X Y} (H : Hyp E cn)
    (h : Tree E cn e s nx R dep bits X Y) : K.TreeInv cn e s nx R dep bits X Y := by
  have up : ∀ {dep : F} {d : Nat}, dep - 1 = (d : F) → dep = ((d + 1 : Nat) : F) := by
    intro dep d h; push_cast; rw [← h]; ring
  induction h with
  | store d hc h1 h2 s0 s1 m0 m1 ho he hcomb =>
    obtain ⟨d', n, a1, a2, a3, a4, a5⟩ := hc.sound K H.ns
    have e1 : d' = d := E.cast32 (by omega) (by omega) (a1.symm.trans h1)
    subst e1
    refine ⟨d', n, a1, a2, a3, a4, ⟨_, he⟩, ?_⟩
    intro j k hk hn
    subst hn
    obtain ⟨_, _, _, he', _⟩ := (K.close k j hk).2.2.1
    have := (he.inj he').2
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, rfl, rfl, _⟩ := this
    exact ⟨rfl, rfl, K.tg_comb H (K.tg_leaf H hk ho m0 (K.colAt_side (s := false) H.ns a5 (a1 ▸ s0)))
      (K.tg_leaf H hk ho m1 (K.colAt_side (s := true) H.ns a5 (a1 ▸ s1))) hcomb⟩
  | join2 d π _ _ h1 h2 h3 h4 h5 hcomb ih1 ih2 =>
    obtain ⟨a1, a2, a3⟩ := ih1.read (m := 2 * π) (up h1) (by omega) (by rw [h4]; push_cast; rfl) (by omega)
    obtain ⟨_, _, b3⟩ := ih2.read (m := 2 * π + 1) (up h1) (by omega) (by rw [h5]; push_cast; rfl) (by omega)
    refine ⟨d, π, rfl, rfl, by omega, by rw [pow_succ] at a1; omega, a2, fun j k hk hn => ?_⟩
    exact ⟨(a3 j k hk hn).1, (a3 j k hk hn).2.1, K.tg_comb H (a3 j k hk hn).2.2 (b3 j k hk hn).2.2 hcomb⟩
  | joinL d π hz _ h1 h2 h3 h4 hcomb ih1 =>
    obtain ⟨a1, a2, a3⟩ := ih1.read (m := 2 * π) (up h1) (by omega) (by rw [h4]; push_cast; rfl) (by omega)
    refine ⟨d, π, rfl, rfl, by omega, by rw [pow_succ] at a1; omega, a2, fun j k hk hn => ?_⟩
    exact ⟨(a3 j k hk hn).1, (a3 j k hk hn).2.1, K.tg_comb H (a3 j k hk hn).2.2 (K.tg_zero hz) hcomb⟩
  | joinH d π hz _ h1 h2 h3 h4 hcomb ih1 =>
    obtain ⟨a1, a2, a3⟩ := ih1.read (m := 2 * π + 1) (up h1) (by omega) (by rw [h4]; push_cast; rfl) (by omega)
    refine ⟨d, π, rfl, rfl, by omega, by rw [pow_succ] at a1; omega, a2, fun j k hk hn => ?_⟩
    exact ⟨(a3 j k hk hn).1, (a3 j k hk hn).2.1, K.tg_comb H (K.tg_zero hz) (a3 j k hk hn).2.2 hcomb⟩

theorem Tree.top (K : Chain E) {cn e s nx R bits X Y} (H : Hyp E cn) (h : Tree E cn e s nx R 0 bits X Y) :
    (∃ l, E.Hs .ec l nx) ∧
    ∀ j k, K.cl k j → nx = K.T (j+1) → s = K.T j ∧ e = (j : F) ∧ K.Good cn R j 0 0 X := by
  obtain ⟨d, n, a1, _, a3, a4, a5, a6⟩ := h.sound K H
  have e1 : d = 0 := E.cast32 (by omega) (by omega) (by simpa using a1.symm)
  subst e1
  have e2 : n = 0 := by simpa using a4
  subst e2
  exact ⟨a5, fun j k hk hn => ⟨(a6 j k hk hn).1, (a6 j k hk hn).2.1, (a6 j k hk hn).2.2.2 rfl⟩⟩

/-- one exclusion test of the segment extension against a whole tree -/
def Excl (E : Env F) (cn e s nx x : F) : Prop :=
  ∃ R bits X Y β k' nm S, Tree E cn e s nx R 0 bits X Y ∧ Path E β k' nm 0 X ∧ E.Named nm S ∧
    Mt cn x R β k' ∧ S.eval x ≠ 0
/-- the inclusion test for an old note (bucket of a tree) or for a note (chunk under the closing word) -/
def Incl (E : Env F) (cn e nx x : F) : Prop :=
  (∃ s R bits X Y β k' nm S, Tree E cn e s nx R 0 bits X Y ∧ Path E β k' nm 0 X ∧ E.Named nm S ∧ S.eval x = 0) ∨
  ∃ s c bh bk r nm S, E.Hs .ec [s, e, c, bh] nx ∧ E.Hs .leaf [bk, r] bh ∧ MPath E nm r ∧ E.Named nm S ∧
    S.eval x = 0
theorem Chain.in_chunk (K : Chain E) {q j nm lh c S x P} (hq : q < P) (hP : P ≤ K.len)
    (ht : K.tick q = .st j nm lh c) (hn : E.Named nm S) (hx : S.eval x = 0) : K.InBase j x P := by
  have := E.named_fn _ _ _ hn (K.linkS q j nm lh c (by omega) ht).2.2
  subst this
  exact ⟨q, nm, lh, c, hq, by omega, ht, lin_root.mp hx⟩
theorem Excl.sound (K : Chain E) {cn e s nx x} (H : Hyp E cn) (h : Excl E cn e s nx x) :
    (∃ l, E.Hs .ec l nx) ∧ ∀ j k, K.cl k j → nx = K.T (j+1) → s = K.T j ∧ e = (j : F) ∧ K.OutW j x := by
  obtain ⟨R, bits, X, Y, β, k', nm, S, h1, h2, h3, h4, h5⟩ := h
  refine ⟨(h1.top K H).1, fun j k hk hn => ?_⟩
  obtain ⟨a, b, c⟩ := (h1.top K H).2 j k hk hn
  exact ⟨a, b, fun hs hx => h5 ((c β k' nm S h2 h3).2 x hs hx h4 rfl)⟩
theorem Incl.sound (K : Chain E) {cn e nx x j k} (H : Hyp E cn) (h : Incl E cn e nx x)
    (hk : K.cl k j) (hn : nx = K.T (j+1)) : K.InBase j x k := by
  rcases h with ⟨s, R, bits, X, Y, β, k', nm, S, h1, h2, h3, h5⟩ | ⟨s, c, bh, bk, r, nm, S, h1, h2, h3, h4, h5⟩
  · exact ((((h1.top K H).2 j k hk hn).2.2 β k' nm S h2 h3).1 x h5).closed hk
  · obtain ⟨hl, _, ⟨bh', bk', r', g1, g2, g3⟩, _⟩ := K.close k j hk
    have := (h1.inj (hn ▸ g1)).2
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨_, _, _, rfl⟩ := this
    have := (h2.inj g2).2
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨_, rfl⟩ := this
    obtain ⟨q, lh, c', hq, ht⟩ := h3.sound H.name_node h4 g3
    exact K.in_chunk hq hl ht h4 h5

/-- words e0, start, mid | e1, next; xs = the values absorbed in the sponge state (ghost) -/
inductive Seg (E : Env F) (cn e0 s0 mid : F) : F → F → List F → Prop
  | init {x} : Excl E cn e0 s0 mid x → Seg E cn e0 s0 mid (e0 + 1) mid [x]
  | ext {e s nx xs x} : Seg E cn e0 s0 mid e s xs → Excl E cn e s nx x →
      Seg E cn e0 s0 mid (e + 1) nx (xs ++ [x])

def All (p : Nat → F → Prop) (g : Nat) (xs : List F) : Prop := ∀ i y, xs[i]? = some y → p (g + i) y
omit [Field F] in
theorem All.snoc {p : Nat → F → Prop} {g xs x} (h : All p g xs) (hx : p (g + xs.length) x) :
    All p g (xs ++ [x]) := by
  intro i y hy
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at hy; exact h i y hy
  · rw [List.getElem?_append_right (by omega)] at hy
    have : i - xs.length = 0 := by
      by_contra hne
      rw [List.getElem?_eq_none (by simp; omega)] at hy; cases hy
    rw [this] at hy
    have e : i = xs.length := by omega
    simp at hy; rw [e, ← hy]; exact hx

theorem Seg.sound (K : Chain E) {cn e0 s0 mid e1 nx xs} (H : Hyp E cn) (h : Seg E cn e0 s0 mid e1 nx xs) :
    (∃ l, E.Hs .ec l nx) ∧ ∀ j k, K.cl k j → nx = K.T (j+1) → ∃ j0 k0, k0 ≤ k ∧ K.cl k0 j0 ∧ j0 ≤ j ∧
      j0 + xs.length = j + 1 ∧ e0 = (j0 : F) ∧ e1 = ((j + 1 : Nat) : F) ∧ s0 = K.T j0 ∧
      mid = K.T (j0+1) ∧ All K.OutW j0 xs := by
  induction h with
  | init hx =>
    refine ⟨(hx.sound K H).1, fun j k hk hn => ?_⟩
    obtain ⟨a, b, c⟩ := (hx.sound K H).2 j k hk hn
    refine ⟨j, k, le_refl _, hk, le_refl _, rfl, b, by rw [b]; push_cast; rfl, a, hn, ?_⟩
    exact All.snoc (xs := []) (fun i y hy => by simp at hy) c
  | ext _ hx ih =>
    refine ⟨(hx.sound K H).1, fun j k hk hn => ?_⟩
    obtain ⟨a, b, c⟩ := (hx.sound K H).2 j k hk hn
    obtain ⟨⟨l, hl⟩, ih⟩ := ih
    obtain ⟨k', j', h1, rfl, h3, _⟩ := K.tback hk (a ▸ hl)
    obtain ⟨j0, k0, b1, b2, b3, b4, b5, _, b7, b8, b9⟩ := ih j' k' h3 a
    exact ⟨j0, k0, by omega, b2, by omega, by simp; omega, b5, by rw [b]; push_cast; rfl, b7, b8,
      b9.snoc (b4 ▸ c)⟩

/-- sponge input: values sit at their index mod 4, the last block is zero padded -/
def enc (g : Nat) (l : List F) : List F :=
  List.replicate (g % 4) 0 ++ l ++ List.replicate (3 - (g + l.length + 3) % 4) 0
theorem enc_inj {g} {l m : List F} (h : enc g l = enc g m) (hl : l.length = m.length) : l = m := by
  unfold enc at h; rw [hl] at h
  exact List.append_cancel_left (List.append_cancel_right h)

/-- words ok, e, anc, tch, te; ghost g (first index of the running segment), ys (values absorbed) -/
inductive NoteD (E : Env F) (cn cm mk e0 : F) : Bool → F → F → F → F → Nat → List F → Prop
  | old {s mid te nx xs tch} (g : Nat) : Seg E cn e0 s mid te nx xs → Incl E cn e0 mid cm →
      e0 = (g : F) → g < 2^32 → E.Hs .ch (enc g xs) tch → NoteD E cn cm mk e0 false e0 nx tch te g []
  | start {e anc t1 t2 g' ys' mid te nx xs tch} (g : Nat) : NoteD E cn cm mk e0 true e anc t1 t2 g' ys' →
      Seg E cn e anc mid te nx xs → e = (g : F) → g < 2^32 → E.Hs .ch (enc g xs) tch →
      NoteD E cn cm mk e0 false e nx tch te g []
  | link {e anc tch te g ys} (n : Nat) : NoteD E cn cm mk e0 false e anc tch te g ys → e = (n : F) → n < 2^32 →
      NoteD E cn cm mk e0 false (e + 1) anc tch te g (ys ++ [E.nfv mk n])
  | fin {e anc tch g ys} : NoteD E cn cm mk e0 false e anc tch e g ys → E.Hs .ch (enc g ys) tch →
      NoteD E cn cm mk e0 true e anc 0 0 0 []
  | finBack {e anc tch te g ys} (m : Nat) : NoteD E cn cm mk e0 false e anc tch te g ys → te = (m : F) → m ≤ g →
      NoteD E cn cm mk e0 true te anc 0 0 0 []

def Chain.Live (K : Chain E) (cm mk e0 : F) (k g : Nat) : Prop :=
  ∃ n0 : Nat, e0 = (n0 : F) ∧ n0 ≤ g ∧ K.InBase n0 cm k ∧ ∀ i, n0 ≤ i → i < g → K.OutW i (E.nfv mk i)

theorem NoteD.sound (K : Chain E) {cn cm mk e0 ok e anc tch te g ys} (H : Hyp E cn)
    (h : NoteD E cn cm mk e0 ok e anc tch te g ys) :
    (∃ l, E.Hs .ec l anc) ∧
    (ok = true → ∀ j k, K.cl k j → anc = K.T (j+1) → e = ((j+1 : Nat) : F) ∧ K.Live cm mk e0 k (j+1)) ∧
    (ok = false → e = ((g + ys.length : Nat) : F) ∧ g + ys.length ≤ 2^32 ∧
      All (fun i y => y = E.nfv mk i) g ys ∧
      ∀ j k, K.cl k j → anc = K.T (j+1) → te = ((j+1 : Nat) : F) ∧ g ≤ j ∧ K.Live cm mk e0 k g ∧
        ∃ xs, E.Hs .ch (enc g xs) tch ∧ g + xs.length = j + 1 ∧ All K.OutW g xs) := by
  induction h with
  | old g hs hi h1 h2 h3 =>
    refine ⟨(hs.sound K H).1, by simp, fun _ => ⟨by simpa using h1, by simp; omega,
      fun i y hy => by simp at hy, fun j k hk hn => ?_⟩⟩
    obtain ⟨j0, k0, b1, b2, b3, b4, b5, b6, _, b8, b9⟩ := (hs.sound K H).2 j k hk hn
    have := (K.close k0 j0 b2).2.1
    have e1 : j0 = g := E.cast32 (by omega) (by omega) (b5.symm.trans h1)
    subst e1
    exact ⟨b6, b3, ⟨j0, b5, le_refl _, (hi.sound K H b2 b8).mono b1, fun i _ _ => by omega⟩, _, h3, b4, b9⟩
  | start g _ hs h1 h2 h3 ih =>
    refine ⟨(hs.sound K H).1, by simp, fun _ => ⟨by simpa using h1, by simp; omega,
      fun i y hy => by simp at hy, fun j k hk hn => ?_⟩⟩
    obtain ⟨j0, k0, b1, b2, b3, b4, b5, b6, b7, _, b9⟩ := (hs.sound K H).2 j k hk hn
    have := (K.close k0 j0 b2).2.1
    have e1 : j0 = g := E.cast32 (by omega) (by omega) (b5.symm.trans h1)
    subst e1
    obtain ⟨⟨l, hl⟩, ih, _⟩ := ih
    obtain ⟨k', j', c1, rfl, c3, _⟩ := K.tback b2 (b7 ▸ hl)
    obtain ⟨_, n0, d1, d2, d3, d4⟩ := ih rfl j' k' c3 b7
    exact ⟨b6, b3, ⟨n0, d1, d2, d3.mono (by omega), d4⟩, _, h3, b4, b9⟩
  | @link e anc tch te g ys n _ h1 h2 ih =>
    obtain ⟨a, _, ih⟩ := ih
    obtain ⟨b1, b2, b3, b4⟩ := ih rfl
    have e1 : g + ys.length = n := E.cast32 (by omega) (by omega) (b1.symm.trans h1)
    refine ⟨a, by simp, fun _ => ⟨?_, by simp; omega, b3.snoc (by rw [e1]), b4⟩⟩
    rw [b1]; simp [add_assoc]
  | @fin e anc tch g ys _ h1 ih =>
    obtain ⟨a, _, ih⟩ := ih
    obtain ⟨b1, b2, b3, b4⟩ := ih rfl
    refine ⟨a, fun _ j k hk hn => ?_, by simp⟩
    obtain ⟨c1, _, ⟨n0, d1, d2, d3, d4⟩, xs, c4, c5, c6⟩ := b4 j k hk hn
    have := (K.close k j hk).2.1
    have e1 : g + ys.length = j + 1 := E.cast32 (by omega) (by omega) (b1.symm.trans c1)
    have e2 : ys = xs := enc_inj (h1.inj c4).2 (by omega)
    subst e2
    refine ⟨c1, n0, d1, by omega, d3, fun i hi hi' => ?_⟩
    by_cases hg : i < g
    · exact d4 i hi hg
    · obtain ⟨t, rfl⟩ : ∃ t, i = g + t := ⟨i - g, by omega⟩
      have ht : t < ys.length := by omega
      have hy := List.getElem?_eq_getElem ht
      rw [← b3 t _ hy]; exact c6 t _ hy
  | finBack m _ h1 h2 ih =>
    obtain ⟨a, _, ih⟩ := ih
    obtain ⟨_, b2, _, b4⟩ := ih rfl
    refine ⟨a, fun _ j k hk hn => ?_, by simp⟩
    obtain ⟨c1, c2, _⟩ := b4 j k hk hn
    have := (K.close k j hk).2.1
    have e1 : m = j + 1 := E.cast32 (by omega) (by omega) (h1.symm.trans c1)
    omega

/-! ## ACTS and STAMP -/
/-- the spend gadget on words: the creation index is a field word e0w -/
def SpendW (E : Env F) (r e0w : F) (x : Nat) (n : Note F) : Prop :=
  ∃ a tg0 tg1 dl, E.Hs .dg [a, tg0, tg1, (x : F)] r ∧
    E.Hs .ow [n.ak, n.nk] n.ow ∧ E.Hs .pk [n.ow, n.bl] n.pk ∧
    E.Hs .cm [n.rcm, n.pk, (n.v : F), n.psi] n.cm ∧ E.Hs .mk [n.rcm + n.bl, n.nk, n.cm, e0w] n.mky ∧ n.v ≤ MAXM ∧
    (∃ th th0, E.Hs .th [th0, ((dl : Nat) : F)] th ∧ E.Hs .sp [th, n.mky, n.ak, (n.v : F)] a) ∧
    x < 2^32 ∧ x ≤ dl ∧ dl < 2^64 ∧ E.Nf n.mky (x / E.EL) tg0 ∧ E.Nf n.mky (x / E.EL + 1) tg1
theorem SpendW.fact {C : Hist F} {r e0w x n P} {k : Nat} (h : SpendW E r e0w x n) (hk : e0w = (k : F))
    (hle : k ≤ x / E.EL) (hi : C.Inc k n.cm P)
    (ho : ∀ j, k ≤ j → j + 2 ≤ x / E.EL → C.Out j (E.nfv n.mky j)) : E.SpendFact C P r := by
  obtain ⟨a, tg0, tg1, dl, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  subst hk
  exact ⟨a, tg0, tg1, x, { n with e0 := k }, dl, h0, ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9, h10, h11, hle⟩, hi, ho⟩
theorem SpendW.lt {r e0w x n} (h : SpendW E r e0w x n) : x / E.EL < 2^32 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h7, _⟩ := h
  exact lt_of_le_of_lt (Nat.div_le_self _ _) h7

def OldSpend (E : Env F) (cn a r : F) : Prop :=
  ∃ (e0w ew Tw t1 t2 prev nw u1 u2 : F) (x g k1 k2 : Nat) (ys rest : List F) (n : Note F),
    SpendW E r e0w x n ∧ NoteD E cn n.cm n.mky e0w true ew Tw u1 u2 g ys ∧
    E.Hs .ep (prev :: nw :: t1 :: t2 :: rest) a ∧ (Tw = t1 ∨ Tw = t2) ∧
    ((x / E.EL : Nat) : F) - e0w = (k1 : F) ∧ k1 < 2^32 ∧
    ew + 1 - ((x / E.EL : Nat) : F) = (k2 : F) ∧ k2 < 2^32
def NewSpend (E : Env F) (a r : F) : Prop :=
  ∃ (e0w prev kw t1 t2 w nm : F) (ρ : Nat → F) (S : F[X]) (x i : Nat) (n : Note F),
    SpendW E r e0w x n ∧ E.Named nm S ∧ S.eval n.cm = 0 ∧
    E.Hs .ep [prev, kw, t1, t2, ρ 0, ρ 1, ρ 2, w] a ∧ i < 3 ∧ e0w + 1 = kw + (i : F) ∧ MPath E nm (ρ i) ∧
    (((x / E.EL : Nat) : F) - e0w = 0 ∨ ((x / E.EL : Nat) : F) - e0w = 1)
/-- an anchor-free root made by a step: the output and fee gadgets (their checks ARE the facts),
PClose over padded parts, and Join; Sig, Part, PMerge are OKd, PO/PC, PP -/
inductive FreeStep (E : Env F) : F → Prop
  | out {r} : E.OutFact r → FreeStep E r
  | fee {r} : E.FeeFact r → FreeStep E r
  | close {M m com flo D val r : F} {n : Nat} {lo hi : F[X]} : n ≤ 244 →
      E.PP M (n : F) D (2^n - 1) (n : F) val false lo hi → E.Hs (.x 2) [m, com, flo] M →
      E.Hs .bd [m, D, val, (n : F)] r → FreeStep E r
  | join {m D r msg com flo ak : F} {l last} {L : Nat → F} {o : Nat → Opn F} {n : Nat} : n ≤ 244 →
      E.OKd msg l ak 0 last → E.Hs .msg [m, ∑ i ∈ Finset.range n, 2^i, com, flo] msg →
      E.DCh 0 L ((n+2)/3) D →
      (∀ i, i < n → E.Opens (L i) (o i) ∧ (o i).au ≠ 0 ∧ ((o i).au = ak ∨ (o i).au ∈ l)) →
      E.Hs .bd [m, D, ∑ i ∈ Finset.range n, (o i).val, (n : F)] r → FreeStep E r
theorem FreeStep.fact {r} (h : FreeStep E r) : E.FreeFact r := by
  cases h with
  | out h => exact Or.inl h
  | fee h => exact Or.inr (Or.inl h)
  | close a b c d => exact Or.inr (Or.inr (pad_close_fact a b c d))
  | join a b c d e f => exact Or.inr (Or.inr (join_fact a b c d e f))
/-- a root made by an Act step at anchor a -/
def NewRoot (E : Env F) (cn a r : F) : Prop :=
  FreeStep E r ∨ (a ≠ 0 ∧ (OldSpend E cn a r ∨ NewSpend E a r))

def Chain.RootOK (K : Chain E) (a r : F) : Prop :=
  E.FreeFact r ∨ (a ≠ 0 ∧ (∃ l, E.Hs .dg l r) ∧ ∀ P, K.At a P → E.SpendFact K.histW P r)

theorem Chain.spend_mono (K : Chain E) {P P' r} (h : E.SpendFact K.histW P r) (hp : P ≤ P') :
    E.SpendFact K.histW P' r := by
  obtain ⟨a, t0, t1, x, n, dl, h0, h1, h2, h3⟩ := h
  exact ⟨a, t0, t1, x, n, dl, h0, h1, Chain.InBase.mono h2 hp, h3⟩
theorem Chain.RootOK.lift {K : Chain E} {a e r} (h : K.RootOK a r) (hl : Lifts E a e) (he : e ≠ 0) :
    K.RootOK e r := by
  rcases h with h | ⟨_, h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨he, h1, fun P hP => ?_⟩
    obtain ⟨P', l, h'⟩ := hl.reach K P hP
    exact K.spend_mono (h2 P' h') l
theorem Chain.RootOK.same {K : Chain E} {a0 a r} (h : K.RootOK a0 r) (he : a0 * (a0 - a) = 0) :
    K.RootOK a r := by
  rcases mul_eq_zero.mp he with rfl | he
  · rcases h with h | ⟨h, _⟩
    · exact Or.inl h
    · exact absurd rfl h
  · rw [← sub_eq_zero.mp he]; exact h

theorem NewRoot.sound (K : Chain E) {cn a r} (H : Hyp E cn) (h : NewRoot E cn a r) : K.RootOK a r := by
  rcases h with h | ⟨ha, h | h⟩
  · exact Or.inl h.fact
  · obtain ⟨e0w, ew, Tw, t1, t2, prev, nw, u1, u2, x, g, k1, k2, ys, rest, n, hs, hn, he, ht, r1, l1, r2, l2⟩ := h
    refine Or.inr ⟨ha, by obtain ⟨_, _, _, _, h, _⟩ := hs; exact ⟨_, h⟩, fun P hP => ?_⟩
    obtain ⟨⟨l, hl⟩, hn, _⟩ := hn.sound K H
    obtain ⟨k, m, ρ, w, hkP, h1, h2⟩ := K.back he hP
    have hk : k < K.len := lt_of_lt_of_le hkP hP.1
    simp only [List.cons.injEq] at h2
    obtain ⟨_, _, rfl, rfl, _⟩ := h2
    obtain ⟨i, hi, rfl⟩ : ∃ i, (i = m ∨ i = m - 1) ∧ Tw = K.T i := by
      rcases ht with h | h
      · exact ⟨_, Or.inl rfl, h⟩
      · split at h
        · exact absurd (h ▸ hl) (K.genT l)
        · exact ⟨_, Or.inr rfl, h⟩
    rcases (K.linkE k m ρ w hk h1).2.1 i hi with h | ⟨k', j, c1, rfl, c3⟩
    · exact absurd hl (h l)
    obtain ⟨d0, n0, d1, d2, d3, d4⟩ := hn rfl j k' c3 rfl
    have := (K.close k' j c3).2.1
    have := hs.lt
    have e1 : x / E.EL = n0 + k1 := E.cast32 (by omega) (by omega) (by
      push_cast; rw [← r1, d1]; ring)
    have e2 : j + 1 + 1 = x / E.EL + k2 := E.cast32 (by omega) (by omega) (by
      rw [Nat.cast_add (j+1), Nat.cast_add (x / E.EL), ← r2, d0]; simp)
    exact hs.fact d1 (by omega) (Chain.InBase.mono d3 (by omega)) (fun i h1 h2 => d4 i h1 (by omega))
  · obtain ⟨e0w, prev, kw, t1, t2, w, nm, ρ, S, x, i, n, hs, hn, hz, ht, hi, hsel, hp, hr⟩ := h
    refine Or.inr ⟨ha, by obtain ⟨_, _, _, _, h, _⟩ := hs; exact ⟨_, h⟩, fun P hP => ?_⟩
    obtain ⟨k, m, ρ', w', hkP, h1, h2⟩ := K.back ht hP
    have hk : k < K.len := lt_of_lt_of_le hkP hP.1
    simp only [List.cons.injEq] at h2
    obtain ⟨_, rfl, _, _, r0, r1, r2, _⟩ := h2
    have hρ : ρ i = ρ' i := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> assumption
    obtain ⟨q, e, lh, c, hq, hq', he'⟩ := hp.sound H.name_node hn (hρ ▸ (K.linkE k m ρ' w' hk h1).2.2 i hi)
    have he := (K.linkS q e nm lh c (by omega) hq').2.1
    have e0 : e0w = (e : F) := by
      have : ((e + 1 : Nat) : F) = ((m + i : Nat) : F) := by rw [he']
      push_cast at this
      exact add_right_cancel (hsel.trans this.symm)
    subst e0
    have := hs.lt
    have e1 : x / E.EL = e ∨ x / E.EL = e + 1 := by
      rcases hr with h | h
      · exact Or.inl (E.cast32 (by omega) (by omega) (sub_eq_zero.mp h))
      · exact Or.inr (E.cast32 (by omega) (by omega) (by rw [Nat.cast_add, Nat.cast_one, ← h]; ring))
    exact hs.fact rfl (by omega) (K.in_chunk (by omega) hP.1 hq' hn hz) (fun i h1 h2 => by omega)

inductive Acts (E : Env F) (cn : F) : F → List F → Prop
  | base {a rs} : (∀ r ∈ rs, r = 0 ∨ NewRoot E cn a r) → Acts E cn a rs
  | ext {a0 rs0 a rs} : Acts E cn a0 rs0 → a0 * (a0 - a) = 0 →
      (∀ r ∈ rs, r = 0 ∨ r ∈ rs0 ∨ NewRoot E cn a r) → Acts E cn a rs
  | lift {a e rs} : Acts E cn a rs → Lifts E a e → e ≠ 0 → Acts E cn e rs

inductive Stamp (E : Env F) (cn : F) : F → F[X] → Prop
  | flush {a rs l} : Acts E cn a rs → (∀ r ∈ l, r ∈ rs ∧ r ≠ 0) → Stamp E cn a (lin l)
  | free {a l} : (∀ r ∈ l, FreeStep E r) → Stamp E cn a (lin l)
  | merge {a1 a2 a S1 S2} : Stamp E cn a1 S1 → Stamp E cn a2 S2 → a1 * (a1 - a) = 0 → a2 * (a2 - a) = 0 →
      Stamp E cn a (S1 * S2)
  | unmerge {a S1 S2 S3} : Stamp E cn a S1 → S1 = S3 * S2 → Stamp E cn a S3
  | lift {a e S} : Stamp E cn a S → Lifts E a e → e ≠ 0 → Stamp E cn e S
  | unanchor {a S r t l} : Stamp E cn a S → S.eval r = 0 → (t = .bd ∨ t = .fee) → E.Hs t l r →
      Stamp E cn 0 (X - C r)

theorem Acts.sound (K : Chain E) {cn a rs} (H : Hyp E cn) (h : Acts E cn a rs) :
    ∀ r ∈ rs, r ≠ 0 → K.RootOK a r := by
  induction h with
  | base h => exact fun r hr h0 => ((h r hr).resolve_left h0).sound K H
  | ext _ he h ih =>
    intro r hr h0
    rcases (h r hr).resolve_left h0 with h | h
    · exact (ih r h h0).same he
    · exact h.sound K H
  | lift _ hl he ih => exact fun r hr h0 => (ih r hr h0).lift hl he

theorem Stamp.sound (K : Chain E) {cn a S} (H : Hyp E cn) (h : Stamp E cn a S) :
    ∀ r, S.eval r = 0 → K.RootOK a r := by
  induction h with
  | flush ha h => exact fun r hr => ha.sound K H r (h r (lin_root.mp hr)).1 (h r (lin_root.mp hr)).2
  | free h => exact fun r hr => Or.inl (h r (lin_root.mp hr)).fact
  | merge _ _ e1 e2 ih1 ih2 =>
    intro r hr
    rw [eval_mul, mul_eq_zero] at hr
    rcases hr with hr | hr
    · exact (ih1 r hr).same e1
    · exact (ih2 r hr).same e2
  | unmerge _ he ih => exact fun r hr => ih r (by rw [he]; simp [hr])
  | lift _ hl he ih => exact fun r hr => (ih r hr).lift hl he
  | unanchor _ hz ht hh ih =>
    intro r' hr
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hr
    subst hr
    rcases ih _ hz with h | ⟨_, ⟨l', h⟩, _⟩
    · exact Or.inl h
    · have := (hh.inj h).1
      rcases ht with rfl | rfl <;> cases this

/-- Fact-root theorem, no squarefreeness assumed: exclusion at j reads: not filed exactly once. -/
theorem fact_root_weak (K : Chain E) {cn a S r P} (H : Hyp E cn) (h : Stamp E cn a S)
    (hr : S.eval r = 0) (hP : K.At a P) : E.Fact K.histW P r := by
  rcases h.sound K H r hr with h | ⟨_, _, h⟩
  · exact Or.inr h
  · exact Or.inl (h P hP)
/-- Fact-root theorem. -/
theorem fact_root (K : Chain E) {cn a S r P} (H : Hyp E cn) (hs : ∀ j, K.Sqf j) (h : Stamp E cn a S)
    (hr : S.eval r = 0) (hP : K.At a P) : E.Fact K.hist P r := by
  rcases fact_root_weak K H h hr hP with ⟨a, t0, t1, x, n, dl, h0, h1, h2, h3⟩ | h
  · exact Or.inl ⟨a, t0, t1, x, n, dl, h0, h1, h2, fun j l1 l2 => h3 j l1 l2 ((hs j).simple _)⟩
  · exact Or.inr h
#print axioms SideOf.split
#print axioms Chain.lifts
#print axioms Chain.outW_once
#print axioms FreeStep.fact
#print axioms fact_root_weak
#print axioms fact_root
end LatticeNode
