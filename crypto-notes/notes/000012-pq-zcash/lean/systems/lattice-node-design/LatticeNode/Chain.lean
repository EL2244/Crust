import LatticeNode.Defs
import LatticeNode.Routing
/-! The validator's chains (main, side, closing), backward walks, stretches, routed columns. -/
set_option linter.deprecated false
namespace LatticeNode
open Polynomial
variable {F : Type} [Field F]

inductive Tick (F : Type)
  | st (e : Nat) (nm lh : F) (c : List F)
  | ep (n : Nat) (r : Nat → F) (w : F)

/-- a validator-hashed tree: leaves satisfy p or are dead words (empties: neither a name nor a node digest) -/
inductive VT (E : Env F) (p : F → Prop) : F → Prop
  | leaf {y S} : p y → E.Named y S → VT E p y
  | dead {y} : (∀ S, ¬ E.Named y S) → (∀ l, ¬ E.Hs .node l y) → VT E p y
  | node {y l} : E.Hs .node l y → (∀ c ∈ l, VT E p c) → VT E p y
/-- a path with free side bits and free depth -/
inductive MPath (E : Env F) (nm : F) : F → Prop
  | stop : MPath E nm nm
  | down {X l c} : E.Hs .node l X → c ∈ l → MPath E nm c → MPath E nm X
theorem MPath.sound {E : Env F} {p nm S X} (hn : ∀ nm S l, E.Named nm S → ¬ E.Hs .node l nm)
    (hS : E.Named nm S) (h : MPath E nm X) (hv : VT E p X) : p nm := by
  induction h with
  | stop =>
    cases hv with
    | leaf h _ => exact h
    | dead h _ => exact absurd hS (h S)
    | node h _ => exact absurd h (hn _ _ _ hS)
  | down h hc _ ih =>
    cases hv with
    | leaf _ h' => exact absurd h (hn _ _ _ h')
    | dead _ h' => exact absurd h (h' _)
    | node h' hl => exact ih (hl _ ((h.inj h').2 ▸ hc))

/-- Native data. Events: a chunk is filed (st) or a block ends (ep; only these move anc). anc = main chain, side j = side chain of index j (read at main positions), T = closing chain. -/
structure Chain (E : Env F) where
  len : Nat
  tick : Nat → Tick F
  anc : Nat → F
  side : Nat → Nat → F
  T : Nat → F
  /-- the word before T 0, which the blocks of index 0 hash -/
  Tg : F
  /-- cl k j: index j is closed at main position k; T (j+1) stands for T_j -/
  cl : Nat → Nat → Prop
  gen : ∀ l, ¬ E.Hs .ep l (anc 0)
  genT : ∀ l, ¬ E.Hs .ec l Tg
  linkS : ∀ k e nm lh c, k < len → tick k = .st e nm lh c →
    anc (k+1) = anc k ∧ e < 2^32 ∧ E.Named nm (lin c)
  linkE : ∀ k n r w, k < len → tick k = .ep n r w →
    E.Hs .ep [anc k, (n : F), T n, if n = 0 then Tg else T (n-1), r 0, r 1, r 2, w] (anc (k+1)) ∧ (∀ i, i = n ∨ i = n - 1 →
      (∀ l, ¬ E.Hs .ec l (T i)) ∨ ∃ k' j', k' ≤ k ∧ i = j' + 1 ∧ cl k' j') ∧
    ∀ i, i < 3 → VT E (fun nm => ∃ q j lh c, q < k ∧ tick q = .st j nm lh c ∧ j + 1 = n + i) (r i)
  close : ∀ k j, cl k j → k ≤ len ∧ j < 2^32 ∧
    (∃ bh bk r, E.Hs .ec [T j, (j : F), side j k, bh] (T (j+1)) ∧ E.Hs .leaf [bk, r] bh ∧
      VT E (fun nm => ∃ q lh c, q < k ∧ tick q = .st j nm lh c) r) ∧ E.Hs .op [(j : F)] (side j 0)
  sideS : ∀ b j k nm lh c, cl b j → k < len → tick k = .st j nm lh c →
    k < b ∧ E.Hs .st [side j k, (j : F), nm, lh] (side j (k+1))
  sideK : ∀ j k, k < len → (∀ nm lh c, tick k ≠ .st j nm lh c) → side j (k+1) = side j k
  order : ∀ k j, cl k j →
    (∀ l, ¬ E.Hs .ec l (T j)) ∨ ∃ k' j', k' ≤ k ∧ j = j' + 1 ∧ cl k' j'

variable {E : Env F}
namespace Chain
variable (K : Chain E)
def At (a : F) (P : Nat) : Prop := P ≤ K.len ∧ K.anc P = a
def chunk (j k : Nat) : List F :=
  match K.tick k with
  | .st e _ _ c => if e = j then c else []
  | .ep .. => []
def rng (j a : Nat) : Nat → List F
  | 0 => []
  | b + 1 => if a ≤ b then rng j a b ++ K.chunk j b else []
def InBase (j : Nat) (x : F) (P : Nat) : Prop :=
  ∃ k nm lh c, k < P ∧ k < K.len ∧ K.tick k = .st j nm lh c ∧ x ∈ c
def Sqf (j : Nat) : Prop := (K.rng j 0 K.len).Nodup
/-- x is filed at most once under index j -/
def Simple (j : Nat) (x : F) : Prop := ¬ (X - C x) ^ 2 ∣ lin (K.rng j 0 K.len)
/-- y is not filed exactly once under index j (outW_once) -/
def OutW (j : Nat) (y : F) : Prop := K.Simple j y → ¬ K.InBase j y K.len
theorem Sqf.simple {K : Chain E} {j} (h : K.Sqf j) (x : F) : K.Simple j x := lin_simple h x
def histW : Hist F := ⟨K.InBase, K.OutW⟩
def hist : Hist F := ⟨K.InBase, fun j y => ¬ K.InBase j y K.len⟩

theorem mem_chunk {j k x} : x ∈ K.chunk j k ↔ ∃ nm lh c, K.tick k = .st j nm lh c ∧ x ∈ c := by
  unfold chunk
  cases h : K.tick k with
  | ep j' r w => simp
  | st e nm lh c =>
    by_cases he : e = j
    · subst he; simp
    · simp [he]
theorem rng_le {j a b} (h : b ≤ a) : K.rng j a b = [] := by
  cases b with
  | zero => rfl
  | succ b => simp only [rng]; rw [if_neg (by omega)]
theorem rng_app {j a b c} (h1 : a ≤ b) (h2 : b ≤ c) : K.rng j a c = K.rng j a b ++ K.rng j b c := by
  induction c, h2 using Nat.le_induction with
  | base => rw [K.rng_le (le_refl b)]; simp
  | succ c h ih => simp only [rng]; rw [if_pos (by omega), if_pos h, ih, List.append_assoc]
theorem mem_rng {j a b x} : x ∈ K.rng j a b ↔ ∃ k, a ≤ k ∧ k < b ∧ x ∈ K.chunk j k := by
  induction b with
  | zero => simp [rng]
  | succ b ih =>
    simp only [rng]
    split
    · rw [List.mem_append, ih]
      constructor
      · rintro (⟨k, h1, h2, h3⟩ | h)
        · exact ⟨k, h1, by omega, h3⟩
        · exact ⟨b, by assumption, by omega, h⟩
      · rintro ⟨k, h1, h2, h3⟩
        by_cases e : k = b
        · right; exact e ▸ h3
        · left; exact ⟨k, h1, by omega, h3⟩
    · simp only [List.not_mem_nil, false_iff]
      rintro ⟨k, h1, h2, _⟩; omega
theorem inBase_iff {j x P} (hP : P ≤ K.len) : K.InBase j x P ↔ x ∈ K.rng j 0 P := by
  rw [mem_rng]
  constructor
  · rintro ⟨k, nm, lh, c, h1, _, h3, h4⟩
    exact ⟨k, by omega, h1, K.mem_chunk.mpr ⟨nm, lh, c, h3, h4⟩⟩
  · rintro ⟨k, _, h1, h2⟩
    obtain ⟨nm, lh, c, h3, h4⟩ := K.mem_chunk.mp h2
    exact ⟨k, nm, lh, c, h1, by omega, h3, h4⟩
theorem outW_once {j y l1 l2} (h : K.OutW j y) (e : K.rng j 0 K.len = l1 ++ y :: l2) : y ∈ l1 ∨ y ∈ l2 := by
  by_contra hn
  refine h (fun hd => hn ?_) ((K.inBase_iff (le_refl _)).mpr (by rw [e]; simp))
  rw [e, lin_append, lin_cons, pow_two, mul_left_comm] at hd
  have := root_of_dvd (x := y) ((mul_dvd_mul_iff_left (X_sub_C_ne_zero y)).mp hd) (by simp)
  rw [eval_mul, mul_eq_zero, lin_root, lin_root] at this
  exact this
theorem InBase.mono {K : Chain E} {j x P P'} (h : K.InBase j x P) (hp : P ≤ P') : K.InBase j x P' := by
  obtain ⟨k, nm, lh, c, h1, h2⟩ := h; exact ⟨k, nm, lh, c, by omega, h2⟩
theorem InBase.closed {K : Chain E} {j x P b} (h : K.InBase j x P) (hb : K.cl b j) : K.InBase j x b := by
  obtain ⟨k, nm, lh, c, _, h2, h3, h4⟩ := h
  exact ⟨k, nm, lh, c, (K.sideS b j k nm lh c hb h2 h3).1, h2, h3, h4⟩
/-- pointwise form of squarefreeness -/
theorem sqf_of {j} (h1 : ∀ k nm lh c, k < K.len → K.tick k = .st j nm lh c → c.Nodup)
    (h2 : ∀ k k' x, k < K.len → k' < K.len → x ∈ K.chunk j k → x ∈ K.chunk j k' → k = k') : K.Sqf j := by
  have : ∀ b, b ≤ K.len → (K.rng j 0 b).Nodup := by
    intro b
    induction b with
    | zero => intro _; simp [rng]
    | succ b ih =>
      intro hb
      simp only [rng, Nat.zero_le, if_true]
      refine List.Nodup.append (ih (by omega)) ?_ ?_
      · unfold chunk
        cases h : K.tick b with
        | ep j' r w => simp
        | st e nm lh c =>
          by_cases he : e = j
          · subst he; simpa using h1 b nm lh c (by omega) h
          · simp [he]
      · intro x hx hx'
        obtain ⟨k, _, hk, hk'⟩ := K.mem_rng.mp hx
        have := h2 k b x (by omega) (by omega) hk' hx'
        omega
  exact this _ (le_refl _)

/-- backward walk, main chain -/
theorem back {l a P} (h : E.Hs .ep l a) (hP : K.At a P) :
    ∃ k n r w, k < P ∧ K.tick k = .ep n r w ∧
      l = [K.anc k, (n : F), K.T n, if n = 0 then K.Tg else K.T (n-1), r 0, r 1, r 2, w] := by
  obtain ⟨h1, rfl⟩ := hP
  induction P with
  | zero => exact absurd h (K.gen l)
  | succ k ih =>
    cases hk : K.tick k with
    | st e nm lh c =>
      rw [(K.linkS k e nm lh c h1 hk).1] at h
      obtain ⟨k', n, r, w, h2, h3⟩ := ih (by omega) h
      exact ⟨k', n, r, w, by omega, h3⟩
    | ep n r w => exact ⟨k, n, r, w, by omega, hk, (h.inj (K.linkE k n r w h1 hk).1).2⟩

/-- backward walk, side chain of a closed index -/
theorem sback {b j q} (hb : K.cl b j) (hq : q ≤ K.len) :
    (E.Hs .op [(j : F)] (K.side j q) ∧ K.rng j 0 q = []) ∨
    ∃ k nm lh, k < q ∧ E.Hs .st [K.side j k, (j : F), nm, lh] (K.side j q) ∧
      E.Named nm (lin (K.rng j k q)) := by
  induction q with
  | zero => exact Or.inl ⟨(K.close b j hb).2.2.2, rfl⟩
  | succ q ih =>
    by_cases h : ∃ nm lh c, K.tick q = .st j nm lh c
    · obtain ⟨nm, lh, c, h⟩ := h
      refine Or.inr ⟨q, nm, lh, by omega, (K.sideS b j q nm lh c hb hq h).2, ?_⟩
      have : K.rng j q (q+1) = c := by
        simp only [rng, le_refl, if_true]; rw [K.rng_le (le_refl q)]; simp [chunk, h]
      rw [this]; exact (K.linkS q j nm lh c hq h).2.2
    · have h' : ∀ nm lh c, K.tick q ≠ .st j nm lh c := fun nm lh c e => h ⟨nm, lh, c, e⟩
      have hc : K.chunk j q = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨nm, lh, c, h3, _⟩ := K.mem_chunk.mp hx
        exact h' _ _ _ h3
      rw [K.sideK j q hq h']
      rcases ih (by omega) with ⟨h1, h2⟩ | ⟨k, nm, lh, h1, h2, h3⟩
      · left; refine ⟨h1, ?_⟩; simp [rng, h2, hc]
      · right; refine ⟨k, nm, lh, by omega, h2, ?_⟩
        simp only [rng]; rw [if_pos (by omega), hc]; simpa using h3
/-- backward walk, closing chain -/
theorem tback {k j l} (h : K.cl k j) (hl : E.Hs .ec l (K.T j)) :
    ∃ k' j', k' ≤ k ∧ j = j' + 1 ∧ K.cl k' j' ∧ ∃ bh, l = [K.T j', (j' : F), K.side j' k', bh] := by
  rcases K.order k j h with h0 | ⟨k', j', h1, rfl, h2⟩
  · exact absurd hl (h0 l)
  · obtain ⟨bh, _, _, h3, _⟩ := (K.close k' j' h2).2.2.1
    exact ⟨k', j', h1, rfl, h2, bh, (hl.inj h3).2⟩
end Chain

/-! ## STRETCH -/
inductive Stretch (E : Env F) : F → F → F[X] → Prop
  | base {s} : Stretch E s s 1
  | tick {s c S l c'} : Stretch E s c S → E.Hs .ep (c :: l) c' →
      Stretch E s c' (S * (X - C c'))
  | stretchJoin {s m e S1 S2 S} : Stretch E s m S1 → Stretch E m e S2 → S ∣ S1 * S2 * (X - C m) * (X - C e) →
      Stretch E s e S
  | thin {s e S S'} : Stretch E s e S → S' ∣ S → Stretch E s e S'

def Chain.Reach (K : Chain E) (a e : F) : Prop := ∀ P, K.At e P → ∃ P', P' ≤ P ∧ K.At a P'
theorem Chain.Reach.rfl {K : Chain E} {a} : K.Reach a a := fun P h => ⟨P, le_refl _, h⟩
theorem Chain.Reach.trans {K : Chain E} {a b c} (h : K.Reach a b) (h' : K.Reach b c) : K.Reach a c := by
  intro P hP
  obtain ⟨P1, h1, h2⟩ := h' P hP
  obtain ⟨P2, h3, h4⟩ := h P1 h2
  exact ⟨P2, by omega, h4⟩

theorem Stretch.sound (K : Chain E) {s e S} (h : Stretch E s e S) :
    K.Reach s e ∧ ∀ a, S.eval a = 0 → K.Reach a e := by
  induction h with
  | base => exact ⟨.rfl, by simp⟩
  | @tick s c S l c' _ hh ih =>
    have hc : K.Reach c c' := by
      intro P hP
      obtain ⟨k, _, _, _, hk, _, h⟩ := K.back hh hP
      have := hP.1
      exact ⟨k, by omega, by omega, (List.cons.inj h).1.symm⟩
    refine ⟨ih.1.trans hc, fun a ha => ?_⟩
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at ha
    rcases ha with ha | rfl
    · exact (ih.2 a ha).trans hc
    · exact .rfl
  | stretchJoin _ _ hd ih1 ih2 =>
    refine ⟨ih1.1.trans ih2.1, fun a ha => ?_⟩
    have := root_of_dvd hd ha
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at this
    rcases this with ((h | h) | rfl) | rfl
    · exact (ih1.2 a h).trans ih2.1
    · exact ih2.2 a h
    · exact ih2.1
    · exact .rfl
  | thin _ hd ih => exact ⟨ih.1, fun a ha => ih.2 a (root_of_dvd hd ha)⟩

/-- the check of Lift -/
def Lifts (E : Env F) (a e : F) : Prop := ∃ s S, Stretch E s e S ∧ S.eval a * (a - s) = 0
theorem Lifts.reach (K : Chain E) {a e} (h : Lifts E a e) : K.Reach a e := by
  obtain ⟨s, S, h1, h2⟩ := h
  rcases mul_eq_zero.mp h2 with h | h
  · exact (h1.sound K).2 a h
  · rw [sub_eq_zero.mp h]; exact (h1.sound K).1
/-- Conversely, an anchor lifts to every later one. -/
theorem Chain.lifts (K : Chain E) {P P'} (h : P ≤ P') (hP : P' ≤ K.len) : Lifts E (K.anc P) (K.anc P') := by
  suffices ∃ S, Stretch E (K.anc P) (K.anc P') S from let ⟨S, s⟩ := this; ⟨_, S, s, by simp⟩
  induction P', h using Nat.le_induction with
  | base => exact ⟨_, .base⟩
  | succ k _ ih =>
    obtain ⟨S, s⟩ := ih (by omega)
    cases hk : K.tick k with
    | st e nm lh c => exact ⟨S, (K.linkS k e nm lh c hP hk).1 ▸ s⟩
    | ep n r w => exact ⟨_, s.tick (K.linkE k n r w hP hk).1⟩

/-! ## PCL, one column at a time -/
/-- what a routing node checks for the side b of P at discriminant R' -/
def SideOf (cn : F) (P : F[X]) (R' : F) (b : Bool) (S : F[X]) : Prop :=
  S = P ∨ ∃ O, S * O = P ∧
    ((∃ k u v, k ≠ 0 ∧ C k * O = u ^ 2 - C (mul cn (!b)) * (X + C R') * v ^ 2) ∨
     (∃ u h, u ^ 2 - C (mul cn (!b)) * (X + C R') = O * h))

/-- An honest split passes the check: the values of the other class can always be set aside. -/
theorem SideOf.split {cn R : F} {b} (hc : ¬ IsSquare cn) (l o : List F) (h : ∀ y ∈ o, Cls cn (y + R) (!b)) :
    SideOf cn (lin l * lin o) R b (lin l) := by
  obtain ⟨u, v, e, _⟩ := norm_exists (mul cn (!b)) R o fun y hy =>
    let ⟨s, hs⟩ := h y hy; ⟨s * (y + R), by rw [← hs]; ring⟩
  refine Or.inr ⟨_, rfl, Or.inl ⟨_, u, v, pow_ne_zero _ (neg_ne_zero.2 ?_), e⟩⟩
  cases b
  · rintro (rfl : cn = 0); exact hc ⟨0, by simp⟩
  · exact one_ne_zero

inductive Col (E : Env F) (cn e R : F) : F → F → F → F → F[X] → Prop
  | empty {a} : Col E cn e R a a 0 0 1
  | ingest {a b nm lh S} : E.Named nm S → E.Hs .st [a, e, nm, lh] b → Col E cn e R a b 0 0 S
  | adv {a b b' dep bits S S' nm lh} : Col E cn e R a b dep bits S → E.Named nm S' →
      E.Hs .st [b, e, nm, lh] b' → Col E cn e R a b' dep bits (S * S')
  | emptyOf {a b dep bits S} : Col E cn e R a b dep bits S → Col E cn e R a a dep bits 1
  | merge {a b c dep bits S S'} : Col E cn e R a b dep bits S → Col E cn e R b c dep bits S' →
      Col E cn e R a c dep bits (S * S')
  | split {a b dep bits P S} (d : Nat) (s : Bool) : Col E cn e R a b dep bits P → dep = (d : F) → d < 32 →
      SideOf cn P (R + dep) s S → Col E cn e R a b (dep + 1) (2 * bits + (s.toNat : F)) S

def Mt (cn x R : F) (β : Nat → Bool) (d : Nat) : Prop := ∀ i, i < d → Cls cn (x + R + (i : F)) (β i)
theorem Mt.mono {cn x R : F} {β d d'} (h : Mt cn x R β d) (hd : d' ≤ d) : Mt cn x R β d' :=
  fun i hi => h i (by omega)

def Chain.ColAt (K : Chain E) (cn R a b : F) (d n : Nat) (S : F[X]) : Prop :=
  ∀ j k q, K.cl k j → q ≤ K.len → b = K.side j q → ∃ q0, q0 ≤ q ∧ a = K.side j q0 ∧
    S ∣ lin (K.rng j q0 q) ∧
    (∀ x, ¬ (X - C x) ^ 2 ∣ lin (K.rng j q0 q) → ∀ β, x ∈ K.rng j q0 q → Mt cn x R β d → code β d = n → S.eval x = 0)

theorem Chain.colAt_one (K : Chain E) {cn R a d n} : K.ColAt cn R a a d n 1 := by
  intro j k q _ _ hb
  refine ⟨q, le_refl _, hb, one_dvd _, ?_⟩
  rw [K.rng_le (le_refl q)]; simp
theorem Chain.colAt_ingest (K : Chain E) {cn e R a b nm lh d n S} (h1 : E.Named nm S)
    (h2 : E.Hs .st [a, e, nm, lh] b) : K.ColAt cn R a b d n S := by
  intro j k q hk hq hb
  subst hb
  rcases K.sback hk hq with ⟨h, _⟩ | ⟨q0, nm', lh', h3, h4, h5⟩
  · exact absurd (h2.inj h).1 (by simp)
  · have := (h2.inj h4).2
    simp only [List.cons.injEq, and_true] at this
    obtain ⟨rfl, _, rfl, _⟩ := this
    have := E.named_fn _ _ _ h1 h5
    subst this
    exact ⟨q0, by omega, rfl, dvd_refl _, fun x _ _ hx _ _ => lin_root.mpr hx⟩
theorem Chain.colAt_mul (K : Chain E) {cn R a b c d n S S'} (h1 : K.ColAt cn R a b d n S)
    (h2 : K.ColAt cn R b c d n S') : K.ColAt cn R a c d n (S * S') := by
  intro j k q hk hq hc
  obtain ⟨q1, l1, e1, d1, c1⟩ := h2 j k q hk hq hc
  obtain ⟨q0, l0, e0, d0, c0⟩ := h1 j k q1 hk (by omega) e1
  refine ⟨q0, by omega, e0, ?_, ?_⟩
  · rw [K.rng_app l0 l1, lin_append]; exact mul_dvd_mul d0 d1
  · intro x hs β hx hm hn
    rw [K.rng_app l0 l1, List.mem_append] at hx
    rw [K.rng_app l0 l1, lin_append] at hs
    rcases hx with hx | hx
    · simp [c0 x (fun g => hs (g.mul_right _)) β hx hm hn]
    · simp [c1 x (fun g => hs (g.mul_left _)) β hx hm hn]
theorem Chain.colAt_side (K : Chain E) {cn R a b d n P S s} (hc : ¬ IsSquare cn)
    (h1 : K.ColAt cn R a b d n P) (h2 : SideOf cn P (R + (d : F)) s S) :
    K.ColAt cn R a b (d + 1) (2 * n + s.toNat) S := by
  intro j k q hk hq hb
  obtain ⟨q0, l0, e0, d0, c0⟩ := h1 j k q hk hq hb
  rcases h2 with rfl | ⟨O, rfl, h2⟩
  · exact ⟨q0, l0, e0, d0, fun x hs β hx hm hn => c0 x hs β hx (hm.mono (by omega)) (code_succ hn).1⟩
  refine ⟨q0, l0, e0, (dvd_mul_right S O).trans d0, ?_⟩
  intro x hs β hx hm hn
  have h0 := c0 x hs β hx (hm.mono (by omega)) (code_succ hn).1
  rw [eval_mul, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact h0
  exfalso
  have hcl : Cls cn (x + (R + (d : F))) s := by
    have := hm d (by omega); rw [(code_succ hn).2, add_assoc] at this; exact this
  rcases h2 with ⟨kk, u, v, hk0, hn'⟩ | ⟨u, h, hn'⟩
  · exact norm_side hc hk0 hn' h0 (fun hd => hs (hd.trans ((dvd_mul_left O S).trans d0))) hcl
  · exact sibling_side hc hn' h0 hcl

theorem Env.cast32 (E : Env F) {a b : Nat} (ha : a < 2^40) (hb : b < 2^40) (h : (a : F) = (b : F)) : a = b :=
  E.cast a b (lt_trans ha (by norm_num)) (lt_trans hb (by norm_num)) h

theorem pow_le32 {d n : Nat} (hd : d ≤ 32) (hn : n < 2^d) : n < 2^32 :=
  lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hd)

theorem Col.sound (K : Chain E) {cn e R a b dep bits S} (hc : ¬ IsSquare cn)
    (h : Col E cn e R a b dep bits S) :
    ∃ d n : Nat, dep = (d : F) ∧ bits = (n : F) ∧ d ≤ 32 ∧ n < 2^d ∧ K.ColAt cn R a b d n S := by
  induction h with
  | empty => exact ⟨0, 0, by simp, by simp, by omega, by omega, K.colAt_one⟩
  | ingest h1 h2 => exact ⟨0, 0, by simp, by simp, by omega, by omega, K.colAt_ingest h1 h2⟩
  | adv _ h1 h2 ih =>
    obtain ⟨d, n, a1, a2, a3, a4, a5⟩ := ih
    exact ⟨d, n, a1, a2, a3, a4, K.colAt_mul a5 (K.colAt_ingest h1 h2)⟩
  | emptyOf _ ih =>
    obtain ⟨d, n, a1, a2, a3, a4, _⟩ := ih
    exact ⟨d, n, a1, a2, a3, a4, K.colAt_one⟩
  | merge _ _ ih1 ih2 =>
    obtain ⟨d, n, a1, a2, a3, a4, a5⟩ := ih1
    obtain ⟨d', n', b1, b2, b3, b4, b5⟩ := ih2
    have e1 : d = d' := E.cast32 (by omega) (by omega) (a1.symm.trans b1)
    have := pow_le32 a3 a4
    have := pow_le32 b3 b4
    have e2 : n = n' := E.cast32 (by omega) (by omega) (a2.symm.trans b2)
    subst e1 e2
    exact ⟨d, n, a1, a2, a3, a4, K.colAt_mul a5 b5⟩
  | split d s _ h1 h2 h3 ih =>
    obtain ⟨d', n, a1, a2, a3, a4, a5⟩ := ih
    have e1 : d' = d := E.cast32 (by omega) (by omega) (a1.symm.trans h1)
    subst e1
    refine ⟨d' + 1, 2 * n + s.toNat, by rw [a1]; push_cast; rfl, by rw [a2]; push_cast; rfl, by omega, ?_,
      K.colAt_side hc a5 (a1 ▸ h3)⟩
    have : s.toNat ≤ 1 := Bool.toNat_le s
    rw [pow_succ]; omega
end LatticeNode
