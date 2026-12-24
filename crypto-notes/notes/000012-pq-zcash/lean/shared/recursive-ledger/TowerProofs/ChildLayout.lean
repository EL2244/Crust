import TowerProofs.PlainOracleStep
/-! The hidden child: its slice of BLAKE3's cipher, the layout (numbered steps, squeezes on the step's input, ternary trees), one plain step. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.HiddenChildSlice
open TowerField Rows
open BlakeCipher hiding Cell sig own prim ideal bun wt own_inj Path Agree Ex Inv step
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
def cT (t : K) : D := ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, 0x1b00000040#64⟩
/-- kind (1 step, 2 squeeze; 4 column and 5 node are the kinds of the tower) and two fields -/
def tg (k a b : ℕ) : K := .ofNat 64 (k + 16 * a + 1048576 * b + 0x400000000000)
/-- The slice: length 64, flags 27, top half of the counter 0x4000 -/
def Sl (z : In) : Prop := z.ct = cT z.ct.c ∧ z.ct.c.toNat / 4294967296 = 0x4000
abbrev C3 := ℕ × ℕ × ℕ
def tag (z : In) : C3 := let n := z.ct.c.toNat; (n % 16, n / 16 % 65536, n / 1048576 % 4096)
def Is (z : In) (k a b : ℕ) : Prop := Sl z ∧ tag z = (k, a, b)
def st (z : In) (t : K) : In := { z with ct := cT t }
theorem is_st (z) {k a b} (h : k < 16 ∧ a < 65536 ∧ b < 4096) : Is (st z (tg k a b)) k a b := by
  simp only [Is, Sl, tag, st, cT, tg, BitVec.toNat_ofNat, true_and, Prod.mk.injEq]; omega
theorem Is.eq {z k a b} (h : Is z k a b) : st z (tg k a b) = z ∧ k < 16 ∧ a < 65536 ∧ b < 4096 := by
  obtain ⟨⟨e, u⟩, t⟩ := h; simp only [tag, Prod.mk.injEq] at t
  exact ⟨by rw [st, show tg k a b = z.ct.c from BitVec.eq_of_toNat_eq (by rw [tg, BitVec.toNat_ofNat]; omega), ← e], by omega⟩
abbrev Cell := Fin 257 → Out
noncomputable instance : Fintype Cell := @Pi.instFintype _ _ (fun a b => instDecidableEqFin _ a b) _ _
noncomputable def own (z : In) : In × Fin 257 := if h : Sl z ∧ (tag z).1 = 2 ∧ (tag z).2.2 < 256 then (st z (tg 1 (tag z).2.1 0), ⟨(tag z).2.2 + 1, by omega⟩) else (z, 0)
theorem own_inj : Function.Injective own := Function.LeftInverse.injective (g := fun p => if p.2 = 0 then p.1 else st p.1 (tg 2 (tag p.1).2.1 (p.2 - 1))) fun z => by
  unfold own; split
  · next h => have e := Is.eq (k := 2) ⟨h.1, Prod.ext h.2.1 rfl⟩; dsimp only; rw [if_neg (by simp), (is_st z (k := 1) (a := (tag z).2.1) (b := 0) ⟨by omega, e.2.2.1, by omega⟩).2]; exact e.1
  · rfl
noncomputable def bun : Bun ((D × D) ⊕ In × Fin 257) Out In 257 where
  pt z j := if h : ∃ p, own p = (z, j) then (.inl (eI h.choose).1, (eI h.choose).2) else (.inr (z, j), default)
  inj {z j z' j'} e := by
    split_ifs at e with h h' h' <;> replace e := Prod.mk.inj e
    · exact Prod.mk.inj (h.choose_spec.symm.trans ((congrArg own (eI.injective (Prod.ext (Sum.inl.inj e.1) e.2))).trans h'.choose_spec))
    · cases e.1
    · cases e.1
    · exact Prod.mk.inj (Sum.inr.inj e.1)
  Real k := k.isLeft
  own p := own (eI.symm (p.1.elim id fun _ => default, p.2))
  own_pt k x r := by
    cases k with
    | inr => cases r
    | inl k => have h : ∃ p, own p = own (eI.symm (k, x)) := ⟨_, rfl⟩; exact (dif_pos h).trans (congrArg (fun p => ((Sum.inl (eI p).1 : (D × D) ⊕ In × Fin 257), (eI p).2)) (own_inj h.choose_spec))
/-- The model: a uniform cipher on 512-bit states under 512-bit keys, asked both ways; a cell shows the cipher's values -/
theorem cell_own (ω z) : bun.cell ω (own z).1 (own z).2 = ω (.inl (z.m0, z.m1)) ⟨z.cv, z.ct⟩ := congrArg (fun p => ω p.1 p.2) (bun.own_pt (.inl (z.m0, z.m1)) ⟨z.cv, z.ct⟩ rfl)
/-- calls with their output blocks -/
def prim (C : Log In Cell) (g : In × Out) : Prop := ∃ c, C ((own g.1).1, c) ∧ outp g.1.cv (c (own g.1).2) = g.2
def fst (C : Log In Cell) (g : In × Out) : Prop := ∃ c, C (g.1, c) ∧ outp g.1.cv (c 0) = g.2
noncomputable def names (z : In) (c : C3) : Finset D := let t := tag z
  if t.1 = 1 ∧ c.1 = 1 ∧ c.2.1 < t.2.1 ∨ t.1 = 4 ∧ c.2.2 < t.2.2 then {z.cv} else if t.1 = 1 ∧ c.1 = 5 ∨ t.1 = 5 ∧ (c.1 = 4 ∨ c.2.2 < t.2.2) then {z.cv, z.m0, z.m1} else ∅
@[reducible] noncomputable def sig : Sig In Cell := ⟨C3 ⊕ In, D, fun z => if Sl z then .inl (tag z) else .inr z, fun e => low (e.2 0), fun z c => c.elim (names z) fun _ => ∅⟩
theorem win0 (z) : sig.win z (sig.cls z) = ∅ := by dsimp only; split; swap; rfl; exact (if_neg (by omega)).trans (if_neg (by omega))
theorem wt : sig.Wt (1 / 2 ^ 256) 3 0 where
  p0 := by positivity
  hp x d := by
    convert cell_density (J := 257) 0 (low · = d) (p := 1 / 2 ^ 256) (le_trans (le_of_eq (congrArg _ (card_equiv (t := {y | y.lo = d}) (outp default) fun _ => by simp [outp]))) (by simpa using low_density {d}))
  hw c e := by
    unfold Sig.forb; split
    · next h => subst h; rw [win0]; simp
    · cases c; swap; simp
      simp only [Sum.elim_inl, names, empty_union]; split_ifs; exacts [by simp, card_le_three, by simp]
  h0 x := by rw [win0]; rfl
def w8 (z : In) : List K := z.m0.l ++ z.m1.l
def part (z : In) (s : ℕ) : D := if s = 0 then z.cv else if s = 1 then z.m0 else z.m1
theorem part_mem (z s) : part z s ∈ ({z.cv, z.m0, z.m1} : Finset D) := by unfold part; split_ifs <;> simp
section
variable (B : In × Out → Prop) (l : ℕ)
inductive Cn : ℕ → List K → D → Prop
  | first {z y} : Is z 4 l 0 → B (z, y) → Cn 0 (z.cv.l ++ w8 z) y.lo
  | next {a z y w} : Is z 4 l (a + 1) → B (z, y) → Cn a w z.cv → Cn (a + 1) (w ++ w8 z) y.lo
/-- the route: (height, slot) from the top down -/
inductive Path (a : ℕ) (w : List K) : List (ℕ × ℕ) → D → Prop
  | col {d} : Cn B l a w d → Path a w [] d
  | node {b s r z y} : Is z 5 l b → (∀ p ∈ r.head?, p.1 < b) → B (z, y) → Path a w r (part z s) → Path a w ((b, s) :: r) y.lo
end
variable {B B' : In × Out → Prop} {C C' : Log In Cell} {P : C3 ⊕ In → D → Prop}
theorem Path.mono (s : ∀ z y, (tag z).1 ≠ 2 → B (z, y) → B' (z, y)) {l a w r d} (t : Path B l a w r d) : Path B' l a w r d := by
  induction t with
  | col t => refine .col ?_; induction t with
    | first i m => exact .first i (s _ _ (by simp [i.2]) m)
    | next i m _ ih => exact .next i (s _ _ (by simp [i.2]) m) ih
  | node i h m _ ih => exact .node i h (s _ _ (by simp [i.2]) m) ih
theorem same (hc : ¬ sig.Col C) {z y z' y' k a b} (m : fst C (z, y)) (m' : fst C (z', y')) (i : Is z k a b) (i' : Is z' k a b) (e : y.lo = y'.lo) : z = z' := by
  obtain ⟨c, m, u⟩ := m; obtain ⟨c', m', u'⟩ := m'; dsimp only at u u'; subst u u'; exact congrArg Prod.fst (Sig.uniq hc m m' (by simp [i.1, i.2, i'.1, i'.2]) e)
theorem rch {z y k a b} (m : fst C (z, y)) (i : Is z k a b) (n : sig.Named C P (.inl (k, a, b)) y.lo) : fst (sig.Reach C P) (z, y) ∧ ∀ c, ∀ d ∈ names z c, sig.Named C P (.inl c) d := by
  obtain ⟨c, m, u⟩ := m; dsimp only at u; subst u; have r := Sig.Named.reach (σ := sig) (P := P) (e := (z, c)) (by simp only [i.1, i.2, if_true]; exact n) m; exact ⟨⟨c, r, rfl⟩, fun _ _ o => .inr ⟨_, r, o⟩⟩
theorem Path.cl {l a w r d} (t : Path (fst C) l a w r d) (n : sig.Named C P (.inl (r.head?.elim (4, l, a) (5, l, ·.1))) d) : Path (fst (sig.Reach C P)) l a w r d := by
  induction t with
  | col t => refine .col ?_; induction t with
    | first i m => exact .first i (rch m i n).1
    | next i m _ ih => have r := rch m i n; exact .next i r.1 (ih (r.2 _ _ (by simp [names, i.2])))
  | @node b s r z y i h m _ ih => have u := rch m i n; exact .node i h u.1 (ih (u.2 _ _ (by cases r <;> simp at h <;> simpa [names, i.2, *] using part_mem z s)))
theorem Path.uniq (hc : ¬ sig.Col C) {l a w w' r d} (t : Path (fst C) l a w r d) : ∀ {d'}, Path (fst C) l a w' r d' → d = d' → w = w' := by
  induction t with
  | col t =>
    intro d' u e; obtain _ | _ := u; rename_i u
    induction t generalizing w' d' with
    | first i m => cases u with | first i' m' => rw [same hc m m' i i' e]
    | next i m _ ih => cases u with | next i' m' u => cases same hc m m' i i' e; rw [ih rfl u]
  | node i _ m _ ih => intro _ u e; cases u with | node i' _ m' u => cases same hc m m' i i' e; exact ih u rfl
/-- fd = first state; cm n = number of steps, up to step n, whose words are the tops of the next tree; by tree: last block of a column, words, depth, route -/
structure HF where
  X : Type
  fd : X → D
  inj : Function.Injective fd
  (cm nc nw dp : X → ℕ → ℕ)
  rt : X → ℕ → ℕ → List (ℕ × ℕ)
namespace HF
variable (N : HF) (x : N.X)
def Opn (B : In × Out → Prop) (l : ℕ) (r : List In) (i : ℕ) (s : List K) : Prop := ∃ z ∈ r[i / 2 ^ N.dp x l / 2]?, (tag z).1 = 1 ∧ N.rt x l i ≠ [] ∧
  ∃ w, Path B l (N.nc x l) w (N.rt x l i) (part z (1 + i / 2 ^ N.dp x l % 2)) ∧ s = w.take (N.nw x l)
/-- newest step first -/
inductive Tx (C : Log In Cell) : List (In × Cell) → In → Prop
  | start {z} : Is z 1 0 0 → z.cv = N.fd x → Tx C [] z
  | more {L e z} : Tx C L e.1 → C e → Is z 1 (L.length + 1) 0 → z.cv = low (e.2 0) → Tx C (e :: L) z
def rs (H : List In) (z : In) : List (List In) := if N.cm x H.length = 0 then [] else [((z :: H).take (N.cm x H.length)).reverse]
def past : List (In × Cell) → List (Itm In (List In) Cell)
  | [] => []
  | e :: L => past L ++ [.msg e.1] ++ (N.rs x (L.map (·.1)) e.1).map .root ++ [.coin e.2]
variable {N x}
theorem rroot (l : List (List In)) : roots (l.map (.root : _ → Itm In _ Cell)) = l := by induction l <;> simp [roots, *]
theorem rs_mem {H z r u} (m : r ∈ N.rs x H z) (n : u ∈ r) : u ∈ z :: H := by unfold rs at m; split at m; cases m; cases List.mem_singleton.1 m; exact List.mem_of_mem_take (List.mem_reverse.1 n)
theorem past_mem {r u} : ∀ L, r ∈ roots (N.past x L) → u ∈ r → u ∈ L.map (·.1)
  | [], m, _ => by cases m
  | e :: L, m, n => by simp only [past, roots_append, roots, rroot, List.append_nil, List.mem_append] at m; exact m.elim (fun m => .tail _ (past_mem L m n)) (rs_mem · n)
theorem Tx.is {L z} (h : N.Tx x C L z) : Is z 1 L.length 0 ∧ ∀ e ∈ L, C e := by induction h with | start => simp [*] | more _ m i _ ih => exact ⟨i, List.forall_mem_cons.2 ⟨m, ih.2⟩⟩
theorem Tx.mono (s : ∀ e, C e → C' e) {L z} (t : N.Tx x C L z) : N.Tx x C' L z := by induction t with | start a b => exact .start a b | more _ m a b ih => exact .more ih (s _ m) a b
theorem Tx.cl {L z} (h : N.Tx x C L z) (w : ∀ c, ∀ d ∈ names z c, sig.Named C P (.inl c) d) : N.Tx x (sig.Reach C P) L z := by
  induction h with
  | start a b => exact .start a b
  | @more L e z t m a b ih =>
    have r : sig.Reach C P e := Sig.Named.reach (by simpa [t.is.1.1, t.is.1.2, ← b] using w (1, L.length, 0) z.cv (by simp [names, a.2])) m
    exact .more (ih fun _ _ o => .inr ⟨e, r, o⟩) r a b
theorem Tx.uniq (hc : ¬ sig.Col C) {x' L L' z} (h : N.Tx x C L z) (h' : N.Tx x' C L' z) : x = x' ∧ L = L' := by
  induction h generalizing L' with
  | start a b => cases h' with
    | start _ b' => exact ⟨N.inj (b.symm.trans b'), rfl⟩
    | more _ _ a' => cases a.2.symm.trans a'.2
  | more t m a b ih => cases h' with
    | start a' => cases a.2.symm.trans a'.2
    | more t' m' a' b' =>
      cases Sig.uniq hc m m' (by simpa [t.is.1.1, t.is.1.2, t'.is.1.1, t'.is.1.2] using a.2.symm.trans a'.2) (b.symm.trans b')
      exact ⟨(ih t').1, by rw [(ih t').2]⟩
variable (N)
@[reducible] noncomputable def fmt : Fmt sig N.X In (List K) where
  R := List In
  ptr _ _ r c d := ∃ z ∈ r, sig.W z c d
  Chain C x tr z := ∃ L, N.Tx x C L z ∧ tr = N.past x L ++ [.msg z] ++ (N.rs x (L.map (·.1)) z).map .root
  Opens C x := N.Opn x (fst C)
  chain_mono s := fun ⟨L, t, e⟩ => ⟨L, t.mono s, e⟩
  opens_mono s := fun ⟨z, a, b, c, w, t, e⟩ => ⟨z, a, b, c, w, t.mono fun _ _ _ m => m.imp fun _ u => ⟨s _ u.1, u.2⟩, e⟩
  chain_cl := fun ⟨L, t, e⟩ => ⟨L, t.cl fun _ _ => .inl, e⟩
  chain_ptr := by
    rintro C x _ z l r ⟨L, t, rfl⟩ m c d ⟨u, n, w⟩
    have := past_mem (N := N) (x := x) ((z, default) :: L) (by rw [past, roots_append]; exact List.mem_append_left _ (List.mem_of_getElem? m)) n
    obtain rfl | y := List.mem_cons.1 this; exact .inl w
    obtain ⟨e, me, rfl⟩ := List.mem_map.1 y; exact .inr ⟨e, (t.cl fun _ _ => .inl).is.2 e me, w⟩
  chain_uniq hc := by rintro ⟨L, t, rfl⟩ ⟨L', t', rfl⟩; obtain ⟨rfl, rfl⟩ := t.uniq hc t'; exact ⟨rfl, rfl⟩
  opens_cl := fun ⟨z, a, b, c, w, t, e⟩ => ⟨z, a, b, c, w, t.cl (.inl ⟨z, List.mem_of_getElem? a, by
    obtain ⟨_, _, u⟩ := List.exists_cons_of_ne_nil c; simpa [u, Sig.W, names, b] using part_mem z _⟩), e⟩
  opens_uniq hc := by rintro ⟨z, a, -, -, w, t, rfl⟩ ⟨z', a', -, -, w', t', rfl⟩; cases Option.mem_unique a a'; rw [t.uniq hc t' rfl]
end HF
variable {α : Type}
def norm : IOP (List K) Cell (List K) α → D → IOP In Cell (List K) α
  | .ret a, _ => .ret a
  | .rej, _ => .rej
  | .send n k, _ => .send n fun z => norm (k (w8 z)) z.cv
  | .commit n k, v => .commit n (norm k v)
  | .coin n k, v => .coin n fun c => norm (k fun j => outp v (c j)) v
  | .read l i k, v => .read l i fun s => norm (k s) v
theorem norm_safe {ε Φ} {p : IOP (List K) Cell (List K) α} {T} (v) (h : p.Safe ε Φ T) : (norm p v).Safe ε Φ T := by
  induction p generalizing T v with
  | ret => exact h
  | rej => trivial
  | send n k ih => exact fun _ => ih _ _ (h _)
  | commit n k ih => exact fun u => ih _ (h u)
  | coin n k ih => exact le_trans (Nat.cast_le.2 (card_le_card_of_injOn (Equiv.piCongrRight fun _ => outp v) (fun c m => mf.2 ⟨mem_univ _, fun s => (mf.1 m).2 (ih _ _ s)⟩) (Equiv.injective _).injOn)) h
  | read l i k ih => exact fun s e => ih _ _ (h s e)
def Agree (B : In × Out → Prop) (z : In) (y : Out) (c : Cell) : Prop := c 0 = y ∧ ∀ (j : Fin 256) y', B (st z (tg 2 (tag z).2.1 j), y') → c j.succ = y'
/-- acceptance on single calls: state, steps so far, roots -/
inductive Ex (B : In × Out → Prop) (N : HF) (x : N.X) : IOP (List K) Cell (List K) α → D → List In → List (List In) → α → Prop
  | ret {a s H r} : Ex B N x (.ret a) s H r a
  | step {n k k' H r a z y} : Is z 1 H.length 0 → B (z, y) → k (w8 z) = (if N.cm x H.length = 0 then .coin 0 k' else .commit 0 (.coin 0 k')) →
      (∀ c, Agree B z y c → Ex B N x (k' c) y.lo (z :: H) (r ++ N.rs x H z) a) → Ex B N x (.send n k) z.cv H r a
  | read {l i k s H r a u w} : r[l]? = some u → N.Opn x B l u i w → Ex B N x (k w) s H r a → Ex B N x (.read l i k) s H r a
theorem ent (z y) (h : (tag z).1 ≠ 2) : prim C (z, y) → fst C (z, y) := by simp only [prim, fst, own, h, false_and, and_false, dite_false, imp_self]
variable {N : HF}
theorem Ex.acc (fn : ∀ z c c', C (z, c) → C (z, c') → c = c') {x} {p : IOP (List K) Cell (List K) α} {s H r a} (h : Ex (prim C) N x p s H r a) :
    ∀ L v, H = L.map (·.1) → r = roots (N.past x L) → (∀ z, Is z 1 L.length 0 → z.cv = s → N.Tx x C L z) → ∃ suf, N.fmt.Acc C x (norm p v) (N.past x L) suf a := by
  induction h with
  | ret => exact fun _ _ _ _ _ => ⟨[], .ret⟩
  | @step n k k' H r a z y i m e _ ih =>
    rintro L v rfl rfl t
    replace m := ent _ _ (by simp [i.2]) m; obtain ⟨c, m, u⟩ := m; dsimp only at u m; subst u
    have tx := t z (by simpa using i) rfl
    obtain ⟨suf, u⟩ := ih (fun j => outp z.cv (c j)) ⟨rfl, fun j y' ⟨c', m', e'⟩ => by
        have s := is_st z (k := 2) (a := (tag z).2.1) (b := j) ⟨by omega, by rw [i.2]; exact i.eq.2.2.1, by omega⟩
        simp only [own, s.1, s.2, j.2, and_self, dite_true] at m' e'
        rw [i.2] at m'; exact fn z c' c (i.eq.1 ▸ m') m ▸ e'⟩ ((z, c) :: L) z.cv rfl (by simp [HF.past, roots_append, roots, HF.rroot]) fun u a b => .more tx m a b
    have ch : N.fmt.Chain C x _ z := ⟨L, tx, rfl⟩
    simp only [HF.past, HF.rs] at u ch
    split at e <;> simp only [*, if_true, if_false, List.map_nil, List.append_nil, List.map_cons] at u ch
    exacts [⟨_, .send (by rw [e]; exact .coin ch m u)⟩, ⟨_, .send (by rw [e]; exact .commit (.coin ch m u))⟩]
  | read m o _ ih => exact fun L v a b t => (ih L v a b t).imp fun _ c => .read (b ▸ m) (have ⟨z, a, b, c, w, t, e⟩ := o; ⟨z, a, b, c, w, t.mono ent, e⟩) c
variable (N) (p : N.X → IOP (List K) Cell (List K) α) (Φ : N.X → List (Tab (List K)) → α → Prop)
def HF.Know (D : Finset (In × Cell)) : Prop := ∀ x a, Ex (prim (· ∈ D)) N x (p x) (N.fd x) [] [] a → ∃ tr, N.fmt.Acc (· ∈ D) x (norm (p x) default) [] tr a ∧ Φ x (N.fmt.tabs (· ∈ D) x tr) a
variable {N p Φ}
/-- One step on the slice: Q e + 3 Q^2 / 2^257; calls off the slice are free -/
theorem knowH {ε : ℝ} (s : ∀ x, (p x).Safe ε (Φ x) []) (e0 : 1 / 2 ^ 168 ≤ ε) {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 131) (A : OP _ (In × Cell) β) (hQ : ∀ ω, (A.calls (bun.ideal.ans ω)).length ≤ Q) :
    bun.ideal.Pr (fun ω => ¬ N.Know p Φ (bun.ideal.log ω A ∅)) ≤ ρ * (Q * ε + 3 / 2 * Q ^ 2 / 2 ^ 256) := by
  have e1 : 0 ≤ ε := le_trans (by positivity) e0
  have r0 := zero_le_one.trans rho1
  have ro : 2 ^ 131 * 257 < Fintype.card Out ∧ (Fintype.card Out : ℝ) ≤ ρ * (Fintype.card Out - (2 ^ 131 : ℕ) * (257 : ℕ) * (257 : ℕ) : ℝ) := by
    rw [card_O]; set_option exponentiation.threshold 600 in norm_num [ρ]
  have rp := rho_pow ro.1 (by omega) ro.2 r0
  have st := bun.step (R := sig.Rb (N.fmt.Bad ε (fun x => norm (p x) default) Φ)) (u := ε) (v := 3 / 2 ^ 256) e1 (by positivity) ro.1 rp.1 rp.2
    (fun D x n => by have := wt.fwd (fun B x => N.fmt.bad_density _ _ e1 B x) D x n; rw [Nat.cast_zero, zero_mul, add_zero, Nat.cast_ofNat, mul_one_div] at this; exact this) fun D k y _ n => by
      refine le_trans (Nat.cast_le.2 (card_le_card fun v m => mf.2 ⟨mem_univ _, ?_⟩)) (wf_density.trans (mul_le_mul_of_nonneg_right (e0.trans (le_add_of_nonneg_right (by positivity))) (by positivity)))
      obtain ⟨f, c, -, b⟩ := (mf.1 m).2
      have : Sl (bun.own (k, v)).1 := by
        by_contra g
        refine ((Sig.flip fun u => ?_).1 b).elim n fun ⟨_, _, _, ⟨_, t, _⟩, _⟩ => g t.is.1.1
        simp only [Sig.L1, Sig.forb, if_neg g, Sum.elim_inr, mem_union, mem_biUnion, notMem_empty, false_or, or_false] at u
        obtain ⟨e, me, u⟩ := u; split_ifs at u with a b b; cases b; cases u; exact f e me (Sum.inr.inj b); cases u
      have g : Sl (eI.symm (k.elim id fun _ => default, v)) := by dsimp only [bun] at this; unfold own at this; split at this; exacts [‹_ ∧ _›.1, this]
      have g1 : v.hi = cT v.hi.c := g.1; have g2 : v.hi.c.toNat / _ = _ := g.2
      exact ⟨congrArg (·.a) g1, congrArg (·.b) g1, by omega, by rw [show v.hi.d = _ from congrArg (·.d) g1]; show 0x1b00000040 < 2 ^ 40; decide⟩
  refine (bun.ideal.bound0 (by positivity) (by positivity) st Sig.not_rb_empty q0 A hQ fun ω c => by_contra fun n => c fun x a t => ?_).trans (le_of_eq (by ring))
  have g := bun.ideal.log_gr ω A ∅ fun _ m => (notMem_empty _ m).elim
  exact (t.acc (fun _ _ _ m m' => (g _ m).symm.trans (g _ m')) [] _ rfl rfl fun _ => .start).imp fun _ k => ⟨k, N.fmt.readout (fun _ _ => id) n (norm_safe _ (s x)) k⟩
/-- at 2^-132: below 1 at 0.79 x 2^128 calls (127.66 bits) -/
theorem bitsH : ρ * ((79 * 2 ^ 128 / 100 : ℝ) * (1 / 2 ^ 132) + 3 / 2 * (79 * 2 ^ 128 / 100) ^ 2 / 2 ^ 256) < 1 := by norm_num [ρ]
#print axioms knowH
end TowerProofs.HiddenChildSlice
