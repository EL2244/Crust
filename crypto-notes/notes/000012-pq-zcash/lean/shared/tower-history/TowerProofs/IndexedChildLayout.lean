import TowerProofs.PlainOracleStep
import LedgerRules.MaskedVerifierText
/-! The hidden child with index tags: its slice of BLAKE3's cipher, the layout, one plain step. A class = one tag; a call names one value in each other class. -/
open Finset Classical
set_option maxRecDepth 8000
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.ChildLayoutSteps
open TowerField Rows
open CompiledCircuits.MaskedVerifierText (tg)
open BlakeCipher hiding Cell sig own prim ideal bun wt own_inj Path Agree Ex Inv step
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
def cT (t : K) : D := ⟨0xBB67AE856A09E667#64, 0xA54FF53A3C6EF372#64, t, 0x1b00000040#64⟩
def kd (t : K) : ℕ := t.toNat / 4294967296 % 16
/-- The slice, that is, the calls reserved for the history proof: length 64, flags 27, and its domain-separation tag 0x332 in the top 16 bits of the counter -/
def Is (z : In) (t : K) : Prop := z.ct = cT t ∧ t.toNat / 281474976710656 = 0x332
abbrev Sl (z : In) : Prop := Is z z.ct.c
theorem Is.c {z t} (h : Is z t) : z.ct.c = t := congrArg (·.c) h.1
theorem Is.sl {z t} (h : Is z t) : Sl z := by rw [Sl, h.c]; exact h
def st (z : In) (t : K) : In := { z with ct := cT t }
theorem tg_nat {k a b i} (h : k < 16 ∧ a < 16 ∧ b < 256 ∧ i < 4294967296) : (tg k a b i).toNat = i + 4294967296 * (k + 16 * a + 256 * b + 0x3320000) := by delta tg; rw [BitVec.toNat_ofNat]; omega
def ix (t : K) : ℕ := t.toNat % 4294967296
def jx (t : K) : ℕ := t.toNat / 1099511627776 % 256
abbrev Cell := Fin 257 → Out
noncomputable instance : Fintype Cell := @Pi.instFintype _ _ (fun a b => instDecidableEqFin _ a b) _ _
noncomputable def own (z : In) : In × Fin 257 := if z.ct = cT (tg 2 0 (jx z.ct.c) (ix z.ct.c)) then (st z (tg 1 0 0 (ix z.ct.c)), ⟨jx z.ct.c + 1, by unfold jx; omega⟩) else (z, 0)
theorem ix_tg {k a b i} (h : k < 16 ∧ a < 16 ∧ b < 256 ∧ i < 4294967296) : ix (tg k a b i) = i ∧ jx (tg k a b i) = b ∧ kd (tg k a b i) = k ∧ (tg k a b i).toNat / 281474976710656 = 0x332 := by rw [ix, jx, kd, tg_nat h]; omega
theorem own_inj : Function.Injective own := Function.LeftInverse.injective (g := fun p => if p.2 = 0 then p.1 else st p.1 (tg 2 0 (p.2 - 1) (ix p.1.ct.c))) fun z => by
  unfold own; split
  · next h => dsimp only; rw [if_neg (by simp), show ix (st z (tg 1 0 0 (ix z.ct.c))).ct.c = _ from (ix_tg (by unfold ix; omega)).1]; exact congrArg (fun c => { z with ct := c }) h.symm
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
/-- The ideal-cipher model: the cipher inside BLAKE3's compression function is replaced by a uniform one on 512-bit states under 512-bit keys, queried in both directions. A cell shows its values. -/
theorem cell_own (ω z) : bun.cell ω (own z).1 (own z).2 = ω (.inl (z.m0, z.m1)) ⟨z.cv, z.ct⟩ := congrArg (fun p => ω p.1 p.2) (bun.own_pt (.inl (z.m0, z.m1)) ⟨z.cv, z.ct⟩ rfl)
/-- calls with their output blocks -/
def prim (C : Log In Cell) (g : In × Out) : Prop := ∃ c, C ((own g.1).1, c) ∧ outp g.1.cv (c (own g.1).2) = g.2
def fst (C : Log In Cell) (g : In × Out) : Prop := ∃ c, C (g.1, c) ∧ outp g.1.cv (c 0) = g.2
def w8 (z : In) : List K := z.m0.l ++ z.m1.l
def part (z : In) (s : ℕ) : D := if s = 0 then z.cv else if s = 1 then z.m0 else z.m1
/-- sl t c = the part of a call with tag t that names a call with tag c; cm n = number of steps, up to step n, that hold the tops of the next tree; by tree: words, step of the top, tags from the top down -/
structure HF where
  sl : K → K → ℕ
  s0 : ∀ t c, kd t = 1 → kd c = 1 → sl t c = 0
  fd : D
  (cm nw : ℕ → ℕ)
  top : ℕ → ℕ → ℕ
  rt : ℕ → ℕ → List (K × Bool)
namespace HF
variable (N : HF)
noncomputable def names (z : In) (c : K) : Finset D := if c = z.ct.c then ∅ else {part z (N.sl z.ct.c c)}
@[reducible] noncomputable def sig : Sig In Cell := ⟨K ⊕ In, D, fun z => if Sl z then .inl z.ct.c else .inr z, fun e => low (e.2 0), fun z c => c.elim (N.names z) fun _ => ∅⟩
theorem win0 (z) : N.sig.win z (N.sig.cls z) = ∅ := by dsimp only; split; exacts [if_pos rfl, rfl]
theorem wt : N.sig.Wt (1 / 2 ^ 256) 1 0 where
  p0 := by positivity
  hp x d := by
    convert cell_density (J := 257) 0 (low · = d) (p := 1 / 2 ^ 256) (le_trans (le_of_eq (congrArg _ (card_equiv (t := {y | y.lo = d}) (outp default) fun _ => by simp [outp]))) (by simpa using low_density {d}))
  hw c e := by
    unfold Sig.forb; split
    · next h => subst h; rw [win0]; simp
    · cases c; swap; simp
      simp only [Sum.elim_inl, names, empty_union]; split <;> simp
  h0 x := by rw [win0]; rfl
/-- a column (flag true: the block holds data) and the nodes above it -/
inductive Pa (B : In × Out → Prop) : List (K × Bool) → List K → D → Prop
  | first {t z y} : Is z t.1 → kd t.1 ≠ 2 → B (z, y) → Pa B [t] (z.cv.l ++ w8 z) y.lo
  | next {t c r z y w} : Is z t.1 → kd t.1 ≠ 2 → c.1 ≠ t.1 → B (z, y) → Pa B (c :: r) w (part z (N.sl t.1 c.1)) → Pa B (t :: c :: r) (if t.2 then w ++ w8 z else w) y.lo
def Opn (B : In × Out → Prop) (l : ℕ) (r : List In) (i : ℕ) (s : List K) : Prop := ∃ z ∈ r[N.top l i]?, ∃ c ∈ (N.rt l i).head?, c.1 ≠ z.ct.c ∧ ∃ w, N.Pa B (N.rt l i) w (part z (N.sl z.ct.c c.1)) ∧ s = w.take (N.nw l)
section
variable {N} {B B' : In × Out → Prop} {C C' : Log In Cell} {P : K ⊕ In → D → Prop}
theorem Pa.mono (s : ∀ z y, kd z.ct.c ≠ 2 → B (z, y) → B' (z, y)) {w r d} (t : N.Pa B r w d) : N.Pa B' r w d := by
  induction t with
  | first i k m => exact .first i k (s _ _ (i.c ▸ k) m)
  | next i k n m _ ih => exact .next i k n (s _ _ (i.c ▸ k) m) ih
theorem same (hc : ¬ N.sig.Col C) {z y z' y' t} (m : fst C (z, y)) (m' : fst C (z', y')) (i : Is z t) (i' : Is z' t) (e : y.lo = y'.lo) : z = z' := by
  obtain ⟨c, m, u⟩ := m; obtain ⟨c', m', u'⟩ := m'; dsimp only at u u'; subst u u'; exact congrArg Prod.fst (Sig.uniq hc m m' (by simp only [i.sl, i'.sl, if_true, i.c, i'.c]) e)
theorem rch {z y t} (m : fst C (z, y)) (i : Is z t) (n : N.sig.Named C P (.inl t) y.lo) : fst (N.sig.Reach C P) (z, y) ∧ ∀ c, ∀ d ∈ N.names z c, N.sig.Named C P (.inl c) d := by
  obtain ⟨c, m, u⟩ := m; dsimp only at u; subst u; have r := Sig.Named.reach (σ := N.sig) (P := P) (e := (z, c)) (by simp only [i.sl, if_true, i.c]; exact n) m; exact ⟨⟨c, r, rfl⟩, fun _ _ o => .inr ⟨_, r, o⟩⟩
theorem Pa.cl {w r d} (t : N.Pa (fst C) r w d) (n : ∀ c ∈ r.head?, N.sig.Named C P (.inl c.1) d) : N.Pa (fst (N.sig.Reach C P)) r w d := by
  induction t with
  | first i k m => exact .first i k (rch m i (n _ rfl)).1
  | next i k e m _ ih => have r := rch m i (n _ rfl); exact .next i k e r.1 (ih (by rintro _ ⟨⟩; exact r.2 _ _ (by simp [names, i.c, e])))
theorem Pa.uniq (hc : ¬ N.sig.Col C) {w w' r d} (t : N.Pa (fst C) r w d) : ∀ {d'}, N.Pa (fst C) r w' d' → d = d' → w = w' := by
  induction t generalizing w' with
  | first i _ m => intro _ u e; cases u with | first i' _ m' => rw [same hc m m' i i' e]
  | next i _ _ m _ ih => intro _ u e; cases u with | next i' _ _ m' u => cases same hc m m' i i' e; rw [ih u rfl]
end
def St (z : In) (n : ℕ) : Prop := Is z (tg 1 0 0 n) ∧ n < 4294967296
theorem St.eq {z n} (h : St z n) : ix z.ct.c = n ∧ kd z.ct.c = 1 := by rw [h.1.c]; have := ix_tg (k := 1) (a := 0) (b := 0) ⟨by omega, by omega, by omega, h.2⟩; exact ⟨this.1, this.2.2.1⟩
/-- newest step first -/
inductive Tx (C : Log In Cell) : List (In × Cell) → In → Prop
  | start {z} : St z 0 → z.cv = N.fd → Tx C [] z
  | more {L e z} : Tx C L e.1 → C e → St z (L.length + 1) → z.cv = low (e.2 0) → Tx C (e :: L) z
def rs (H : List In) (z : In) : List (List In) := if N.cm H.length = 0 then [] else [((z :: H).take (N.cm H.length)).reverse]
def past : List (In × Cell) → List (Itm In (List In) Cell)
  | [] => []
  | e :: L => past L ++ [.msg e.1] ++ (N.rs (L.map (·.1)) e.1).map .root ++ [.coin e.2]
variable {N} {C C' : Log In Cell} {P : K ⊕ In → D → Prop}
theorem rroot (l : List (List In)) : roots (l.map (.root : _ → Itm In _ Cell)) = l := by induction l <;> simp [roots, *]
theorem rs_mem {H z r u} (m : r ∈ N.rs H z) (n : u ∈ r) : u ∈ z :: H := by unfold rs at m; split at m; cases m; cases List.mem_singleton.1 m; exact List.mem_of_mem_take (List.mem_reverse.1 n)
theorem past_mem {r u} : ∀ L, r ∈ roots (N.past L) → u ∈ r → u ∈ L.map (·.1)
  | [], m, _ => by cases m
  | e :: L, m, n => by simp only [past, roots_append, roots, rroot, List.append_nil, List.mem_append] at m; exact m.elim (fun m => .tail _ (past_mem L m n)) (rs_mem · n)
theorem Tx.is {L z} (h : N.Tx C L z) : HF.St z L.length ∧ ∀ e ∈ L, C e := by induction h with | start => simp [*] | more _ m i _ ih => exact ⟨i, List.forall_mem_cons.2 ⟨m, ih.2⟩⟩
theorem Tx.mono (s : ∀ e, C e → C' e) {L z} (t : N.Tx C L z) : N.Tx C' L z := by induction t with | start a b => exact .start a b | more _ m a b ih => exact .more ih (s _ m) a b
theorem Tx.cl {L z} (h : N.Tx C L z) (w : ∀ c, ∀ d ∈ N.names z c, N.sig.Named C P (.inl c) d) : N.Tx (N.sig.Reach C P) L z := by
  induction h with
  | start a b => exact .start a b
  | @more L e z t m a b ih =>
    have i := t.is.1
    have r : N.sig.Reach C P e := Sig.Named.reach (by
      simp only [i.1.sl, if_true, ← b]; exact w _ _ (by rw [names, if_neg fun x => by have := i.eq.1; have := a.eq.1; rw [x] at *; omega, N.s0 _ _ a.eq.2 i.eq.2]; exact mem_singleton_self _)) m
    exact .more (ih fun _ _ o => .inr ⟨e, r, o⟩) r a b
theorem Tx.uniq (hc : ¬ N.sig.Col C) {L L' z} (h : N.Tx C L z) (h' : N.Tx C L' z) : L = L' := by
  induction h generalizing L' with
  | start a b => cases h' with
    | start => rfl
    | more _ _ a' => cases a.eq.1.symm.trans a'.eq.1
  | more t m a b ih => cases h' with
    | start a' => cases a.eq.1.symm.trans a'.eq.1
    | more t' m' a' b' =>
      cases Sig.uniq hc m m' (by simp only [t.is.1.1.sl, t'.is.1.1.sl, if_true, t.is.1.1.c, t'.is.1.1.c, Nat.succ.inj (a.eq.1.symm.trans a'.eq.1)]) (b.symm.trans b')
      rw [ih t']
variable (N)
@[reducible] noncomputable def fmt : Fmt N.sig Unit In (List K) where
  R := List In
  ptr _ _ r c d := ∃ z ∈ r, N.sig.W z c d
  Chain C x tr z := ∃ L, N.Tx C L z ∧ tr = N.past L ++ [.msg z] ++ (N.rs (L.map (·.1)) z).map .root
  Opens C x := N.Opn (fst C)
  chain_mono s := fun ⟨L, t, e⟩ => ⟨L, t.mono s, e⟩
  opens_mono s := fun ⟨z, a, b, c, d, w, t, e⟩ => ⟨z, a, b, c, d, w, t.mono fun _ _ _ m => m.imp fun _ u => ⟨s _ u.1, u.2⟩, e⟩
  chain_cl := fun ⟨L, t, e⟩ => ⟨L, t.cl fun _ _ => .inl, e⟩
  chain_ptr := by
    rintro C x _ z l r ⟨L, t, rfl⟩ m c d ⟨u, n, w⟩
    have := past_mem (N := N) ((z, default) :: L) (by rw [past, roots_append]; exact List.mem_append_left _ (List.mem_of_getElem? m)) n
    obtain rfl | y := List.mem_cons.1 this; exact .inl w
    obtain ⟨e, me, rfl⟩ := List.mem_map.1 y; exact .inr ⟨e, (t.cl fun _ _ => .inl).is.2 e me, w⟩
  chain_uniq hc := by rintro ⟨L, t, rfl⟩ ⟨L', t', rfl⟩; obtain rfl := t.uniq hc t'; exact ⟨rfl, rfl⟩
  opens_cl := fun ⟨z, a, b, c, d, w, t, e⟩ => ⟨z, a, b, c, d, w, t.cl fun _ u => Option.mem_unique c u ▸ .inl ⟨z, List.mem_of_getElem? a, by simp [Sig.W, names, d]⟩, e⟩
  opens_uniq hc := by rintro ⟨z, a, b, c, -, w, t, rfl⟩ ⟨z', a', b', c', -, w', t', rfl⟩; cases Option.mem_unique a a'; cases Option.mem_unique c c'; rw [t.uniq hc t' rfl]
end HF
variable {α : Type} {C : Log In Cell}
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
def Agree (B : In × Out → Prop) (z : In) (y : Out) (c : Cell) : Prop := c 0 = y ∧ ∀ (j : Fin 256) y', B (st z (tg 2 0 j (ix z.ct.c)), y') → c j.succ = y'
/-- acceptance on single calls: state, steps so far, roots -/
inductive Ex (B : In × Out → Prop) (N : HF) : IOP (List K) Cell (List K) α → D → List In → List (List In) → α → Prop
  | ret {a s H r} : Ex B N (.ret a) s H r a
  | step {n k k' H r a z y} : HF.St z H.length → B (z, y) → k (w8 z) = (if N.cm H.length = 0 then .coin 0 k' else .commit 0 (.coin 0 k')) →
      (∀ c, Agree B z y c → Ex B N (k' c) y.lo (z :: H) (r ++ N.rs H z) a) → Ex B N (.send n k) z.cv H r a
  | read {l i k s H r a u w} : r[l]? = some u → N.Opn B l u i w → Ex B N (k w) s H r a → Ex B N (.read l i k) s H r a
theorem ent (z y) (h : kd z.ct.c ≠ 2) : prim C (z, y) → fst C (z, y) := by
  have : own z = (z, 0) := if_neg fun e => h ((congrArg (fun c : D => kd c.c) e).trans (ix_tg (k := 2) (a := 0) (b := jx z.ct.c) (i := ix z.ct.c) (by unfold ix jx; omega)).2.2.1)
  simp only [prim, fst, this, imp_self]
variable {N : HF}
theorem Ex.acc (fn : ∀ z c c', C (z, c) → C (z, c') → c = c') {p : IOP (List K) Cell (List K) α} {s H r a} (h : Ex (prim C) N p s H r a) :
    ∀ L v, H = L.map (·.1) → r = roots (N.past L) → (∀ z, HF.St z L.length → z.cv = s → N.Tx C L z) → ∃ suf, N.fmt.Acc C () (norm p v) (N.past L) suf a := by
  induction h with
  | ret => exact fun _ _ _ _ _ => ⟨[], .ret⟩
  | @step n k k' H r a z y i m e _ ih =>
    rintro L v rfl rfl t
    replace m := ent _ _ (by simp [i.eq.2]) m; obtain ⟨c, m, u⟩ := m; dsimp only at u m; subst u
    have tx := t z (by simpa using i) rfl
    obtain ⟨suf, u⟩ := ih (fun j => outp z.cv (c j)) ⟨rfl, fun j y' ⟨c', m', e'⟩ => by
        have s := ix_tg (k := 2) (a := 0) (b := j) (i := ix z.ct.c) (by unfold ix; omega)
        have o : own (st z (tg 2 0 j (ix z.ct.c))) = (z, j.succ) := by
          have c : (st z (tg 2 0 j (ix z.ct.c))).ct.c = tg 2 0 j (ix z.ct.c) := rfl
          rw [own, if_pos (by rw [c, s.1, s.2.1]; rfl)]; simp only [c, s.1, s.2.1]
          exact Prod.ext (show st z (tg 1 0 0 (ix z.ct.c)) = z by rw [i.eq.1, st, ← i.1.1]) rfl
        simp only [o] at m' e'; exact fn z c' c m' m ▸ e'⟩ ((z, c) :: L) z.cv rfl (by simp [HF.past, roots_append, roots, HF.rroot]) fun u a b => .more tx m a b
    have ch : N.fmt.Chain C () _ z := ⟨L, tx, rfl⟩
    simp only [HF.past, HF.rs] at u ch
    split at e <;> simp only [*, if_true, if_false, List.map_nil, List.append_nil, List.map_cons] at u ch
    exacts [⟨_, .send (by rw [e]; exact .coin ch m u)⟩, ⟨_, .send (by rw [e]; exact .commit (.coin ch m u))⟩]
  | read m o _ ih => exact fun L v a b t => (ih L v a b t).imp fun _ c => .read (b ▸ m) (have ⟨z, a, b, c, d, w, t, e⟩ := o; ⟨z, a, b, c, d, w, t.mono ent, e⟩) c
variable (N) (p : IOP (List K) Cell (List K) α) (Φ : List (Tab (List K)) → α → Prop)
def HF.Know (D : Finset (In × Cell)) : Prop := ∀ a, Ex (prim (· ∈ D)) N p N.fd [] [] a → ∃ tr, N.fmt.Acc (· ∈ D) () (norm p default) [] tr a ∧ Φ (N.fmt.tabs (· ∈ D) () tr) a
variable {N p Φ}
theorem sl_density : (#{x : Out | ∃ t, x.hi = cT t} : ℝ) ≤ 1 / 2 ^ 192 * Fintype.card Out := by
  have : #{x : Out | ∃ t, x.hi = cT t} ≤ #((univ : Finset (D × K)).image fun p => Out.mk p.1 (cT p.2)) := card_le_card fun x m => have ⟨t, e⟩ := (mf.1 m).2; mem_image.2 ⟨(x.lo, t), mem_univ _, e ▸ rfl⟩
  refine (Nat.cast_le.mpr (this.trans card_image_le)).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_prod, card_O, card_D, card_K, ← pow_add, Nat.cast_pow, Nat.cast_pow, show 512 = 192 + (256 + 64) from rfl, pow_add _ 192]; field_simp; norm_num
/-- ONE STEP on the slice: Q e + Q^2 / 2^257; calls off the slice are free -/
theorem knowH {ε : ℝ} (s : p.Safe ε Φ []) (e0 : 1 / 2 ^ 192 ≤ ε) {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 131) (A : OP _ (In × Cell) β) (hQ : ∀ ω, (A.calls (bun.ideal.ans ω)).length ≤ Q) :
    bun.ideal.Pr (fun ω => ¬ N.Know p Φ (bun.ideal.log ω A ∅)) ≤ ρ * (Q * ε + 1 / 2 * Q ^ 2 / 2 ^ 256) := by
  have e1 : 0 ≤ ε := le_trans (by positivity) e0
  have r0 := zero_le_one.trans rho1
  have ro : 2 ^ 131 * 257 < Fintype.card Out ∧ (Fintype.card Out : ℝ) ≤ ρ * (Fintype.card Out - (2 ^ 131 : ℕ) * (257 : ℕ) * (257 : ℕ) : ℝ) := by
    rw [card_O]; set_option exponentiation.threshold 600 in norm_num [ρ]
  have rp := rho_pow ro.1 (by omega) ro.2 r0
  have st := bun.step (R := N.sig.Rb (N.fmt.Bad ε (fun _ => norm p default) fun _ => Φ)) (u := ε) (v := 1 / 2 ^ 256) e1 (by positivity) ro.1 rp.1 rp.2
    (fun D x n => by have := N.wt.fwd (fun B x => N.fmt.bad_density _ _ e1 B x) D x n; rw [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at this; exact this) fun D k y _ n => by
      refine le_trans (Nat.cast_le.2 (card_le_card fun v m => mf.2 ⟨mem_univ _, ?_⟩)) (sl_density.trans (mul_le_mul_of_nonneg_right (e0.trans (le_add_of_nonneg_right (by positivity))) (by positivity)))
      obtain ⟨f, c, -, b⟩ := (mf.1 m).2
      have : Sl (bun.own (k, v)).1 := by
        by_contra g
        refine ((Sig.flip fun u => ?_).1 b).elim n fun ⟨_, _, _, ⟨_, t, _⟩, _⟩ => g t.is.1.1.sl
        simp only [Sig.L1, Sig.forb, if_neg g, Sum.elim_inr, mem_union, mem_biUnion, notMem_empty, false_or, or_false] at u
        obtain ⟨e, me, u⟩ := u; split_ifs at u with a b b; cases b; cases u; exact f e me (Sum.inr.inj b); cases u
      dsimp only [bun] at this; unfold own at this; split at this; exacts [⟨_, ‹_›⟩, ⟨_, this.1⟩]
  refine (bun.ideal.bound0 (by positivity) (by positivity) st Sig.not_rb_empty q0 A hQ fun ω c => by_contra fun n => c fun a t => ?_).trans (le_of_eq (by ring))
  have g := bun.ideal.log_gr ω A ∅ fun _ m => (notMem_empty _ m).elim
  exact (t.acc (fun _ _ _ m m' => (g _ m).symm.trans (g _ m')) [] _ rfl rfl fun _ => .start).imp fun _ k => ⟨k, N.fmt.readout (fun _ _ => id) n (norm_safe _ s) k⟩
/-- at 2^-132: below 1 at 1.35 x 2^128 calls (128.43 bits) -/
theorem bitsH : ρ * ((135 * 2 ^ 128 / 100 : ℝ) * (1 / 2 ^ 132) + 1 / 2 * (135 * 2 ^ 128 / 100) ^ 2 / 2 ^ 256) < 1 := by norm_num [ρ]
#print axioms knowH
end TowerProofs.ChildLayoutSteps
