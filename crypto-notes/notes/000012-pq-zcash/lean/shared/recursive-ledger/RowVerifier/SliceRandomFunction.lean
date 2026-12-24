import RowVerifier.SqueezeFunction
import RowVerifier.IopAcceptance
import LeafSpec.Blake3LeafSpec
/-! The row's slice (length 64, flags 27; counter = prefix, kind, number, index or nonce) as a random function: classes, lines, trees, one step. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum Leaf.instDecidableEqD
set_option maxRecDepth 8000
namespace TowerProofs.SqueezeOracle
open TowerField Leaf
noncomputable instance fK : Fintype K := .ofEquiv _ BitVec.equivFin.toEquiv.symm
theorem cK : Fintype.card K = 2 ^ 64 := (Fintype.card_congr BitVec.equivFin.toEquiv).trans (Fintype.card_fin _)
def eD : K × K × K × K ≃ Dg := ⟨fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩, fun x => (x.a, x.b, x.c, x.d), fun _ => rfl, fun _ => rfl⟩
noncomputable instance fD : Fintype Dg := .ofEquiv _ eD
theorem cD : Fintype.card Dg = 2 ^ 256 := by rw [← Fintype.card_congr eD]; simp only [Fintype.card_prod, cK, ← pow_add]
attribute [local irreducible] fK fD
/-- counter, chaining value, block -/
abbrev In := K × Dg × Dg × Dg
abbrev Out := Dg × Dg
abbrev Cell := Ce Out
def tg (k n i : ℕ) : ℕ := (0xe0b10000 + 256 * k + n) * 2 ^ 32 + i
def kd (t : ℕ) : ℕ := t / 2 ^ 40 % 16
/-- the class of a counter: steps lose their nonce -/
def cl (z : In) : ℕ := let t := z.1.toNat; if kd t = 1 ∨ kd t = 9 then t / 2 ^ 32 * 2 ^ 32 else t
def Is (z : In) (t : ℕ) : Prop := cl z = t ∧ kd z.1.toNat ≠ 4
def SQ : Sq In Out Dg where
  lo := (·.1)
  cv := (·.2.1)
  sq z d j := (.ofNat 64 (tg 4 (z.1.toNat / 2 ^ 32 % 256) j), d, Z, Z)
  Is z := kd z.1.toNat = 4
  is z d j l := ⟨by simp only [kd, tg, BitVec.toNat_ofNat]; omega, rfl⟩
  ne z d := by refine ⟨?_, ?_, ?_⟩ <;> (intro h; have := congrArg (·.1.toNat) h; simp only [tg, BitVec.toNat_ofNat] at this; omega)
def w8 (z : In) : List K := z.2.2.1.l ++ z.2.2.2.l
/-- the part of z that names a call of class c -/
def part (z : In) (c : ℕ) : Dg := if kd (cl z) = kd c ∧ kd c ≠ 3 then z.2.1 else if c % 2 = 0 then z.2.2.1 else z.2.2.2
noncomputable def names (z : In) (c : ℕ) : Finset Dg := if c = cl z then ∅ else {part z c}
@[reducible] noncomputable def sig : Sig In Cell := ⟨ℕ ⊕ In, Dg, fun z => if kd z.1.toNat = 4 then .inr z else .inl (cl z), fun e => e.2.1.1, fun z c => c.elim (names z) fun _ => ∅⟩
theorem win0 (z) : sig.win z (sig.cls z) = ∅ := by dsimp only; split; exacts [rfl, if_pos rfl]
theorem den {A B : Type} [Fintype A] [Fintype B] (e : A ≃ Dg × B) (d) : (#{y | (e y).1 = d} : ℝ) ≤ 1 / 2 ^ 256 * Fintype.card A := by
  have : #{y | (e y).1 = d} ≤ #(univ : Finset B) := card_le_card_of_injOn (fun y => (e y).2) (fun _ _ => mem_univ _) fun x m y n h => e.injective (Prod.ext ((mem_filter.1 m).2.trans (mem_filter.1 n).2.symm) h)
  refine (Nat.cast_le.2 this).trans (le_of_eq ?_)
  rw [Fintype.card_congr e, Fintype.card_prod, cD, card_univ]; push_cast; ring
theorem wt : sig.Wt (1 / 2 ^ 256) 1 0 where
  p0 := by positivity
  hp x d := by convert den (Equiv.prodAssoc Dg Dg (Out × Out × Out)) d; rfl
  hw c e := by
    unfold Sig.forb; split
    · next h => subst h; rw [win0]; simp
    · cases c; swap; simp
      simp only [Sum.elim_inl, names, empty_union]; split <;> simp
  h0 x := by rw [win0]; rfl
/-- a column (flag true: the block holds data) and the nodes above it -/
inductive Pa (C : Log In Cell) : List (ℕ × Bool) → List K → Dg → Prop
  | first {t z y} : Is z t.1 → C (z, y) → Pa C [t] (z.2.1.l ++ w8 z) y.1.1
  | next {t c r z y w} : Is z t.1 → c.1 ≠ t.1 → C (z, y) → Pa C (c :: r) w (part z c.1) → Pa C (t :: c :: r) (if t.2 then w ++ w8 z else w) y.1.1
variable {C C' : Log In Cell} {P : ℕ ⊕ In → Dg → Prop}
theorem Is.cls {z t} (i : Is z t) : sig.cls z = .inl t := (if_neg i.2).trans (congrArg _ i.1)
theorem Pa.mono (s : ∀ e, C e → C' e) {w r d} (t : Pa C r w d) : Pa C' r w d := by
  induction t with
  | first i m => exact .first i (s _ m)
  | next i n m _ ih => exact .next i n (s _ m) ih
theorem rch {z y t} (m : C (z, y)) (i : Is z t) (n : sig.Named C P (.inl t) y.1.1) : sig.Reach C P (z, y) := Sig.Named.reach (σ := sig) (e := (z, y)) (i.cls ▸ n) m
theorem nam {z t c} (i : Is z t) (n : c ≠ t) : sig.W z (.inl c) (part z c) := by simp [Sig.W, names, i.1, n]
theorem Pa.cl {w r d} (t : Pa C r w d) (n : ∀ c ∈ r.head?, sig.Named C P (.inl c.1) d) : Pa (sig.Reach C P) r w d := by
  induction t with
  | first i m => exact .first i (rch m i (n _ rfl))
  | next i e m _ ih => have r := rch m i (n _ rfl); exact .next i e r (ih (by rintro _ ⟨⟩; exact .inr ⟨_, r, nam i e⟩))
theorem Pa.uniq (hc : ¬ sig.Col C) {w w' r d} (t : Pa C r w d) : ∀ {d'}, Pa C r w' d' → d = d' → w = w' := by
  induction t generalizing w' with
  | first i m => intro _ u e; cases u with | first i' m' => cases Sig.uniq hc m m' (i.cls.trans i'.cls.symm) e; rfl
  | next i _ m _ ih => intro _ u e; cases u with | next i' _ m' u => cases Sig.uniq hc m m' (i.cls.trans i'.cls.symm) e; rw [ih u rfl]
/-- a line: class of call i; first chaining value; calls up to the cap; blocks of the message that ends at call i (0: none); for column i the step of its top and the classes from the top down -/
structure Ln where
  sc : ℕ → ℕ
  inj : Function.Injective sc
  fd : Dg
  nc : ℕ
  bl : ℕ → ℕ
  top : ℕ → ℕ
  rt : ℕ → List (ℕ × Bool)
namespace Ln
variable (N : Ln)
def Opn (C : Log In Cell) (r : List In) (i : ℕ) (s : List K) : Prop := ∃ z ∈ r[N.top i]?, ∃ c ∈ (N.rt i).head?, c.1 ≠ cl z ∧ Pa C (N.rt i) s (part z c.1)
/-- newest call first -/
inductive Tx (C : Log In Cell) : List (In × Cell) → In → Prop
  | start {z} : Is z (N.sc 0) → z.2.1 = N.fd → Tx C [] z
  | more {L e z} : Tx C L e.1 → C e → Is z (N.sc (L.length + 1)) → part z (N.sc L.length) = e.2.1.1 → Tx C (e :: L) z
def rs (H : List In) : List In := H.reverse.take (N.nc + 1)
def ms (H : List In) : List (List K ⊕ Cell) := if H.length = N.nc + 1 then [] else [.inl ((H.take (N.bl (H.length - 1))).reverse.flatMap w8)]
def past : List (In × Cell) → List (List K ⊕ Cell)
  | [] => []
  | e :: L => if N.nc ≤ L.length ∧ N.bl L.length ≠ 0 then past L ++ N.ms (e.1 :: L.map (·.1)) ++ [.inr e.2] else past L
def it (r : List In) (l : List (List K ⊕ Cell)) : List (Itm (List K) (List In) Cell) := .root r :: l.map (Sum.elim .msg .coin)
theorem it_roots (r l) : roots (it r l) = [r] := by unfold it; rw [roots]; congr 1; induction l with | nil => rfl | cons a l ih => cases a <;> exact ih
/-- the statement: the first block -/
def stm (r : List In) : List K := w8 (r.headD default)
variable {N}
theorem Tx.is {L z} (h : N.Tx C L z) : Is z (N.sc L.length) ∧ ∀ e ∈ L, C e := by induction h with | start => simp [*] | more _ m i _ ih => exact ⟨i, List.forall_mem_cons.2 ⟨m, ih.2⟩⟩
theorem Tx.mono (s : ∀ e, C e → C' e) {L z} (t : N.Tx C L z) : N.Tx C' L z := by induction t with | start a b => exact .start a b | more _ m a b ih => exact .more ih (s _ m) a b
theorem Tx.cl {L z} (h : N.Tx C L z) (w : ∀ c d, sig.W z c d → sig.Named C P c d) : N.Tx (sig.Reach C P) L z := by
  induction h with
  | start a b => exact .start a b
  | @more L e z t m a b ih =>
    have r : sig.Reach C P e := rch (y := e.2) m t.is.1 (b ▸ w _ _ (nam a fun h => by have := N.inj h; omega))
    exact .more (ih fun _ _ o => .inr ⟨_, r, o⟩) r a b
theorem Tx.uniq (hc : ¬ sig.Col C) {L L' z} (h : N.Tx C L z) (h' : N.Tx C L' z) : L = L' := by
  induction h generalizing L' with
  | start a b => cases h' with
    | start => rfl
    | more _ _ a' => cases N.inj (a.1.symm.trans a'.1)
  | more t m a b ih => cases h' with
    | start a' => cases N.inj (a.1.symm.trans a'.1)
    | more t' m' a' b' =>
      have e := Nat.succ.inj (N.inj (a.1.symm.trans a'.1))
      cases Sig.uniq hc m m' (t.is.1.cls.trans (e ▸ t'.is.1.cls.symm)) (b.symm.trans (e ▸ b'))
      rw [ih t']
variable (N)
@[reducible] noncomputable def fmt : Fmt sig (List K) (List K) (List K) where
  R := List In
  ptr _ _ r c d := ∃ z ∈ r, sig.W z c d
  Chain C x tr z := ∃ L, N.Tx C L z ∧ x = stm (N.rs (z :: L.map (·.1))) ∧ tr = it (N.rs (z :: L.map (·.1))) (N.past L ++ N.ms (z :: L.map (·.1)))
  Opens C _ _ := N.Opn C
  chain_mono s := fun ⟨L, t, e⟩ => ⟨L, t.mono s, e⟩
  opens_mono s := fun ⟨z, a, b, c, d, t⟩ => ⟨z, a, b, c, d, t.mono s⟩
  chain_cl := fun ⟨L, t, e⟩ => ⟨L, t.cl fun _ _ => .inl, e⟩
  chain_ptr := by
    rintro C x _ z l r ⟨L, t, -, rfl⟩ m c d ⟨u, n, w⟩
    rw [it_roots] at m; cases List.mem_singleton.1 (List.mem_of_getElem? m)
    obtain rfl | y := List.mem_cons.1 (List.mem_reverse.1 (List.mem_of_mem_take n)); exact .inl w
    obtain ⟨e, me, rfl⟩ := List.mem_map.1 y; exact .inr ⟨e, (t.cl fun _ _ => .inl).is.2 e me, w⟩
  chain_uniq hc := by rintro ⟨L, t, rfl, rfl⟩ ⟨L', t', rfl, rfl⟩; obtain rfl := t.uniq hc t'; exact ⟨rfl, rfl⟩
  opens_cl := fun ⟨z, a, b, c, d, t⟩ => ⟨z, a, b, c, d, t.cl fun _ u => Option.mem_unique c u ▸ .inl ⟨z, List.mem_of_getElem? a, by simp [Sig.W, names, d]⟩⟩
  opens_uniq hc := by rintro ⟨z, a, b, c, -, t⟩ ⟨z', a', b', c', -, t'⟩; cases Option.mem_unique a a'; cases Option.mem_unique c c'; exact t.uniq hc t' rfl
variable {N} {α : Type}
def Good (N : Ln) (C : Log In Cell) (r : List In) (l : List (List K ⊕ Cell)) : Prop := ∀ a c, a ++ [.inr c] <+: l → ∃ z, N.fmt.Chain C (stm r) (it r a) z ∧ C (z, c)
theorem acc {r} {p : IOP (List K) Cell (List K) α} {l a} (h : Run (N.Opn C r) p l a) : ∀ q, N.Good C r (q ++ l) → N.fmt.Acc C (stm r) p (it r q) (l.map (Sum.elim .msg .coin)) a := by
  induction h with
  | ret => exact fun _ _ => .ret
  | @send n k m l a _ ih => exact fun q g => .send (by have := ih (q ++ [.inl m]) (by simpa using g); rwa [it, List.map_append] at this)
  | @coin n k c l a _ ih => exact fun q g => have ⟨z, u, v⟩ := g q c ⟨l, by simp⟩; .coin u v (by have := ih (q ++ [.inr c]) (by simpa using g); rwa [it, List.map_append] at this)
  | read o _ ih => exact fun q g => .read (by rw [it_roots]; rfl) o (ih q g)
theorem past0 : ∀ L : List (In × Cell), L.length ≤ N.nc → N.past L = []
  | [], _ => rfl
  | e :: L, h => by rw [List.length_cons] at h; rw [past, if_neg (by omega), past0 L (by omega)]
theorem good : ∀ {L z c}, N.Tx C L z → C (z, c) → N.Good C (N.rs (z :: L.map (·.1))) (N.past ((z, c) :: L)) := by
  intro L z c t
  have key : ∀ {L z c}, N.Tx C L z → C (z, c) → N.Good C (N.rs (z :: L.map (·.1))) (N.past L) → N.Good C (N.rs (z :: L.map (·.1))) (N.past ((z, c) :: L)) := fun {L z c} t m g a y h => by
    rw [past] at h; split at h; swap; exact g a y h
    rcases List.prefix_concat_iff.1 h with e | e
    · obtain ⟨rfl, ⟨⟩⟩ := List.append_inj' e rfl; exact ⟨z, ⟨L, t, rfl, rfl⟩, m⟩
    · refine g a y ?_
      unfold ms at e; split at e; simpa using e
      rcases List.prefix_concat_iff.1 e with e | e; cases (List.append_inj' e rfl).2
      exact e
  induction t generalizing c with
  | start a b => exact fun m => key (.start a b) m fun a y h => by simp [past] at h
  | @more L e z t m a b ih =>
    refine fun k => key (.more t m a b) k ?_
    by_cases h : L.length < N.nc
    · rw [past0 (e :: L) h]; intro a y h; simp at h
    · rw [rs, List.reverse_cons, List.take_append_of_le_length (by simp; omega)]; exact ih m
variable (N) (p : List K → IOP (List K) Cell (List K) α) (Φ : List K → List (Tab (List K)) → α → Prop)
/-- every accepted line of the log has its conclusion on the table under its cap -/
def Know (D : Finset (In × Cell)) : Prop := ∀ L z c a, N.Tx (· ∈ D) L z → (z, c) ∈ D → let r := N.rs (z :: L.map (·.1))
  Run (N.Opn (· ∈ D) r) (p (stm r)) (N.past ((z, c) :: L)) a → Φ (stm r) [N.fmt.tab (· ∈ D) (stm r) 0 r] a
end Ln
/-- One step, G lines: Q G e + 3 Q^2 / 2^257. Forward calls of a random function; each answer also shows its squeezes -/
theorem know {α β : Type} {ε : ℝ} {G Q : ℕ} (N : ℕ → Ln) {p : ℕ → List K → IOP (List K) Cell (List K) α} {Φ} (s : ∀ g x u, (p g x).Safe ε (Φ x) [u]) (e0 : 0 ≤ ε) (A : OP In (In × Cell) β)
    (hQ : ∀ ω, (A.calls (SQ.ideal.ans ω)).length ≤ Q) : SQ.ideal.Pr (fun ω => ¬ ∀ g < G, (N g).Know (p g) Φ (SQ.ideal.log ω A ∅)) ≤ Q * (G * ε) + 3 / 2 * Q ^ 2 / 2 ^ 256 := by
  obtain ⟨Bad, hb⟩ : ∃ Bad : Log In Cell → In × Cell → Prop, ∀ B e, Bad B e ↔ ∃ g ∈ range G, (N g).fmt.Bad ε (fun x => .commit 0 (p g x)) Φ B e := ⟨_, fun _ _ => .rfl⟩
  have hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ G * ε * Fintype.card Cell := fun B x => by
    have : #{y | Bad B (x, y)} ≤ ∑ g ∈ range G, #{y | (N g).fmt.Bad ε (fun x => .commit 0 (p g x)) Φ B (x, y)} := le_trans (card_le_card fun y m => have ⟨g, a, b⟩ := (hb _ _).1 (mem_filter.1 m).2; mem_biUnion.2 ⟨g, a, mem_filter.2 ⟨mem_univ _, b⟩⟩) card_biUnion_le
    refine (Nat.cast_le.2 this).trans ?_
    rw [Nat.cast_sum]; refine (sum_le_card_nsmul _ _ _ fun g _ => (N g).fmt.bad_density _ _ e0 B x).trans (le_of_eq ?_)
    rw [card_range, nsmul_eq_mul, mul_assoc]
  have st := SQ.step (R := sig.Rb Bad) (u := G * ε) (v := 1 / 2 ^ 256) (p := 1 / 2 ^ 256) (by positivity) (by positivity) (by positivity) (fun d => by convert den (.refl Out) d; rfl)
    (fun D x n => by have := wt.fwd hB D x n; rwa [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at this) (fun D x c n (i : _ = 4) f b => by
      refine ((Sig.flip fun u => ?_).1 b).elim n fun h => have ⟨_, _, _, _, _, ⟨_, t, _⟩, _⟩ := (hb _ _).1 h; t.is.1.2 i
      simp only [Sig.L1, Sig.forb, if_pos i, Sum.elim_inr, mem_union, mem_biUnion, notMem_empty, false_or, or_false] at u
      obtain ⟨e, me, u⟩ := u; split_ifs at u with a b b; exact f e me (Sum.inr.inj b); cases u; cases b; cases u) Q
  have := SQ.ideal.bound (by positivity) (by positivity) st Sig.not_rb_empty (by simp) A hQ
  rw [Ideal.PrC_empty] at this
  refine (SQ.ideal.Pr_mono fun ω c => by_contra fun n => c fun g l L z y a t m r => ?_).trans (this.trans (le_of_eq (by simp; ring)))
  have k := (N g).fmt.readout (ver := fun x => .commit 0 (p g x)) (fun _ _ b => (hb _ _).2 ⟨g, mem_range.2 l, b⟩) n (s g _) (.commit (Ln.acc r [] (Ln.good t m)))
  exact (congrArg (fun x => Φ _ (List.mapIdx _ x) a) (Ln.it_roots _ _)).mp k
#print axioms know
end TowerProofs.SqueezeOracle
