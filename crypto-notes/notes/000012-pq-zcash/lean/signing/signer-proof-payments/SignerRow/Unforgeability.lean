import SignerRow.ManyDevices
/-! EUF: every accepted line decodes, and to no shut key that never signed its label. Any G lines, any signer. -/
open Finset Classical Function
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq Leaf.instDecidableEqD
set_option linter.unusedSectionVars false
namespace TowerProofs.SqueezeOracle
open TowerProofs.CosetLeafHiding Leaf TowerField
attribute [local irreducible] fK fD
theorem log_card {A B α} (I : Ideal A B) (ω) (p : OP A B α) : ∀ D, #(I.log ω p D) ≤ #D + (p.calls (I.ans ω)).length := by
  induction p with
  | ret => exact fun _ => le_rfl
  | ask q k ih => exact fun D => (ih _ _).trans (by have := card_insert_le (I.ans ω q) D; simp only [OP.calls, List.length_cons]; omega)
theorem Pr_eq {A B} (I : Ideal A B) {i : Fintype I.Ω} (E) : @pr _ i E = I.Pr E := by unfold pr Ideal.Pr; congr!
theorem pr_mix {X : Type} [Fintype X] (E : X × ro.Ω → Prop) : pr E = av fun f0 => pr fun z : X × ro.Ω => E (z.1, mix f0 z.2) := by
  rw [pr_swap, pr_avg]
  exact (av_mix fun ω => pr fun x => E (x, ω)).trans (congrArg av (funext fun f0 => ((pr_swap fun z : X × ro.Ω => E (z.1, mix f0 z.2)).trans (pr_avg _)).symm))
/-- the knowledge theorem know, with no collision -/
theorem knowB {α β : Type} {ε : ℝ} {G Q : ℕ} (N : ℕ → Ln) {p : ℕ → List K → IOP (List K) Cell (List K) α} {Φ : ℕ → List K → List (Tab (List K)) → α → Prop} (s : ∀ g < G, ∀ x u, (p g x).Safe ε (Φ g x) [u]) (e0 : 0 ≤ ε) (A : OP In (In × Cell) β)
    (hQ : ∀ ω, (A.calls (SQ.ideal.ans ω)).length ≤ Q) : SQ.ideal.Pr (fun ω => ¬ (¬ sig.Col (· ∈ SQ.ideal.log ω A ∅) ∧ ∀ g < G, (N g).Know (p g) (Φ g) (SQ.ideal.log ω A ∅))) ≤ Q * (G * ε) + 3 / 2 * Q ^ 2 / 2 ^ 256 := by
  obtain ⟨Bad, hb⟩ : ∃ Bad : Log In Cell → In × Cell → Prop, ∀ B e, Bad B e ↔ ∃ g ∈ range G, (N g).fmt.Bad ε (fun x => .commit 0 (p g x)) (Φ g) B e := ⟨_, fun _ _ => .rfl⟩
  have hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ G * ε * Fintype.card Cell := fun B x => by
    have : #{y | Bad B (x, y)} ≤ ∑ g ∈ range G, #{y | (N g).fmt.Bad ε (fun x => .commit 0 (p g x)) (Φ g) B (x, y)} := le_trans (card_le_card fun y m => have ⟨g, a, b⟩ := (hb _ _).1 (mem_filter.1 m).2; mem_biUnion.2 ⟨g, a, mem_filter.2 ⟨mem_univ _, b⟩⟩) card_biUnion_le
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
  refine (SQ.ideal.Pr_mono fun ω c => by_contra fun n => c ⟨fun x => n (.inl x), fun g l L z y a t m r => ?_⟩).trans (this.trans (le_of_eq (by simp; ring)))
  have k := (N g).fmt.readout (ver := fun x => .commit 0 (p g x)) (fun _ _ b => (hb _ _).2 ⟨g, mem_range.2 l, b⟩) n (s g l _) (.commit (Ln.acc r [] (Ln.good t m)))
  exact (congrArg (fun x => Φ g _ (List.mapIdx _ x) a) (Ln.it_roots _ _)).mp k
theorem Run.imp {M C S α} {O O' : ℕ → S → Prop} (i : ∀ j s, O j s → O' j s) {p : IOP M C S α} {l a} (h : Run O p l a) : Run O' p l a := by
  induction h with
  | ret => exact .ret
  | send _ ih => exact .send ih
  | coin _ ih => exact .coin ih
  | read o _ ih => exact .read (i _ _ o) ih
theorem Run.uniq {M C S α} {O : ℕ → S → Prop} (u : ∀ j s t, O j s → O j t → s = t) {p : IOP M C S α} {l a} (h : Run O p l a) : ∀ {b}, Run O p l b → a = b := by
  induction h with
  | ret => rintro _ ⟨⟩; rfl
  | send _ ih | coin _ ih => rintro _ (_ | x | x); exact ih x
  | read o _ ih => rintro _ (_ | _ | _ | ⟨o', x⟩); exact ih (u _ _ _ o' o ▸ x)
theorem Is.kind {z t} (h : Is z t) : kind z = kd t := by rw [← h.1, SqueezeOracle.kind, cl]; split; simp only [kd]; omega; rfl
/-- nodes over the two blocks of a column -/
inductive Shp : List (ℕ × Bool) → Prop
  | col {i} : i < 2 ^ 32 → Shp [(tg 2 1 i, true), (tg 2 0 i, true)]
  | node {t l} : kd t = 3 → Shp l → Shp ((t, false) :: l)
theorem pa_cut {D D' : Finset Ent} {R s} (c : ¬ sig.Col (· ∈ D)) (v : ∀ e ∈ D, e ∈ D' ∨ Sgn.Pv R D e) (n : ¬ R s) {l} (h : Shp l) : ∀ {w d}, Pa (· ∈ D) l w d → (∀ k < 4, w.getD k 0 = s.l.getD k 0) → Pa (· ∈ D') l w d := by
  have k : ∀ {b i}, b < 2 → i < 2 ^ 32 → kd (tg 2 b i) = 2 := fun _ _ => by simp only [kd, tg]; omega
  have q : ∀ {z a b i j}, Is z (tg 2 a i) → Is z (tg 2 b j) → i < 2 ^ 32 → j < 2 ^ 32 → a = b ∧ i = j := fun x y _ _ => by have := x.1.symm.trans y.1; simp only [tg] at this; omega
  induction h with
  | @col i l =>
    rintro _ _ (_ | @⟨_, _, _, z, y, w, a, b, m, t⟩) p
    generalize e : part z _ = d at t; obtain @⟨_, z', y', a', m'⟩ := t
    have s' : z'.2.1 = s := Leaf.D.ext (p 0 (by omega)) (p 1 (by omega)) (p 2 (by omega)) (p 3 (by omega))
    refine .next a b ((v _ m).resolve_right ?_) (e ▸ .first a' ((v _ m').resolve_right ?_)) <;> rintro (x | ⟨j, u, x, o, f, g, rfl | ⟨r, t⟩⟩)
    · exact x.1 (a.kind.trans (k one_lt_two l))
    · cases (q a f l u).1
    · rw [part, a.1, k one_lt_two l, k two_pos l, if_pos (by omega)] at e; cases (q a r l u).2
      cases Sig.uniq c o m' (f.cls.trans a'.cls.symm) (t.symm.trans e); exact n (s' ▸ g)
    exacts [x.1 (a'.kind.trans (k two_pos l)), n (s' ▸ g), nomatch (q a' r l u).1]
  | node e h ih =>
    rintro _ _ (_ | ⟨a, b, m, t⟩) p; cases h
    refine .next a b ((v _ m).resolve_right ?_) (ih t p)
    rintro (x | ⟨j, u, x, -, f, -, rfl | ⟨f, -⟩⟩); exact x.2 (a.kind.trans e)
    all_goals cases (a.kind.trans e).symm.trans (f.kind.trans (k (by omega) u))
/-- a row format: line, verifier, label, extractor, relation -/
structure Fm (α W : Type) where
  N : Ln
  V : List K → IOP (List K) Cell (List K) α
  lb : List K → Leaf.Dg
  ex : List K → List (Tab (List K)) → α → W
  Rel : List K → W → Prop
namespace Fm
variable {α W : Type} (R : Fm α W)
/-- sound; the extractor reads only columns under the label -/
structure OK (ε : ℝ) : Prop where
  safe : ∀ x u, (R.V x).Safe ε (fun T a => R.Rel x (R.ex x T a)) [u]
  key : ∀ x T T' a, (∀ i s, Shp (R.N.rt i) → (∀ k < 4, s.getD k 0 = (R.lb x).l.getD k 0) → (T i = some s ↔ T' i = some s)) → R.ex x [T] a = R.ex x [T'] a
def rs (e : Ent) (y : List Ent × α) : List In := R.N.rs (e.1 :: y.1.map (·.1))
/-- the line y.1 ends in e and is accepted with output y.2, on calls in D -/
def Acc (D : Finset Ent) (e : Ent) (y : List Ent × α) : Prop := R.N.Tx (· ∈ D) y.1 e.1 ∧ e ∈ D ∧ Run (R.N.Opn (· ∈ D) (R.rs e y)) (R.V (Ln.stm (R.rs e y))) (R.N.past (e :: y.1)) y.2
/-- THE DECODER: the table that D opens under the line's cap -/
noncomputable def dec (D : Finset Ent) (e : Ent) (y : List Ent × α) : W := let x := Ln.stm (R.rs e y); R.ex x [R.N.fmt.tab (· ∈ D) x 0 (R.rs e y)] y.2
variable {R} {D D' : Finset Ent} {e : Ent} {y y' : List Ent × α}
theorem Acc.mono (h : R.Acc D e y) (s : D ⊆ D') : R.Acc D' e y := ⟨h.1.mono fun _ m => s m, s h.2.1, h.2.2.imp fun _ _ => R.N.fmt.opens_mono (x := []) (l := 0) fun _ m => s m⟩
theorem Acc.uniq (c : ¬ sig.Col (· ∈ D)) (h : R.Acc D e y) (g : R.Acc D e y') : y = y' := by
  obtain ⟨L, a⟩ := y; obtain ⟨L', a'⟩ := y'; cases h.1.uniq c g.1
  exact congrArg _ (Run.uniq (O := R.N.Opn (· ∈ D) (R.rs e (L, a))) (fun _ _ _ => R.N.fmt.opens_uniq (x := []) (l := 0) c) h.2.2 g.2.2)
theorem dec_cut {ε P} (o : R.OK ε) (c : ¬ sig.Col (· ∈ D)) (w : D' ⊆ D) (v : ∀ e ∈ D, e ∈ D' ∨ Sgn.Pv P D e) (n : ¬ P (R.lb (Ln.stm (R.rs e y)))) : R.dec D e y = R.dec D' e y := o.key _ _ _ _ fun i s h p => by
  rw [R.N.fmt.tab_iff c, R.N.fmt.tab_iff fun x => c (x.mono fun _ m => w m)]
  exact ⟨fun ⟨z, a, b, d, f, t⟩ => ⟨z, a, b, d, f, pa_cut c v n h t p⟩, R.N.fmt.opens_mono fun _ m => w m⟩
end Fm
variable {Key Tk Rq Rl Sd ι α β W : Type} {IM J : Rq → Type} [∀ r, DecidableEq (IM r)] [∀ r, DecidableEq (J r)] [∀ r, Fintype (IM r)] [∀ r, Fintype (J r)] [Fintype Sd] [Nonempty Sd] [Fintype Key] [Nonempty Key] [Fintype Tk] [Fintype ι]
  (S : Sgn Key Rq Rl IM J Sd) (F : Key → Tk) (A : (ι → Tk) → GmN ι (Key × List Sd) Rq Rl α) {n : ℕ} (R : ℕ → Fm β W) (G : ℕ) (lab : Rq → Leaf.Dg) (key : ℕ → W → Key)
/-- the game on keys and n secrets per device -/
noncomputable def Sgn.play (z : ι → Key × (Fin n → Sd)) := S.game (fun j => ((z j).1, List.ofFn (z j).2)) (A fun j => F (z j).1) (fun j => List.ofFn (z j).2) [] [] ∅
/-- at most q calls by all but one device and n requests to it, on every branch; at most Q calls in all -/
def Sgn.Cap (n q Q : ℕ) : Prop := ∀ z : ι → Key × (Fin n → Sd), (∀ i e, (S.only (fun j => ((z j).1, List.ofFn (z j).2)) i (A e) (fun j => List.ofFn (z j).2) ∅).Bd q n) ∧ ∀ ω, ((S.play F A z).calls (ro.ans ω)).length ≤ Q
/-- k is the key of no shut device that never signed the label s -/
def Unf (a : ι → Key) (U : List (ι × Rq)) (L : List ι) (s : Leaf.Dg) (k : Key) : Prop := ∀ i ∉ L, (∀ r, (i, r) ∈ U → lab r ≠ s) → k ≠ a i
/-- THE GOOD EVENT: keys a, requests U, leaked devices L, the attacker's calls D0, all calls D -/
def Good (a : ι → Key) (U : List (ι × Rq)) (L : List ι) (D0 D : Finset Ent) : Prop := D0 ⊆ D ∧ ∀ g < G, ∀ e y, (R g).Acc D0 e y → let x := Ln.stm ((R g).rs e y); let w := (R g).dec D e y
  (R g).Rel x w ∧ Unf lab a U L ((R g).lb x) (key g w)
variable {S F A R G} {nm opn pt} {p ε : ℝ} {l q Q : ℕ}
attribute [local irreducible] Ideal.log Sgn.game Ideal.Pr pr Fm.dec OP.run Sig.Col Ln.Know in
/-- UNFORGEABILITY. Keys, secrets and the function are uniform; A sees all images F, calls, asks for rows, leaks devices -/
theorem euf [Nonempty β] (o : S.OK F nm opn pt p l) (p0 : 0 ≤ p) (e0 : 0 ≤ ε) (k : ∀ g < G, (R g).OK ε) (h : S.Cap F A n q Q) :
    pr (fun z : (ι → Key × (Fin n → Sd)) × ro.Ω => ∃ y, (S.play F A z.1).run (ro.ans z.2) = some y ∧ ¬ Good R G S.lab key (fun j => (z.1 j).1) y.2.1 y.2.2.1 y.2.2.2 (ro.log z.2 (S.play F A z.1) ∅)) ≤
    Q * (G * ε) + 3 / 2 * Q ^ 2 / 2 ^ 256 + Fintype.card ι * (n * (2 * q + n * l) * p + Fintype.card Tk * (G * Q : ℕ) / Fintype.card Key) := by
  refine (pr_or (p := fun z => let D := ro.log z.2 (S.play F A z.1) ∅; ¬ (¬ sig.Col (· ∈ D) ∧ ∀ g < G, (R g).N.Know (R g).V (fun x T a => (R g).Rel x ((R g).ex x T a)) D)) (q := fun z => let D := ro.log z.2 (S.play F A z.1) ∅; ∃ y, (S.play F A z.1).run (ro.ans z.2) = some y ∧ ¬ sig.Col (· ∈ D) ∧ ∃ g < G, ∃ e w, (R g).Acc y.2.2.2 e w ∧
      ¬ Unf S.lab (fun j => (z.1 j).1) y.2.1 y.2.2.1 ((R g).lb (Ln.stm ((R g).rs e w))) (key g ((R g).dec D e w))) fun z ⟨y, a, d⟩ => or_iff_not_imp_left.2 fun c => ?_).trans
    (add_le_add (pr_prod (by positivity) fun z => (Pr_eq ro _).trans_le (knowB (fun g => (R g).N) (fun g l => (k g l).safe) e0 _ (h z).2)) ((pr_mix _).trans_le ((av_le fun f0 => ?_).trans (av_const _).le)))
  swap
  · have v := (Sgn.game_sub _ _ _ _ _ ∅ a).2 Subset.rfl; have c := not_not.1 c
    refine ⟨y, a, c.1, by_contra fun x => d ⟨v, fun g l e w b => ⟨?_, by_contra fun u => x ⟨g, l, e, w, b, u⟩⟩⟩⟩
    have := c.2 g l; have b := b.mono v; unfold Ln.Know at this; unfold Fm.dec; exact this _ _ _ _ b.1 b.2.1 b.2.2
  refine (pr_mono fun z ⟨y, a, c, g, u, e, w, b, d⟩ => ?_).trans (Sgn.many (gs := fun D0 D => (List.range G ×ˢ D0.toList.take Q).map fun x => key x.1 ((R x.1).dec D x.2 (epsilon ((R x.1).Acc D0 x.2)))) o p0
    (fun _ _ => by rw [List.length_map, List.length_product, List.length_range]; exact Nat.mul_le_mul_left _ (List.length_take_le ..)) (fun i e z => (h z).1 i e) f0)
  simp only [Unf, not_forall, not_not] at d
  obtain ⟨j, m, s, d⟩ := d
  have v := (Sgn.game_sub _ _ _ _ _ ∅ a).2 Subset.rfl
  refine ⟨j, y, a, m, fun D' t => List.mem_map.2 ⟨(g, e), List.mem_product.2 ⟨List.mem_range.2 u, ?_⟩, ?_⟩⟩
  · rw [List.take_of_length_le ((length_toList _).trans_le ((card_le_card v).trans ((log_card ..).trans ((zero_add _).trans_le ((h z.1).2 _)))))]; exact mem_toList.2 b.2.1
  · rw [((epsilon_spec ⟨w, b⟩).mono v).uniq c (b.mono v), ← Fm.dec_cut (k g u) c t.1 t.2 fun ⟨r, a, b⟩ => s r a b]; exact d
#print axioms euf
end TowerProofs.SqueezeOracle
