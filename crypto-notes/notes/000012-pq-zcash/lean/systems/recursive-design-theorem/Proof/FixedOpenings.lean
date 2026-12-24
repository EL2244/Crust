import UnpinnedLevels.HonestVerifierOutput
import RecursiveGate.ChildVerifier
import Validator.OuterCodes
/-! Openings of fixed form: acceptance whose reads meet any relation Op; the text of the shapes that are not fixed gives it. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace ReadStatement
open RecursiveGate CompiledCircuits TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren RecursiveVerifier.WholeMessageStep
open TowerProofs (IOP Log Fmt roots roots_append mle)
open TowerProofs.ChildLayoutSteps (Cell)
open TowerProofs.HiddenFolds (ek ptE σ wd)
attribute [local irreducible] Wp
section
variable {α : Type} (N : WholeMessageStep.Lay) (C : Log Wi Cell) (x : N.X)
/-- Lay.Ex with reads in Op -/
inductive ExStrict (Op : ℕ → Wi → ℕ → List K → Prop) : IOP (List K) Cell (List K) α → ℕ → DD → List Wi → List K → List Wi → Bool → List (List K × Cell) → α → Prop
  | ret {a i s o b r f} : ExStrict Op (.ret a) i s o b r f [] a
  | send {n k i s o b r f G a} : ExStrict Op (k (b.take n)) i s o (b.drop n) r f G a → ExStrict Op (.send n k) i s o b r f G a
  | commit {n k i s z o b r G a} : ExStrict Op k i s (z :: o) (b.drop 4) (r ++ [z]) true G a → ExStrict Op (.commit n k) i s (z :: o) b r false G a
  | coin {n k i s o b r G a c} (o') : N.Seg C x i s o c → ExStrict Op (k c) (i + o.length) (c 0).lo o' (wds o') r false G a → ExStrict Op (.coin n k) i s o b r (N.cm x (i + o.length - 1)) ((wds o, c) :: G) a
  | read {l j k i s o b r f G a u w} : r[l]? = some u → Op l u j w → ExStrict Op (k w) i s o b r f G a → ExStrict Op (.read l j k) i s o b r f G a
def AccStrict (Op : ℕ → Wi → ℕ → List K → Prop) (p : IOP (List K) Cell (List K) α) (G : RecursiveGate.Sg) (a : α) : Prop := ∃ o, ExStrict N C x Op p 0 N.key o (wds o) [] false G a
variable (Op : N.X → ℕ → Wi → ℕ → List K → Prop) (un : ∀ x l r i s s', Op x l r i s → Op x l r i s' → s = s')
/-- the chain of N, the tables of Op -/
@[reducible] noncomputable def fm : Fmt sig N.X (List Wi) (List K) := { N.fmt with Opens := fun _ => Op, opens_mono := fun _ => id, opens_cl := id, opens_uniq := fun _ => un _ _ _ _ _ _ }
variable {N C x Op}
theorem ExStrict.mono {C' O O'} (h : ∀ e, C e → C' e) (g : ∀ l u j w, O l u j w → O' l u j w) {p : IOP (List K) Cell (List K) α} {i s o b r f G a} (e : ExStrict N C x O p i s o b r f G a) : ExStrict N C' x O' p i s o b r f G a := by
  induction e with | ret => exact .ret | send _ i => exact .send i | commit _ i => exact .commit i | coin o t _ i => exact .coin o (t.mono h) i | read m o _ i => exact .read m (g _ _ _ _ o) i
theorem ExStrict.map {β O} (g : α → β) {p : WideChildren.Pg α} {i s o b r f G a} (e : ExStrict N C x O p i s o b r f G a) : ExStrict N C x O (p.bind fun x => .ret (g x)) i s o b r f G (g a) := by
  induction e with | ret => exact .ret | send _ i => exact .send i | commit _ i => exact .commit i | coin o t _ i => exact .coin o t i | read m o _ i => exact .read m o i
theorem ExStrict.snd {O} {p : WideChildren.Pg α} {b k i s o r f G a} (h : Snd p b k) (e : ∀ n b, ExStrict N C x O (.coin n k) i s o b r f G a) : ExStrict N C x O p i s o b r f G a := by induction h with | coin => exact e .. | send _ i => exact .send (i e)
theorem ExStrict.acc (one : ∀ j, N.cm x (j + 1) = true → N.en x j = true) (np : ∀ e, C e → dg e ≠ N.key) {p : IOP (List K) Cell (List K) α} {i s o b r f} {G a} (h : ExStrict N C x (Op x) p i s o b r f G a) : ∀ L F, L.length = i → (N.st x L).2 = [] → r = roots ((N.st x L).1 ++ seg f o) → (∀ z, N.Lk x i s z → N.Tx C x L z) →
    ∃ suf, ((fm N Op un).Acc C x (norm p b) ((N.st x L).1 ++ seg f o) suf a ∧ coins suf = G.map (·.2)) ∧ Tc (F ++ G) p (wds o) b F.length ((roots suf).map fun z => WholeMessageStep.w4 (ms z) 4) a ∧ (G ≠ [] → f = true → o.length = 1) := by
  induction h with
  | ret => exact fun _ _ _ _ _ _ => ⟨[], ⟨.ret, rfl⟩, rfl, fun n => (n rfl).elim⟩
  | send _ ih => exact ih
  | @commit n k i s z o b r G a _ ih =>
    intro L F l e q t
    obtain ⟨suf, u, v, w⟩ := ih L F l e (by simp [q, seg, roots_append, roots]) t
    refine ⟨_, ⟨.commit (r := z) (by simpa [seg] using u.1), u.2⟩, ⟨_, _, rfl, fun y => ?_, v⟩, nofun⟩
    cases List.length_eq_zero_iff.1 (Nat.succ.inj (w (by rintro rfl; simp at y) rfl)); simp [wds, WholeMessageStep.w4, TowerProofs.Rows.D.of]
  | @coin n k i s o b r G a c o' g _ ih =>
    intro L F l e q t
    obtain ⟨L', z, a1, a2, a4, a5, a6, a7⟩ := g.tx np L l t
    have y := seg_one one g
    rw [e, List.nil_append] at a6
    rw [← a4, Nat.add_sub_cancel] at q y ⊢
    have s1 : N.st x ((z, c) :: L') = ((N.st x L).1 ++ seg (N.cm x L'.length) o ++ [.coin c], []) := by rw [Lay.st, if_pos a7, a5, a6]
    obtain ⟨suf, u, v, -⟩ := ih ((z, c) :: L') (F ++ [(wds o, c)]) a4 (by rw [s1]) (by rw [s1, q]; simp [seg, roots_append, roots]) fun u v => .more a1 a2 v.1 (np _ a2)
    rw [s1] at u
    exact ⟨_, ⟨.coin ⟨L', a1, by rw [a5, a6]⟩ a2 (.send u.1), congrArg (c :: ·) u.2⟩, ⟨c, _, by simp, by simpa [roots] using v⟩, fun _ => y⟩
  | read m o _ ih => exact fun L F a b c t => (ih L F a b c t).imp fun _ k => ⟨⟨.read (c ▸ m) o k.1.1, k.1.2⟩, ⟨_, k.2.1⟩, k.2.2⟩
end
def sides (d q : ℕ) : List (Fin 3) := ((range d).map fun h => if q.testBit h then 2 else 1).reverse
theorem sides_succ (d q) : sides (d + 1) q = (if q.testBit d then 2 else 1) :: sides d q := by simp [sides, range_succ]
/-- T r W d c: the route r leads from d to a leaf with the W words c; nodes have 8 words -/
structure Tre (P : Hp) (ρ : Env) (B : ℕ → NodeText.Cu → Prop) (Ms : Log Wi Cell) where
  T : List (Fin 3) → ℕ → DD → List K → Prop
  leaf : ∀ {e W}, Ms e → (ms e.1).length = W + 1 → W < 128 → T [] W (WholeMessageStep.dg e) ((ms e.1).take W)
  up : ∀ {e r W c b} {s : Bool}, Ms e → let n := (ms e.1).length; b ≤ (n - 1) / 8 → T r W (WholeMessageStep.w4 (ms e.1) (8 * b + 4 * s.toNat)) c → T (toB ((n - 1) / 8) b 4 0 ((n + 127) / 128) ++ (if s then 2 else 1) :: r) W (WholeMessageStep.dg e) c
  nd : ∀ k u {b c}, b.v ρ = RowChecker.bitK c → Wp ρ B (P.nd k u b) fun y => ∃ e, Ms e ∧ WholeMessageStep.dg e = D4 ρ y ∧ WholeMessageStep.w4 (ms e.1) (4 * c.toNat) = D4 ρ u ∧ (ms e.1).length = 8
variable {P : Hp} {ρ : Env} {B : ℕ → NodeText.Cu → Prop} {Ms : Log Wi Cell} (O : P.Ok ρ B Ms) (T : Tre P ρ B Ms) {α : Type}
/-- strata, depth, words -/
def Tre.Op (y : ℕ × ℕ × ℕ) (z : Wi) (q : ℕ) : List K → Prop := T.T (toB (y.1 - 1) (q / 2 ^ y.2.1) 4 0 ((y.1 + 15) / 16) ++ sides y.2.1 q) y.2.2 (WholeMessageStep.w4 (ms z) 4)
def tdw (w : Shw) (l : ℕ) : ℕ × ℕ × ℕ := ((w.shU 0).t l, (w.shU 0).d l, (w.shU 0).w l)
theorem wp_ndStrict {km y d W ws u} {X : ℕ} (hy : ∀ i < d, (gk y i).v ρ = RowChecker.bitK (X.testBit i)) (p : T.T [] W (D4 ρ u) ws) : ∀ h < d, Wp ρ B (ndW P km y h u) fun v => T.T (sides h X) W (D4 ρ v) ws
  | 0, _ => .pure p
  | h + 1, e => (wp_ndStrict hy p h (by omega)).bind fun v q => (T.nd _ _ (hy h (by omega))).mono fun _ ⟨z, a, b, c, l⟩ => by
    have := T.up (b := 0) a (Nat.zero_le _) (by rw [Nat.mul_zero, Nat.zero_add, c]; exact q); rw [l, b] at this; rw [sides_succ]; exact this
theorem wp_qsStrict {km l d t W m b f} {Q : ℕ → List K → α → Prop} {X : ℕ → ℕ} (d0 : 0 < d ∧ t ≤ 256 ∧ W < 128) (hb : ∀ j < t, X j / 2 ^ d = j ∧ X j < 2 ^ 24 ∧ ∀ i < d, (gk b (j * d + i)).v ρ = RowChecker.bitK ((X j).testBit i))
    (hf : ∀ c p y, c.length = W → (vk ρ p).map ek = R m (σ^[·] (ptE y)) → Wp ρ B (f c p) (Q y (vk ρ c))) : ∀ n j c w, j + n = t → w.length = 8 * j → O.TI (km 31) t j w c → Wp ρ B (qsW P km l d t W m b f n j c) fun A =>
    A.1.length = n ∧ ∃ v, O.TI (km 31) t t (w ++ v) A.2 ∧ v.length = 8 * n ∧ ∀ i < n, ∃ ws, T.T (sides (d - 1) (X (j + i))) W (WholeMessageStep.w4 (w ++ v) (8 * (j + i) + 4 * ((X (j + i)).testBit (d - 1)).toNat)) ws ∧ ∀ y, Q (X (j + i)) ws (A.1.getD i y)
  | 0, _, _, _, e, _, h => .pure ⟨rfl, [], by subst e; rwa [append_nil], rfl, nofun⟩
  | n + 1, j, c, w, e, lw, h => by
    have jt : j < t := by omega
    have hy : ∀ i < d, (gk (R d fun i => gk b (j * d + i)) i).v ρ = RowChecker.bitK ((X j).testBit i) := fun i u => by rw [gk, get_R, if_pos u]; exact (hb j jt).2.2 i u
    unfold qsW
    generalize R d (fun i => gk b (j * d + i)) = y at hy ⊢
    wp wp_news _ with v, lv
    wp O.lf _ _ (by simp; omega) with u0, ⟨z, z1, z2, z3, -⟩
    wp wp_ndStrict T hy (z2 ▸ T.leaf z1 (by rw [z3, vk, length_map, length_append, lv]; rfl) d0.2.2) _ (by omega) with u1, p1
    wp O.tp _ h ⟨jt, d0.2.1⟩ (hy _ (by omega)) with u, ⟨p, a1, a2, a3⟩
    wp hf v _ (X j) lv (by simp only [vk, R, map_map]; exact map_congr_left fun i _ => pt_eq' hy (hb j jt).1 (hb j jt).2.1) with a, q
    wp wp_qsStrict d0 hb hf n (j + 1) u _ (by omega) (by rw [length_append]; omega) a3 with A, ⟨A1, r, A2, A3, A4⟩
    refine .pure ⟨congrArg (· + 1) A1, p ++ r, append_assoc .. ▸ A2, by rw [length_append]; omega, fun i l => ?_⟩
    rw [← append_assoc]
    cases i with
    | zero =>
      have := Bool.toNat_le ((X j).testBit (d - 1))
      refine ⟨(ms z.1).take W, ?_, fun _ => by rw [z3, vk, map_append, take_left' ((length_map _).trans lv)]; exact q⟩
      rw [Nat.add_zero, Hp.Ok.w4_app lw a1 (by omega), a2]; exact p1
    | succ i => have := A4 i (by omega); rwa [Nat.add_right_comm j 1 i] at this
theorem wp_opnStrict {l d tt W gr m root} {z : Wi} {t : Tw P} {f : List Tm → List Tm → M α} {Q : ℕ → List K → α → Prop} (i : O.Hv t.h) (rt : WholeMessageStep.w4 (ms z) 4 = D4 ρ root)
    (hf : ∀ c p y, c.length = W → (vk ρ p).map ek = R m (σ^[·] (ptE y)) → Wp ρ B (f c p) (Q y (vk ρ c))) : Wp ρ B (opnW t l d tt gr W m root f) fun A =>
    ∃ Xf, ∃ (X : ℕ → ℕ) (cs : ℕ → List K), (∀ c, O.Co t c → qc gr tt d c = some (Xf, ev ρ A.2)) ∧ (∀ j, (ps _ _ Xf j : ℕ) = X j ∧ T.Op (tt, d, W) z (X j) (cs j)) ∧ A.1.length = tt ∧ ∀ y, ∀ j < tt, Q (X j) (cs j) (A.1.getD j y) := by
  unfold opnW
  wp wp_need _ with -, nd
  simp only [decide_eq_true_eq] at nd
  wp O.wp_sqW i _ true with u, hu
  wp wp_mr _ fun i _ => wp_bits (gk u i) (lo := if i = 0 then gr else 0) (by split <;> omega) with b, ⟨b1, b2⟩
  let bw := fun p => ((gk u (p / 64)).v ρ).getLsbD (p % 64)
  let Xf : Fin tt → Fin (2 ^ d) := fun j => ⟨Nat.ofBits fun i : Fin d => bw (gr + j * d + i), Nat.ofBits_lt_two_pow _⟩
  let X := fun j => 2 ^ d * j + Nat.ofBits fun i : Fin d => bw (gr + j * d + i)
  have bd : ∀ j < tt, ∀ i < d, gr + (j * d + i) < 64 * ((gr + tt * d + 63) / 64) := fun j a i c => by have := Nat.mul_le_mul_right d a; rw [Nat.succ_mul] at this; omega
  have hX : ∀ j, X j / 2 ^ d = j := fun j => by rw [Nat.mul_add_div (Nat.two_pow_pos d), Nat.div_eq_of_lt (Nat.ofBits_lt_two_pow _)]; rfl
  wp wp_qsStrict O T (X := X) (by omega) (fun j a => ⟨hX j, lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).1 ((hX j).symm ▸ a)) nd.2.2.1, fun i c => by
    rw [flat_bits (fun i => (gk u i).v ρ) _ b 0 (.inl rfl) nd.2.1.le b1 (fun i a => by simpa using (b2 [] i a).1) _ (bd j a i c), Nat.testBit_two_pow_mul_add _ (Nat.ofBits_lt_two_pow _), if_pos c, Nat.testBit_ofBits_lt _ _ c, Nat.zero_add, ← Nat.add_assoc]⟩)
    hf _ 0 _ [] (by omega) rfl (O.t0 ..) with A, ⟨A1, v, A2, A3, A4⟩
  wp O.te A2 (by omega) A3 with y, ⟨e, e1, e2, e3⟩
  wp wp_eqs rfl with -, ey
  simp only [Nat.zero_add] at A4
  choose! ws h1 h2 using A4
  refine .pure ⟨Xf, X, ws, fun c q => ?_, fun j => ⟨Nat.add_comm .., ?_⟩, A1, fun y j a => h2 j a y⟩
  · have hu := hu c q; simp only [if_true] at hu
    have e : ∀ p < 64 * ((gr + tt * d + 63) / 64), bt c p = bw p := fun p a => by rw [RecursiveVerifier.bt, ← hu _ (by omega)]
    rw [qc, if_pos fun p a => (e p (by omega)).trans (by have := (b2 [] 0 (by omega)).2 p a; simp only [bw]; rwa [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)])]
    refine congrArg some (Prod.ext (funext fun j => Fin.ext (congrArg Nat.ofBits (funext fun i => e _ (by have := bd j j.2 i i.2; omega)))) ?_)
    simp only [RecursiveVerifier.el, NodeText.ev, NodeText.el]; rw [hu _ (by omega), hu _ (by omega), hu _ (by omega)]
  · have := j.2; have l : (ms e.1).length = 8 * tt := e3 ▸ A3
    rw [Tre.Op, rt, ← show D4 ρ y = D4 ρ root from D4_of (y := y.l) (d := D4 ρ root) (e := []) ey, ← e2, hX]; dsimp only
    have := T.up e1 (show j.1 ≤ _ by omega) (e3 ▸ h1 j j.2); rw [← sides_succ, l] at this; convert this using 3 <;> omega
variable (Y : WholeMessageStep.Lay) (x : Y.X) (Op : ℕ → Wi → ℕ → List K → Prop)
def KpStrict (e t : Tw P) (rs : List Wi) (p : WideChildren.Pg α) (a : α) : Prop := ∃ o G, ExStrict Y Ms x Op p t.n (D4 ρ t.st) o (wds o) rs false G a ∧ O.hist t ++ G = O.hist e
variable {Y x Op}
theorem coin2 {t m f u} (h : O.St Y x t m f u) : ∃ z o, wds (z :: o) = m ∧ WholeMessageStep.w4 (ms z) 4 = .of (m.getD · 0) 0 ∧ ∀ {α e rs k} {q : WideChildren.Pg α} {a}, (∀ c, O.Co u c → k c = q) → KpStrict O Y x Op e u rs q a →
    ∃ G, (∀ n b, ExStrict Y Ms x Op (.coin n k) t.n (D4 ρ t.st) (z :: o) b rs f G a) ∧ O.hist t ++ G = O.hist e :=
  let ⟨_, c, _, hh, z, o, a1, a2, a3, a4, a5⟩ := h; ⟨z, o, a1, a2, fun e ⟨o', G, y, y1⟩ => ⟨(wds (z :: o), O.cl u.h) :: G, fun n b => by rw [← a5, a4]; exact .coin o' a3 (by rw [e _ c, c.2, ← a4]; exact y), by rw [← y1, hh, a1, append_assoc]; rfl⟩⟩
theorem KpStrict.acc {e t : Tw P} {ky} {p : WideChildren.Pg α} {a} (i : t.k0 = ky ∧ t.st = ky ∧ t.n = 0 ∧ t.hs = []) (k : D4 ρ ky = Y.key) (h : KpStrict O Y x Op e t [] p a) : AccStrict Y Ms x Op p (O.hist e) a := by
  obtain ⟨o, G, y, a1⟩ := h; rw [Hp.Ok.hist, i.2.2.2] at a1; rw [i.2.1, i.2.2.1, k, show G = _ from a1] at y; exact ⟨o, y⟩
/-- end states are digests; a short segment is one message -/
def One (l : List (List Tm × Leaf.D Tm × P.Hd)) : Prop := ∀ y ∈ l, (O.cl y.2.2 0).lo = D4 ρ y.2.1 ∧ (y.1.length ≤ 124 → ∃ z, Ms (z, O.cl y.2.2) ∧ (ms z).drop 4 = vk ρ y.1)
theorem wp_abStrict {z0} (hz : ∀ m z, (∀ t ∈ z0 m, t.v ρ = 0) → (ms z).drop 4 = (vk ρ m).take 124 → Y.hd z = x) {t} (i : O.Inv Y x t ∧ One O t.hs) (m f) :
    Wp ρ B (abW (Y.en x) (Y.cm x) z0 t m f) fun u => O.St Y x t (vk ρ m) f u ∧ One O u.hs := (O.wp_abW hz i.1 m f).and <| by
  unfold abW
  wp wp_need _ with -, e
  wp wp_zeros _ with -, h
  have e := (of_decide_eq_true e).1; rw [show (m.length + 123) / 124 = (m.length - 1) / 124 + 1 by omega]
  wp O.wp_abL _ t m (by omega) (fun n z => hz m z (by rwa [if_pos n] at h)) with u, ⟨-, u2, -, -, z, o, u5, -, u7, u8⟩
  refine .pure (forall_mem_append.2 ⟨i.2, forall_mem_singleton.2 ⟨u2, fun l : m.length ≤ 124 => ?_⟩⟩)
  cases length_eq_zero_iff.1 (u8.trans (by omega)); generalize O.cl u.h = c at u7; cases u7 with | last _ _ a => exact ⟨z, a, (append_nil _).symm.trans u5⟩ | more _ _ _ g => cases g
variable (Y x) in
def wholeStrict (s : ℕ → ℕ × ℕ × ℕ) {z0} (hz : ∀ m z, (∀ t ∈ z0 m, t.v ρ = 0) → (ms z).drop 4 = (vk ρ m).take 124 → Y.hd z = x) : (RecursiveGate.whole P (Y.en x) (Y.cm x) z0).Ok ρ B := { O.whole Y x hz with
  Inv t := O.Inv Y x t ∧ One O t.hs
  St t m f u := O.St Y x t m f u ∧ One O u.hs
  start ky := ((O.whole Y x hz).start ky).mono fun _ h => ⟨⟨h.1, h.2.2.2.2 ▸ nofun⟩, h.2⟩
  ab := wp_abStrict O hz
  rd i n f := (wp_news n).bind fun m l => (wp_abStrict O hz i m f).bind fun _ s => .pure ⟨(length_map _).trans l, s⟩
  inv h := ⟨⟨h.1.1.1, h.2⟩, h.1.1.2⟩
  Kp := KpStrict O Y x fun l => T.Op (s l)
  Opn l := T.Op (s l)
  Lv l d t W := s l = (t, d, W)
  opn e := e ▸ wp_opnStrict O T
  coin h s e y := let ⟨_, _, a, _, b⟩ := coin2 O h.1; let ⟨G, c⟩ := b e y; ⟨_, G, .snd (a ▸ s) c.1, c.2⟩
  root h := let ⟨z, _, a, r, b⟩ := coin2 O h.1; ⟨z, r, fun s e y => let ⟨G, c⟩ := b e y; ⟨_, G, .commit (.snd (a ▸ s) c.1), c.2⟩⟩
  read m o := fun ⟨u, G, y, c⟩ => ⟨u, G, .read m o y, c⟩
  ret _ := ⟨[], [], .ret, append_nil _⟩
  map g := fun ⟨u, G, y, c⟩ => ⟨u, G, y.map g, c⟩ }
theorem lvu2 {H : Hl} {Ω : H.Ok ρ B} : ∀ (ls : List RecursiveVerifier.Ln) n l W, chainU ls n → (∀ j, Ω.Lv (l + j) (((n :: ls).map (·.d)).getD j 0) (((n :: ls).map (·.t)).getD j 0) ((W :: ls.map fun n : RecursiveVerifier.Ln => 3 * 2 ^ n.R).getD j 0)) → Lvu Ω (ls.getLastD n).k ls n l W
  | [], _, _, _, c, h => ⟨h 0, c.1.2.1, rfl⟩
  | _ :: r, _, l, _, c, h => ⟨h 0, c.2.2.1, by rw [getLastD_cons]; exact lvu2 r _ _ _ c.2.2.2.2 fun j => Nat.add_right_comm l j 1 ▸ h (j + 1)⟩
attribute [local irreducible] mle Wf.M Finset.sum in
/-- L = the number of steps -/
theorem ver_u2 {w : Shw} (o : w.okU) (z : SzU w) {d ky xs} {z0 : List Tm → List Tm} (L kl Gm)
    (f : ∀ m z, (∀ t ∈ z0 m, t.v ρ = 0) → (ms z).drop 4 = (vk ρ m).take 124 → Y.hd z = x) (k : D4 ρ ky = Y.key) :
    Wp ρ B (verUH (qU w) w.s.gf (NodeText.sp w.s d) (lq w.l0) (w.ls.map lq) P (Y.en x) (Y.cm x) z0 L ky xs) fun u => let y := u.1; let G := u.2.map fun u => (vk ρ u.1, O.cl u.2.2); let p := ptU w G; let N := w.N kl Gm (vk ρ xs)
      One O u.2 ∧ (TruU w N p (NodeText.ev ρ y.v1) (NodeText.ev ρ y.v2) → ∃ e a, AccStrict Y Ms x (fun l => T.Op (tdw w l)) (w.VU kl Gm) G ((vk ρ xs, e), a)) := by
  have f' := f; have lv := lvu2 (Ω := wholeStrict O T Y x (tdw w) f) _ _ 0 (NodeText.sp w.s d).w0 o.1 fun j => by
    rw [zero_add]; refine Prod.ext rfl (Prod.ext rfl (congrArg (fun a => getD (a :: _) j 0) ?_)); show _ + 3 * w.s.zk.toNat = _ + ite (w.s.zk = true) _ _; cases w.s.zk <;> rfl
  have hd : ∀ {t u v : Tw P}, (O.whole Y x f).Ini ky t → Hed (wholeStrict O T Y x (tdw w) f) xs t u v → O.Inv Y x v → (Y.Run Ms x v.n (O.hist v) (D4 ρ v.st) ∧ ((O.hist v).headD default).1 = vk ρ xs ∧ ((O.hist v).map fun y => (y.2 0).lo).getLastD Y.key = D4 ρ v.st) ∧
      O.Co u ((O.hist v).getD 1 default).2 := fun {t _ v} t0 ⟨_, _, ⟨s1, _⟩, ⟨s2, _⟩, s3⟩ i => by
    obtain ⟨r1, ⟨q, r2⟩, r3⟩ := reach s2 (s3.lift id fun _ _ h => h.imp fun _ => .imp fun _ => And.left : Relation.ReflTransGen _ _ v) Y.key; rw [s1.2.2.2.1, show O.hist t = [] from congrArg (map _) t0.2.2.2] at r2; rw [s1.2.2.1, t0.1] at r1
    exact ⟨⟨i.1 (r1 ▸ k), r2 ▸ rfl, r3⟩, r2 ▸ s2.2.1⟩
  have sm : ∀ {l : List E} {s} (F : ℕ → FF), vs ρ l = Rn 64 s → ∑ c ∈ Finset.range 64, F c * s c = ∑ c ∈ Finset.range 64, F c * fn ρ l c := fun F b => Finset.sum_congr rfl fun j m => congrArg _ ((congrFun (fn_of b).2 j).trans (if_pos (Finset.mem_range.1 m))).symm
  rw [verUH]; unfold SzU at z; unfold ptU TruU cfU; refine .ite (fun c : w.s.k0 = 7 => ?_) fun c : ¬ w.s.k0 = 7 => ?_
  · unfold verUW; rw [if_pos c] at z; have zk : w.s.zk = false := by have := o.2.2; rw [if_pos c] at this; exact this.1
    wp wp_verWU kl xs o ky ⟨c, z.1, z.2.1⟩ (by omega) ((show (NodeText.sp w.s d).w0 = w.s.R by simp [Sp.w0, NodeText.sp, zk, z.2.2.1]) ▸ lv) with ⟨f, rw, v2, v⟩, ⟨⟨-, i, j⟩, t, u, t0, ⟨s, mu⟩, a, h⟩
    wp wp_cs i .. with _, a2; wp wp_tie .. with -, b2; wp wp_cs i .. with _, a3; wp wp_cs i .. with _, a4; wp wp_tie .. with -, b3
    refine (wp_end i ..).mono ?_; rintro _ ⟨rfl, n, b1, b4, b6, b5⟩; obtain ⟨r, s⟩ := hd t0 s i; obtain ⟨h, hv⟩ := h Gm; rw [vs_app, a3, a4] at b3; rw [a2] at b2; replace mu := (mu _ s).trans (congrArg (· ^ _) (show _ = cn (O.hist v) 1 4 from rfl))
    simp only [eq_true c, true_and, NodeText.sp, Hp.Ok.hist, if_true] at b1 b2 b3 b4 b5 b6 mu ⊢; rw [← b1, ← b2, ← b3, ← b4, ← b5, ← mu]
    exact ⟨j, fun c => ⟨_, _, (KpStrict.acc O t0 k (hv (c.1.trans (sm _ b6)) c.2))⟩⟩
  · unfold verUN; rw [if_neg c] at z
    wp wp_verU kl xs o ky z lv with ⟨f, rw, v2, v⟩, ⟨⟨-, i, j⟩, h, t, u, t0, ⟨s, mu⟩, e, a, hv⟩
    wp wp_cs i .. with _, a2; wp wp_tie .. with -, b2; wp wp_cs i .. with _, a3; wp wp_tie .. with -, b3
    refine (wp_end i ..).mono ?_; rintro _ ⟨rfl, n, b1, b4, b6, b5⟩; obtain ⟨r, s⟩ := hd t0 s i; rw [a3] at b3; rw [a2] at b2; replace mu := mu.trans (congrArg (· ^ _) (show cn (O.hist v) 1 0 = _ from Option.some.inj (co_ch (Ω := O.whole Y x f') s)).symm)
    simp only [eq_false c, false_and, one_mul, NodeText.sp, Hp.Ok.hist, if_false] at b1 b2 b3 b4 b5 b6 mu ⊢; rw [← b1, ← b2, ← b3, ← b4, ← b5, ← mu]
    exact ⟨j, fun c => ⟨_, _, (KpStrict.acc O t0 k (hv Gm (c.1.trans (sm _ b6)) c.2))⟩⟩
end ReadStatement
