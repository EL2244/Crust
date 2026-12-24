import NextBlock.Code.CloserFrame
import NextBlock.Proofs.ProverFits
import NextBlock.Proofs.HostileLogSeal
/-! The frame closes what fits. -/
open Finset Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ByteValidator
/-- From the log g, on all answers, the program ends in Φ within n calls. -/
def Pg.Ends {α : Type} (Φ : α → Log → Prop) : Pg 0 α → ℕ → Log → Prop
  | .out x, _, g => Φ x g
  | .ask p k, n, g => 0 < n ∧ ∀ a h, g.Le h → h p = some a → (k a).Ends Φ (n - 1) h
  | .press .., _, _ => False
theorem Pg.Ends.le {α : Type} {Φ : α → Log → Prop} : ∀ {t : Pg 0 α} {n m g}, t.Ends Φ n g → n ≤ m → t.Ends Φ m g
  | .out _, _, _, _, x, _ => x
  | .ask .., _, _, _, x, l => ⟨x.1.trans_le l, fun a h u v => le (x.2 a h u v) (by omega)⟩
theorem Pg.Ends.sure {α β : Type} {B} {Φ : α → Log → Prop} {Ψ} {e : α → Q β} {m ms} : ∀ {t : Pg 0 α} {n g}, t.Ends Φ n g →
    (∀ x h, g.Le h → Φ x h → (e x).Sure B Ψ m h ms) → (t.play (·.u.elim0) e).Sure B Ψ (m + n) g ms
  | .out x, _, g, u, k => (k x g (.refl g) u).le (Nat.le_add_right _ _)
  | .ask .., _ + 1, _, u, k => .ask fun a h x y => (List.append_nil ms).symm ▸ sure (u.2 a h x y) fun z i v => k z i (x.trans v)
/-- DeadG, on the rounds of G' alone. -/
def DeadP (h : Log) : Prop := DeadG fun p => if SealLevels.Gp p ∧ p[5]! = 2 then h p else none
theorem DeadP.dead {h} : DeadP h → DeadG h := DeadG.mono _ _ fun _ _ e => (Option.ite_none_right_eq_some.1 e).2
namespace SealLevels
variable {Φ : Str → Log → Prop} {g : Log} {n : ℕ} {sid : Str} {k : Str → PS}
theorem at_push (a : Ds) (s x) : Ds.at (a.push (pk s)) x = if x = a.size then s else a.at x := by
  simp only [Ds.at, Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> simp [pk, Function.comp_def]
theorem e_dig {p} (h : ∀ s h, g.Le h → dig h p = some s → (k s).Ends Φ n h) : (digK p k).Ends Φ (n + 1) g :=
  ⟨n.succ_pos, fun _ i u v => h _ i u (congrArg (Option.map lab) v)⟩
theorem e_drain : ∀ m st ix b g, (∀ s h, g.Le h → drain h m st ix b = some (s, ix + m, b.drop (64 * m)) → (k s).Ends Φ n h) → (drainK k m st ix b).Ends Φ (n + m) g
  | 0, _, _, _, g, h => h _ g (.refl g) rfl
  | m + 1, _, _, _, _, h => e_dig fun _ _ u e => e_drain m _ _ _ _ fun t i x v => h t i (u.trans x) (by
      rw [drain, (Sq.sd _).mono x e, Option.bind_some, v, List.drop_drop, Nat.add_right_comm, Nat.mul_succ, Nat.add_comm 64]; rfl)
theorem e_col (l q) : ∀ m f (s c : Str) g, s.length = 32 → (∀ t h, g.Le h → colDig h l q m f s c = some t ∧ List.length t = 32 → (k t).Ends Φ n h) → (colK l q k m f s c).Ends Φ (n + m) g
  | 0, _, _, _, g, x, h => h _ g (.refl g) ⟨rfl, x⟩
  | m + 1, _, _, _, _, _, h => e_dig fun _ _ u e => e_col l q m _ _ _ _ (dig_len e) fun t i x v => h t i (u.trans x) ⟨by
      rw [colDig, (Sq.sd _).mono x e, Option.bind_some, v.1], v.2⟩
theorem e_many {σ : Type} {f} {k : Ds → PS} {I : σ → Prop} {P : ℕ → Str → Log → Prop} (mo : ∀ i s g h, g.Le h → P i s g → P i s h) {N w}
    (t : ∀ i < N, ∀ c e n g, I c → (∀ s c h, g.Le h → I c → P i s h → (e s c).Ends Φ n h) → (f i c e).Ends Φ (n + w) g) : ∀ m c (o : Ds) g, I c → o.size + m = N →
    (∀ i < o.size, P i (o.at i) g) → (∀ (a : Ds) h, g.Le h → a.size = N → (∀ i < N, P i (a.at i) h) → (k a).Ends Φ n h) → (manyK f k m c o).Ends Φ (n + m * w) g
  | 0, _, o, g, _, e, x, h => (h o g (.refl g) e (e ▸ x)).le (Nat.le_add_right _ _)
  | m + 1, c, o, g, u, e, x, h => (t _ (by omega) c _ _ g u fun s c i l v p => e_many mo t m c _ i v (by simp; omega) (fun j z => by
      rw [at_push]; split
      exacts [by subst j; exact p, mo _ _ _ _ l (x j (by simp at z; omega))]) fun a j y => h a j (l.trans y)).le (by rw [Nat.succ_mul]; omega)
variable (g sid) in
def UpL (l : ℕ) (rt : Str) : ℕ → Ds → List Ds → Prop
  | _, a, [] => ∀ x < a.size, a.at x = rt
  | ht, a, b :: L => (b.size = (a.size + 1) / 2 ∧ ∀ x < (a.size + 1) / 2, Par g sid l (ht + 1) a.size a.at x (b.at x)) ∧ UpL l rt (ht + 1) b L
variable {l : ℕ} {rt : Str} {h : Log}
theorem UpL.mono (u : g.Le h) : ∀ {L ht a}, UpL g sid l rt ht a L → UpL h sid l rt ht a L
  | [], _, _ => id
  | _ :: _, _, _ => fun x => ⟨⟨x.1.1, fun y z => (Sq.sd _).mono u (x.1.2 y z)⟩, x.2.mono u⟩
theorem UpL.up : ∀ {L ht a}, UpL g sid l rt ht a L → Up g sid l rt L.length ht a.size a.at
  | [], _, _ => id
  | b :: _, _, _ => fun x => ⟨b.at, x.1.2, x.1.1 ▸ x.2.up⟩
theorem e_up (N) : ∀ m ht (a : Ds) k g, a.size ≤ 2 ^ m → a.size ≤ N → (∀ x < a.size, (a.at x).length = 32) →
    (∀ L rt h, g.Le h → List.length L = m → List.length rt = 32 → UpL h sid l rt ht a L → (k L rt).Ends Φ n h) → (upK sid l m ht a k).Ends Φ (n + m * N) g
  | 0, _, _, _, g, x, _, y, h => (h _ _ g (.refl g) rfl (fit_len ..) fun i u => by
      rw [show i = 0 by omega, fit, List.take_left' (y 0 (by omega))]).le (Nat.le_add_right _ _)
  | m + 1, ht, a, _, g, x, z, _, h => (e_many (I := fun _ => True) (P := fun i s h => Par h sid l (ht + 1) a.size a.at i s) (fun _ _ _ _ u => (Sq.sd _).mono u) (w := 1)
      (fun _ _ _ _ _ _ _ t => e_dig fun s i u v => t s _ i u trivial v) _ _ _ g trivial (Nat.zero_add _) (fun _ x => absurd x (Nat.not_lt_zero _)) fun b i u v e =>
      e_up N m _ b _ i (by omega) (by omega) (fun j o => dig_len (e j (v ▸ o))) fun L rt j x y r s => h (b :: L) rt j (u.trans x) (congrArg (· + 1) y) r
        ⟨⟨v, fun q o => (Sq.sd _).mono x (e q o)⟩, s⟩).le (by rw [Nat.succ_mul]; omega)
variable (g sid) in
def Got (z : Tb × Ds × List Ds) (rt : Str) : Prop := z.1.Ok ∧ (z.2.1.size = z.1.N ∧ z.2.2.length = lg z.1.N) ∧
  (∀ q < z.1.N, colDig g z.1.l q ((z.1.nb + 87) / 88) 1 sid (z.1.tr.at q) = some (z.2.1.at q) ∧ (z.2.1.at q).length = 32) ∧ UpL g sid z.1.l rt 0 z.2.1 z.2.2
theorem Got.mono (u : g.Le h) {z} (x : Got g sid z rt) : Got h sid z rt :=
  ⟨x.1, x.2.1, fun q z => (x.2.2.1 q z).imp_left ((Sq.col' _ _ _ _ _ _).mono u), x.2.2.2.mono u⟩
theorem Got.built {z} (x : Got g sid z rt) : z.1.tr.Ok ∧ Built g sid z.1.tr rt := ⟨x.1.1, _, x.2.2.1, by have := x.2.2.2.up; rwa [x.2.1.1, x.2.1.2] at this⟩
theorem e_tree (hs : sid.length = 32) {t : Tb} (o : t.Ok) {k} (h : ∀ a L rt h, g.Le h → List.length rt = 32 → Got h sid (t, a, L) rt → (k a L rt).Ends Φ n h) :
    (treeK sid t k).Ends Φ (n + 2 ^ 26 * 38) g := by
  have n1 : t.N ≤ 2 ^ 26 := o.1.1
  have n2 : t.nb ≤ 1024 := o.1.2.1
  refine (e_many (I := fun c => c.2 = t.run c.1) (P := fun q s h => colDig h t.l q ((t.nb + 87) / 88) 1 sid (t.tr.at q) = some s ∧ s.length = 32)
    (fun _ _ _ _ u => .imp_left ((Sq.col' _ _ _ _ _ _).mono u)) (w := (t.nb + 87) / 88) (fun q v c e m g u x => ?_) _ _ _ g rfl (Nat.zero_add _) (fun _ x => absurd x (Nat.not_lt_zero _)) fun a i u v e =>
    e_up t.N _ _ a _ i (v ▸ le_lg _) v.le (fun j o => (e j (v ▸ o)).2) fun L rt j x y r s => h a L rt j (u.trans x) r
      ⟨o, ⟨v, y⟩, fun q z => (e q z).imp_left ((Sq.col' _ _ _ _ _ _).mono x), s⟩).le ?_
  · have : (if c.1 = q / 2 ^ t.m then c else (q / 2 ^ t.m, t.run (q / 2 ^ t.m))) = (q / 2 ^ t.m, t.run (q / 2 ^ t.m)) := by
      split; exacts [Prod.ext ‹_› (by rw [u, ‹c.1 = _›]), rfl]
    simp only [this, o.2 q v]
    exact e_col _ _ _ _ _ _ _ hs fun s i y z => x s _ i y rfl z
  · have := Nat.mul_le_mul (lg_le n1) n1
    have := Nat.mul_le_mul n1 (show (t.nb + 87) / 88 ≤ 12 by omega)
    omega
section
variable {ht : ℕ} {a : Ds} {b : ℕ → Str} (e : ∀ x < (a.size + 1) / 2, Par g sid l ht a.size a.at x (b x)) (la : ∀ x < a.size, (a.at x).length = 32)
include e la
theorem sib_ok {x} (u : x < a.size) : (sib a x).length ≤ 32 ∧ ∀ r, alone g sid l ht a.size x (a.at x) (sib a x ++ r) = some (b (x / 2), r) := by
  have p := e (x / 2) (by omega)
  refine ⟨by unfold sib; split; exacts [(la _ ‹_›).le, Nat.zero_le _], fun r => ?_⟩
  rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
  · have z : 2 * y ^^^ 1 = 2 * y + 1 := Nat.xor_one_of_even (even_two_mul y)
    rw [Par, show 2 * y / 2 = y by omega] at p
    by_cases c : 2 * y + 1 < a.size
    · rw [if_pos c] at p
      simp only [alone, sib, z, c, if_true, List.take_left' (la _ c), List.drop_left' (la _ c), la _ c, Nat.mul_mod_right, show 2 * y / 2 = y by omega, p, Option.map_some]
    · rw [if_neg c] at p
      simp only [alone, sib, z, c, if_true, if_false, zero_len, Nat.mul_mod_right, show 2 * y / 2 = y by omega, p, Option.map_some, List.nil_append]
  · have z : 2 * y + 1 ^^^ 1 = 2 * y := Nat.xor_one_of_odd (odd_two_mul_add_one y)
    have c : 2 * y < a.size := by omega
    rw [Par, show (2 * y + 1) / 2 = y by omega, if_pos u] at p
    simp only [alone, sib, z, c, if_true, List.take_left' (la _ c), List.drop_left' (la _ c), la _ c, show ¬ (2 * y + 1) % 2 = 0 by omega, if_false,
      show (2 * y + 1) / 2 = y by omega, p, Option.map_some]
theorem open1_ok : ∀ d : List ℕ, (∀ x ∈ d, x < a.size) → let s := open1 a d; (s.1.length ≤ 32 * d.length ∧ s.2.length ≤ d.length ∧ ∀ x ∈ s.2, x < (a.size + 1) / 2) ∧
    ∀ r, climb1 g sid l ht a.size (d.map fun x => (x, a.at x)) (s.1 ++ r) = some (s.2.map fun x => (x, b x), r)
  | [], _ => by simp [open1, climb1]
  | [x], u => by
    have := u x (.head _)
    obtain ⟨v, y⟩ := sib_ok e la this
    simp only [open1]
    exact ⟨⟨v, le_rfl, by simp; omega⟩, fun r => by simp [climb1, y]⟩
  | x :: y :: d, u => by
    have := u x (.head _)
    by_cases c : x % 2 = 0 ∧ y = x + 1
    · obtain ⟨v, z⟩ := open1_ok d fun i m => u i (.tail _ (.tail _ m))
      have p := e (x / 2) (by omega)
      rw [Par, show 2 * (x / 2) = x by omega, ← c.2, if_pos (u y (.tail _ (.head _)))] at p
      simp only [open1, if_pos c]
      exact ⟨⟨by simp; omega, by simp; omega, List.forall_mem_cons.2 ⟨by omega, v.2.2⟩⟩, fun r => by
        simp only [List.map_cons, climb1, if_pos c, p, z, Option.bind_some, Option.map_some]⟩
    · obtain ⟨v, z⟩ := open1_ok (y :: d) fun i m => u i (.tail _ m)
      obtain ⟨v', p⟩ := sib_ok e la this
      rw [open1, if_neg c]
      exact ⟨⟨by simp at v ⊢; omega, by simp at v ⊢; omega, List.forall_mem_cons.2 ⟨by omega, v.2.2⟩⟩, fun r => by
        rw [List.map_cons] at z
        simp only [List.map_cons, climb1, if_neg c, List.append_assoc, p, z, Option.bind_some, Option.map_some]⟩
end
theorem openL_ok : ∀ L ht (a : Ds) (d : List ℕ), UpL g sid l rt ht a L → (∀ x < a.size, (a.at x).length = 32) → (∀ x ∈ d, x < a.size) → ∃ d' : List (ℕ × Str),
    ((openL a L d).length ≤ 32 * d.length * L.length ∧ ∀ z ∈ d', z.2 = rt) ∧ ∀ r, climb g sid l L.length ht a.size (d.map fun x => (x, a.at x)) (openL a L d ++ r) = some (d', r)
  | [], _, _, d, u, _, y => ⟨_, ⟨le_rfl, List.forall_mem_map.2 fun x m => u x (y x m)⟩, fun _ => rfl⟩
  | b :: L, ht, a, d, ⟨⟨s, e⟩, u⟩, x, y => by
    obtain ⟨v, z⟩ := open1_ok e x d y
    obtain ⟨d'', v', z'⟩ := openL_ok L _ b _ u (fun i o => dig_len (e i (s ▸ o))) (s ▸ v.2.2)
    refine ⟨d'', ⟨?_, v'.2⟩, fun r => by rw [List.length_cons, climb, openL, List.append_assoc, z, Option.bind_some, ← s, z']⟩
    have := Nat.mul_le_mul_right L.length (Nat.mul_le_mul_left 32 v.2.1)
    rw [openL, List.length_append, List.length_cons, Nat.mul_succ]; omega
theorem open_ok {tb : Tb} {A L} (b : Got g sid (tb, A, L) rt) {qs : List ℕ} (u : ∀ q ∈ qs, q < tb.N) : let d := qs.foldr ins []; let s := d.flatMap tb.col ++ openL A L d
    s.length ≤ 16 * (116 * qs.length) ∧ ∀ r, openc g sid tb.l tb.nb tb.N rt qs (s ++ r) = some (qs.map tb.tr.at, r) := by
  obtain ⟨⟨o, -⟩, ⟨b1, b2⟩, e, b⟩ := b
  dsimp only at b1 b2 e b
  show List.length (List.flatMap tb.tr.col _ ++ _) ≤ _ ∧ ∀ r, openc g sid tb.tr.l tb.tr.nb tb.tr.N rt qs (List.flatMap tb.tr.col _ ++ _ ++ r) = _
  change _ = tb.tr.N at b1
  change _ = lg tb.tr.N at b2
  change ∀ q < tb.tr.N, colDig g tb.tr.l q ((tb.tr.nb + 87) / 88) _ _ _ = _ ∧ _ at e
  change UpL g sid tb.tr.l _ _ _ _ at b
  change ∀ q ∈ qs, q < tb.tr.N at u
  generalize tb.tr = t at *
  obtain ⟨x, y⟩ := sort_ok qs
  have rd : ∀ d : List ℕ, (∀ q ∈ d, q < t.N) → ∀ r, readCols g sid t.l t.nb d (d.flatMap t.col ++ r) = some (d.map fun q => (q, t.at q, A.at q), r) := fun d => by
    induction d with
    | nil => exact fun _ _ => rfl
    | cons q d ih =>
      intro v r
      have := (e q (v q (.head _))).1
      rw [Tr.at] at this
      simp only [readCols, List.flatMap_cons, List.append_assoc, List.take_left' (o.2.2 q), List.drop_left' (o.2.2 q), o.2.2 q, if_true, this,
        ih fun i m => v i (.tail _ m), Option.bind_some, Option.map_some, List.map_cons, Tr.at]
  obtain ⟨d', v, z⟩ := openL_ok _ _ _ (qs.foldr ins []) b (fun i m => (e i (b1 ▸ m)).2) fun q m => b1 ▸ u q ((y q).1 m)
  rw [b1, b2] at z
  rw [b2] at v
  refine ⟨?_, fun r => ?_⟩
  · have p := Nat.mul_le_mul (Nat.mul_le_mul_left 32 x) (lg_le o.1)
    have q := Nat.mul_le_mul x o.2.1
    simp only [List.length_append, List.length_flatMap, o.2.2, List.map_const', List.sum_replicate, smul_eq_mul]; omega
  · rw [openc, List.append_assoc, rd _ fun q m => u q ((y q).1 m), Option.bind_some, List.map_map]
    refine (congrArg (Option.bind · _) (z r)).trans ?_
    rw [Option.bind_some, if_pos (List.all_eq_true.2 fun i m => beq_iff_eq.2 (v.2 i m)), pick_ex _ _ _ fun q m => (y q).2 m]; rfl
theorem dead_of {b n f0 f1 ix st buf} (hb : b ≤ 24) (hn : n < 1022) (hf : f1 ≤ n)
    (x : ∀ j < 2 ^ b * 150, ∃ a, h (rpt b ix st buf j) = some a ∧ ¬ (ground a b && offSub (coins a n) f0 f1) = true) : DeadP h := by
  have c : gbits (Fin.ofNat 256 (b + 32) :: le 4 ix ++ [2, 0, 0] ++ fit 32 st ++ fit 48 buf) = b := by show min 24 ((b + 32) % 256 - 32) = b; omega
  refine ⟨⟨Fin.ofNat 256 (b + 32) :: le 4 ix ++ [2, 0, 0] ++ fit 32 st ++ fit 48 buf, by simp [fit_len]⟩, fun j l => ?_⟩
  rw [c] at l ⊢
  refine (x j l).imp fun a y => ⟨(if_pos ⟨show 32 ≤ (b + 32) % 256 by omega, rfl⟩).trans (Eq.trans (congrArg h ?_) y.1), fun z => y.2 ?_⟩
  · rw [rpt, gp, fit_eq (n := 88) (by simp [fit_len])]; simp [fit_len]
  · exact Bool.and_eq_true_iff.2 ((Bool.and_eq_true_iff.1 z).imp_right (off_le hn hf))
theorem e_grind {b m f0 f1 ix st buf} {k : ℕ → Ans → PS} (hb : b ≤ 24 ∧ m < 1022 ∧ f1 ≤ m) (D : ∀ h, DeadP h → Φ [] h) : ∀ f j g, j + f = 2 ^ b * 150 →
    (∀ i < j, ∃ a, g (rpt b ix st buf i) = some a ∧ ¬ (ground a b && offSub (coins a m) f0 f1) = true) → (∀ j < 2 ^ b * 150, ∀ a h, Log.Le g h → offSub (coins a m) f0 f1 →
      (∀ u c, c ≤ j → j < c + u → grind h b m f0 f1 ix st buf u c = some a) → (k j a).Ends Φ n h) → (grindK b m f0 f1 ix st buf k f j).Ends Φ (n + f) g
  | 0, _, _, e, x, _ => D _ (dead_of hb.1 hb.2.1 hb.2.2 fun i l => x i (l.trans_eq e.symm))
  | f + 1, j, g, e, x, t => ⟨Nat.succ_pos _, fun a h u v => by
    have x := fun i l => (x i l).imp fun a => And.imp_left (u _ a)
    dsimp only
    split
    · exact (t j (by omega) a h u (Bool.and_eq_true_iff.1 ‹_›).2 (grind_ex v ‹_› x)).le (by omega)
    · exact e_grind hb D f _ h (by omega) (fun i l => (Nat.lt_succ_iff_lt_or_eq.1 l).elim (x i) fun e => e ▸ ⟨a, v, ‹_›⟩) fun i l a j y => t i l a j (u.trans y)⟩
theorem bitL_ok : ∀ k x, x < 2 ^ k → (bitL k x).length = k ∧ SealLevels.num (bitL k x) = x
  | 0, _, h => ⟨rfl, by rw [bitL, SealLevels.num]; omega⟩
  | k + 1, x, h => let ⟨u, v⟩ := bitL_ok k (x / 2) (by omega)
    ⟨congrArg (· + 1) u, by rw [bitL, SealLevels.num, v]; rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e] <;> omega⟩
theorem nbits_ok {b j} (hb : b ≤ 24) (hj : j < 2 ^ b * 150) : ∃ c, ((nbits b j).length ≤ 317 ∧ c ≤ j ∧ j < c + min (2 ^ (b - 1)) 64) ∧ ∀ r, nonce b (nbits b j ++ r) = some (c, r) := by
  have p := Nat.two_pow_pos (b - 1)
  have q := Nat.mod_lt j p
  have a : 2 ^ b ≤ 2 ^ (b - 1) * 2 ^ 1 := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have c : 2 ^ (b - 1) ≤ 2 ^ 6 * 2 ^ (b - 7) := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have d : j / 2 ^ (b - 1) < 300 := Nat.div_lt_of_lt_mul (by omega)
  have e := Nat.div_add_mod' j (2 ^ (b - 1))
  obtain ⟨u, v⟩ := bitL_ok (b - 7) (j % 2 ^ (b - 1) / 64) (by omega)
  refine ⟨j / 2 ^ (b - 1) * 2 ^ (b - 1) + 64 * (j % 2 ^ (b - 1) / 64), ⟨by simp [nbits]; omega, by omega, by omega⟩, fun r => ?_⟩
  rw [nonce, nbits, List.append_assoc, List.cons_append, ones_ex, Option.bind_some]
  simp only [List.take_left' u, List.drop_left' u, u, v, and_true, if_pos (show j / 2 ^ (b - 1) ≤ 511 by omega)]
theorem pack_ok : ∀ n (l : List Bool), l.length = 8 * n → (packB n l).length = n ∧ bitsOf (packB n l) = l
  | 0, l, h => ⟨rfl, (List.length_eq_zero_iff.1 h).symm⟩
  | n + 1, a :: b :: c :: d :: e :: f :: i :: j :: l, h => by
    obtain ⟨u, v⟩ := pack_ok n l (by simp at h; omega)
    refine ⟨congrArg (· + 1) u, (congrArg₂ (· ++ ·) ?_ v : _ = [a, b, c, d, e, f, i, j] ++ l)⟩
    show (List.range 8).map (Fin.ofNat 256 (SealLevels.num [a, b, c, d, e, f, i, j])).1.testBit = _
    clear h u v; revert a b c d e f i j; decide +kernel
variable {α β : Type} {P : α → List Tr → Prop}
theorem e_walk (hs : sid.length = 32) (D : ∀ h, DeadP h → Φ [] h) {e : XP α} {p : PP β} {Us σ d} (x : Fits (fun a _ Us σ _ => σ = 0 ∧ P a (Us.map Tb.tr)) e p Us σ d) :
    ∀ g st (buf : Str) ix Ts rs (ro : Bool) m k, Us = List.map (·.1) Ts → List.Forall₂ (Got g sid) Ts rs → e.Rn m →
    (16 ∣ buf.length ∧ buf.length ≤ 48 ∧ (σ = 0 → buf = []) ∧ (σ ≤ 1 → ro = false)) → (∀ (s : Str) (nb : List Bool) h a st' ix' rs' Us', g.Le h →
      (P a Us' ∧ List.Forall₂ (fun t r => t.Ok ∧ Built h sid t r) Us' rs') → (8 * s.length + nb.length ≤ 128 * d ∧ nb.length ≤ 317 * m ∧ (σ ≠ 0 → nb ≠ [])) →
      (∀ pad : List Bool, pad.length < 8 → pad.all (!·) → e.run h sid ⟨s, nb ++ pad, st, buf, ix, rs, ro⟩ = some (a, ⟨[], pad, st', [], ix', rs', false⟩)) →
      (k s nb).Ends Φ n h) → (walk sid e p st buf ix Ts k).Ends Φ (n + 2 ^ 28 * d) g := by
  have bm : ∀ {g h : Log} {Ts rs}, g.Le h → List.Forall₂ (Got g sid) Ts rs → List.Forall₂ (Got h sid) Ts rs := fun u => .imp fun _ _ => .mono u
  induction x with
  | pure p =>
    rintro g st buf ix Ts rs ro m k rfl b - ⟨-, -, u, v⟩ t
    obtain ⟨rfl, p⟩ := p
    refine (t [] [] g _ st ix rs _ (.refl g) ⟨p, ?_⟩ (by simp) fun pad x y => ?_).le (Nat.le_add_right _ _)
    · rw [List.map_map, List.forall₂_map_left_iff]; exact b.imp fun _ _ => Got.built
    · rw [u rfl, v zero_le_one, XP.run, if_pos (by simpa [x] using y)]; rfl
  | @send n' c _ s0 _ _ _ _ l e0 _ ih =>
    rintro g st buf ix Ts rs ro m k rfl b nw ⟨u, v, -, w⟩ t
    have z : (buf ++ (s0 ++ zero c)).length = buf.length + 16 * n' := by simp [e0]
    refine (e_drain _ _ _ _ _ fun st1 h y e1 => ih h st1 _ _ Ts rs ro m _ rfl (bm y b) (nw _) ⟨by rw [List.length_drop]; omega, by rw [List.length_drop]; omega, by omega,
      fun z => w (by omega)⟩ fun s nb h' a st' ix' rs' Us' z p ⟨p3, p4, p5⟩ q => t _ nb h' a st' ix' rs' Us' (y.trans z) p
        ⟨by rw [List.length_append]; omega, p4, fun _ => p5 (by omega)⟩ fun pad i j => ?_).le (by omega)
    have o : s0.length = 16 * n' - c := by omega
    simp only [XP.run, List.take_left' o, List.drop_left' o]
    rw [if_pos (by simp [e0]), (Sq.drain' _ _ _ _).mono z e1]
    exact q pad i j
  | @round b _ _ _ _ _ _ _ _ l hb _ ih =>
    rintro g st buf ix Ts rs ro o k rfl bt ⟨o0, nw⟩ ⟨-, v, -, -⟩ t
    have M : 2 ^ b ≤ 2 ^ 24 := Nat.pow_le_pow_right two_pos hb.1
    refine (e_grind hb D _ 0 g (Nat.zero_add _) (fun _ x => absurd x (Nat.not_lt_zero _)) fun j hj a0 h y e2 e3 => ih _ (tab_size _ _) e2 h _ _ _ Ts rs false _ _ rfl (bm y bt) (nw _) (by simp)
      fun s nb h' a st' ix' rs' Us' z p ⟨p3, p4, _⟩ q => ?_).le (by omega)
    obtain ⟨c, ⟨m2, m3, m4⟩, m5⟩ := nbits_ok hb.1 hj
    refine t _ _ h' a st' ix' rs' Us' (y.trans z) p ⟨by rw [List.length_append]; omega, by rw [List.length_append]; omega, by simp [nbits]⟩ fun pad i j => ?_
    simp only [XP.run]
    rw [if_pos ⟨by omega, hb.2.1, v⟩, List.append_assoc, m5, Option.bind_some, (Sq.grind' _ _ _ _ _ _ _ _ _).mono z (e3 _ _ m3 m4)]
    exact q pad i j
  | root l s1 o _ ih =>
    rintro g st buf ix Ts rs ro m k rfl b nw ⟨-, v, -, w⟩ t
    obtain rfl := w s1
    refine (e_tree hs o fun A L rt h1 y1 r1 r2 => e_drain _ _ _ _ _ fun st1 h2 y2 e1 => e_dig fun st2 h3 y3 e2 => ih h3 st2 [] _ _ (rs ++ [rt]) true m _ (by simp)
      (bm (y2.trans y3) (List.rel_append (bm y1 b) (.cons r2 .nil))) nw (by simp) fun s nb h' a st' ix' rs' Us' z p ⟨p3, p4, p5⟩ q =>
      t _ nb h' a st' ix' rs' Us' (y1.trans (y2.trans (y3.trans z))) p ⟨by rw [List.length_append]; omega, p4, fun _ => p5 (by omega)⟩ fun pad i j => ?_).le (by omega)
    simp only [XP.run, List.take_left' r1, List.drop_left' r1]
    rw [if_pos (by simp [r1]), (Sq.drain' _ _ _ _).mono (y3.trans z) e1, Option.bind_some, (Sq.sd _).mono z e2]
    exact q pad i j
  | @cols j _ _ _ _ _ _ _ l e u _ ih =>
    rintro g st buf ix Ts rs ro m k rfl b nw v t
    obtain ⟨⟨_, A, L⟩, e', rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ e)
    obtain ⟨jl, e⟩ := List.getElem?_eq_some_iff.1 e'
    have jr := jl.trans_eq b.length_eq
    rw [walk, e']
    refine (ih g st buf ix Ts rs ro m _ rfl b (nw _) v fun s nb h' a st' ix' rs' Us' z p ⟨p3, p4, p5⟩ q => ?_).le (by omega)
    obtain ⟨e1, e2⟩ := open_ok ((congrArg (Got h' sid · rs[j]) e).mp ((List.forall₂_iff_get.1 (bm z b)).2 j jl jr)) u
    refine t _ nb h' a st' ix' rs' Us' z p ⟨by rw [List.length_append]; dsimp only at e1 ⊢; omega, p4, p5⟩ fun pad i j => ?_
    simp only [XP.run]
    rw [List.getElem?_eq_getElem jr, Option.bind_some]
    exact (congrArg (Option.bind · _) (e2 s)).trans (q pad i j)
/-- **The frame**, from any log and on all answers. -/
theorem close_ends {e : XP α} {p : PP β} {D} (x : Fits (fun a _ Us σ _ => σ = 0 ∧ P a (Us.map Tb.tr)) e p [] 1 D) (hs : sid.length = 32) (nw : e.Rn 1600) :
    (closeP sid e p).Ends (fun s h => DeadP h ∨ ∃ r, s.length ≤ 16 * D + 3 ∧ e.verify h sid s = some r ∧
      ∃ Us, P r.1 Us ∧ List.Forall₂ (fun t r => t.Ok ∧ Built h sid t r) Us r.2.1) (2 ^ 28 * D) g := by
  refine (e_walk (n := 0) hs (fun _ => .inl) x g sid [] 0 [] [] false _ _ rfl .nil nw (by simp) fun s nb h a st' ix' rs' Us' _ p ⟨p3, p4, p5⟩ q => ?_).le (Nat.zero_add _).le
  refine Or.inr ?_
  have := List.length_pos_iff.2 (p5 one_ne_zero)
  obtain ⟨u, v⟩ := pack_ok ((nb.length + 7) / 8) (nb ++ .replicate (8 * ((nb.length + 7) / 8) - nb.length) false) (by simp; omega)
  generalize packB _ _ = y at u v ⊢
  have w : val (le 2 y.length) = y.length := (val_le _ _).trans (Nat.mod_eq_of_lt (by omega))
  refine ⟨(a, rs', st' ++ le 8 (ix' - 1)), by simp; omega, ?_, Us', p⟩
  rw [bitsOf] at v
  rw [← u]
  simp only [XP.verify, List.take_left' (le_len 2 _), ← List.drop_drop, List.drop_left' (le_len 2 _), w, List.take_left', List.drop_left', v]
  rw [if_pos ⟨by omega, by simp [hs]⟩, q _ (by simp; omega) (by simp)]; rfl
end SealLevels
end ByteValidator
#print axioms ByteValidator.SealLevels.close_ends
