import TowerZeroKnowledge.MaskedSealProver
/-! THEOREM: the masked seal is perfect zero knowledge against every strategy, by a simulator that speaks in order; unopened columns are uniform given the view. -/
open Finset Classical
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace TowerProofs.ReferenceVerifier
open IndexMaps VP VO Vk Cx Fmt AP
attribute [local irreducible] instFintypeQ
namespace AP
def ex0 {A : Type} [Zero A] {n} (d : Fin n → A) (i : ℕ) : A := if h : i < n then d ⟨i, h⟩ else 0
variable (L : Lu) (η : ℕ → List Q) (f p : ℕ → Q)
/-- the 256 rows at pin q; slopes; first words; the table after eight folds; opened columns -/
def prw (q : ℕ) (g : ℕ → Q) : Q := mle ((η q).drop 8) g
def Rw (q ρ : ℕ) : Q := if q < L.np then if ρ < 128 then prw η q fun c => f (ρ + 128 * c) else prw η q p else 0
def slp (R : T2 Q) (rs : List Q) (q : ℕ) : Q := mle (((η q).take 8).drop (rs.length + 1)) fun i => folds rs (R q) (2 * i + 1) - folds rs (R q) (2 * i)
def pinm (R : T2 Q) (i : ℕ) : Q := if i < L.np then mle ((η i).take 8) (R i) else slp η R [] (i - L.np)
def D2 (z : List Q) (y : Q) (c : ℕ) : Q := folds z f c + y * (p c - folds z f c)
def enc (x : ℕ) (g : ℕ → Q) : Q := (rs cbQ (L.N + 1) L.k L.nv).enc x g
def colm (X : List ℕ) (i : ℕ) : Q := if i % 129 < 128 then enc L (X.getD (i / 129) 0) fun c => f (i % 129 + 128 * c) else enc L (X.getD (i / 129) 0) p
/-- coefficients 0 and 2 of x ↦ <a + x (a + b), g + x (g + h)> -/
def c02 (n : ℕ) (a b g h : ℕ → Q) (i : ℕ) : Q := if i = 0 then TowerProofs.ip n a g else TowerProofs.ip n (a + b) (g + h)
def foA (d : ℕ → Q) (sl : List Q → ℕ → Q) (P : Pv) : ℕ → (ℕ → Q) → (ℕ → Q) → List Q → PX → (ℕ → Q) → AP (List Q × PX × (ℕ → Q))
  | 0, _, _, rs, v, a => .ret (rs, v, a)
  | n + 1, A, f, rs, v, a => .rcv (if rs = [] then 2 else 2 + L.np) (fun i => if i < 2 then c02 (n + L.nv) (fold 0 A) (fold 1 A) (fold 0 f) (fold 1 f) i + d (v.j + i) else sl rs (i - 2)) fun m => .ch L.gf fun x =>
      foA d sl P n (fold x A) (fold x f) (rs ++ [x]) (v.qd x x m) fun p => a p + (x + (P.1 p).getD rs.length 0) * if rs = [] then P.2.2 p else m (2 + p)
/-- the clear words of fold 8 -/
def m8 (A lam : ℕ → Q) (z : List Q) (i : ℕ) : Q := if i < 2 then c02 L.nv A lam (folds z f) p i else slp η (Rw L η f p) z (i - 2)
/-- a row that the pins do not see and the weight A does -/
noncomputable def dl (A : ℕ → Q) : ℕ → Q := epsilon fun e => (∀ c, L.k ≤ c → e c = 0) ∧ (∀ q < L.np, prw η q e = 0) ∧ TowerProofs.ip L.nv A e = 1
/-- t = 0: the row p. t = 1: p moved so that the claim v on D'' is true -/
noncomputable def mv (t : Q) (A : ℕ → Q) (z : List Q) (y v : Q) (c : ℕ) : Q := p c + t * ((v - TowerProofs.ip L.nv A (D2 f p z y)) / y) * dl L η A c
theorem dl_ok {A} : let P := fun e => (∀ c, L.k ≤ c → e c = 0) ∧ (∀ q < L.np, prw η q e = 0) ∧ TowerProofs.ip L.nv A e = 1; (∃ e, P e) → P (dl L η A) := epsilon_spec
theorem h_eq (n) (A G : ℕ → Q) (z y) : TowerProofs.ip n (fun i => (1 + y) * A i + y * G i) (D2 f p z y) = TowerProofs.ip n A (folds z f) + y * (TowerProofs.ip n A (folds z f) + TowerProofs.ip n G p) + (y + y * y) * TowerProofs.ip n (A + G) (folds z f + p) := by
  simp only [TowerProofs.ip, D2, Pi.add_apply, mul_sum, ← sum_add_distrib, CharTwo.sub_eq_add]
  exact sum_congr rfl fun i _ => by linear_combination -(y * G i * p i) * two0 (K := Q)
theorem lam_ip {n} {l : List (ℕ × Q)} (h : 3072 ≤ 2 ^ n) (c : l.all (·.1 < 2048)) : TowerProofs.ip n (gd (acc 3072 (l.map fun y => (1024 + y.1, y.2)))) p = (l.map fun y => y.2 * p (1024 + y.1)).sum := by
  have sz : (acc 3072 (l.map fun y => (1024 + y.1, y.2))).size = 3072 := (adda_sz ..).trans (Array.size_replicate ..)
  rw [TowerProofs.ip, ← sum_subset (range_mono h) fun i _ n => by rw [gd_out (sz.trans_le (not_lt.1 (mt mem_range.2 n))), zero_mul],
    acc_dot _ _ (List.forall_mem_map.2 fun y n => by have := of_decide_eq_true (List.all_eq_true.1 c y n); dsimp only; omega), List.map_map]; rfl
abbrev Fq (a : Q) : Prop := a ^ 2 ^ 32 = a
/-- the prover's test TsField -/
def TsField (z : List Q) : Prop := ∀ a, ∃ e : ℕ → Q, (∀ ρ, Fq (e ρ)) ∧ ∑ ρ ∈ range 128, eqT z ρ * e ρ = a
def TsZero (X : List ℕ) : Prop := ∀ a b : ℕ → Q, (∀ x, Fq (a x)) → ∃ g : ℕ → Q, (∀ c, Fq (g c) ∧ (1024 ≤ c → g c = 0)) ∧ (∀ x ∈ X, enc L x g = a x) ∧ ∀ q < L.np, prw η q g = b q
variable {Θ : Type} {d sl P}
theorem fo_tri : ∀ n A (f : Θ → _) rs (v : PX) a, Tri (foM L P n rs v a) (fun τ d => foA L d sl P n A (f τ) rs v a) 0 v.j (·.2.1.j)
  | 0, _, _, _, _, _ => .ret rfl
  | n + 1, _, _, _, _, _ => .pad 2 (by split <;> omega) (Nat.zero_le _) (fun _ _ _ _ _ l => by simp only [if_pos l, CharTwo.add_cancel_right]) (fun _ _ _ _ _ _ l => by simp only [if_neg (not_lt.2 l)]) fun _ => .ch fun _ => fo_tri n ..
theorem fo_er {n A f rs v a} : er (foA L d sl P n A f rs v a) = foM L P n rs v a := (fo_tri L n A (fun _ => f) rs v a).1 () d
theorem fold_add (x : Q) (a b : ℕ → Q) : fold x (a + b) = fold x a + fold x b := funext fun _ => by simp only [fold, Pi.add_apply]; ring
theorem folds_add (z : List Q) (a b : ℕ → Q) : folds z (a + b) = folds z a + folds z b := funext fun _ => by simp only [folds_eq, Pi.add_apply, mul_add, sum_add_distrib]
theorem ip_add (n) (A a b : ℕ → Q) : TowerProofs.ip n A (a + b) = TowerProofs.ip n A a + TowerProofs.ip n A b := by simp only [TowerProofs.ip, Pi.add_apply, mul_add, sum_add_distrib]
theorem fo_aff {e g t u} : ∀ n A a b c rs v w, Af3 (foA L d sl P n A a rs v w) (foA L e t P n A b rs v w) (foA L g u P n A c rs v w) (foA L (d + e + g) (sl + t + u) P n A (a + b + c) rs v w)
  | 0, _, _, _, _, _, _, _ => .rfl
  | n + 1, _, _, _, _, _, _, _ => .rcv (fun i _ => by simp only [c02, fold_add, ip_add, Pi.add_apply]; split_ifs <;> ring) fun _ => .ch fun _ => by rw [fold_add, fold_add]; exact fo_aff n ..
theorem fo_cmp {A f} {b : Prop} : ∀ n rs (v : PX) a, (b → v.ev d = TowerProofs.ip (n + L.nv) (folds rs A) (folds rs f)) →
    Cmp (fun o => o.1.length = rs.length + n ∧ (b → o.2.1.ev d = TowerProofs.ip L.nv (folds o.1 A) (folds o.1 f))) (foA L d sl P n (folds rs A) (folds rs f) rs v a)
  | 0, _, _, _, h => ⟨rfl, by simpa using h⟩
  | n + 1, rs, v, a, h => fun m e x => by
    dsimp only; rw [← folds_snoc x, ← folds_snoc x]
    refine (fo_cmp n _ _ _ fun u => ?_).mono fun o z => ⟨by have := z.1; simp at this; omega, z.2⟩
    rw [PX.ev_qd, e 0 (by split <;> omega), e 1 (by split <;> omega), h u, add_right_comm n, ip_succ, folds_snoc, folds_snoc]
    simp only [c02, Nat.ofNat_pos, Nat.one_lt_ofNat, if_true, one_ne_zero, if_false, CharTwo.add_cancel_right, add_zero, TowerProofs.ip, mul_sum, ← sum_add_distrib, Pi.add_apply, fold_zero, fold_one]
    refine sum_congr rfl fun i _ => ?_
    simp only [fold, CharTwo.sub_eq_add]
    generalize folds rs A (2 * i) = a, folds rs A (2 * i + 1) = b, folds rs f (2 * i) = c, folds rs f (2 * i + 1) = g
    linear_combination x * b * g * two0 (K := Q)
/-- A vanishes below H; f and g agree from H on -/
def Cut (H : ℕ) (A f g : ℕ → Q) : Prop := (∀ j < H, A j = 0) ∧ ∀ j, H ≤ j → f j = g j
variable {H A f g}
theorem Cut.fold (h : Cut (2 * H) A f g) (x y) : Cut H (fold x A) (fold y f) (fold y g) := ⟨fun j l => by simp [TowerProofs.fold, h.1 (2 * j) (by omega), h.1 (2 * j + 1) (by omega)], fun j l => by simp only [TowerProofs.fold, h.2 (2 * j) (by omega), h.2 (2 * j + 1) (by omega)]⟩
theorem Cut.ip (h : Cut H A f g) (n) : TowerProofs.ip n A f = TowerProofs.ip n A g := sum_congr rfl fun j _ => (lt_or_ge j H).elim (fun l => by rw [h.1 j l, zero_mul, zero_mul]) fun l => by rw [h.2 j l]
theorem Cut.folds : ∀ (z : List Q) {A f g}, Cut (2 ^ z.length * H) A f g → Cut H (folds z A) (folds z f) (folds z g)
  | [], _, _, _, h => by simpa using h
  | x :: z, _, _, _, h => Cut.folds z (Cut.fold (by rwa [List.length_cons, pow_succ', mul_assoc] at h) x x)
theorem fo_cut : ∀ n {A f g} rs v a, Cut (2 ^ n * H) A f g → foA L d sl P n A f rs v a = foA L d sl P n A g rs v a
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, A, f, g, _, _, _, h => by
    rw [pow_succ', mul_assoc] at h
    have k : ∀ y, Cut _ (fold 0 A + fold 1 A) (fold y f) (fold y g) := fun y => ⟨fun j l => by rw [Pi.add_apply, (h.fold 0 0).1 j l, (h.fold 1 0).1 j l, add_zero], (h.fold 0 y).2⟩
    simp only [foA, c02, ip_add, (h.fold 0 0).ip, (k _).ip, fun x rs v a => fo_cut n rs v a (h.fold x x)]
theorem folds7 {z : List Q} (l : z.length = 7) (a : ℕ → Q) (c) : folds z a c = ∑ ρ ∈ range 128, eqT z ρ * a (ρ + 128 * c) := by rw [folds_eq, l]; rfl
theorem Tri.aff {α V j nx} {A : Θ → _ → AP α} (h : Tri V A 0 j nx) {τ τ' a b c} : Af3 (A τ a) (A τ b) (A τ' c) (A τ' (a + b + c)) := by
  refine ⟨by simp only [h.1, and_self], fun Z o x y z => ?_⟩
  obtain ⟨_, -, -, k⟩ := h.2 Z o τ a x; obtain ⟨e, u⟩ := k τ; obtain ⟨_, v⟩ := k τ'
  exact (v _).2 fun i l => by rw [Pi.add_apply, Pi.add_apply, (u a).1 x i l, (u b).1 y i l, CharTwo.add_self_eq_zero, zero_add, (v c).1 z i l]
end AP
namespace Vs
variable (s : Vs) (L : Lu) (x : ℕ → Q) (t : Q) (n : ℕ) (g : (ℕ → List Q) → List ℕ → Prop) (Y : List ℕ) (C : T2 Q) (p : ℕ → Q)
/-- symbols before the ring unit, and in all mask units -/
def N1 : ℕ := 2 ^ s.ub * (s.MU - 1)
def N0 : ℕ := 2 ^ s.ub * s.MU
/-- the prover's test TsSum -/
def TsSum (r : ResM) (z : List Q) : Prop := ∀ a b, ∃ T ⊆ Ico s.N1 s.N0, ∑ i ∈ T, s.XM r.t i = a ∧ ∑ i ∈ T, folds z (s.AwM r) (i / 128) * eqT z (i % 128) = b
noncomputable def f8A (P : Pv) (r : ResM) : AP (List Q × Q × Q × (ℕ → Q) × Array Q) := (foA L (fun i => p (1024 + i)) (slp P.1 (Rw L P.1 (sy C) p)) P 7 (s.AwM r) (sy C) [] r.v P.2.1).bind fun a =>
  if a.2.1.j ≤ 2048 ∧ a.2.1.l.all (·.1 < 2048) then let G := acc 3072 (a.2.1.l.map fun y => (1024 + y.1, y.2)); .tst (s.TsSum r a.1 ∧ TsField a.1) <|
  .rcv (2 + L.np) (m8 L P.1 (sy C) p (folds a.1 (s.AwM r)) (gd G) a.1) fun m => .ch L.gf fun z => .tst (z ≠ 0 ∧ z ≠ 1) <|
  .ret (a.1, z, m 0 + z * (a.2.1.c + m 1 + z * m 1), fun p => a.2.2 p + (z + (P.1 p).getD 7 0) * m (2 + p), G) else .rej
def ys (w : ℕ → Q) : List Q := List.ofFn fun i : Fin (s.k.f.gg + 3 + s.k.NRB) => w (if i < s.k.f.gg then s.k.f.gg - 1 - i else i)
/-- V's weight on D'' (opM) -/
def A2 (r : ResM) (a : List Q × Q × Q × (ℕ → Q) × Array Q) (i : ℕ) : Q := (1 + a.2.1) * folds a.1 (s.AwM r) i + a.2.1 * gd a.2.2.2.2 i
/-- t = 0: the prover on bits C and row p; t = 1: the simulator. D'' is shown whole: all later words, trees and coins are functions of it, of the columns and of the public state. n columns are shown (all: L.t); g = the test of pins and opened points; result: pins, points, columns -/
noncomputable def prv : AP ((ℕ → List Q) × List ℕ × (ℕ → Q)) := let f := sy C; let d := fun i => p (1024 + i)
  .chv (L.np * (L.R + L.nv)) fun w => let η := (pvM s.k.f L (ex0 w) 0).1; .rcv (2 * L.np) (pinm L η (Rw L η f p)) fun m => .chv (s.LN + s.k.NRB) fun y =>
  (s.hfA (fun i => C (s.N0 + s.ix i)) d x (s.ys (ex0 y))).bind fun o => (s.enA C d o).bind fun r => (s.f8A L C p (pvM s.k.f L (ex0 w) m) r).bind fun a => let q := mv L η f p t (s.A2 r a) a.1 a.2.1 a.2.2.1
  .rcv L.k (D2 f q a.1 a.2.1) fun _ => .chv ((L.t + 1) / 2) fun u => let X := xs L.t L.N (ex0 u) 0; .tst (g η X) <| .rcv (129 * n) (colm L f q X) fun m => .ret (η, X, m)
theorem f8_er (P r) : er (s.f8A L C p P r) = f8 L P r.v := by
  rw [f8A, er_bind, fo_er, f8]; congr; funext a; split <;> rfl
/-- the verifier of VX (pins, allM, opM) up to the eighth fold -/
def V0 : VP ((ℕ → List Q) × List ℕ × (ℕ → Q)) := .chv (L.np * (L.R + L.nv)) fun w => .rcv (2 * L.np) fun m => .chv (s.LN + s.k.NRB) fun y => ((s.headY x (s.ys (ex0 y))).bind fun g => s.backM g.1 g.2.1 g.2.2).bind fun o =>
    (f8 L (pvM s.k.f L (ex0 w) m) o.v).bind fun _ => .rcv L.k fun _ => .chv ((L.t + 1) / 2) fun u => .rcv (129 * n) fun m => .ret ((pvM s.k.f L (ex0 w) 0).1, xs L.t L.N (ex0 u) 0, m)
/-- the points Y are not shown on the tape Z, and the test g gives TsZero for them and for the opened points (TsPoints) -/
def Sh (Z : ℕ → Q) : Prop := ∀ o, out Z (s.V0 L x n) 0 = some o → g o.1.1 o.1.2.1 → (∀ y ∈ Y, y ∉ o.1.2.1.take n) ∧ TsZero L o.1.1 (Y ++ o.1.2.1)
theorem prv_er : er (s.prv L x t n g C p) = s.V0 L x n := by
  simp only [prv, V0, er, er_bind, f8_er]; congr; funext w; congr; funext m; congr; funext y
  obtain ⟨V, a, b⟩ := s.hf_tri x (s.ys (ex0 y)); rw [a.1, ← b C, VP.assoc]
/-- the mask units hold the low and the pad columns and lie inside the code -/
def Geo : Prop := 128 * 3072 ≤ s.N1 ∧ s.N0 ≤ 128 * L.k ∧ L.k ≤ 2 ^ L.nv ∧ 7 + L.nv = s.k.f.LN + 16
/-- the committed bits: masks M first, then the clients' units W -/
def tab (W M : T2 Q) (i : ℕ) : ℕ → Q := if i < s.N0 then M i else W (i - s.N0)
/-- a table of bits that fits the code -/
def Tb (W : T2 Q) : Prop := ∀ i c, Bit (W i c) ∧ (128 * L.k ≤ s.N0 + i → W i c = 0)
/-- the columns at Y hold the symbols a -/
def Col (a : T2 Q) : Prop := ∀ ρ < 128, ∀ y ∈ Y, enc L y (fun c => sy C (ρ + 128 * c)) = a ρ y
def B2 : AddSubgroup Q := ⟨⟨⟨{a | Bit a}, Bit.add⟩, .inl rfl⟩, fun h => by rwa [CharTwo.neg_eq]⟩
/-- The masks: MU units of uniform bits, k uniform words -/
abbrev Om := (Fin s.N0 → Fin 32 → B2) × (Fin L.k → Q)
def tO (W : T2 Q) (ω : s.Om L) : T2 Q := s.tab W fun i c => (ex0 (ex0 ω.1 i) c : B2)
variable {s L x t n g Y C p}
theorem sy_add (C D : T2 Q) : sy (C + D) = sy C + sy D := funext fun _ => by simp only [sy, Pi.add_apply, mul_add, sum_add_distrib]
theorem sy_fq (hC : ∀ i c, Bit (C i c)) (i) : Fq (sy C i) := by simp only [Fq, sy, fr_sum, mul_pow, tfQ_fix, (hC _ _).pow]
theorem prv_aff {D E q r} (e : ∀ i, C (s.N0 + i) = D (s.N0 + i)) : Af3 (s.prv L x t n g C p) (s.prv L x t n g D q) (s.prv L x t n g E r) (s.prv L x t n g (C + D + E) (p + q + r)) := by
  have pr : ∀ η (a b u v : ℕ → Q), Rw L η (a + b) (u + v) = Rw L η a u + Rw L η b v := fun η a b u v => funext₂ fun _ _ => by
    simp only [Rw, prw, mle, Pi.add_apply, mle_add, folds_add]; split_ifs <;> simp
  have sl : ∀ η (a b : T2 Q), slp η (a + b) = slp η a + slp η b := fun η a b => funext₂ fun _ _ => by simp only [slp, mle, Pi.add_apply, folds_add, ← mle_add]; congr; funext i; ring
  have d2 : ∀ (a b u v : ℕ → Q) z y, D2 (a + b) (u + v) z y = D2 a u z y + D2 b v z y := fun _ _ _ _ _ _ => funext fun _ => by simp only [D2, folds_add, Pi.add_apply]; ring
  have m3 : ∀ η A z y v, mv L η (sy C + sy D + sy E) (p + q + r) t A z y v = mv L η (sy C) p t A z y v + mv L η (sy D) q t A z y v + mv L η (sy E) r t A z y v := fun η A z y v => funext fun c => by
    simp only [mv, d2, ip_add, Pi.add_apply]; linear_combination -(t * (v / y) * dl L η A c) * two0 (K := Q)
  refine .chv fun w => .rcv (fun i _ => by simp only [pinm, sy_add, pr, sl, mle, folds_add, Pi.add_apply]; split <;> rfl) fun m => .chv fun y => .bind ?_ fun o => .bind ?_ fun a => .bind (.bind ?_ fun b => ?_) fun a =>
    .rcv (fun i _ => by simp only [sy_add, m3, d2, Pi.add_apply]) fun _ => .chv fun u => .tst (.rcv (fun i _ => by simp only [colm, AP.enc, Code.enc, sy_add, m3, Pi.add_apply, add_mul, sum_add_distrib]; split <;> rfl) fun _ => .rfl)
  · obtain ⟨V, a, -⟩ := s.hf_tri x (s.ys (ex0 y))
    simp only [← e, Pi.add_apply, show ∀ u : ℕ → Q, u + u = 0 from fun u => funext fun _ => CharTwo.add_self_eq_zero _, zero_add]; exact a.aff
  · exact .rcv (fun i _ => by simp only [YR, Pi.add_apply, mul_add (eqT _ _), sum_add_distrib]; ring) fun _ => .ch fun _ => .rcv (fun i _ => by simp only [SR, TowerProofs.ip, Pi.add_apply, mul_add, sum_add_distrib]) fun _ => .rfl
  · simp only [sy_add, pr, sl]; exact fo_aff ..
  split; swap; exact .rfl
  exact .tst (.rcv (fun i _ => by simp only [m8, c02, sy_add, pr, sl, folds_add, ip_add, Pi.add_apply]; split_ifs <;> ring) fun _ => .rfl)
theorem tO_add {W W' a b c} : s.tO L W' (a + b + c) = s.tO L W a + s.tO L W b + s.tO L W' c ∧ ex0 (a + b + c).2 = ex0 a.2 + ex0 b.2 + ex0 c.2 := by
  have e : ∀ {A : Type} [AddZeroClass A] {n} (a b : Fin n → A), ex0 (a + b) = ex0 a + ex0 b := fun a b => funext fun i => by unfold ex0; rw [Pi.add_apply]; split <;> simp
  exact ⟨funext₂ fun i j => by simp only [tO, tab, Prod.fst_add, e, Pi.add_apply]; split; rfl; rw [CharTwo.add_self_eq_zero, zero_add], by simp only [Prod.snd_add, e]⟩
theorem tO_mk {W M : T2 Q} (m : ∀ i c, Bit (M i c) ∧ (32 ≤ c → M i c = 0)) (q) : s.tO L W (fun i c => ⟨M i c, (m _ _).1⟩, q) = s.tab W M := funext₂ fun i c => by
  unfold tO tab ex0; split; swap; rfl
  simp only [*, dite_true]; split; rfl; exact ((m _ _).2 (by omega)).symm
theorem Col.add {D E a b} (u : Col L Y C a) (v : Col L Y D a) (w : Col L Y E b) : Col L Y (C + D + E) b := fun ρ l y m => by
  have := u ρ l y m; have := v ρ l y m; have := w ρ l y m
  simp only [AP.enc, Code.enc, sy_add, Pi.add_apply, add_mul, sum_add_distrib] at *; simp only [*, CharTwo.add_self_eq_zero, zero_add]
theorem tab_hi (W M i) : s.tab W M (s.N0 + i) = W i := by rw [tab, if_neg (by omega), Nat.add_sub_cancel_left]
variable (G : s.Geo L) {Z : ℕ → Q}
include G
theorem f8_cmp {P} {r : ResM} (h : r.v.ev (fun i => p (1024 + i)) = TowerProofs.ip (s.k.f.LN + 16) (s.AwM r) (sy C)) : Cmp (fun a => a.2.2.1 = TowerProofs.ip L.nv (s.A2 r a) (D2 (sy C) p a.1 a.2.1)) (s.f8A L C p P r) := by
  refine (fo_cmp L (A := s.AwM r) (f := sy C) (b := True) 7 [] _ _ fun _ => G.2.2.2 ▸ h).bind fun b e => ?_
  split; swap; trivial
  next c =>
  intro _ m u z _; have : s.N1 ≤ s.N0 := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  refine Eq.trans ?_ (h_eq ..).symm
  rw [lam_ip p (by have := G.1; have := G.2; omega) c.2, u 0 (by omega), u 1 (by omega), eq_sub_of_add_eq (e.2 trivial), CharTwo.sub_eq_add]
  simp only [m8, c02, Nat.ofNat_pos, Nat.one_lt_ofNat, if_true, one_ne_zero, if_false]; ring
attribute [local irreducible] hfA enA f8A pvM in
/-- COMPLETENESS to the eighth fold: on true rows V's claim on D'' is true, so nothing is moved -/
theorem sw (h : s.CoreJ) (hC : ∀ i c, Bit (C i c)) (z : s.Hon (fun i => C (s.N0 + s.ix i)) x) (t') (u : ok Z (s.prv L x t n g C p) 0) : ok Z (s.prv L x t' n g C p) 0 := by
  simp only [prv, ok, ok_bind] at u ⊢
  obtain ⟨u1, u2, o, e1, u3, r, e2, u4, a, e3, u5⟩ := u
  have k := (f8_cmp G ((en_cmp _ h.num (fun i _ => by rw [TF, h.k.cb]; rfl) hC ((hf_cmp _ h (A := fun i => C (s.N0 + i)) rfl (fun _ _ => hC _ _) z (by simp [ys, LN])).out u2 e1)).out u3 e2)).out u4 e3
  have : ∀ η t, mv L η (sy C) p t (s.A2 r.1 a.1) a.1.1 a.1.2.1 a.1.2.2.1 = p := fun _ _ => funext fun _ => by rw [mv, ← k]; simp
  exact ⟨u1, u2, o, e1, u3, r, e2, u4, a, e3, by rwa [this] at u5 ⊢⟩
set_option maxHeartbeats 400000 in
attribute [local irreducible] hfA foA in
/-- The core of the zero-knowledge proof: masks for any table W that give the words of a released run, and any columns at Y -/
theorem solve {W κ : T2 Q} (hC : ∀ i c, Bit (C i c) ∧ (128 * L.k ≤ i → C i c = 0)) (hp : ∀ c, L.k ≤ c → p c = 0) (hW : s.Tb L W) (hκ : ∀ ρ y, Fq (κ ρ y)) (hn : n ≤ L.t) (hY : s.Sh L x n g Y Z) (u : ok Z (s.prv L x 1 n g C p) 0) :
    ∃ M q, (∀ i c, Bit (M i c) ∧ (32 ≤ c → M i c = 0)) ∧ (∀ c, L.k ≤ c → q c = 0) ∧ ok Z (s.prv L x 1 n g (s.tab W M) q) 0 ∧ Col L Y (s.tab W M) κ := by
  obtain ⟨g1, g2, g3, g4⟩ := G; have g5 : s.N1 ≤ s.N0 := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have g6 : 2 ^ (s.k.f.LN + 16) = 128 * 2 ^ L.nv := by rw [← g4, pow_add]; rfl
  rw [Sh, ← prv_er s L x 1 n g C p] at hY; simp only [prv, er, er_bind, out, out_bind, f8_er] at hY
  simp only [prv, ok, ok_bind, f8_er, tab_hi] at u ⊢
  generalize 0 + L.np * (L.R + L.nv) = o0 at u hY ⊢; generalize s.ys _ = ys, cut Z _ (2 * L.np) = m, ex0 (A := Q) (n := L.np * (L.R + L.nv)) _ = w at u hY ⊢
  rw [show (pvM s.k.f L w 0).1 = (pvM s.k.f L w m).1 from rfl] at u hY ⊢; generalize pvM s.k.f L w m = P at u hY ⊢
  obtain ⟨V, tr, -⟩ := s.hf_tri x ys
  obtain ⟨u1, u2, o, e1, ⟨u3, u3', -⟩, r, e2, u4, a, e3, u5, tg, u6, -⟩ := u
  simp only [e1, e2, e3, Option.bind_some] at hY; obtain ⟨t5, t4⟩ := hY _ rfl tg; dsimp only at t5 t4
  obtain ⟨_, e1', -, k1⟩ := tr.2 Z _ _ _ u2; obtain ⟨d1, k1⟩ := k1 fun i => W (s.ix i); cases ((congrArg (out Z · _) (tr.1 _ _)).symm.trans e1).symm.trans e1'
  obtain ⟨rt, rj⟩ : s.cls o.1 (Z (o.2 + 1)) = r.1.t ∧ r.1.v.j = o.1.v.j + 1 := by cases e2; exact ⟨rfl, rfl⟩
  obtain ⟨v1, b, e4, v2⟩ := ok_bind.1 u4
  have l7 : b.1.1.length = 7 := ((fo_cmp L (A := s.AwM r.1) (f := sy C) (b := False) 7 [] _ _ nofun).out v1 e4).1
  rw [fo_er] at e4
  split at v2; swap; exact v2.elim
  next c =>
  obtain ⟨⟨t2, t3⟩, v2, y0, -⟩ := v2
  have lam := fun p => lam_ip p (show 3072 ≤ 2 ^ L.nv by omega) c.2
  generalize hy : Z (b.2 + (2 + L.np)) = y at y0; generalize hG : acc 3072 _ = Λ at v2 lam
  obtain ⟨a1, a2, a3⟩ : a.1.1 = b.1.1 ∧ a.1.2.1 = y ∧ a.1.2.2.2.2 = Λ := by rw [f8, out_bind, e4, Option.bind_some, if_pos c] at e3; cases e3; exact ⟨rfl, hy, hG⟩
  have a4 : s.A2 r.1 a.1 = fun i => (1 + y) * folds b.1.1 (s.AwM r.1) i + y * gd Λ i := by unfold A2; rw [a1, a2, a3]
  rw [a1, a2, a4] at u5 u6
  have wz : ∀ i < s.N1, ∀ t ∈ r.1.t, s.Wg t i = 0 := fun i l => by
    have := Nat.div_lt_of_lt_mul l
    have : ∀ q n c h, s.Wg (q, s.hM n c h) i = 0 := fun q n c h => by
      unfold Wg hM; split; rfl
      generalize i / 2 ^ s.ub = u at this; rw [gd_mk, if_pos (by omega), if_pos (by omega), if_neg (by omega), mul_zero]
    simp only [← rt, cls, List.forall_mem_cons, this, List.not_mem_nil, false_implies, implies_true, and_self]
  have xz : ∀ i < s.N1, s.XM r.1.t i = 0 ∧ s.AwM r.1 i = 0 := fun i l => ⟨List.sum_eq_zero (List.forall_mem_map.2 (wz i l)), List.sum_eq_zero (List.forall_mem_map.2 fun t m => by simp [wz i l t m])⟩
  have y1 : 1 + y ≠ 0 := fun e => y0.2 (CharTwo.add_eq_zero.1 e).symm
  have ia : ∀ g, TowerProofs.ip L.nv (fun i => (1 + y) * folds b.1.1 (s.AwM r.1) i + y * gd Λ i) g = (1 + y) * TowerProofs.ip L.nv (folds b.1.1 (s.AwM r.1)) g + y * TowerProofs.ip L.nv (gd Λ) g := fun g => by
    simp only [TowerProofs.ip, mul_sum, add_mul (_ * _), sum_add_distrib, mul_assoc]
  have cf := fun f g (h : ∀ i, 128 * 3072 ≤ i → f i = g i) => (⟨fun j l => (xz j (by omega)).2, h⟩ : Cut (2 ^ 7 * 3072) (s.AwM r.1) f g)
  -- the row that moves p
  obtain ⟨n1, n2, n3⟩ := dl_ok L P.1 (A := fun i => (1 + y) * folds b.1.1 (s.AwM r.1) i + y * gd Λ i) (by
    obtain ⟨T, i, -, e⟩ := t2 0 1; obtain ⟨j, m, n⟩ := exists_ne_zero_of_sum_ne_zero (e ▸ one_ne_zero); have := mem_Ico.1 (i m); replace n := left_ne_zero_of_mul n
    generalize hu : (fun c => if c = j / 128 then ((1 + y) * folds b.1.1 (s.AwM r.1) (j / 128))⁻¹ else 0) = u
    obtain ⟨g, p1, -, p2⟩ := t4 0 (prw P.1 · u) fun _ => zero_pow (by positivity)
    refine ⟨u + g, fun c l => by rw [← hu, Pi.add_apply, if_neg (by omega), (p1 c).2 (by omega), add_zero], fun q l => (mle_add ..).trans (CharTwo.add_eq_zero.2 (p2 q l).symm), ?_⟩
    rw [ia, lam, List.sum_eq_zero (List.forall_mem_map.2 fun z m => by have := of_decide_eq_true (List.all_eq_true.1 c.2 z m); rw [← hu, Pi.add_apply, if_neg (by omega), (p1 _).2 (by omega), add_zero, mul_zero]),
      Cut.ip (H := 3072) (g := u) ⟨(Cut.folds _ (l7 ▸ cf 0 0 fun _ _ => rfl)).1, fun c l => by rw [Pi.add_apply, (p1 c).2 (by omega), add_zero]⟩, ← hu]
    simp only [TowerProofs.ip, mul_ite, mul_zero, sum_ite_eq', mem_range, show j / 128 < 2 ^ L.nv by omega, if_true, add_zero]; field_simp)
  generalize hA : (fun i => (1 + y) * folds b.1.1 (s.AwM r.1) i + y * gd Λ i) = A at u5 u6 a4 n1 n2 n3
  have mw : ∀ f p v, ∀ j < L.np, prw P.1 j (mv L P.1 f p 1 A b.1.1 y v) = prw P.1 j p := fun f p v j l => (mle_add ..).trans (by rw [← mle, ← mle, mle_cmul]; exact (congrArg (_ + _ * ·) (n2 j l)).trans (by rw [mul_zero, add_zero]; rfl))
  have md : ∀ f p (e : Q), TowerProofs.ip L.nv A (D2 f (fun c => p c + e * dl L P.1 A c) b.1.1 y) = TowerProofs.ip L.nv A (D2 f p b.1.1 y) + y * e := fun f p e => by
    rw [← mul_one (y * e), ← n3]; simp only [TowerProofs.ip, mul_sum, ← sum_add_distrib, D2]; exact sum_congr rfl fun _ _ => by ring
  have a5 : a.1.2.2.1 = Z (b.2 + 0) + y * (b.1.2.1.c + Z (b.2 + 1) + y * Z (b.2 + 1)) := by
    rw [f8, out_bind, e4, Option.bind_some, if_pos c] at e3; cases e3; simp only [hy, cut, show 0 < 2 + L.np by omega, show 1 < 2 + L.np by omega, if_true]
  have vd : TowerProofs.ip L.nv A (D2 (sy C) (mv L P.1 (sy C) p 1 A b.1.1 y a.1.2.2.1) b.1.1 y) = a.1.2.2.1 := (md ..).trans (by have := y0.1; field_simp; ring)
  have pz : ∀ c, L.k ≤ c → mv L P.1 (sy C) p 1 A b.1.1 y a.1.2.2.1 c = 0 := fun c l => by rw [mv, hp c l, n1 c l, mul_zero, add_zero]
  have mw0 := mw (sy C) p a.1.2.2.1
  generalize mv L P.1 (sy C) p 1 A b.1.1 y a.1.2.2.1 = p' at u5 u6 vd pz mw0
  -- the ring unit
  have t0 : tfQ 0 ≠ 0 := fun e => by simpa using tfQ_indep (a₁ := {0}) (a₂ := ∅) (by simpa using e)
  choose T sT s1 s2 using fun c => t2 (s.SR C r.1.t c - s.SR (s.tab W 0) r.1.t c) (if c = 0 then (TowerProofs.ip L.nv (folds b.1.1 (s.AwM r.1)) (folds b.1.1 (sy C)) - TowerProofs.ip L.nv (folds b.1.1 (s.AwM r.1)) (folds b.1.1 (sy (s.tab W 0)))) / tfQ 0 else 0)
  let δ : T2 Q := fun i c => if c < 32 ∧ i ∈ T c then 1 else 0
  have c1 : s.tab W δ = s.tab W 0 + δ := funext₂ fun i c => by
    simp only [tab, Pi.add_apply]; split; simp
    exact (add_zero _).symm.trans (congrArg _ (if_neg fun u => by have := mem_Ico.1 (sT c u.2); omega).symm)
  have sm : ∀ c < 32, ∀ g : ℕ → Q, ∑ i ∈ range (2 ^ (s.k.f.LN + 16)), g i * δ i c = ∑ i ∈ T c, g i := fun c l g => by
    simp only [δ, l, true_and, mul_ite, mul_one, mul_zero, ← sum_filter]; exact sum_congr (by ext i; simpa using fun m => by have := mem_Ico.1 (sT c m); omega) fun _ _ => rfl
  have bδ : ∀ i c, Bit (δ i c) ∧ (32 ≤ c → δ i c = 0) := fun i c => ⟨by unfold δ; split; exacts [.inr rfl, .inl rfl], fun l => if_neg (by omega)⟩
  have r1 : ∀ c < 32, s.SR (s.tab W δ) r.1.t c = s.SR C r.1.t c := fun c l => by
    have := s1 c; rw [← sm c l] at this; rw [c1]; exact (ip_add ..).trans (eq_sub_iff_add_eq'.1 this)
  have r2 : TowerProofs.ip L.nv (folds b.1.1 (s.AwM r.1)) (folds b.1.1 (sy (s.tab W δ))) = TowerProofs.ip L.nv (folds b.1.1 (s.AwM r.1)) (folds b.1.1 (sy C)) := by
    rw [c1, sy_add, folds_add, ip_add, ← eq_sub_iff_add_eq']
    have := sum_split 128 (2 ^ L.nv) fun i => folds b.1.1 (s.AwM r.1) (i / 128) * eqT b.1.1 (i % 128) * sy δ i
    rw [← g6] at this
    refine Eq.trans (sum_congr rfl fun c _ => by rw [folds7 l7 (sy δ), mul_sum]; exact sum_congr rfl fun ρ m => by rw [(dm (mem_range.mp m) c).1, (dm (mem_range.mp m) c).2, mul_assoc]) (this.symm.trans ?_)
    simp only [sy, mul_sum, mul_left_comm _ (tfQ _)]; rw [sum_comm, sum_congr rfl fun c m => by rw [← mul_sum, sm c (mem_range.1 m), s2]]
    simp [mul_div_cancel₀ _ t0]
  have f1q := sy_fq (C := s.tab W δ) fun i c => by unfold tab; split; exacts [(bδ _ _).1, (hW _ _).1]
  clear_value δ; clear c1 sm s1 s2 sT T
  -- the pads
  obtain ⟨_, e4', jl, k2⟩ := (fo_tri L 7 _ id [] _ _).2 Z _ _ _ v1; cases e4.symm.trans e4'; obtain ⟨d2, k2⟩ := k2 (sy (s.tab W δ))
  obtain ⟨d, hd⟩ : ∃ d : ℕ → Q, d = fun i => if i < o.1.v.j then d1 i else if i = o.1.v.j then Z o.2 - s.YR (s.tab W δ) o.1 else d2 i := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = b.1.2.1.c - Z (b.2 + 0) - (b.1.2.1.l.map fun y => y.2 * d y.1).sum := ⟨_, rfl⟩
  -- the pad columns, the low columns
  choose e eq he using fun c => t3 ((D2 (sy C) p' b.1.1 y c - y * (d (c - 1024) + ε * dl L P.1 A c)) / (1 - y))
  obtain ⟨f2, hf⟩ : ∃ f : ℕ → Q, f = fun i => if i < 128 * 1024 then 0 else if i < 128 * 3072 then e (i / 128) (i % 128) else sy (s.tab W δ) i := ⟨_, rfl⟩
  have f2q : ∀ i, Fq (f2 i) := fun i => by rw [hf]; dsimp only; split_ifs; exacts [zero_pow (by positivity), eq .., f1q _]
  choose γ γq γ1 γ2 using fun ρ => t4 (fun x => (if x ∈ Y then κ ρ x else enc L x fun c => sy C (ρ + 128 * c)) - enc L x fun c => f2 (ρ + 128 * c)) (fun q => prw P.1 q (fun c => sy C (ρ + 128 * c)) - prw P.1 q fun c => f2 (ρ + 128 * c)) fun x => by
    simp only [Fq, AP.enc, Code.enc, sub_pow_char_pow, ite_pow, fr_sum, mul_pow, rs_fix cantorQ, show ∀ i, _ = f2 i from f2q, show ∀ i, _ = sy C i from sy_fq fun i c => (hC i c).1, show _ = κ ρ x from hκ ..]
  obtain ⟨f, hs⟩ : ∃ f : ℕ → Q, f = fun i => γ (i % 128) (i / 128) + f2 i := ⟨_, rfl⟩
  let M : T2 Q := fun i => if i < 128 * 3072 then trunc 32 (Coin.cdQ (f i)) else δ i
  have m1 : ∀ i, 128 * 3072 ≤ i → s.tab W M i = s.tab W δ i := fun i l => by simp only [tab, M, if_neg (not_lt.2 l)]
  have fh : ∀ i, 128 * 3072 ≤ i → f i = sy (s.tab W δ) i := fun i l => by rw [hs, hf]; dsimp only; rw [(γq _ _).2 (by omega), if_neg (by omega), if_neg (by omega), zero_add]
  have m2 : sy (s.tab W M) = f := funext fun i => (lt_or_ge i (128 * 3072)).elim (fun l => by
    rw [sy, tab, if_pos (by omega), Coin.cdQ_ok.2 (f i) (by rw [hs, add_pow_char_pow, (γq _ _).1, f2q])]; exact sum_congr rfl fun c m => by simp only [M, if_pos l, trunc, mem_range.1 m, if_true]) fun l => by rw [fh i l, sy, m1 i l]; rfl
  have rw' : ∀ ρ < 128, (fun c => f (ρ + 128 * c)) = γ ρ + fun c => f2 (ρ + 128 * c) := fun ρ l => funext fun c => by rw [hs]; dsimp only; rw [(dm l c).1, (dm l c).2]; rfl
  have cl : ∀ ρ < 128, ∀ x ∈ _, enc L x (fun c => f (ρ + 128 * c)) = _ := fun ρ l x m => Eq.trans (by rw [rw' ρ l]; simp only [AP.enc, Code.enc, Pi.add_apply, add_mul, sum_add_distrib]) (eq_sub_iff_add_eq.1 (γ1 ρ x m))
  -- the row p
  obtain ⟨q, hq⟩ : ∃ q : ℕ → Q, q = fun c => (D2 (sy C) p' b.1.1 y c - (1 - y) * folds b.1.1 f c) / y - ε * dl L P.1 A c := ⟨_, rfl⟩
  have dd : D2 f (fun c => q c + ε * dl L P.1 A c) b.1.1 y = D2 (sy C) p' b.1.1 y := funext fun c => by rw [D2, hq]; have := y0.1; field_simp; ring
  have vq := md f q ε; rw [dd, vd] at vq
  have qm : mv L P.1 f q 1 A b.1.1 y a.1.2.2.1 = fun c => q c + ε * dl L P.1 A c := funext fun c => by rw [mv, vq, add_sub_cancel_left, mul_div_cancel_left₀ _ y0.1, one_mul]
  have mw1 := mw f q a.1.2.2.1; rw [← qm] at dd; clear qm
  have qd : ∀ i < 2048, q (1024 + i) = d i := fun i l => by
    have := he (1024 + i); rw [Nat.add_sub_cancel_left] at this
    rw [hq]; dsimp only; rw [folds7 l7 f, sum_congr rfl (g := fun ρ => eqT b.1.1 ρ * e (1024 + i) ρ) fun ρ m => by
      have m := mem_range.1 m; rw [hs, hf]; dsimp only; rw [(γq _ _).2 (by omega), if_neg (by omega), if_pos (by omega), zero_add, (dm m _).1, (dm m _).2], this, mul_div_cancel₀ _ (sub_ne_zero.2 y0.2.symm), sub_sub_cancel, mul_div_cancel_left₀ _ y0.1, add_sub_cancel_right]
  have pp : ∀ n (g : ℕ → Q), (∀ ρ < 128, ∑ c ∈ range n, g c * f (ρ + 128 * c) = ∑ c ∈ range n, g c * sy C (ρ + 128 * c)) → ∑ c ∈ range n, g c * mv L P.1 f q 1 A b.1.1 y a.1.2.2.1 c = ∑ c ∈ range n, g c * p' c := fun n g a => by
    have k : ∀ f p : ℕ → Q, ∑ c ∈ range n, g c * D2 f p b.1.1 y c = (1 - y) * ∑ ρ ∈ range 128, eqT b.1.1 ρ * ∑ c ∈ range n, g c * f (ρ + 128 * c) + y * ∑ c ∈ range n, g c * p c := fun f p => by
      simp only [mul_sum (range n)]; rw [sum_comm, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun c _ => by simp only [D2, folds7 l7, mul_left_comm _ (g c), ← mul_sum]; ring
    have := k (sy C) p'
    rw [← dd, k, sum_congr rfl fun ρ m => by rw [a ρ (mem_range.mp m)], add_right_inj] at this
    exact mul_left_cancel₀ y0.1 this
  have pr : Rw L P.1 f q = Rw L P.1 (sy C) p := funext₂ fun j ρ => by
    unfold Rw; split; swap; rfl
    have : ∀ ρ < 128, prw P.1 j (fun c => f (ρ + 128 * c)) = prw P.1 j fun c => sy C (ρ + 128 * c) := fun ρ l => by rw [rw' ρ l]; exact (mle_add ..).trans (eq_sub_iff_add_eq.1 (γ2 ρ j ‹_›))
    split; exact this _ ‹_›
    rw [← mw1 j ‹_›, ← mw0 j ‹_›]; simp only [prw, mle_eq, TowerProofs.ip] at this ⊢; exact pp _ _ this
  have ct := cf _ _ fh
  have j2 := c.1; dsimp only [id] at k1 k2 jl
  refine ⟨M, q, fun i c => ?_, fun c l => ?_, ?_, fun ρ l x m => m2 ▸ (cl ρ l x (List.mem_append_left _ m)).trans (if_pos m)⟩
  · unfold M; split; swap; exact bδ _ _
    unfold trunc; split; exacts [⟨Coin.cdQ_ok.1 _ _, by omega⟩, ⟨.inl rfl, fun _ => rfl⟩]
  · have : ∀ g : ℕ → Q, (∀ i, 128 * L.k ≤ i → g i = 0) → folds b.1.1 g c = 0 := fun g h => by rw [folds7 l7]; exact sum_eq_zero fun ρ _ => by rw [h _ (by omega), mul_zero]
    rw [hq]; dsimp only; rw [D2, pz c l, n1 c l, this (sy C) fun i h => sum_eq_zero fun c _ => by rw [(hC i c).2 h, mul_zero], this f fun i h => by
      rw [fh i (by omega)]; exact sum_eq_zero fun c _ => by rw [tab, if_neg (by omega), (hW _ c).2 (by omega), mul_zero]]; simp
  rw [m2, pr]
  refine ⟨u1, (k1 _).2 fun i l => by rw [qd i (by omega), hd]; exact if_pos (by omega), o, (congrArg (out Z · _) (tr.1 _ _)).trans e1', ⟨fun i l => ?_, fun i l => ?_, trivial⟩, r, (congrArg (out Z · _) (by simp only [enA, er])).trans e2, ok_bind.2 ?_, a, e3,
    by rwa [a1, a2, a4, dd], tg, fun i l => (u6 i l).trans ?_, trivial⟩
  · obtain rfl : i = 0 := by omega
    dsimp only; rw [add_zero, add_zero, qd _ (by omega), hd]; dsimp only; rw [if_neg (lt_irrefl _), if_pos rfl, show s.YR (s.tab W M) o.1 = s.YR (s.tab W δ) o.1 by simp only [YR, fun x => m1 (x + 2 ^ s.ub * (s.MU - 1)) (g1.trans (Nat.le_add_left ..))], add_sub_cancel]
  · rw [u3' i l, rt, ← r1 i l]; exact (Cut.ip (H := 128 * 3072) ⟨fun j l => (xz j (by omega)).1, fun j l => congrFun (m1 j l) i⟩ _).symm
  · rw [m2, pr, fo_cut L 7 _ _ _ ct, fo_er]
    refine ⟨(k2 _).2 fun i l => by rw [qd i (by omega), hd]; exact (if_neg (by omega)).trans (if_neg (by omega)), b, e4, ?_⟩
    have z0 : Z (b.2 + 0) = TowerProofs.ip L.nv (folds b.1.1 (s.AwM r.1)) (folds b.1.1 f) := (v2 0 (by omega)).trans (((Cut.folds _ (l7 ▸ ct)).ip _).trans r2).symm
    rw [if_pos c, hG]; refine ⟨⟨t2, t3⟩, fun i l => ?_, hy ▸ y0, trivial⟩
    rcases i with _ | _ | i; exact z0; swap; rw [v2 _ l, m8, m8, if_neg (by omega), if_neg (by omega), pr]
    rw [← hA, h_eq, ← z0, lam, List.map_congr_left (g := fun y => y.2 * d y.1) fun z m => by rw [qd _ (of_decide_eq_true (List.all_eq_true.1 c.2 z m))], a5, hε] at vq
    exact mul_left_cancel₀ (mul_ne_zero y0.1 y1) (by show _ * Z (b.2 + 1) = _ * TowerProofs.ip _ _ _; linear_combination vq)
  generalize hX : xs L.t L.N _ 0 = X at cl t5 ⊢
  have m : X.getD (i / 129) 0 ∈ X.take n := by rw [List.getD_eq_getElem _ _ (by simp [← hX, xs]; omega)]; exact List.mem_take_iff_getElem.2 ⟨_, by simp [← hX, xs]; omega, rfl⟩
  have := fun ρ l => (cl ρ l _ (List.mem_append_right _ (List.mem_of_mem_take m))).trans (if_neg fun u => t5 _ u m)
  unfold colm; split; exact (this _ ‹_›).symm
  simp only [AP.enc, Code.enc, mul_comm _ (Code.gen ..), a1, a2, a4] at this ⊢; exact (pp _ _ this).symm
theorem tO_ok {W} (h : s.Tb L W) (ω : s.Om L) (i c) : Bit (s.tO L W ω i c) ∧ (128 * L.k ≤ i → s.tO L W ω i c = 0) := by
  unfold tO tab; split; exacts [⟨Subtype.mem (s := {a | Bit a}) _, by have := G.2.1; omega⟩, (h _ _).imp_right fun u l => u (by omega)]
/-- Zero knowledge. W has true rows, W' is any table (say 0): against every strategy S the prover's view on W has the law of the simulator's on W'; beside it, the columns at the unopened points Y take all values a, a' alike -/
theorem zk (h : s.CoreJ) {W W' a a' : T2 Q} (b : s.Tb L W) (z : s.Hon (fun i => W (s.ix i)) x) (b' : s.Tb L W') (c : ∀ ρ y, Fq (a ρ y)) (c' : ∀ ρ y, Fq (a' ρ y)) (hn : n ≤ L.t) (S) {v : List Q} (hY : s.Sh L x n g Y (v.getD · 0)) :
    (pr fun ω : s.Om L => play S (s.prv L x 0 n g (s.tO L W ω) (ex0 ω.2)) [] = some v ∧ Col L Y (s.tO L W ω) a) = pr fun ω : s.Om L => play S (s.prv L x 1 n g (s.tO L W' ω) (ex0 ω.2)) [] = some v ∧ Col L Y (s.tO L W' ω) a' := by
  have k := fun Z ω t t' => sw (Z := Z) (t := t) (n := n) (g := g) (p := ex0 ω.2) G h (fun i c => (tO_ok G b ω i c).1) (by simpa only [tO, tab_hi] using z) t'
  simp only [play_iff, prv_er, List.nil_prefix, true_and, List.length_nil]; by_cases e : cns S v (s.V0 L x n) 0 <;> simp only [e, and_true, and_false, false_and]
  generalize (v.getD · 0) = Z at hY ⊢
  refine (congrArg pr (funext fun ω => propext (and_congr_left' ⟨k Z ω 0 1, k Z ω 1 0⟩))).trans
    (pr_shift (P := fun (τ : {y : T2 Q × T2 Q // s.Tb L y.1 ∧ ∀ ρ z, Fq (y.2 ρ z)}) (ω : s.Om L) => ok Z (s.prv L x 1 n g (s.tO L τ.1.1 ω) (ex0 ω.2)) 0 ∧ Col L Y (s.tO L τ.1.1 ω) τ.1.2) (fun τ τ' ω u => ?_) (fun τ τ' _ _ _ u v w => ?_) ⟨(W, a), b, c⟩ ⟨(W', a'), b', c'⟩)
  · obtain ⟨M, q, m, z, v⟩ := solve G (tO_ok G τ.2.1 ω) (fun c l => dif_neg (by omega)) τ'.2.1 τ'.2.2 hn hY u.1
    refine ⟨(fun i c => ⟨M i c, (m _ _).1⟩, fun c => q c), ?_⟩
    rwa [tO_mk m, show ex0 _ = q from funext fun c => by unfold ex0; split; rfl; exact (z c (by omega)).symm]
  rw [(tO_add (W := τ.1.1)).1, (tO_add (W := 0) (W' := 0)).2]
  exact ⟨(prv_aff fun i => (tab_hi ..).trans (tab_hi ..).symm).2 _ _ u.1 v.1 w.1, u.2.add v.2 w.2⟩
/-- the plain case: all columns shown, the test is TsZero -/
theorem zk0 (h : s.CoreJ) {W W'} (b : s.Tb L W) (z : s.Hon (fun i => W (s.ix i)) x) (b' : s.Tb L W') (e : ∀ η X, g η X → TsZero L η X) (S v) :
    (pr fun ω : s.Om L => play S (s.prv L x 0 L.t g (s.tO L W ω) (ex0 ω.2)) [] = some v) = pr fun ω : s.Om L => play S (s.prv L x 1 L.t g (s.tO L W' ω) (ex0 ω.2)) [] = some v := by
  simpa [Col] using zk (Y := []) (a := 0) (a' := 0) G h b z b' (fun _ _ => zero_pow (by positivity)) (fun _ _ => zero_pow (by positivity)) le_rfl S fun _ _ u => ⟨nofun, e _ _ u⟩
#print axioms prv_er
#print axioms zk
end Vs
end TowerProofs.ReferenceVerifier
