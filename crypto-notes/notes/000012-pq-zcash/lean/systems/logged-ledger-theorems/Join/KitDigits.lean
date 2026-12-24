import Join.CoveringCharge
import Join.SlotWeights
/-! Digits for a kit at j ≤ 36: payment leaves of seven rounds and up to 8 groups, approvals of
three rounds, nodes four and one; weights 8 over a form, at least 9 over a node, 0 if void; sums up to 2^14. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car TapeTheorems.CompiledLine.Sys
/-- Read with l_j = x_j k_j and shares s_j. -/
structure Rd where
  (x1 x2 x3 : ℕ)
  (s1 s2 s3 : ℝ)
namespace Rd
variable (d : Rd) (ν : ℕ × ℕ × ℕ)
def OK : Prop := (2 ≤ d.x1 ∧ 2 ≤ d.x2 ∧ 2 ≤ d.x3) ∧ (d.x1 ≤ 128 ∧ d.x2 ≤ 128 ∧ d.x3 ≤ 128) ∧
  0 < d.s1 ∧ 0 < d.s2 ∧ 0 < d.s3 ∧ d.s1 + d.s2 + d.s3 ≤ 1
noncomputable def n (K : ℕ) : ℝ := d.x1 * 64 * ν.1 + d.x2 * K * ν.2.1 + d.x3 * (64 * K) * ν.2.2
noncomputable def ζ : ℝ := (d.x1 / (d.x1 - 1) * ν.1 ^ 2 + d.x2 / (d.x2 - 1) * ν.2.1 ^ 2 + d.x3 / (d.x3 - 1) * ν.2.2 ^ 2) / 2 / 2 ^ 128
def Nu (a : ℝ) : Prop := (6 ≤ ν.1 ∧ 0.84 * (d.x1 / (d.x1 - 1)) / (d.s1 * a) + 3 ≤ ν.1) ∧
  (6 ≤ ν.2.1 ∧ 0.84 * (d.x2 / (d.x2 - 1)) / (d.s2 * a) + 3 ≤ ν.2.1) ∧ 6 ≤ ν.2.2 ∧ 0.84 * (d.x3 / (d.x3 - 1)) / (d.s3 * a) + 3 ≤ ν.2.2
def Fits {C : Car} (R : Kit C) (id : C.Ty) (hd : C.Hd) (s : C.Sl) : Prop := let r := R.rp id hd s
  R.sh id hd s = (d.s1, d.s2, d.s3) ∧ r.l1 = d.x1 * (r.k1 + 1) ∧ r.l2 = d.x2 * (r.k2 + 1) ∧ r.l3 = d.x3 * ((r.k1 + 1) * (r.k2 + 1))
end Rd
theorem beta {x k : ℕ} (h : 2 ≤ x) : 0 ≤ RP.β (x * k) k ∧ RP.β (x * k) k ≤ x / (x - 1) := by
  refine ⟨by unfold RP.β; positivity, ?_⟩
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [RP.β, show (y + 2) * k + 1 - k = (y + 1) * k + 1 by rw [Nat.succ_mul (y + 1)]; omega]
  push_cast
  rw [show (y + 2 - 1 : ℝ) = y + 1 by ring, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (0 : ℝ) ≤ y := by positivity
  nlinarith
theorem nu_le' {l k ν : ℕ} {a a' w : ℝ} (a0 : 0 < a') (le : a' ≤ a ∨ a = 0) (hw : 0 ≤ RP.β l k ∧ RP.β l k ≤ w)
    (h : 6 ≤ ν ∧ 0.84 * w / a' + 3 ≤ ν) : nu l k a ≤ ν := by
  obtain ⟨b0, hw⟩ := hw
  refine max_le h.1 (Nat.add_le_of_le_sub (by omega) (Nat.ceil_le.mpr ?_))
  rw [Nat.cast_sub (by omega)]
  have : 0.84 * RP.β l k / a ≤ 0.84 * w / a' := by
    have := b0.trans hw
    rcases le with le | rfl
    exacts [by gcongr, by rw [div_zero]; positivity]
  push_cast; linarith [h.2]
theorem Rd.read {C : Car} {R : Kit C} {id hd s} {d : Rd} {ν a K} (o : d.OK) (f : d.Fits R id hd s) (u : d.Nu ν a) (a0 : 0 < a)
    (le : a ≤ R.α id hd s ∨ R.α id hd s = 0) (k : (R.rd id).k1 + 1 ≤ 64 ∧ (R.rd id).k2 + 1 ≤ K) (q : 2 ^ 128 ≤ Fintype.card C.K) :
    (R.rp id hd s).n ≤ d.n ν K ∧ (R.rp id hd s).ζ ≤ d.ζ ν := by
  obtain ⟨e, l1, l2, l3⟩ := f
  obtain ⟨⟨x1, x2, x3⟩, -, s1, s2, s3, -⟩ := o
  have w1 := beta (k := (R.rd id).k1 + 1) x1; have w2 := beta (k := (R.rd id).k2 + 1) x2
  have w3 := beta (k := ((R.rd id).k1 + 1) * ((R.rd id).k2 + 1)) x3
  have b1 := nu_le' (mul_pos s1 a0) (le.imp (mul_le_mul_of_nonneg_left · s1.le) (mul_eq_zero_of_right _)) w1 u.1
  have b2 := nu_le' (mul_pos s2 a0) (le.imp (mul_le_mul_of_nonneg_left · s2.le) (mul_eq_zero_of_right _)) w2 u.2.1
  have b3 := nu_le' (mul_pos s3 a0) (le.imp (mul_le_mul_of_nonneg_left · s3.le) (mul_eq_zero_of_right _)) w3 u.2.2
  have := w1.1.trans w1.2; have := w2.1.trans w2.2; have := w3.1.trans w3.2
  have := w1.2; have := w2.2; have := w3.2
  have : (2 : ℝ) ^ 128 ≤ Fintype.card C.K := by exact_mod_cast q
  have : (((R.rd id).k1 + 1 : ℕ) : ℝ) ≤ 64 := by exact_mod_cast k.1
  have : (((R.rd id).k2 + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast k.2
  dsimp only at l1 l2 l3
  simp only [RP.n, RP.ζ, Rd.n, Rd.ζ, e, l1, l2, l3, Nat.cast_mul]
  constructor <;> gcongr

noncomputable def εL : ℕ → ℝ
  | 0 => 0.7072 / 2 ^ 119 | 1 => 1 / 2 ^ 125 | 2 => 316 / 2 ^ 128 | 3 => 156 / 2 ^ 128 | 4 => 5401 / 2 ^ 128
  | 5 => 1 / 2 ^ 116 | _ => 0.7072 / 2 ^ 111
noncomputable def εA : ℕ → ℝ | 0 => 1 / 2 ^ 133 | 1 => 6 / 2 ^ 128 | _ => 9 / 2 ^ 129
def bL : ℕ → ℕ | 6 => 20 | _ => 18
def bA (_ : ℕ) : ℕ := 0
/-- A node: last round, slots, errors, grinding. -/
structure Shape where
  (r cb : ℕ)
  ε : ℕ → ℝ
  b : ℕ → ℕ
noncomputable def four : Shape where
  r := 7; cb := 4
  ε | 0 => 1 / 2 ^ 143 | 1 => 3 / 2 ^ 128 | 2 => 315 / 2 ^ 128 | 3 => 730 / 2 ^ 128 | 4 => 488 / 2 ^ 128 | 5 => 12 / 2 ^ 128
    | 6 => 12776 / 2 ^ 128 | _ => 0.7 / 2 ^ 115
  b | 0 => 10 | 1 => 20 | 5 => 9 | 6 => 18 | 7 => 17 | _ => 14
noncomputable def one : Shape where
  r := 5; cb := 1
  ε | 0 => 1 / 2 ^ 152 | 1 => 3 / 2 ^ 128 | 2 => 315 / 2 ^ 128 | 3 => 730 / 2 ^ 128 | 4 => 4744 / 2 ^ 128 | _ => 0.81 / 2 ^ 112
  b | 0 => 10 | 1 => 19 | 4 => 17 | 5 => 20 | _ => 14
/-- Below 2^(4n)/√2: the work factor read for a cut to n bytes. -/
noncomputable def wf (n : ℕ) : ℝ := 0.7071 * 2 ^ (4 * n)
theorem wf0 (n) : 0 < wf n := by unfold wf; positivity
/-- Δ, e, t of the largest leaf; bytes of leaf digests and of the cut on witnesses; tenths of log2 T; work factors are capped at that of cap bytes
and divided by ch; K = 13 j bounds the width of a slot's block; the choices of the analysis. -/
structure NRow where
  (D e t dg cm bits wb ch cap K : ℕ)
  (dL dN : Rd)
  (νL ν0 ν1 ν2 ν3 νH : ℕ × ℕ × ℕ)
  (wh a M G G1 m T1 goal level : ℝ)
namespace NRow
variable (r : NRow)
noncomputable def W (n : ℕ) : ℝ := (if min n r.cap < 64 then wf (min n r.cap) else 2 ^ 255) / r.ch
noncomputable def al (π : ℝ) : ℝ := r.a * (1 / 33) * π / (1 + r.a * (32 / 33) * π)
noncomputable def band (ν : ℕ × ℕ × ℕ) (π : ℝ) : ℝ × ℝ × ℝ := (r.dN.n ν r.K, r.dN.ζ ν, r.a * (32 / 33) * π)
noncomputable def cL : Cert :=
  { r with pL := r.T1 / r.W r.dg, pN := r.T1 / r.W 64, p := r.T1 / r.W 64, ps := r.T1 / r.W r.cm, F := 4, xL := 0,
           vs := (r.D + 2 * r.e : ℕ) + (128 : ℕ), nL := r.dL.n r.νL r.K, ζL := r.dL.ζ r.νL, nH := r.dN.n r.νH r.K, ζH := r.dN.ζ r.νH,
           sw := 0, Pm := r.a * (32 / 33) * 2 ^ 14, r := 6, ℓ := 65536, io := 1, cb := 8, nk := 1, v := r.D + 2 * r.e, rL := 6,
           tL := r.t, rN := 7, tN := 32, ε := εL, b := bL,
           bands := [r.band r.ν0 96, r.band r.ν1 256, r.band r.ν2 768, r.band r.ν3 2048] }
noncomputable def cA : Cert := { r.cL with r := 2, rL := 2, cb := 1, ℓ := 1024, v := 128, ε := εA, b := bA }
noncomputable def cN (s : Shape) (G : ℝ) : Cert :=
  { r.cL with r := s.r, cb := s.cb, ε := s.ε, b := s.b, G := G, sw := s.cb + r.a * 2 ^ 14, xL := r.cL.gL + r.cA.gL }
/-- flat + Q m, for at most 2^46 needed items. -/
noncomputable def total : ℝ := 1.5 * r.T1 * r.T1 / 2 ^ 256 + (1 + 2 ^ 46 * r.wb) * (r.cL.pL + r.cL.pN) + 2 ^ 46 * r.wb * r.cL.p +
  2 * r.cL.ps + r.m * r.T1
structure Holds : Prop where
  leaf : r.cL.Leaf
  appr : r.cA.Leaf
  /-- K = 0: a row for kits with no node type -/
  node : r.K = 0 ∨ (r.cN four r.G).Node ∧ (r.cN one r.G1).Node
  /-- room for names (255 bits), a seal with rounds at 2^-133, clashes, and 2^-69 -/
  total : r.total ≤ r.goal ∧ r.goal + r.ch * r.T1 / 2 ^ 127 + r.T1 / 2 ^ 133 + 3 * (r.T1 + 1) ^ 2 / 2 ^ 256 + 1 / 2 ^ 69 ≤ r.level
  K : r.K = 0 ∨ 403 ≤ r.K
  T1 : 0 ≤ r.m ∧ 0 ≤ r.T1 ∧ 2 ^ r.bits ≤ r.T1 ^ 10
  rd : r.dL.OK ∧ r.dN.OK
  ν : r.dL.Nu r.νL (r.a * 8) ∧ r.dN.Nu r.ν0 (r.al 33) ∧ r.dN.Nu r.ν1 (r.al 96) ∧ r.dN.Nu r.ν2 (r.al 256) ∧ r.dN.Nu r.ν3 (r.al 768) ∧
    r.dN.Nu r.νH (r.al 2048)
  wb : 0 < r.a ∧ 6593 ≤ r.D ∧ r.e ≤ 1450 ∧ 40 ≤ r.t ∧ 1 + (r.D + 2 * r.e : ℝ) / (r.e + 1) ≤ r.wh ∧ r.wh ≤ r.wb ∧
    1 + r.a * 2 ^ 14 ≤ r.wb ∧ 0 < r.ch
theorem Holds.W0 {r : NRow} (k : r.Holds) (n) : 0 < r.W n := by
  have := k.wb.2.2.2.2.2.2.2; have := wf0 (min n r.cap)
  unfold W; split_ifs <;> positivity
end NRow
variable {C : Car}
/-- The kit has the sizes of row r; π is the declared weight, ap marks approvals. -/
structure Kit.Sized (R : Kit C) (r : NRow) (π : C.Ty → C.Hd → C.Sl → ℝ) (ap : C.Ty → Prop) : Prop where
  pi : R.Pi π r.a (32 / 33) (2 ^ 14)
  (wb : R.wb ≤ r.wb) (W : r.W 64 ≤ R.W) (q : 2 ^ 128 ≤ Fintype.card C.K) (lk : 2 ^ 256 ≤ Fintype.card C.Link)
  leaves : ∀ id, R.leaf id → R.sys.t id ≤ r.t ∧ 1 + (R.sys.v id : ℝ) / (R.sys.e id + 1) ≤ r.wh ∧ let c := if ap id then r.cA else r.cL
    R.sys.v id ≤ c.v ∧ R.sys.last id = c.r ∧ #(R.slots id) ≤ c.cb ∧ R.ℓ id ≤ c.ℓ ∧ ∀ i ≤ c.r, R.ε id i ≤ c.ε i ∧ c.b i ≤ R.b id i
  nodes : ∀ id, ¬ R.leaf id → R.sys.t id ≤ 32 ∧ R.ℓ id ≤ 65536 ∧ ((R.rd id).k1 + 1 ≤ 64 ∧ (R.rd id).k2 + 1 ≤ r.K) ∧
    ∃ s ∈ [four, one], R.sys.last id = s.r ∧ #(R.slots id) ≤ s.cb ∧ ∀ i ≤ s.r, R.ε id i ≤ s.ε i ∧ s.b i ≤ R.b id i
  /-- native rules on headers: the cap; a slot holds a payment (with an approval), one node or nothing -/
  heads : ∀ id hd, ¬ R.leaf id → R.allowed id hd → ∑ s ∈ R.slots id, π id hd s ≤ 2 ^ 14 ∧ ∀ s ∈ R.slots id,
    (8 ≤ π id hd s ∧ r.dL.Fits R id hd s ∧ ∃ j, R.leaf j ∧ ¬ ap j ∧ (R.types id hd s = [j] ∨
      ∃ j', R.types id hd s = [j, j'] ∧ R.leaf j' ∧ ap j')) ∨ (r.dN.Fits R id hd s ∧
      ((R.types id hd s = [] ∧ π id hd s = 0) ∨ ∃ j, R.types id hd s = [j] ∧ ¬ R.leaf j ∧ 9 ≤ π id hd s))
/-- Work factors: two width classes, leaves and nodes. -/
structure Kit.Widths (R : Kit C) (B : Heads R.sys) (r : NRow) (Ws : ℝ) (Wd : B.Kd → ℝ) : Prop where
  hs : r.W r.cm ≤ Ws
  hd : ∀ id, (if R.leaf id then r.W r.dg else r.W 64) ≤ Wd (B.cls id)
  one : ∀ i j, R.leaf i → R.leaf j → B.cls i = B.cls j
  Wd0 : ∀ k, 0 < Wd k
  sum : ∑ k, 1 / Wd k ≤ 1 / r.W r.dg + 1 / r.W 64
variable {R : Kit C} {B : Heads R.sys} {r : NRow} {π ap} {T Ws : ℝ} {Wd : B.Kd → ℝ} (k : r.Holds) (h : R.OK) (z : R.Sized r π ap)
  (w : R.Widths B r Ws Wd) (T0 : 0 ≤ T) (hT : T ^ 10 ≤ 2 ^ r.bits)
include k hT in
theorem NRow.Holds.le : T ≤ r.T1 := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) k.T1.2.1 (hT.trans k.T1.2.2)
include k h z w T0 hT
/-- At a row, the maximum of the charge is at most r.m. -/
theorem NRow.Holds.max : R.sys.Max (charge B R.Ψ T Ws Wd) r.m := by
  have dv : ∀ {a b : ℝ}, 0 < a → a ≤ b → T / b ≤ r.T1 / a := div_le_div₀ k.T1.2.1 (k.le hT)
  have p := dv (k.W0 _) z.W
  have ps := dv (k.W0 _) w.hs
  have pN : ∀ j, ¬ R.leaf j → T / Wd (B.cls j) ≤ r.T1 / r.W 64 := fun j n => dv (k.W0 _) ((if_neg n).ge.trans (w.hd j))
  have a0 := k.wb.1
  have pL : ∀ j, R.leaf j → T / Wd (B.cls j) ≤ r.T1 / r.W r.dg := fun j l => dv (k.W0 _) ((if_pos l).ge.trans (w.hd j))
  have kL : ∀ j, R.leaf j → ¬ ap j → r.cL.Kid B T Wd j ∧ r.cL.Own (S := R.sys) T Ws j 0 := fun j l n => by
    obtain ⟨y1, y2, y⟩ := z.leaves j l
    rw [if_neg n] at y
    exact ⟨⟨l, y.2.1.le, y1, y.1, y2, pL j l⟩, y.2.1, y.2.2.1, y.2.2.2.1, p, ps, y.2.2.2.2⟩
  have kA : ∀ j, R.leaf j → ap j → r.cA.Kid B T Wd j ∧ r.cA.Own (S := R.sys) T Ws j 0 := fun j l n => by
    obtain ⟨y1, y2, y⟩ := z.leaves j l
    rw [if_pos n] at y
    exact ⟨⟨l, y.2.1.le, y1, y.1, y2, pL j l⟩, y.2.1, y.2.2.1, y.2.2.2.1, p, ps, y.2.2.2.2⟩
  refine max_le_of h.sys h.weights.Ψ0 T0 ((k.W0 _).trans_le w.hs) w.Wd0 k.T1.1 fun id => ?_
  by_cases l : R.leaf id
  · by_cases a : ap id
    exacts [⟨r.cA, le_rfl, .inl ⟨k.appr, kA id l a⟩⟩, ⟨r.cL, le_rfl, .inl ⟨k.leaf, kL id l a⟩⟩]
  obtain ⟨-, y2, kk, sh, ms, y0, y1, y3⟩ := z.nodes id l
  obtain ⟨G, hG⟩ : ∃ G, (r.cN sh G).Node := by
    have nd := k.node.resolve_left (by omega)
    rcases List.mem_pair.mp ms with rfl | rfl; exacts [⟨_, nd.1⟩, ⟨_, nd.2⟩]
  refine ⟨r.cN sh G, le_rfl, .inr ⟨hG, 0, l, ⟨y0, y1, y2, p, ps, y3⟩, rfl, pN id l, fun hd al => ?_⟩⟩
  obtain ⟨sm, sl⟩ := z.heads id hd l al
  have sm' := mul_le_mul_of_nonneg_left sm a0.le
  refine ⟨?_, (sum_le_sum fun s _ => (z.pi.Ψ_le id hd s).2).trans ?_, fun s hs => ?_⟩
  · have : (#(R.slots id) : ℝ) ≤ sh.cb := by exact_mod_cast y1
    rw [sum_congr rfl fun s _ => z.pi.wn id hd s, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    show _ ≤ _ * (sh.cb + r.a * 2 ^ 14)
    linarith
  · rw [← mul_sum]
    show _ ≤ _ * (r.a * (32 / 33) * 2 ^ 14)
    linarith
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := k.ν
  have al0 : ∀ x, 0 < x → 0 < r.al x := fun _ _ => by unfold NRow.al; positivity
  rcases sl s hs with ⟨π8, f, j, lj, na, e⟩ | ⟨f, ⟨e, π1⟩ | ⟨j, e, nj, π9⟩⟩
  · have lo : R.Low id hd s := by rcases e with e | ⟨j', e, l', -⟩ <;> simp [Kit.Low, *]
    have P : R.Ψ id hd s = 0 := (z.pi.Ψ _ _ _).trans (if_pos lo)
    have v : (R.sys.v j : ℝ) ≤ (r.D + 2 * r.e : ℕ) := Nat.cast_le.mpr (kL j lj na).1.2.2.2.1
    refine .inl ⟨P, ?_, card_le_one.mpr fun x hx y hy => ?_, ?_, fun j hj => ⟨lo j hj, pL j (lo j hj)⟩,
      Rd.read k.rd.1 f n1 (by positivity) (.inl (by rw [z.pi.α, P]; simpa using mul_le_mul_of_nonneg_left π8 a0.le)) kk z.q⟩
    · have x := (kL j lj na).1.xi h.sys T0 w.Wd0 p
      rcases e with e | ⟨j', e, l', a'⟩ <;> simp only [e, List.map, List.sum_cons, List.sum_nil]
      · have := k.T1.2.1; have := k.W0 r.dg; have := k.W0 64; have : 0 ≤ r.wh := le_trans (by positivity) k.wb.2.2.2.2.1
        exact add_le_add x (by simp only [NRow.cA, NRow.cL, Cert.gL]; positivity)
      · exact add_le_add x ((add_zero _).trans_le ((kA j' l' a').1.xi h.sys T0 w.Wd0 p))
    · obtain ⟨x, mx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      obtain ⟨y, my, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      exact w.one _ _ (lo x mx) (lo y my)
    · rcases e with e | ⟨j', e, l', a'⟩ <;> simp only [Sys.vs, e, List.map, List.sum_cons, List.sum_nil, ind_pos lj, one_mul]
      · exact add_le_add v (Nat.cast_nonneg _)
      · rw [ind_pos l', one_mul, add_zero]
        exact add_le_add v (Nat.cast_le.mpr (kA j' l' a').1.2.2.2.1)
  · have P : R.Ψ id hd s = 0 := (z.pi.Ψ _ _ _).trans (if_pos (by simp [Kit.Low, e]))
    have := Rd.read k.rd.2 f n2 (al0 _ (by norm_num)) (.inr (by simp [z.pi.α, P, π1])) kk z.q
    exact .inr ⟨by simp [Sys.F, e, NRow.cN, NRow.cL], by simp [e], .inl ⟨_, List.mem_cons_self, this.1, this.2, P.trans_le
      (show 0 ≤ r.a * (32 / 33) * 96 by positivity)⟩⟩
  obtain ⟨P0, P⟩ := z.pi.Ψ_le id hd s
  have P1 : R.Ψ id hd s ≤ r.a * (π id hd s - 1) := ((z.pi.Ψ _ _ _).trans (if_neg (by simpa [Kit.Low, e] using nj))).trans_le
    (mul_le_mul_of_nonneg_left (max_le (by linarith) (min_le_left _ _)) a0.le)
  have rd : ∀ {ν x}, r.dN.Nu ν (r.al x) → 0 < x → x ≤ π id hd s ∨ x = 33 → _ := fun {ν x} n x0 le => Rd.read k.rd.2 f n (al0 _ x0) (.inl (by
    rw [z.pi.α, NRow.al, div_le_div_iff₀ (by positivity) (by positivity)]
    generalize R.Ψ id hd s = ψ at *
    generalize π id hd s = y at *
    rcases le_total x y with c | c
    · nlinarith [mul_le_mul_of_nonneg_left c a0.le, mul_le_mul_of_nonneg_left P (by positivity : 0 ≤ 1 + r.a * x)]
    · rcases le with le | rfl
      · obtain rfl := le_antisymm le c
        nlinarith [mul_le_mul_of_nonneg_left P (by positivity : 0 ≤ 1 + r.a * x)]
      · nlinarith [mul_le_mul_of_nonneg_left c (mul_pos a0 a0).le, mul_le_mul_of_nonneg_left P1 (by positivity : 0 ≤ 1 + r.a * 33)])) kk z.q
  have t : ∀ {ν x y}, r.dN.Nu ν (r.al x) → 0 < x → x ≤ π id hd s ∨ x = 33 → π id hd s ≤ y → r.band ν y ∈ r.cL.bands → ∃ t ∈ r.cL.bands,
      (R.rp id hd s).n ≤ t.1 ∧ (R.rp id hd s).ζ ≤ t.2.1 ∧ R.Ψ id hd s ≤ t.2.2 := fun n x0 a b m =>
    ⟨_, m, (rd n x0 a).1, (rd n x0 a).2, P.trans (mul_le_mul_of_nonneg_left b (by positivity))⟩
  obtain ⟨u1, -, -, s', ms', u0, u2, -⟩ := z.nodes j nj
  have u3 : s'.r ≤ 7 ∧ s'.cb ≤ 4 := by rcases List.mem_pair.mp ms' with rfl | rfl <;> decide
  refine .inr ⟨by simpa [Sys.F, Sys.cnt, nj, e, NRow.cN, NRow.cL] using u2.trans u3.2, by
    simpa only [e, List.forall_mem_singleton] using ⟨nj, u0.trans_le u3.1, u1, pN j nj⟩, ?_⟩
  rcases le_total (π id hd s) 96 with c | c1; · exact .inl (t n2 (by norm_num) (.inr rfl) c (by simp [NRow.cL]))
  rcases le_total (π id hd s) 256 with c | c2; · exact .inl (t n3 (by norm_num) (.inl c1) c (by simp [NRow.cL]))
  rcases le_total (π id hd s) 768 with c | c3; · exact .inl (t n4 (by norm_num) (.inl c2) c (by simp [NRow.cL]))
  rcases le_total (π id hd s) 2048 with c | c4; · exact .inl (t n5 (by norm_num) (.inl c3) c (by simp [NRow.cL]))
  exact .inr (rd n6 (by norm_num) (.inl c4))
/-- At a row, flat plus m times the queries is at most r.goal. -/
theorem NRow.Holds.flat {Q N E : ℝ} (QT : Q ≤ T) (ET : E ≤ T) (hN : N ≤ 2 ^ 46) : flat B Q T N Ws Wd + r.m * E ≤ r.goal := by
  have le := k.le hT
  obtain ⟨m0, T1, -⟩ := k.T1
  have dv : ∀ {a b : ℝ}, 0 < a → a ≤ b → T / b ≤ r.T1 / a := div_le_div₀ T1 le
  have p : T / R.W ≤ r.cL.p := dv (k.W0 _) z.W
  have ps : T / Ws ≤ r.cL.ps := dv (k.W0 _) w.hs
  have s0 : 0 ≤ ∑ k, T / Wd k := sum_nonneg fun k _ => div_nonneg T0 (w.Wd0 k).le
  have s : ∑ k, T / Wd k ≤ r.cL.pL + r.cL.pN := by
    have := mul_le_mul_of_nonneg_left w.sum T0
    simp only [mul_sum, mul_add, mul_one_div] at this
    exact this.trans (add_le_add (dv (k.W0 _) le_rfl) (dv (k.W0 _) le_rfl))
  have w0 : 0 ≤ R.wb := le_trans (by have := z.pi.a0; positivity) z.pi.wb
  have := z.wb; have := QT.trans le; have := ET.trans le; have := h.W0
  have : (2 : ℝ) ^ 256 ≤ Fintype.card C.Link := by exact_mod_cast z.lk
  refine le_trans ?_ k.total.1
  unfold LoggedLedger.flat NRow.total
  gcongr
omit T0 hT in
/-- At a row: up to T = 2^(bits/10), a witnessed event has chance at most Pr[Short] + κ + goal. -/
theorem NRow.Holds.bound {M : Main R.sys} (U : Use B M) {Q T : ℕ} {N : ℝ} (hy : U.Hyp Q T N Ws Wd) (hN : N ≤ 2 ^ 46)
    (hT : (T : ℝ) ^ 10 ≤ 2 ^ r.bits) :
    M.law.P U.Win ≤ M.law.P U.Short + M.law.P (fun H => ¬ M.Clash H ∧ ¬ M.Read H) + r.goal :=
  (U.bound h.sys h.weights hy (k.max h z w T.cast_nonneg hT)).trans ((add_assoc _ _ _).trans_le (add_le_add le_rfl
    (k.flat h z w T.cast_nonneg hT (Nat.cast_le.mpr hy.QT) (Law.E_le _ fun H => Nat.cast_le.mpr ((hy.hQ H).trans hy.QT)) hN)))
end LoggedLedger
