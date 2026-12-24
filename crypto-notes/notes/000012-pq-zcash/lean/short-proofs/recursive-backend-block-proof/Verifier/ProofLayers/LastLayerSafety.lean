import Verifier.ProofLayers.UniformFieldDraws
import TerminalLayersClosed
/-! A closed shape makes the last layer's byte tree safe; TerminalVerifier.run on the last layer is commitFin, then finBody on tested fields. -/
open Polynomial Finset Module
set_option linter.deprecated false
namespace TerminalVerifier
open SampledLists SampledLists.Pt SampledLists.BuiltInstances SampledLists.TerminalLayers Fold PinProtocolCounts PinRoundKnowledge FieldLiftQuotients
/-- the numbers of a layer line are those of s -/
def Shp (s : TerminalLayers.Sh) (st : Bool) (c : Ch) (p : LP) (E : Ext) (fo : Forest) (r : ℕ) : Prop := c.par.g.i "lam" = 132 ∧ (st = true ↔ p.i "sp" = 1) ∧ 80 ≤ s.L * s.D ∧ s.L * s.D ≤ 128 ∧
  2 ≤ s.D * s.j ∧ s.dz + s.sg ≤ 15 + s.s0 + 2 ^ 11 ∧ 0 < s.t ∧ (r + 2) * (s.t + s.b * s.D) ≤ 2 ^ 22 ∧ E.k = s.D * s.j ∧ s.n = fo.n ∧ s.L = E.f.L ∧ s.D = E.D ∧ s.b = p.i "k2" ∧ s.j = E.k / E.D ∧
  s.t = p.i "t" ∧ s.q = p.i "q" ∧ s.zk = 0 ∧ s.sg = p.i "sig0" ∧ s.tp = p.i "thrpin" ∧ s.tg = p.i "thrgam" ∧ s.tq = p.i "thrq"
variable {c : Ch} {E : Ext} [Fact (E.ok = true)] {C : Circ} {fs : GF} {fo : Forest} {p : LP} {r : ℕ} (hb : 1 ≤ p.i "k2")
variable (fo) in
/-- The extractor, a function of the table T and of what the run read and drew (o): a slots at distinct points pass the run's tests, and on EVERY such set
the kernel of the quotients names a reduced fraction whose symbols have Wit -/
def Got (a : ℕ) (T : ℕ → Option (ℕ × Poly)) (Wit : (Fin r × Fin (p.i "k2") × Fin (E.k / E.D) → E.K.K) → Prop) (o : FO) : Prop :=
  ∃ (_ : Fact (Irreducible (m0 E.f (p.i "t") (tapN (0 :: p.v "m0").toArray)))) (hz : E.K.i o.ze ∈ Xi E.f.K E.K.K E.D), PinRoundKnowledge.Good (xt E fo T) (vs E fo r T) (p.i "k2" * E.k - 1) a (Wo fo r hb T o hz) (if p.i "sp" = 1 then okS fo r hb T o hz else okP fo r hb T o hz)
    fun π => Wit fun x => Om (E.ts _ hb).T (E.ts _ hb).Xc (E.ts _ hb).zt π x.1 x.2.1 x.2.2
theorem fin_safe {s : TerminalLayers.Sh} {st} (ok : s.ok) (cl : s.Closed st) (h : Shp s st c p E fo r) (hi : irrL E.f.L (p.i "t") (tapN (0 :: p.v "m0").toArray) = true)
    {mid Wit} {A : List ℚ} (h1 : ∀ Om, ¬ Wit Om → Holds (Out.no Om) mid) (h2 : LabS A mid) (h3 : ∀ ε ∈ A, 0 ≤ ε)
    (hm : Ref (1 / 2 ^ 132) c (fun _ : Unit => True) (fun _ => middle C fs E.K (p.v "ra")) mid fun _ u s => s.1 ∧ E.K.i u.2.2.c = s.2.2 ∧
      ∀ x, E.K.i (u.2.1.getD ((x.1 * p.i "k2" + x.2.1) * (E.k / E.D) + x.2.2) 0) = s.2.1 x) (T) :
    ∃ ct : CT Prop, ct.Safe (1 / 2 ^ 132) id ∧ ∀ (B : Lg' × D4) pos col l b c', Opd fo T (pos, col) → Run B.1 (finBody C E fs fo p r pos col) (c.at B) l b c' →
      ∃ a, ct.walk .empty l = .ret a ∧ (a → Got (r := r) fo hb s.a T Wit b) := by
  classical
  have : Fact (Irreducible _) := ⟨m0_irr hi⟩
  obtain ⟨n, k, a, L, D, b, j, t, q, zk, s0, sg, tp, tg, tq, e0, e1, e2⟩ := s
  obtain ⟨lam, sp, l1, l2, l3, l4, l5, l6, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨⟨k1, k2, k3⟩, -, -, -, -, x0, ht⟩ := ok
  dsimp only at *
  obtain rfl : k = p.i "k2" * E.k := by rw [k1, ← hk]; simp
  obtain ⟨_, ⟨H, -⟩, -⟩ := cl E.f.K E.K.K (K0 E.f (p.i "t") (tapN (0 :: p.v "m0").toArray)) (Fin r) Unit _ (Fin fo.n) (E.ts _ hb) (univ.image (xs E fo)) Unit (ret ())
    (fun _ _ => mid) (fun _ _ => Wit) A (fun _ => 0) card_KK (by simpa using finrank_eq_card_basis (b0K ..)) (Fintype.card_fin _)
    (by rw [card_image_of_injective (f := xs E fo) _ fun a b e => Fin.ext (Sm.pt_inj (a.2.trans_le k2) (b.2.trans_le k2) e)]; simp)
    (fun _ _ => Nat.zero_le _) (.ret fun _ => h1) ⟨.ret, fun _ _ => h2⟩ fun ε e => ⟨h3 ε e, by simp⟩
  simp only [Sh.tab, List.forall_mem_cons] at ht
  obtain ⟨⟨-, t1⟩, -, ⟨-, t2⟩, ⟨-, t3⟩, ⟨-, t4⟩, ⟨-, t5⟩, -⟩ := ht
  have g : ∀ {ε : ℚ} {t : ℕ}, t ≠ 0 → ε * t / 2 ^ 64 ≤ 1 / 2 ^ 132 → Gd (1 / 2 ^ 132) ε t := fun a b => by rwa [Gd, if_neg a]
  simp only [Nat.pos_iff_ne_zero, mul_ne_zero_iff] at k3
  have gz : Gd (1 / 2 ^ 132) ((2 * (E.D * (E.k / E.D) - 1) + 0 + s0 : ℕ) / (Xi E.f.K E.K.K E.D).card) (thrF (c.par.g.i "lam") E.K.s (2 * E.k - 2 + p.i "sig0")) := by
    have c := xi_card (Ext.rank (E := E))
    have y : 2 ^ 8 ≤ 2 ^ (E.f.L * E.D - 72) := Nat.pow_le_pow_right two_pos (by omega)
    have z : 2 ^ (E.f.L * E.D - 72) ≤ 2 ^ 56 := Nat.pow_le_pow_right two_pos (by omega)
    rw [card_KK] at c
    simp only [Sh.dz] at l4 t1
    generalize (Xi E.f.K E.K.K E.D).card = w at c
    rw [lam, Ext.sz.2.2, thrF, show 60 + E.f.L * E.D - 132 = E.f.L * E.D - 72 by omega, if_pos ((Nat.div_le_self ..).trans_lt (by omega)),
      show 2 * E.k - 2 + p.i "sig0" = 2 * (E.D * (E.k / E.D) - 1) + 0 + s0 + p.i "sig0" - s0 by omega]
    exact g (Nat.div_pos (by omega) (by omega)).ne' (le_trans (by gcongr) t1)
  obtain ⟨ct, u, v⟩ := fin_ref (hb := hb) (mid := fun _ : Unit => mid) (st := ()) (T := T) (Gl := Got fo hb a T Wit) (a := a)
    (cl := fun _ acc good => acc → good fun π => Wit fun x => Om (E.ts _ hb).T (E.ts _ hb).Xc (E.ts _ hb).zt π x.1 x.2.1 x.2.2)
    ⟨by positivity, bal_ok E k2 _, ⟨hk, by omega, l5, k2, l6⟩, gz, g k3.1.2 t4, g k3.2 t5, hm⟩ (g k3.1.1 t2) (fun _ => g k3.1.1 t3) fun acc o hz ok e x y => ⟨_, hz, e ▸ y x⟩
  · refine ⟨ct, u.safe (by positivity) ?_, fun B pos col l b c' x y => (v B (pos, col) l b c' x y).2.imp fun _ => .imp_left (·.walk)⟩
    simp only [← sp]; exact H
/-- the fields and sizes that TerminalVerifier.run builds on the last layer -/
def extOf (p : LP) : Ext := Ext.init (p.i "L") (p.i "D") (p.i "k" / p.i "k2")
def fsOf (p : LP) : GF := if p.i "s" = p.i "L" * p.i "D" then (extOf p).K else GF.init (p.i "s")
def foOf (p : LP) : Forest := ⟨2, (p.v "dep").head!, (p.v "dep").length⟩
def rOf (p : LP) (W : ℕ) : ℕ := let m := p.i "k" / p.i "k2" / p.i "D" * p.i "k2"; ((W + p.i "L" * p.i "D" - 1) / (p.i "L" * p.i "D") + m - 1) / m
theorem run_last {B c l x c'} (t : c.ly + 1 = c.par.ly.size) (e : p = c.par.ly[c.ly]!) (h : Run B (run C) c l x c') :
    (irrL (p.i "L") (p.i "t") (tapN (0 :: p.v "m0").toArray) = true ∧ (extOf p).ok = true ∧ (fsOf p).ok = true) ∧ ∃ l1 l2 y c1 o, l = l1 ++ l2 ∧
      Run B (commitFin (foOf p) (p.i "L") (rOf p C.W) (p.i "q")) c l1 y c1 ∧
      Run B (finBody C (extOf p) (fsOf p) (foOf p) p (rOf p C.W) y.1 (y.2.map (·.map (·.toUInt32)))) c1 l2 o c' := by
  have h := h.lp.term.get
  simp only [← e, t, decide_true, ite_true, forest, bind_assoc, pure_bind] at h
  obtain ⟨-, h⟩ := h.lp.need
  rw [← e] at h
  obtain ⟨a, h⟩ := h.need
  obtain ⟨m, z, -⟩ := (of_decide_eq_true a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [m, z, ite_false, zero_mul, mul_zero, Nat.sub_zero, add_zero] at h
  obtain ⟨b, h⟩ := h.need
  obtain ⟨l1, _, y, c1, rfl, u, v⟩ := h.need.2.bind
  obtain ⟨l2, _, _, _, rfl, v1, w⟩ := v.bind
  obtain ⟨rfl, rfl, -⟩ := w.pure
  simp only [Bool.and_eq_true] at b
  exact ⟨⟨b.1.1.2, b.1.2, b.2⟩, l1, l2, y, c1, _, by simp, u, v1⟩
end TerminalVerifier
#print axioms TerminalVerifier.fin_safe
#print axioms TerminalVerifier.run_last
