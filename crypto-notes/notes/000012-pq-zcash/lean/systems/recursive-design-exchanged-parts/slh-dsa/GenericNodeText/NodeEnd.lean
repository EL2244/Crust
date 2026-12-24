import GenericNodeText.NodeChildren
import WideChildText.CopiedRowsSound
import RecursiveGate.WholeMessageLayer
/-! The node theorem for any registry, any call-level primitives and any verifier texts. -/
set_option linter.deprecated false
namespace GenericNodeText
open TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.WholeMessageStep RecursiveGate
open CompiledCircuits hiding ev ev_add Rg V4
open Leaf (D Dg d4 BK Calls)
open CompiledCircuits.FrameRows (xr v4 ten)
deriving instance DecidableEq for Ln, Shp, Shw
/-- frame data: rank band, domain of the shape, trapdoor call; keys of headers, pads (two), trapdoor call; tau -/
structure Fx where
  (lo hi dom : ℕ → ℕ)
  tp : ℕ → Bool
  (ka kp kc kt t0 t1 : Dg)
/-- primitives by owner and tag word; verifier texts by shape and domain, and the test under which they are proved -/
structure Tv where
  P : ℕ → Tm → Hp
  vf : Shp ⊕ Shw → ℕ → ℕ → Tm → D Tm → List Tm → M Vo
  fit : Shp ⊕ Shw → Bool
variable (V : Tv) (R : Rg) (X : Fx) (i : ℕ)
def Tv.Ok : Prop := ∀ ρ C, (∀ o t, Nonempty ((V.P o t).Ok ρ (fun _ => C) (WB ρ.c C))) ∧ ∀ j ∈ R.ids, V.fit (R.sh j) → ∀ d o rk, VerX ρ R (fun _ => C) o (R.sh j) (V.vf (R.sh j) d o rk)
/-- the node of id i -/
def nd : Nd := ⟨i, X.lo i, X.hi i, (R.kids i).map fun p => let j := p.headD 0; ⟨p, dim R j, X.lo i < X.hi i || (R.kids i).flatten.any (X.lo i ≤ X.lo ·), (R.sh j).isRight, R.rg j,
    if R.ids.any (R.ib · = 0) ∧ R.ib i ≤ R.ib j then (p.map X.lo).min?.getD 0 else 0, (R.s j).nb, V.vf (R.sh j) (X.dom j)⟩,
  dim R i, (R.s i).zk, X.tp i, (R.sh i).isRight, 6 * 2 ^ 54 + 2 ^ 40, X.ka, X.kp, X.kc, X.kt, X.t0, X.t1⟩
def kh := (V.P 99 (cs 0)).lf
def hl (t : Tm) : WideChildren.Hl := whole (V.P 99 t) (fun j => (R.fn i - 1) / 124 ≤ j) (fun _ => false) fun _ => []
def txt := run (kh V) (hl V R i) (nd V R X i)
/-- sizes; one shape and one accumulator a slot -/
def szOk : Bool := decide (((dim R i).n ≤ 256 ∧ 3 * (dim R i).pt ≤ 256) ∧ 6 ≤ R.nb i ∧ R.ib i ≤ 8 ∧ X.lo i < 2 ^ 64 ∧ X.hi i < 2 ^ 64) && (R.kids i).all fun p => let h := p.headD 0
  V.fit (R.sh h) && decide ((dim R h).n ≤ 256) && p.all fun j => j ∈ R.ids ∧ j < 2 ^ R.ib i ∧ R.sh j = R.sh h ∧ R.nb j = R.nb h ∧ R.ib j = R.ib h ∧ (R.rg j → RegionReader.s (R.s j).rx = RegionReader.s R.rd) ∧ (R.nq j → RegionReader.n2 R.rd ≤ R.np j)
/-- THE TEST of id i: xb renames the rows, F = columns of the frame's ports, a = advice -/
def nodeOk (xb : RowChecker.Row → RowChecker.Row) (cap : ℕ) (F : List ℕ) (a : S → AdC) : Bool := szOk V R X i && checkC (kh V) (hl V R i) (nd V R X i) (R.C i) xb cap F a
variable (a : S → AdC) (c : Cf) (w : Asg)
def env : Env := ⟨fun j => CompiledCircuits.ev w ((a (txt V R X i).2).var j), c, fun _ _ => []⟩
/-- the own header; the children -/
def hd : List K := vk (env V R X i a c w) (hdr (dim R i) 0)
noncomputable def kd (C : NodeText.Cu → Prop) : List Nm := (txt V R X i).1.2.map (Kd.nm (env V R X i a c w) (WB c C) R)
variable {V R X i a c w} {ρ : Env} {C : NodeText.Cu → Prop}
theorem fl_ok {B Ms t} (O : (V.P 99 t).Ok ρ B Ms) : Fl ρ B Ms R i (hl V R i t) := ⟨O.whole (R.flay i) () fun _ _ _ _ => rfl, fun j ky ⟨_, s, _, _, z, o, a, _, b, n, _⟩ e ⟨u, G, x, _⟩ => ⟨_, _, a, by
  rw [j.2.1, j.2.2.1, ← ky] at b; rw [n, j.2.2.1, ← s.2, ← e _ s] at x; exact .coin u b x⟩⟩
theorem nd_ok (v : V.Ok R) (h : szOk V R X i) : (nd V R X i).Ok ρ C R i := by
  simp only [szOk, Bool.and_eq_true, decide_eq_true_eq, all_eq_true] at h
  obtain ⟨⟨a, b, c, d, e⟩, h⟩ := h
  refine ⟨⟨rfl, rfl, a, b, c⟩, map_map.trans (map_id' _), d, e, forall_mem_map.2 fun p m => ⟨(h p m).1.2, fun j n => ?_⟩⟩
  obtain ⟨l, x, y, z, u, t⟩ := (h p m).2 j n
  exact ⟨x, by simp only [dim, Rg.nq, z, u], by rw [y], by simp only [Rg.s, y], ⟨by simp only [Rg.rg, Rg.s, y], t⟩, by have := (v ρ C).2 j l (y ▸ (h p m).1.1); dsimp only; rw [← y]; exact this _⟩
theorem ten_eq (f : Kd → Nm) (h : ∀ x, (f x).m = vk ρ x.m ∧ (f x).d = D4 ρ x.h) : ∀ ks, ten ((vk ρ (ports ks)).drop 4) = (ks.map f).map fun y => y.d.l ++ [y.m.getD 0 0, y.m.getD 1 0]
  | [] => rfl
  | x :: l => by rw [map_cons, map_cons, ← ten_eq f h l, (h x).1, (h x).2, ← v_gk, ← v_gk]; rfl
theorem NodeOk.node {N h ks F} (k : N.kids.map (·.ids) = R.kids i) (o : NodeOk ρ C R i N h ks) (d : d4 w 169 = V4 ρ h) (p : vk ρ (ports ks) = F.map w) :
    R.Node (WB ρ.c C) i (ks.map (Kd.nm ρ (WB ρ.c C) R)) F w (vk ρ (hdr N.dm 0)) := by
  obtain ⟨-, -, ⟨e, e1, e2, e3, -⟩, -, q, f⟩ := o
  refine ⟨by rw [d, ← e3, show RecursiveGate.cD _ = _ from e2.symm]; exact .nil e1, p ▸ ten_eq _ (fun _ => ⟨rfl, rfl⟩) _, fun y => ?_⟩
  have y : R.key = D4 ρ (v4 2) := by rw [← y, w4, TowerProofs.Rows.D.of, hdr_v 0 (by omega), hdr_v 0 (by omega), hdr_v 0 (by omega), hdr_v 0 (by omega)]; rfl
  refine ⟨k ▸ forall₂_map_left_iff.2 (forall₂_map_right_iff.2 (q.imp fun _ _ ⟨⟨_, ⟨_, a, b, c, _⟩, u, _, t, _⟩, z⟩ => ⟨u, b ▸ c ▸ .nil a, (z y).1.1.1, (z y).1.1.2.1, t⟩)), forall_mem_map.2 fun x m => ?_, fun n => f y (mt (congrArg _) n)⟩
  obtain ⟨j, u⟩ := getElem?_of_mem m; obtain ⟨_, -, z⟩ := f2get q.flip j x u
  exact ⟨z.1.2.2.2.2.2.trans y.symm, (z.2 y).1.2.2.2⟩
variable (v : V.Ok R) {Lg : Calls} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) {xb cap F} (t : nodeOk V R X i xb cap F a = true)
  (one : w 168 = 1#64) (bk : ∀ j < cap, BK Lg (RowChecker.blk w j)) (rows : ∀ r ∈ tableC (R.C i), (xb r).Holds w)
include v hL t one bk rows
/-- from the rows: frame, children, fold, on calls of Lg; the public words; the ports -/
theorem node_ok : let ρ := env V R X i a c w; let y := (txt V R X i).1
    NodeOk ρ (On Lg) R i (nd V R X i) y.1 y.2 ∧ (d4 w 169 = V4 ρ y.1 ∧ w 173 = ρ.v 0 ∧ w 174 = ρ.v 1 ∧ w 175 = 0) ∧ vk ρ (ports y.2) = F.map w := by
  intro ρ y
  obtain ⟨s, t⟩ := Bool.and_eq_true_iff.1 t
  obtain ⟨z, u, q⟩ := chkC_sat hL (fun _ _ => []) one bk t rows
  exact ⟨wp_node (ρ := ρ) ((v ρ _).1 _ _).some.lf (fun _ => fl_ok ((v ρ _).1 _ _).some) (nd_ok v s) _ z, ⟨D.ext (u 0 _ rfl) (u 1 _ rfl) (u 2 _ rfl) (u 3 _ rfl), u 4 _ rfl, u 5 _ rfl, u 6 _ rfl⟩, q⟩
theorem node_end : R.Node (WB c (On Lg)) i (kd V R X i a c w (On Lg)) F w (hd V R X i a c w) :=
  have h := node_ok v hL t one bk rows; h.1.node (map_map.trans (map_id' _)) h.2.1.1 h.2.2
#print axioms node_ok
#print axioms node_end
end GenericNodeText
