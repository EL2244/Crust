import TowerBytes.LadderTwoLanesEnd
import TowerBytes.UnionDisjoint
import TowerBytes.IdealPlay
/-! The union image with its batches on bytes: the top's program run as code, in both directions. -/
set_option maxRecDepth 20000
namespace TowerProofs.ByteImages
open TowerProofs.BlakeCipher SlotProgramsModel SliceQuantum Bt Nt TLanes TL GSeal.ImagePinning
open Leaf (Dg)
open Rows (In Out)
/-- calls off the batch's slice (those of the lift) are answered by real BLAKE3 -/
def sl {α : Type} : OP In Out α → OP In Out α
  | .ret a => .ret a
  | .ask z k => if z.ct.d = LF then .ask z fun y => sl (k y) else sl (k (Rows.E z))
theorem sl_iff {α : Type} {B} {a : α} (p : OP In Out α) : (sl p).Runs B a ↔ p.Runs (fun g => if g.1.ct.d = LF then B g else RealB g) a := by
  induction p with
  | ret => constructor <;> intro h <;> cases h <;> exact .ret
  | ask z k ih =>
    rw [sl]; split
    · next h => constructor <;> intro r <;> cases r with | ask m r => first | exact .ask ((if_pos h).mpr m) ((ih _).1 r) | exact .ask ((if_pos h).mp m) ((ih _).2 r)
    · next h => exact ⟨fun r => .ask (y := Rows.E z) ((if_neg h).mpr rfl) ((ih _).1 r), fun r => by cases r with | ask m r => exact (ih _).2 ((show _ = Rows.E z from (if_neg h).mp m) ▸ r)⟩
theorem item_get {L : List Dg} {J y} (e : L[J]? = some y) : item (wds L) J = y := by
  obtain ⟨n, rfl⟩ := List.getElem?_eq_some_iff.1 e
  have := item_wds (f := (L.getD · ⟨0, 0, 0, 0⟩)) n
  rwa [show (List.range L.length).map _ = L from List.ext_getElem (by simp) fun i _ u => by simp [u], List.getD_eq_getElem _ _ n] at this
namespace FTwoLanes.Im
variable (I : Im)
/-- the top's program on the items L of a batch and the rest q of a client's input -/
def cli (L : List Dg) (q : ByteArray) : P := GSeal.ImagePinning.gd (I.ns < I.nf ∧ 2 * L.length = I.nb) (sl (nodeCheck I.R (fun _ _ => 0) (wds L) q))
/-- The batch check: p = proof, then 66 B a cell; bits, indices, bounds and pads are 0 -/
def batch (L : List Dg) (p : ByteArray) : P := let a := L.length / 2; let z := p.size - 66 * a; let o := fun n => ByteArray.mk (.replicate n 0)
  GSeal.ImagePinning.gd (66 * a ≤ p.size) (I.cli L ((List.range a).foldl (fun b i => b ++ p.extract (z + 66 * i) (z + 66 * i + 64)) (p.extract 0 z ++ o (L.length / 8)) ++ o (6 * a + 16 * 910)))
/-- the input that is cut from a client W -/
def cutc (W : Rows.Client) : ByteArray := ser ((I.R.op.toList.drop I.nb).flatMap (rds I.R fun y => wd W 0 (lc I.R y)))
def EvC (B : In × Out → Prop) (V : List (List Dg × ByteArray)) (y : SliceQuantum.Ty) : Prop := ∃ v ∈ V, (I.cli v.1 v.2).Runs B true ∧ ∃ J, v.1[J]? = some y.2 ∧ y.1 = J % 2
variable (t : TLanes) (s : Fin t.m → GS)
/-- L = leaf tables decoded from the seals of ev, V = inputs cut from the clients that are decoded from its tops -/
def Gotc (D : TShort.LgShort) (ev : List Ob) (L : TLanes.Lv) (V : List (List Dg × ByteArray)) : Prop := ∃ U : List t.St, U.map (fun x => (x.i.1, x.nt, x.L)) = ev.map (fun e => (e.1, e.2.1, e.2.2.1)) ∧
  (L.length ≤ (U.flatMap t.its).length ∧ ∀ y ∈ L, ∃ x ∈ U, (∃ z ∈ t.its x, (s x.i).R x.n x.L z y.1) ∧ ∃ f W J, t.DecLanes s D x f W ∧ y.2 = f J) ∧
  V.length ≤ (U.map fun x => (t.gd x.i).mc).sum ∧ ∀ v ∈ V, ∃ x ∈ U, ∃ f W J, t.DecLanes s D x f W ∧ (wds v.1, v.2) = ((W J).2, I.cutc (W J).1)
def Met (D : TShort.LgShort) (lf : List (ℕ × ByteArray)) (ev : List Ob) : Prop := (∀ b ∈ lf, I.Bare RealK lf (b.1, itemB b.2)) ∧ ∃ L V, I.Gotc t s D ev L V ∧ ∀ o ∈ ev, I.claim (fun y => t.EvBase RealK L y ∨ I.EvC RealB V y) o
def DownG' (D : TShort.LgShort) : Prop := ∀ ptr pa lf ev, (I.block (I.pre ptr pa) lf ev).Runs (GSeal.prim (· ∈ D)) true → I.Met t s D lf ev
/-- batches that pass on logged calls of BLAKE3's cipher decode to leaf tables of both lanes -/
def DownC (D : t.toBt.Lg) : Prop := ∀ V : List (List Dg × ByteArray), ∃ L : TLanes.Lv, L.length ≤ V.length * I.nb ∧
  (∀ y ∈ L, ∃ v ∈ V, ∃ f J, t.Dec D 0 f ∧ y = ((J % 2, item (wds v.1) J), t.lz (t.vk 0) (t.la 0) (t.em 0) f J)) ∧ ∀ y, I.EvC (prim t.π (· ∈ D)) V y → t.EvBase RealK L y
variable {σ τ ρ : Type} (a : ListProofImage.Ad σ) (f : ℕ → AdF) (aL : ℕ → AdL τ ρ) (row : ℕ → ℕ)
def partsB (t : TL) : List (Unit → Bool) := [fun _ => I.nf ≤ I.ns || okN I.R a.VT (a.μ 0) (a.inv 0) (a.ix 0) (a.A 0) I.nb (last (t.kid 0) (t.fd 0)), fun _ => I.nf ≤ I.ns || let τ := (t.T 15).tb; okBack I.R (a.μ 0) τ (a.AD τ).1.find a.ad]
/-- The test, with the op list and the disjointness of the union -/
def okDisj (pin : Rows.D) : Bool := (I.fd = pin && hdLanes I.m I.R I.K I.V I.S I.fdBatch I.f0) && let t := I.t0 a f; tasks (I.partsB a t ++ I.parts a aL row t ++ [fun _ => I.disj])
variable {I a f aL row t s}
theorem claim.mono {e e' : SliceQuantum.Ty → Prop} (i : ∀ y, e y → e' y) {o} (c : I.claim e o) : I.claim e' o := fun J l y m => by
  have := c J l y m; split_ifs at this ⊢; exacts [this.imp fun _ x => ⟨x.1, x.2.imp fun _ z => ⟨z.1, i _ z.2⟩⟩, i _ this]
theorem okDisj_ok {pin} (o : I.okDisj a f aL row pin = true) : I.ok a f aL row pin = true ∧ ∀ g ∈ I.partsB a (I.t0 a f) ++ I.parts a aL row (I.t0 a f), g () = true :=
  have o := Bool.and_eq_true_iff.1 o; have k := (List.forall_mem_append.1 (tasks_iff.1 o.2)).1; ⟨Bool.and_eq_true_iff.2 ⟨o.1, tasks_iff.2 fun g m => k g (List.mem_append_right _ m)⟩, k⟩
/-- the premise of pair: the disjointness of the union -/
theorem okDisj_disj {pin} (o : I.okDisj a f aL row pin = true) : I.disj = true := tasks_iff.1 (Bool.and_eq_true_iff.1 o).2 _ (List.mem_append_right _ (.head _))
attribute [local irreducible] opOk okBack sym heads lf FOneLane.Im.fdBatch em h in
theorem both {pin} (o : I.okDisj a f aL row pin = true) : let t := I.tLanes a f; (∀ L q B, (I.cli L q).Runs B true → t.Pass B 0 (wds L) ∧ 2 * L.length = I.nb ∧ (t.vk 0).ni = 2) ∧
    ∀ i B m, (I.gs a f i).Mid B m → ∃ L, wds L = m.2 ∧ (I.cli L (I.cutc m.1)).Runs B true := by
  obtain ⟨o, k⟩ := okDisj_ok o; have h := (ok_all o).2.2.1
  have k : I.ns < I.nf → _ := fun u => have r := fun {x} (e : (decide (I.nf ≤ I.ns) || x) = true) => (Bool.or_eq_true_iff.1 e).resolve_left (by simpa using u)
    And.intro (r (k _ (.head _))) (And.intro (r (k _ (.tail _ (.head _)))) (Bool.and_eq_true_iff.1 (r (k _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  refine ⟨fun L q B r => ?_, fun i B m r => ?_⟩
  · obtain ⟨u, r⟩ := gd_ok r; have b : (I.t0 a f).bat 0 = true := decide_eq_true u.1
    obtain ⟨_, _, _, a1, a2, a3⟩ := node_acc (x := 0) (TL.regd h b) rfl (k u.1).1 ((wds_len L).trans u.2) ((sl_iff _).1 r)
    exact ⟨⟨b, _, 0, fun _ _ _ _ => rfl, _, _, _, a1, a2, a3.slice fun g e => by rw [if_pos e]⟩, u.2, of_decide_eq_true (k u.1).2.2.1⟩
  · unfold gs at r; dsimp only at r; split_ifs at r with b; swap; cases r; swap; cases r
    have u : I.ns < I.nf := (of_decide_eq_true b).trans_lt i.2
    obtain ⟨k1, k2, -, k3⟩ := k u
    simp only [okN, checkL, Bool.and_eq_true, Option.any_eq_true, List.isEmpty_iff] at k1 k3
    obtain ⟨k0, X, e, -⟩ := k1
    have O : Ok (fun g => if g.1.ct.d = LF then B g else RealB g) ((I.t0 a f).T 15).tb (fun _ _ => 0) _ _ := tb_ok k3.1.1.1.1 m.1 0 r.1 (by simp [Prog.Tru, k3.1.1.1.2]) r.2.1
    obtain ⟨l, q⟩ := node_back (tv' := fun _ _ => 0) O (fun n e => by simp [wd, e]) k0 k2 e
    obtain ⟨L, j⟩ := FOneLane.Im.wds_ex _ _ ((List.length_map ..).trans l)
    exact ⟨L, by rw [j, r.2.2, sf, e]; rfl, by rw [cli, GSeal.ImagePinning.gd, if_pos ⟨u, by rw [← wds_len, j, List.length_map, l]⟩, j]; exact (sl_iff _).2 q⟩
variable {pin} (o : I.okDisj a f aL row pin = true)
include o
attribute [local irreducible] lf FOneLane.Im.fdBatch em h gs in
theorem downG' {D} (d : I.DownG (I.tLanes a f) (I.gs a f) D) : I.DownG' (I.tLanes a f) (I.gs a f) D := fun _ _ lf ev r => by
  obtain ⟨b, U, L, V, u, x, y, z⟩ := d _ _ _ _ r
  obtain ⟨V', p, q, c⟩ := TShort.pool (A := fun v : (I.tLanes a f).St × Md => v ∈ V ∧ (I.gs a f v.1.i).Mid RealB v.2) (R := fun v l => ∀ y, (I.tLanes a f).Cov 0 v.2.2 y → I.EvC RealB l y)
    (P := fun v => ∃ x ∈ U, ∃ g W J, (I.tLanes a f).DecLanes (I.gs a f) D x g W ∧ (wds v.1, v.2) = ((W J).2, I.cutc (W J).1)) (fun _ => 1) (fun v ⟨m, r⟩ => by
      obtain ⟨n, g, W, J, p, e⟩ := y.2 v m; obtain ⟨L, q, r⟩ := (both o).2 _ _ _ r; have w := ((both o).1 _ _ _ r).2
      refine ⟨[(L, _)], le_rfl, List.forall_mem_singleton.2 ⟨_, n, g, W, J, p, show (wds L, I.cutc v.2.1) = _ by rw [q, e]⟩, ?_⟩
      rintro l i _ ⟨j, k, rfl⟩
      have : j < L.length := by change _ < I.nb at k; omega
      exact ⟨_, i (.head _), r, j, by rw [← q, item_get (List.getElem?_eq_getElem this), List.getElem?_eq_getElem], w.2 ▸ rfl⟩) V
  exact ⟨b, L, V', ⟨U, u, x, p.trans (by simpa using y.1), q⟩, fun e m => (z e m).mono fun y => .imp_right fun ⟨v, n, r, k⟩ => c _ (List.Subset.refl _) v n ⟨n, r⟩ y (Subsingleton.elim (α := Fin 1) _ 0 ▸ k)⟩
attribute [local irreducible] lf FOneLane.Im.fdBatch em h in
theorem downH {D} (k : (I.tLanes a f).KnowH D) : I.DownC (I.tLanes a f) D := fun V => by
  refine (TShort.pool (A := fun v => v ∈ V ∧ (I.cli v.1 v.2).Runs (prim (I.tLanes a f).π (· ∈ D)) true) (R := fun v l => ∀ J < v.1.length, (I.tLanes a f).EvBase RealK l (J % 2, item (wds v.1) J)) (fun _ => I.nb) (fun v r => ?_) V).imp fun L x => ⟨by simpa using x.1, x.2.1, ?_⟩
  · obtain ⟨p, l, n⟩ := (both o).1 _ _ _ r.2; obtain ⟨g, d, w⟩ := k.2 _ _ p
    refine ⟨(List.range _).map fun J => ((J % 2, item (wds v.1) J), _), by rw [List.length_map, List.length_range], List.forall_mem_map.2 fun J _ => ⟨v, r.1, g, J, d, rfl⟩, fun _ i J m => ?_⟩
    have := w J (show _ < I.nb by omega); rw [n] at this
    exact ⟨this.1, _, i (List.mem_map_of_mem (List.mem_range.2 (by omega))), this.2⟩
  · rintro ⟨_, y⟩ ⟨v, m, r, J, e, rfl⟩
    exact (show _ = y from item_get e) ▸ x.2.2 _ (List.Subset.refl _) v m ⟨m, r⟩ J (List.getElem?_eq_some_iff.1 e).1
omit o
open Classical
attribute [-instance] Rows.instDecidableEqIn
attribute [local irreducible] opn lf FOneLane.Im.fdBatch em gs gd pre block in
/-- The end-to-end statement, with batches on bytes. The step under G is also given in plain form: G uniform, A outputs a block, the check runs under G; Q counts the calls of both. -/
theorem finBytes {m pin} (o : (opn m).okDisj a f aL row pin = true) : let I := opn m; let t := I.tLanes a f; let s := I.gs a f
    fdOf gB m = pin ∧ ∃ h : t.Ok, ∀ (β : Type) (Q : ℕ), Q ≤ 2 ^ 129 →
      (∀ A : OP _ _ β, (∀ ω, (A.calls (GSeal.ideal.ans ω)).length ≤ Q) → GSeal.ideal.Pr (fun ω => ¬ I.DownG' t s (GSeal.ideal.log ω A ∅)) ≤ Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257) ∧
      (∀ ptr pa (A : OP In Out (List (ℕ × ByteArray) × List Ob)), let V := fun x : _ × _ => I.block (I.pre ptr pa) x.1 x.2; (∀ G, ((A.bind V).calls G).length ≤ Q) →
        PrU (fun G : In → Out => let x := A.run G; (V x).run G = true ∧ ¬ ∃ ω, GSeal.gv ω = G ∧ I.Met t s (GSeal.ideal.log ω (GSeal.up (A.bind V)) ∅) x.1 x.2) ≤ Q * (1 / 2 ^ 132) + Q ^ 2 / 2 ^ 257) ∧
      (∀ A : OP _ _ β, (∀ ω, (A.calls ((ideal t.π (TL.hJ h)).ans ω)).length ≤ Q) → (ideal t.π (TL.hJ h)).Pr (fun ω => ¬ I.DownC t ((ideal t.π (TL.hJ h)).log ω A ∅)) ≤ NF.b1 (1 / 2 ^ 132) (5 / 6) Q) ∧
      (∀ A : OP _ _ β, (∀ ω, (A.calls ((FamilyFormats.ideal t.κ2 t.hK).ans ω)).length ≤ Q) → (FamilyFormats.ideal t.κ2 t.hK).Pr (fun ω => ¬ I.DownK h ((FamilyFormats.ideal t.κ2 t.hK).log ω A ∅)) ≤ t.wK * NF.b1 (1 / 2 ^ 132) (3 / 4) Q) := by
  intro I t s
  obtain ⟨p, h, k⟩ := fin (okDisj_ok o).1
  refine ⟨p, h, fun β Q q => ⟨fun A c => (Ideal.Pr_mono _ fun _ => mt (downG' o)).trans ((k β Q q).1 A c), ?_, fun A c => (Ideal.Pr_mono _ fun _ => mt (downH o)).trans (TL.stepH h q A c), (k β Q q).2.2⟩⟩
  intro ptr pa A V c
  exact (PrU_le GSeal.ideal GSeal.gv_unif _).trans ((Ideal.Pr_mono _ fun ω ⟨x, n⟩ d => n ⟨ω, rfl, downG' o d _ _ _ _ (x ▸ OP.runs_of_calls _ _ fun c m => (GSeal.up_ok ω (A.bind V)).2 ∅ c (OP.calls_bind .. ▸ List.mem_append_right _ m))⟩).trans
      ((k _ Q q).1 (GSeal.up (A.bind V)) fun ω => (GSeal.up_ok ω _).1 ▸ c _))
#print axioms finBytes
end FTwoLanes.Im
end TowerProofs.ByteImages
