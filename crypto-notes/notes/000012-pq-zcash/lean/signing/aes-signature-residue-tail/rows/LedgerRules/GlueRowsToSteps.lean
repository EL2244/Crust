import LedgerRules.GlueRelation
import LedgerRules.JoinedDerivation
import LedgerRules.QuorumAuthority
/-! The row back end, any t: rows give the steps of the recursive design; sgt as an S leaf for quorum r under 'joined'. -/
namespace CompiledCircuits
open TowerField RowChecker Leaf LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.Safe
theorem Dv.ok {w} (one : w 168 = 1#64) (e : Dv) (h : ∀ q ∈ e.rows.1, Holds w q) : ∀ q ∈ e.rows.2, Holds w q := by
  cases e <;> simp only [rows, List.forall_mem_cons, holds_mul, holds_prs, holds_zero, dot_fx, ev_add, ev_scl, ev_ck one, List.map_cons, List.map_nil, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h ⊢
  case tri p q r =>
    obtain ⟨b0, b1, b2⟩ := h; generalize ev w p = p, ev w q = q, ev w r = r at *
    simp only [dotF, fadd, fmul, List.getD_nil, BitVec.ofNat_eq_ofNat, kmul_comm r q, kmul_comm r p, kmul_comm q p, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_zero] at b0 b1 b2
    exact ⟨b0.symm, by have x := congrArg iK b2; have y := congrArg iK b1; simp only [iK_xor, iK_mul] at x y; kq; linear_combination y - x - iK p * iK r * k2, b1.symm⟩
  case cut n a b c x =>
    obtain ⟨p, q, r, h⟩ := h
    obtain z | z := (kmul_eq_zero _ _).1 h
    · revert z; rcases (kmul_idem _).1 p with p | p <;> rcases (kmul_idem _).1 q with q | q <;> rcases (kmul_idem _).1 r with r | r <;> rw [p, q, r] <;> cases n <;>
        first | exact fun _ => ⟨zero_kmul _, zero_kmul _, zero_kmul _⟩ | exact fun z => absurd z (by decide +kernel)
    · exact ⟨(kmul_eq_zero _ _).2 (.inr z), (kmul_eq_zero _ _).2 (.inr z), (kmul_eq_zero _ _).2 (.inr z)⟩
  case lin => exact (one_kmul _).symm.trans h
theorem more_holds {w T ds} (one : w 168 = 1#64) (h : ∀ r ∈ T, r.Holds w) : ∀ r ∈ more T ds, r.Holds w := fun r m => (Array.mem_append.1 m).elim (h r) fun m => by
  obtain ⟨e, -, m⟩ := List.mem_flatMap.1 (List.mem_toArray.1 m)
  split at m
  · obtain ⟨q, u, rfl⟩ := List.mem_map.1 m
    exact (holds_toRow q).2 (e.ok one (fun q z => (holds_toRow q).1 (h _ (Array.mem_of_getElem? (of_decide_eq_true (List.all_eq_true.1 ‹_› q z))))) q u)
  · cases m
namespace FrameRows
variable {Lg : Calls} {I : Inst} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi))
include hL in
theorem relD {R : Rel Ck} (hN : R.Natural) {x : Ob} (s : x.Sat Lg) {ds p L} (k : R.checkD I.cv x.1.b x.1.cap ds p L = true) :
    R.Holds I.o (wit L decW x.2) (decW (d4 x.2 169)) ((grp ((p.port.map (·.2)).map x.2)).map decW) :=
  have z := check_sat hL (extH I.o decW encW) s.1 s.2.1 k (more_holds s.1 (tableC_holds s.2.2))
  wit_eq L x.2 realC _ ▸ (stm_iff (ρ := L.env x.2 realC _) hN I.real rfl (by simpa using (congrArg List.length z.2.2).symm)).1 z
/-- an object with its glue: kind, rows, advice -/
structure Gl where
  x : Ob
  k : Nat
  os : List Nat
  ds : List Dv
  p : Prog
  L : Lay
variable (Lg I) (d : Nat) (alg : U) (sg : W4 → W4 → Bool) (n : Nat) (ka : Dg)
def Gl.v (y : Gl) := wit y.L decW y.x.2
def Gl.step (y : Gl) : Gw W4 × U × U := (gwW I.o y.v d y.k y.os, (runA (val I.o) y.v d alg y.os).2)
/-- checked; the ports agree with the frame's; sg holds of each row's pair (row_met) -/
def Gl.Good (y : Gl) : Prop := y.x.Sat Lg ∧ check y.x.1.g y.x.1.b y.x.1.cap y.x.1.p y.x.1.L = true ∧ y.x.1.g.n = n ∧ y.x.1.g.ka = ka ∧ (glueR d alg y.k y.os).checkD I.cv y.x.1.b y.x.1.cap y.ds y.p y.L = true ∧
  y.x.1.g.kids = min y.k 1 ∧ (∃ r, y.p.port.map (·.2) = (y.x.1.F.take 8).drop (if y.k < 2 then 0 else 4) ++ r) ∧ ∀ i ∈ y.os, sg (y.v.w i) (y.v.w (i + 2))
variable {Lg I d alg sg n ka} {hs : List (Nat → K)} (inj : ∀ a ∈ hs, ∀ b ∈ hs, kh (fV realC) 0 n a ka = kh (fV realC) 0 n b ka → d4 a 6 = d4 b 6)
include hL
theorem Gl.run {y : Gl} {l : List Gl} (g : y.Good Lg I d alg sg n ka) (k : Link y.x (l.map (·.x))) (h : heads [y.x] ⊆ hs)
    (ih : ∀ a ∈ hs, ∀ z ∈ l, kh (fV realC) 0 n a ka = d4 z.x.2 169 → decW (d4 a 6) ∈ (l.map (·.step I d alg)).map (Gw.root I.o)) :
    (y.step I d alg).1.run I.o sg d alg ((l.map (·.step I d alg)).map (Gw.root I.o)) = some (y.step I d alg).2 ∧ (1 < y.k → (y.step I d alg).2.1 = 0) ∧
      (y.k < 2 → decW (d4 (y.x.σ 0) 300) = Gw.root I.o (y.step I d alg)) := by
  obtain ⟨s, c, rfl, rfl, e, u, ⟨r, q⟩, t⟩ := g
  have f := (fr hL s c).2.2; have e := relD hL (glue_nat _ _ _ _) s e
  have b := (glue_ok (sg := sg) e (kn := [_]) fun _ => .head _).2.2
  rw [q, List.map_append, List.map_drop, List.map_take, f, Cfg.ks, u] at b
  have m : y.k ≠ 0 → y.v.w 1 = decW (d4 (y.x.σ 1000) 6) ∧ 1000 ∈ y.x.1.g.ks := fun z => by
    rw [Cfg.ks, u]; match y.k, z, b with
    | 1, _, b => exact ⟨(List.cons.inj (List.cons.inj b).2).1.symm, .head _⟩
    | j + 2, _, b => rw [show min (j + 2) 1 = 1 by omega] at b ⊢; exact ⟨(List.cons.inj b).1.symm, .head _⟩
  have a := glue_ok (sg := sg) e (kn := (l.map (·.step I d alg)).map (Gw.root I.o)) fun z => by
    obtain ⟨v, w, i⟩ := k.kid hL s c (m z).2; obtain ⟨v, w', rfl⟩ := List.mem_map.1 w
    exact (m z).1 ▸ ih _ (h (List.mem_append_left _ (.tail _ (List.mem_map_of_mem (m z).2)))) v w' i
  exact ⟨a.1 t, a.2.1, fun z => by simp only [ite_eq_left z] at b; exact (List.cons.inj b).1⟩
def LinksG : List Gl → Prop
  | [] => True
  | y :: l => Link y.x (l.map (·.x)) ∧ LinksG l
include inj in
theorem downG : ∀ l : List Gl, (∀ y ∈ l, y.Good Lg I d alg sg n ka ∧ y.k < 2 ∧ ¬ y.x.Hit) → LinksG l → heads (l.map (·.x)) ⊆ hs → validG I.o sg d alg (l.map (·.step I d alg)) ∧
    ∀ a ∈ hs, ∀ z ∈ l, kh (fV realC) 0 n a ka = d4 z.x.2 169 → decW (d4 a 6) ∈ (l.map (·.step I d alg)).map (Gw.root I.o)
  | [], _, _, _ => ⟨rfl, fun _ _ _ => nofun⟩
  | y :: l, g, k, h => by
    have h := List.append_subset.1 h; have ih := downG l (List.forall_mem_cons.1 g).2 k.2 h.2
    obtain ⟨g, j, t⟩ := g y (.head _)
    have a := y.run hL g k.1 (List.append_subset.2 ⟨h.1, nofun⟩) ih.2
    obtain ⟨s, c, rfl, rfl, -⟩ := g
    have f := fr hL s c
    refine ⟨Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 a.1, ih.1⟩, fun b m => List.forall_mem_cons.2 ⟨fun e => ?_, fun z u e => .tail _ (ih.2 b m z u e)⟩⟩
    rw [inj b m _ (h.1 (.head _)) (e.trans f.1), f.2.1.resolve_right t, a.2.2 j]; exact .head _
/-- sgt over private objects l: Lost, or a break among the calls of the steps, or for each r from some t <= 2^d on there are rows with calls in D and passed signatures that make y an S leaf for quorum r -/
theorem sgt_app {P Hs} (hd : d < 64) {y : Gl} {l : List Gl} (g : y.Good Lg I d alg sg n ka) (k2 : y.k = 2) (gl : ∀ z ∈ l, z.Good Lg I d alg sg n ka ∧ z.k < 2) (k : LinksG (y :: l)) {j ds p L}
    (c : ((sR P box).moved j true).checkD I.cv y.x.1.b y.x.1.cap ds p L = true) (f : p.port.map (·.2) = y.x.1.F.take 4 ++ ((y.p.port.map (·.2)).drop 4).take 8) :
    let i := Tr.sin.ofVars (.blank P box) (wit L decW y.x.2); let D := (y :: l).flatMap fun z => Gw.calls I.o d alg (z.step I d alg)
    Lost n ka (y.x.σ 0) ((y :: l).map (·.x)) ∨ OrBad I.o.H (zero I.o) [] (y :: l) (fun z => Gw.calls I.o d alg (z.step I d alg))
      (decW (d4 (y.x.σ 0) 300) = (Step.s i.1 i.2).root I.o ∧ ∃ t ≤ 2 ^ d, ∀ r, t ≤ r → r < 2 ^ 64 → Signed I.o P Hs sg d alg D r i.1 i.2) := Classical.or_iff_not_imp_left.2 fun z => orBad fun nc => by
  have w := downG hL (fun a p b q u => Classical.byContradiction fun w => z (.inl ⟨a, p, b, q, u, w⟩)) l (fun v m => ⟨(gl v m).1, (gl v m).2, fun h => z (.inr ⟨_, .tail _ (List.mem_map_of_mem m), h⟩)⟩) k.2
    fun _ m => .tail _ (List.mem_append_right _ m)
  have a := y.run hL g k.1 (fun _ m => .tail _ (List.mem_append_left _ (by simpa [heads] using m))) w.2
  have e := relD hL (moved_nat (s_nat P box_nat) _ _) g.1 c
  have b := (glue_ok (sg := sg) (relD hL (glue_nat _ _ _ _) g.1 g.2.2.2.2.1) (kn := [_]) fun _ => .head _).2.2
  have u := e.2.2; have v := List.forall_mem_append.1 e.1
  rw [f, List.map_append, List.map_take, (fr hL g.1 g.2.1).2.2, List.map_take, List.map_drop] at u; rw [k2] at b
  generalize List.map y.x.2 _ = q at b u
  have : y.v.w 5 = _ ∧ y.v.w 4 = _ := match q, b, u with
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, b, u => have b := (List.cons.inj b).2; have u := (List.cons.inj u).2
      ⟨((List.cons.inj u).1.trans (List.cons.inj b).1).symm, ((List.cons.inj (List.cons.inj u).2).1.trans (List.cons.inj (List.cons.inj b).2).1).symm⟩
  have h : (y.step I d alg).2 = (0, (y.step I d alg).2.2) := Prod.ext (a.2.1 (by omega)) rfl
  refine ⟨(List.cons.inj u).1.symm.trans (congrArg (I.o.H DomainTagNumber.it [·, _]) (eq_of_beq (v.2 _ (.head _)))), many hd I.num w.1 (a.1.trans (congrArg _ h)) (Option.isSome_iff_exists.2 ⟨_, (R_s P _).trans
    (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(SIn.shape_iff P box _).2 (Tr.sin.unit_ofVars _ _), (live_ok P).1 v.1⟩))⟩) this.1 this.2 nc ?_⟩
  rw [← h]; exact fun s m => let ⟨z, u, e⟩ := List.mem_map.1 (show s ∈ (y :: l).map (·.step I d alg) from m); e ▸ fun _ q => List.mem_flatMap.2 ⟨z, u, q⟩
/-- a copy of the row file: its public word is H(key, message) of a pair, read off, that passes G -/
theorem row_met {x : Ob} (s : x.Sat Lg) {G j p L g} (c : rowR.checkCL I.cv [G] x.1.b x.1.cap j false p L [g] = true) : let v := wit L decW x.2
    ((grp ((p.port.map (·.2)).map x.2)).map decW).head? = some (I.o.H 1033 [v.w 0, v.w 1]) ∧ Mets realC [G] ((encW (v.w 0)).l ++ (encW (v.w 1)).l) [fun i => ev x.2 (g.2.var i)] := by
  obtain ⟨_, _, ⟨-, rfl, rfl⟩, e, m⟩ := leaf_rows hL I.real s.1 s.2.1 s.2.2 row_nat c
  exact ⟨congrArg _ e, m⟩
omit hL in
theorem own {P Hs r y ps} : ∀ w, LedgerRules.ChainCircuits.R I.o P Hs (quorum r d alg) (.s y) (.s w) = some ps → (∀ p ∈ ps, sg p.1 p.2) → Signed I.o P Hs sg d alg (rowsQ I.o d alg w.auth) r y w
  | ⟨_, _, _, _, _, _, []⟩, e, _ => by simp [LedgerRules.ChainCircuits.R, quorum] at e
  | ⟨_, _, _, _, _, _, hd :: rs⟩, e, g => ⟨hd, rs, _, e, g, .head _, List.subset_cons_self ..⟩
/-- sig, whose file has r0 rows, is Signed on its own rows for every r from r0 on (g: s_ver); so sig and sgt both enter 'joined' and whole_R at the dial r = 2^d -/
theorem sig_signed {P Hs r0 r Gs j p L gs} {x : Ob} (s : x.Sat Lg) (k : check x.1.g x.1.b x.1.cap x.1.p x.1.L = true) (on : ∀ c, P.off c = false) (l : r0 ≤ r) (b : r < 2 ^ 64)
    (c : (sR P (quorum r0 d alg)).checkCL I.cv Gs x.1.b x.1.cap j true p L gs = true) (f : (p.port.map (·.2)).take 4 = x.1.F.take 4) : let i := Tr.sin.ofVars (.blank P (quorum r0 d alg)) (wit L decW x.2)
    (∀ y ∈ SIn.ports (val I.o) P (quorum r0 d alg) i, sg y.1 y.2) → decW (d4 (x.σ 0) 300) = (Step.s i.1 i.2).root I.o ∧ Signed I.o P Hs sg d alg (rowsQ I.o d alg i.2.auth) r i.1 i.2 := fun g => by
  have h := leaf hL s k (s_nat P (quorum_nat _ _ _)) c f
  have e := (R_s (Hs := Hs) P I.o).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(SIn.shape_iff P _ _).2 (Tr.sin.unit_ofVars _ _), (live_ok P).1 h.1⟩))
  exact ⟨h.2.1, pad on (own _ e (by rw [on]; exact g)) l b⟩
omit hL in
/-- an S leaf from Signed -/
theorem signed_app {P Hs D r i w} {x : Ob} (h : Signed I.o P Hs sg d alg D r i w) (e : decW (d4 (x.σ 0) 300) = (Step.s i w).root I.o) (on : P.off .sSig = false) : ∃ hd rs, ((DomainTagNumber.au, (val I.o).pk (hd.ns.headD 0) (algW alg) (.ofNat d) 0 :: hd.ws) ∈ D ∧
    LedgerRules.Safe.rowC I.o rs ⊆ D) ∧ (∀ p ∈ SIn.ports (val I.o) P (quorum r d alg) (i, { w with auth := hd :: rs }), sg p.1 p.2) ∧ Ob.App I P Hs (quorum r d alg) ({ x.1 with read := fun _ => [.s i { w with auth := hd :: rs }] }, x.2) :=
  let ⟨hd, rs, _, a, b, c⟩ := h
  ⟨hd, rs, c, by cases (Option.ite_none_right_eq_some.1 a).2; rwa [on] at b, fun _ v _ => ⟨Bool.and_eq_true_iff.2 ⟨Option.isSome_of_eq_some a, v⟩, List.mem_cons.2 (.inl e)⟩⟩
#print axioms sgt_app
#print axioms row_met
#print axioms sig_signed
#print axioms signed_app
end FrameRows
end CompiledCircuits
