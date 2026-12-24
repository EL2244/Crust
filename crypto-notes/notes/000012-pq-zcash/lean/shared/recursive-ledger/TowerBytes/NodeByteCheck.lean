import TowerBytes.ProofFileChecker
/-! nodeCheck: statement words, then proof bytes, through the program's run. If okN holds, an accepting run is a run of the verifier term on THAT statement. -/
namespace TowerProofs.ByteImages
open SlotProgramsModel TowerProofs.BlakeCipher
open Rows (D In Out)
def rdr (S : Array Q) (b : ByteArray) (o n : Nat) : Q := if o < 16 * S.size then S.getD (o / 16) 0 else rq b (o - 16 * S.size) n
/-- the input is the statement followed by the proof -/
def nodeCheck (R : Raw) (tv : Nat → List (List Q) → Q) (S : List Q) (b : ByteArray) : OP In Out Bool := if 16 * S.length + b.size = R.hd.getD 16 0 then gk R tv (rdr S.toArray b) else .ret false
variable (R : Raw) (VT : Array (Array Q)) (μ inv ix : Nat → Nat)
def ky (n : Nat) : Nat := if 52 ≤ n % 4096 then n % 4096 else n
def lc (x : Nat) : Nat := R.loc.getD x 0
def fm (f : Nat) : Fm := tr ((R.fw.getD f []).map fun t => (lc R t.1, μ t.2.1, t.2.2))
def slot (c : Nat) : D := match R.op[ix c]? with
  | some (.cl p [a, b, d, e, f, g] o) => if [a, b, d, e, f, g, o, o + 1, o + 2, o + 3].map (fun x => (decide (x < R.loc.size), lc R x)) = (List.range 10).map fun g => (true, c / 2 * 4096 + 2 * g + c % 2) then (cin R (fun _ => 0) p []).ct else ⟨0, 0, 0, 0⟩
  | _ => ⟨0, 0, 0, 0⟩
/-- the rows, claims and calls that the op list tests -/
def tb : Tb := ⟨6, VT, (Array.range (8 * R.P.ct.size)).map (slot R ix),
  (R.op.filterMap fun | .row p n _ _ => some (nrm ((List.range' p n).map fun i => (fm R μ (R.P.sa.getD i 0), fm R μ (R.P.sb.getD i 0))) (fm R μ (R.P.sc.getD p 0))) | _ => none).push ⟨[], []⟩,
  R.op.filterMap fun | .tb c x _ => let q := R.P.clm.getD c (0, 0, []); if x < R.loc.size then some (q.1, q.2.2.map fun f => (f.map (List.map fun p => nf (fm R μ (R.P.sx.getD p 0)))).getD [[(0, 1)]], pl (lc R x)) else none | _ => none⟩
def vOk (view : Array (Array Q)) : Bool := (List.range view.size).all fun v => μ v < 4096 ∧ VT.getD (μ v) #[] = view.getD v #[]
def opOk : Bool := ((List.range 128).all (fun i => (R.P.view.getD 0 #[]).getD i 0 = Q.of (2 ^ i)) && (μ 0 = 0 ∧ 0 < R.P.view.size ∧ R.hd.getD 7 0 ≤ 4096 ∧ R.hd.getD 12 0 ≤ 2 ^ 20) && vOk VT μ R.P.view && R.fw.all fun l => l.all fun t => t.1 < R.loc.size ∧ t.2.1 < R.P.view.size) &&
  ((List.range R.loc.size).all (fun x => inv (ky (lc R x)) = x) && (inv 52 = 0 ∧ R.fw.getD 0 [] = []) && seq R R.op.toList (mark (.replicate R.loc.size false) [0]) 1)
/-- the first n ops read whole words -/
def heads : List Op → Nat → Option (List Fm)
  | _, 0 => some []
  | .rd x 16 k :: l, n + 1 => if k = 0 ∧ x < R.loc.size then (heads l n).map (pl (lc R x) :: ·) else none
  | _, _ => none
def okN {σ} (A : Tb → Adv σ × σ) (ns : Nat) (t : List Fm → PG Fm) : Bool := opOk R VT μ inv && (heads R R.op.toList ns).any fun X => let τ := tb R VT μ ix; let a := A τ; (sym τ a.1 (t X) a.2).isSome
variable {R VT μ inv ix} {tv inp} {B : In × Out → Prop}
theorem Hold.mem {v} : ∀ {l i}, Hold R tv inp B v l i → ∀ o ∈ l, ∃ j, Hold R tv inp B v [o] j
  | [], _, _ => nofun
  | o :: l, i, h => List.forall_mem_cons.2 (by cases o <;> first | exact ⟨⟨i, h.1, trivial⟩, Hold.mem h.2⟩ | exact ⟨⟨i, trivial⟩, Hold.mem (l := l) h⟩)
theorem heads_ok {v w} (k : ∀ x < R.loc.size, w (lc R x) = v x) : ∀ n l i X, heads R l n = some X → Hold R tv inp B v l i → X.map (ev (atom VT w)) = (List.range' i n 16).map (inp · 16)
  | 0, l, _, _, e, _ => by cases l <;> cases e <;> rfl
  | n + 1, l, i, X, e, h => by
    unfold heads at e; split at e <;> first | cases e | skip
    · contradiction
    next u =>
    cases u
    obtain ⟨⟨rfl, c⟩, e'⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨Y, y, rfl⟩ := Option.map_eq_some_iff.1 e'
    rw [List.map_cons, heads_ok k n _ _ Y y h.2, ev_pl, k _ c, h.1, add_zero]; rfl
theorem nat_iv {ϖ a} (p : PG Q) : ∀ t, (nat ϖ p t).Runs (fun e => B e ∨ e.1.ct.a = 0) a → (nat ϖ p t).Runs B a := by
  have r : ∀ {x}, (OP.ret x).Runs (fun e => B e ∨ e.1.ct.a = 0) a → (OP.ret x).Runs B a := fun h => by cases h; exact .ret
  induction p with
  | ret => exact fun _ => r
  | op i k ih =>
    intro t h
    cases i
    case call => cases h with | ask m h => exact .ask (m.resolve_right (by simp [mkIn])) (ih _ _ h)
    case inp => rcases t with _ | _; exacts [r h, ih _ _ h]
    case mux => rcases t with _ | ⟨_, _ | _⟩; exacts [r h, r h, ih _ _ h]
    all_goals simp only [nat] at h ⊢; split at h <;> first | exact ih _ _ h | exact r h
theorem fm_ok {v w} (o : opOk R VT μ inv = true) (w1 : ∀ n, n % 4096 = 52 → w n = 1) (k : ∀ x < R.loc.size, w (lc R x) = v x) (f) : ev (atom VT w) (fm R μ f) = val R v f := by
  simp only [opOk, vOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, Array.all_eq_true_iff_forall_mem] at o
  obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, -⟩ := o
  have v0 : ∀ x, ap R.P.view 0 x = x := fun x => (Q.apl_congr x _ o1).trans (Q.apl_id x)
  have : ∀ t ∈ R.fw.getD f [], t.1 < R.loc.size ∧ t.2.1 < R.P.view.size := by
    rw [Array.getD_eq_getD_getElem?]; cases e : R.fw[f]?; simp; exact o4 _ (Array.mem_of_getElem? e)
  rw [fm, tr_ok (fun x => by have := (o3 0 o2.2.1).2; rw [o2.1] at this; rw [ap, this]; exact v0 x) w1 _ (List.forall_mem_map.2 fun t m => (o3 _ (this t m).2).1), val]
  generalize R.fw.getD f [] = l at this ⊢
  induction l with
  | nil => rfl
  | cons t l ih =>
    have a := this t (.head _)
    rw [List.map_cons, SlotProgramsModel.tsum, fsum, ih fun t m => this t (.tail _ m), k _ a.1, ap, (o3 _ a.2).2, vw]; split
    · next u => rw [u]; exact congrArg (_ * · + _) (v0 _)
    · rfl
theorem gk_ok (o : opOk R VT μ inv = true) (r : (gk R tv inp).Runs B true) : ∃ v w, (∀ x < R.loc.size, w (lc R x) = v x) ∧ Hold R tv inp B v R.op.toList 0 ∧ Ok (fun e => B e ∨ e.1.ct.a = 0) (tb R VT μ ix) tv (fun i => w (52 + i)) w := by
  have o' := o
  simp only [opOk, vOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, Array.all_eq_true_iff_forall_mem] at o
  obtain ⟨-, ⟨o5, o6⟩, o7⟩ := o
  obtain ⟨d, m, h⟩ := run_ok _ (fv := #[0]) o7 r
  have p := put_ok [(0, 1)] (w := .replicate R.loc.size 0) m ⟨by simp, fun x _ => by simp only [Array.getD_eq_getD_getElem?]; grind⟩
  obtain ⟨v, x, h⟩ := h p.1 fun v _ f l _ => by rw [show f = 0 from Nat.lt_one_iff.1 l, val, o6.2]; rfl
  have k : ∀ x < R.loc.size, v (inv (ky (lc R x))) = v x := fun x l => by rw [o5 x l]
  have f := fm_ok (w := fun n => v (inv (ky n))) o' (fun n e => by rw [ky, e, if_pos le_rfl, o6.1]; exact (p.2 v x).2 _ (.head _)) k
  refine ⟨v, fun n => v (inv (ky n)), k, h, fun r m => ?_, fun c m => ?_, fun c i a b => by simp only [ky]; rw [if_pos (by omega), if_pos (by omega)]; congr 2; omega, fun c d e => ?_⟩
  · obtain m | rfl := Array.mem_push.1 m; swap; rfl
    obtain ⟨o, m, e⟩ := Array.mem_filterMap.1 m
    obtain ⟨_, h⟩ := h.mem o (Array.mem_toList_iff.2 m)
    cases o <;> cases e
    rw [nrm_val rfl, ← h.1]; simp only [Row.v, rowv, tb, List.map_map, Function.comp_def, Prod.map, f]
  · obtain ⟨o, m, e⟩ := Array.mem_filterMap.1 m
    obtain ⟨_, h⟩ := h.mem o (Array.mem_toList_iff.2 m)
    cases o <;> first | cases e | skip
    obtain ⟨l, e⟩ := Option.ite_none_right_eq_some.1 e; cases e
    simp only [tb, ev_pl, k _ l, h.1, clv, List.map_map]; congr 2; funext o
    cases o <;> simp [ev_nf, f, ev, atom]
  · intro g z
    refine ⟨⟨d2 (g 6) (g 7), d2 (g 8) (g 9)⟩, ?_, by simp only [out4, z, d2, q2_eta]⟩
    have e : slot R ix c = d := by
      simp only [tb, show ctq 6 c = c by unfold ctq; omega, Array.getElem?_map, Option.map_eq_some_iff, Array.getElem?_range, Option.ite_none_right_eq_some] at e
      obtain ⟨_, ⟨-, e⟩, u⟩ := e; cases e; exact u
    unfold slot at e; split at e; split at e
    · next m u =>
      obtain ⟨_, ⟨y, b, q⟩, -⟩ := h.mem _ (Array.mem_toList_iff.2 (Array.mem_of_getElem? m))
      simp only [List.range_succ, List.range_zero, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, decide_eq_true_eq] at u
      simp only [cout, List.forall_mem_cons] at q
      obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, -⟩ := u
      simp only [z, g, ← u0.2, ← u1.2, ← u2.2, ← u3.2, ← u4.2, ← u5.2, ← u6.2, ← u7.2, ← u8.2, ← u9.2, k _ u0.1, k _ u1.1, k _ u2.1, k _ u3.1, k _ u4.1, k _ u5.1, k _ u6.1, k _ u7.1, k _ u8.1, k _ u9.1, q.1, q.2.1, q.2.2.1, q.2.2.2.1, ← e]
      simp only [show ∀ a b c d, d2 (q2 a b) (q2 c d) = ⟨a, b, c, d⟩ from fun _ _ _ _ => by simp only [d2, lo_q2, hi_q2]]; exact .inl b
    all_goals exact .inr (congrArg D.a e.symm)
theorem node_run {σ} {A : Tb → Adv σ × σ} {l : List Fm → PG Fm} {n : List Q → PG Q} (sim : ∀ f : Fm → Q, (∀ c, f (cst c) = cst c) → ∀ X, Sim f (l X) (n (X.map f))) {S b}
    (o : okN R VT μ inv ix A S.length l = true) (r : (nodeCheck R tv S b).Runs B true) : ∃ x p a, Rn B ⟨VT, tv, x⟩ (n S) p a := by
  simp only [okN, Bool.and_eq_true, Option.any_eq_true, Option.isSome_iff_exists] at o
  obtain ⟨o, X, e, a, s⟩ := o
  unfold nodeCheck at r; split at r; swap; cases r
  obtain ⟨v, w, k, h, O⟩ := gk_ok (ix := ix) o r
  have := sym_ok O (sim _ (fun c => by simp [cst, ev, atom]) X) _ a.1 a.2 s
  rw [show X.map (ev (atom (tb R VT μ ix).VT w)) = S from (heads_ok k _ _ _ _ e h).trans (List.ext_getElem (by simp) fun i _ u => by simp [rdr, u])] at this
  exact ⟨_, _, _, nat_iv _ _ this⟩
/-- the text of a last verifier over one format -/
def last {V} [Cst V] (c : Kid) (fd : Q × Q) (S : List V) : PG V := child c (cst fd.1, cst fd.2) [] S fun _ => .ret []
theorem node_acc {σ π n0} {N : NF π n0} {A : Tb → Adv σ × σ} {c fd S b x} (g : Regd N VT c) (e : c.fds = [fd]) (o : okN R VT μ inv ix A c.ns (last c fd) = true) (l : S.length = c.ns)
    (r : (nodeCheck R tv S b).Runs B true) : Acc B ⟨VT, tv, x⟩ N c [] S :=
  have ⟨_, _, _, h⟩ := node_run (n := last c fd) (fun f hf X => by rw [last, last, ← hf fd.1, ← hf fd.2]; exact child_sim hf c (_, _) [] X fun _ => .ret []) (l ▸ o) r
  have ⟨_, _, a, _⟩ := child_inv g (.inl ⟨e, rfl⟩) l h; a
#print axioms node_acc
end TowerProofs.ByteImages
