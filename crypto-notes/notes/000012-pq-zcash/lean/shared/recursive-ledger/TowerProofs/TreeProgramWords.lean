import TowerProofs.TreeProgramTexts
import TowerProofs.ProgramOracleProof
import TowerProofs.LeafLaneSound
import TowerProofs.Blake3EndStatement
/-! What a run of a tree program says about its public words. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace TowerProofs.SlotProgramsModel
open TowerProofs.Rows TowerProofs.BlakeCipher
section sim
variable {V W : Type} [Cst V] [Cst W] {f : V → W} (hf : ∀ c, f (cst c) = cst c)
theorem pick_map (w l) : ∀ n (s : List V), pick w l n (s.map f) = (pick w l n s).map f
  | 0, _ => rfl
  | n + 1, s => by rw [pick, pick, ← List.map_drop, pick_map w l n, List.map_append, List.map_take]
include hf
theorem h0_map (l : List V) : h0 (l.map f) = f (h0 l) := g0 hf l 0
theorem child_sim (c fd par S) {k k'} (h : ∀ x, Sim f (k x) (k' (x.map f))) : Sim f (child c fd par S k) (child c (f fd.1, f fd.2) (par.map f) (S.map f) k') := dig_sim hf _ _ fun d => by
  simpa only [Tr.map, Array.map_empty, List.map_cons, List.map_nil, List.map_toArray, List.map_drop] using interp_sim hf (κ := fun _ => k d) (κ' := fun _ => k' (d.map f)) (fun _ => h d) c.body (par.drop 1).toArray ⟨c.rank, true, fd, #[], S, d, [fd.1, fd.2], [], []⟩
theorem out2_sim (i a) {k k'} (h : Sim f k k') : Sim f (out2 i a k) (out2 i (a.map f) k') := .op' rfl fun x => .op' rfl fun y => by
  rw [h0_map hf, h0_map hf]; exact eq2_sim hf h a [h0 x, h0 y]
theorem com_sim (i) {k k'} (h : ∀ x, Sim f (k x) (k' (f x))) : Sim f (com i k) (com i k') := .op' rfl fun u => .op' rfl fun x =>
  .op' (by simp only [Ins.map, List.map_cons, List.map_nil, Prod.map, hf, h0_map hf]) fun _ => h0_map hf u ▸ h _
theorem sum2_sim (a b c) {k k'} (h : ∀ x, Sim f (k x) (k' (f x))) : Sim f (sum2 a b c k) (sum2 (f a) (f b) c k') := .op' rfl fun u => h0_map hf u ▸ h _
theorem m2_sim (a b) {k k'} (h : ∀ x, Sim f (k x) (k' (f x.1, f x.2))) : Sim f (m2 a b k) (m2 (f a.1, f a.2) (f b.1, f b.2) k') := .op' rfl fun t => sum2_sim hf _ _ _ fun s =>
  .op' (by simp only [Ins.map, List.map_cons, List.map_nil, Prod.map, hf, h0_map hf]) fun x => .op' (by simp only [Ins.map, List.map_cons, List.map_nil, Prod.map, hf]) fun y => by
    rw [h0_map hf, h0_map hf]; exact h (_, _)
theorem bitv_sim (bv b i) {k k'} (h : ∀ x, Sim f (k x) (k' (f x))) : Sim f (bitv bv b i k) (bitv bv (b.map f) i k') :=
  .op' (by simp only [Ins.map, List.map_cons, List.map_nil, g0 hf]) fun t => h0_map hf t ▸ h _
theorem obit_sim (bv nb b i) {k k'} (h : ∀ x, Sim f (k x) (k' (f x))) : Sim f (obit bv nb b i k) (obit bv nb (b.map f) i k') := by
  cases nb
  · have := h (cst 1); rwa [hf] at this
  · exact bitv_sim hf _ _ _ h
theorem lists_sim (r ns n) {k k'} (h : ∀ x y, Sim f (k x y) (k' (x.map f) (y.map f))) : ∀ m d s, Sim f (lists r ns n m d s k) (lists r ns n m (d.map f) (s.map f) k')
  | 0, _, _ => h ..
  | m + 1, d, s => inps_sim (fun t => dig_sim hf _ t fun x => by simpa only [List.map_append, List.map_take] using lists_sim r ns n h m (d ++ x) (s ++ t.take (2 * n))) _ []
theorem fpr_sim (bv nb w g b) {k k'} (h : ∀ x, Sim f (k x) (k' (f x.1, f x.2))) : ∀ n i s a, Sim f (fpr bv nb w g b n i s a k) (fpr bv nb w (f g.1, f g.2) (b.map f) n i (s.map f) (f a.1, f a.2) k')
  | 0, _, _, _ => h _
  | n + 1, i, s, a => by
    rw [fpr, fpr]; refine obit_sim hf _ _ _ _ fun t => ?_
    rw [← List.map_tail, ← List.map_drop, h0_map hf, h0_map hf, ← hf 0]
    refine sum2_sim hf _ _ _ fun u => ?_
    refine sum2_sim hf _ _ _ fun v => .op' rfl fun x => .op' rfl fun y => ?_
    rw [h0_map hf, h0_map hf]; refine sum2_sim hf _ _ _ fun x => ?_
    refine m2_sim hf a (x, h0 y) fun a => ?_
    exact fpr_sim bv nb w g b h n _ _ a
theorem cut_sim (bv g n s d o) : Sim f (cut bv g n s d o) (cut bv (f g.1, f g.2) n (s.map f) (d.map f) o) := by
  rw [cut, cut, ← hf, ← hf]
  exact inps_sim (fun b => List.map_append ▸ dig_sim hf _ (d ++ b) fun c => out2_sim hf _ _ (fpr_sim hf _ _ _ _ _ (fun a => out2_sim hf _ [a.1, a.2] (.ret [])) _ _ _ (_, _))) _ []
theorem hot_sim (bv w) {k k'} (h : ∀ s x, Sim f (k s x) (k' (f s) (f x.1, f x.2))) : ∀ l i s a, Sim f (hot bv w l i s a k) (hot bv (f w) l i (f s) (f a.1, f a.2) k')
  | [], _, _, _ => h ..
  | q :: l, i, s, a => by
    rw [hot, hot, ← hf 0]; refine bitv_sim hf _ [w] _ fun t => .op' rfl fun _ => ?_
    refine sum2_sim hf _ _ _ fun s => .op' rfl fun x => .op' rfl fun y => ?_
    rw [h0_map hf, h0_map hf]; exact hot_sim bv w h l _ s (_, _)
theorem bits_sim (bv w) {k k'} (h : ∀ x, Sim f (k x) (k' (x.map f))) : ∀ n i a, Sim f (bits bv w n i a k) (bits bv (f w) n i (a.map f) k')
  | 0, _, _ => h _
  | n + 1, i, a => by
    rw [bits, bits]; refine bitv_sim hf _ [w] _ fun t => ?_
    simpa only [List.map_append, List.map_singleton] using bits_sim bv w h n (i + 1) (a ++ [t])
theorem fmt_sim (bv c) {k k'} (h : ∀ x p, Sim f (k x p) (k' (f x.1, f x.2) (p.map f))) : Sim f (fmt bv c k) (fmt bv c k') := by
  unfold fmt; split
  · rw [← hf, ← hf]; exact h (_, _) []
  · refine .op' rfl fun w => ?_
    rw [h0_map hf, ← hf 0, ← hf 1]
    refine hot_sim hf _ _ (fun s a => .op' rfl fun _ => .op' rfl fun x => .op' rfl fun y => ?_) _ _ _ (_, _)
    rw [h0_map hf, h0_map hf]; exact bits_sim hf _ _ (h (_, _)) _ _ [_, _, _]
theorem optD_sim (z r w) {k k'} (h : Sim f (k ()) (k' ())) : Sim f (optD z r w k) (optD z r (w.map f) k') := by
  cases z; exacts [h, dig_sim hf _ _ fun d => out2_sim hf _ d h]
theorem kid2_sim (bv c S) {k k'} (h : Sim f (k ()) (k' ())) : Sim f (kid2 bv c S k) (kid2 bv c (S.map f) k') := by
  cases c; exact h
  rw [kid2, kid2]
  refine fmt_sim hf _ _ fun fd par => ?_
  exact child_sim hf _ fd par _ fun _ => h
theorem salted_sim (z x) {k k'} (h : ∀ x, Sim f (k x) (k' (x.map f))) : Sim f (salted z x k) (salted z (x.map f) k') := by
  cases z; exacts [h x, inps_sim (fun t => List.map_append ▸ dig_sim hf _ (x ++ t) h) _ []]
theorem seal_sim (K t x i) {k k'} (h : ∀ x, Sim f (k x) (k' (f x))) : Sim f (sealK K t x i k) (sealK (K.map f) (t.map f) (x.map f) i k') := by
  rw [sealK, sealK, ← List.map_drop, ← List.map_drop, ← List.map_drop, h0_map hf, h0_map hf, List.zip_map, ← List.map_tail, ← List.map_take, ← hf 0]
  refine sum2_sim hf _ _ _ fun c => .op' rfl fun a => ?_
  rw [h0_map hf]; refine sum2_sim hf _ _ _ fun c => .op' rfl fun o => ?_
  rw [h0_map hf]; exact h _
theorem childS_sim (c fd par S) {k k'} (h : ∀ x y, Sim f (k x y) (k' (x.map f) (y.map f))) : Sim f (childS c fd par S k) (childS c (f fd.1, f fd.2) (par.map f) (S.map f) k') := dig_sim hf _ _ fun d => by
  simpa only [Tr.map, Array.map_empty, List.map_cons, List.map_nil, List.map_toArray, List.map_drop] using interp_sim hf (κ := fun s => k d s.toList) (κ' := fun s => k' (d.map f) s.toList) (fun s => by rw [Array.toList_map]; exact h d s.toList) c.body (par.drop 1).toArray ⟨c.rank, true, fd, #[], S, d, [fd.1, fd.2], [], []⟩
theorem own1_sim (z a b g q) {k k'} (h : ∀ x, Sim f (k x) (k' (f x))) : Sim f (own1 z a b g q k) (own1 z (f a) (f b) (f g) q k') := by
  rw [own1, own1, ← hf 0]; refine .op' (by cases z <;> rfl) fun x => ?_
  rw [h0_map hf]; exact .op' rfl fun y => h0_map hf y ▸ h _
theorem less_sim (bv e s) {k k'} (h : ∀ x, Sim f (k x) (k' (f x))) : ∀ n i t, Sim f (less bv e s n i t k) (less bv (f e) (f s) n i (f t) k')
  | 0, _, _ => h _
  | n + 1, i, t => by
    rw [less, less]; refine bitv_sim hf _ [e] _ fun a => ?_
    refine bitv_sim hf _ [s] _ fun b => ?_
    refine sum2_sim hf _ _ _ fun u => ?_
    refine sum2_sim hf _ _ _ fun v => .op' rfl fun t => ?_
    rw [h0_map hf]; exact less_sim bv e s h n _ _
theorem jn_sim (t b x y) {k k'} (h : ∀ x, Sim f (k x) (k' (f x))) : Sim f (jn t b x y k) (jn (f t) (f b) (f x) (f y) k') := by
  rw [jn, jn, ← hf 0]; refine sum2_sim hf _ _ _ fun u => .op' rfl fun _ => ?_
  refine sum2_sim hf _ _ _ fun u => .op' rfl fun o => ?_
  rw [h0_map hf]; exact h _
theorem joins_sim (bv w) {k k'} (h : ∀ x, Sim f (k x) (k' (f x.1, f x.2))) : ∀ n i s b, Sim f (joins bv w n i s b k) (joins bv (f w) n i (s.map f) (f b.1, f b.2) k')
  | 0, _, _, _ => h _
  | n + 1, i, s, b => by
    rw [joins, joins]; simp only [← List.map_drop, ← List.map_tail, h0_map hf]; refine bitv_sim hf _ [w] _ fun t => ?_
    refine jn_sim hf _ _ _ _ fun u => ?_
    refine jn_sim hf _ _ _ _ fun v => ?_
    exact joins_sim bv w h n _ _ (u, v)
theorem depth_sim (bv z d) {k k'} (h : ∀ x, Sim f (k x) (k' (x.map f))) : Sim f (depth bv z d k) (depth bv z (f d) k') := by
  cases z; exact h []
  refine .op' rfl fun s => .op' rfl fun e => ?_
  rw [h0_map hf, h0_map hf, ← hf 0, ← hf 1]; exact less_sim hf _ _ _ (fun t => .op' rfl fun _ => h [_]) _ _ _
theorem top_pg_sim (bv) (t : Top) : Sim f (t.pg bv) (t.pg bv) := by
  cases t <;> rw [Top.pg, Top.pg]
  · refine fmt_sim hf _ _ fun fd par => inps_sim (fun S => childS_sim hf _ fd par S fun d t => inps_sim (fun x => ?_) _ []) _ []
    rw [← List.map_tail, h0_map hf, h0_map hf, show [f (h0 t), f (h0 t.tail)] = [h0 t, h0 t.tail].map f from rfl, ← List.map_append]
    exact dig_sim hf _ _ fun s => out2_sim hf _ x (List.map_append ▸ dig_sim hf _ (x ++ s) fun y => out2_sim hf _ y (.ret []))
  · next c n z =>
    refine .op' rfl fun w => ?_
    rw [h0_map hf]; refine com_sim hf _ fun g => ?_
    refine com_sim hf _ fun h => ?_
    refine bitv_sim hf _ [_] _ fun b0 => ?_
    refine bitv_sim hf _ [_] _ fun b1 => ?_
    refine sum2_sim hf _ _ _ fun _ => .op' rfl fun _ => ?_
    refine own1_sim hf _ _ _ _ _ fun x => ?_
    refine own1_sim hf _ _ _ _ _ fun y => .op' rfl fun x => .op' rfl fun y => ?_
    refine com_sim hf _ fun d => ?_
    refine depth_sim hf _ _ _ fun e => inps_sim (fun S => .op' rfl fun v => ?_) _ []
    simp only [← List.map_drop, ← List.map_tail, ← List.map_take, h0_map hf]
    refine joins_sim hf _ _ (fun b => out2_sim hf _ _ (out2_sim hf _ [b.1, b.2] ?_)) _ _ _ (_, _)
    rw [show (if z then [f g, f h] else []) = (if z then [g, h] else []).map f by cases z <;> rfl, ← List.map_append, ← List.map_append]
    exact child_sim hf c (_, _) [_, _, _, _, _] _ fun _ => .ret []
  · refine fmt_sim hf _ _ fun fd par => ?_
    exact inps_sim (fun S => child_sim hf _ fd par S fun d => out2_sim hf _ d (.ret [])) _ []
  · refine fmt_sim hf _ _ fun fd par => ?_
    refine com_sim hf _ fun g => ?_
    refine com_sim hf _ fun h => ?_
    exact inps_sim (fun S => child_sim hf _ fd par S fun d => cut_sim hf bv (g, h) _ S d 3) _ []
  · refine com_sim hf _ fun g => ?_
    refine com_sim hf _ fun h => ?_
    exact inps_sim (fun S => dig_sim hf _ S fun d => out2_sim hf _ d (cut_sim hf bv (g, h) _ S d 5)) _ []
  · refine com_sim hf _ fun g => ?_
    refine com_sim hf _ fun h => ?_
    exact lists_sim hf _ _ _ (fun d S => inps_sim (fun d => dig_sim hf _ d fun d => out2_sim hf _ d (cut_sim hf bv (g, h) _ S d 5)) _ d) _ [] []
  · next c n =>
    refine fmt_sim hf _ _ fun fd par => ?_
    refine com_sim hf _ fun g => ?_
    refine com_sim hf _ fun h => ?_
    refine inps_sim (fun S => child_sim hf c fd par (g :: h :: S) fun _ => inps_sim (fun b => ?_) _ []) _ []
    rw [← hf 0, ← hf 1, ← List.map_drop]
    refine fpr_sim hf _ _ _ (_, _) b (fun p => ?_) n 0 _ (_, _)
    simp only [pick_map, ← List.map_take, List.length_map, ← List.map_replicate, ← List.map_append]
    refine dig_sim hf _ _ fun x => inps_sim (fun t => inps_sim (fun K => ?_) _ []) _ []
    refine seal_sim hf _ _ _ _ fun u => ?_
    refine seal_sim hf _ _ _ _ fun v => dig_sim hf _ (u :: v :: t) fun y => ?_
    simp only [← List.map_drop, ← List.map_take]
    exact out2_sim hf _ y (out2_sim hf _ [p.1, p.2] (out2_sim hf _ _ (out2_sim hf _ _ (out2_sim hf _ _ (out2_sim hf _ _ (.ret []))))))
  · next c n w tw z c2 salt =>
    refine fmt_sim hf _ _ fun fd par => ?_
    refine com_sim hf _ fun g => ?_
    refine com_sim hf _ fun h => ?_
    refine inps_sim (fun S => child_sim hf c fd par (g :: h :: S) fun _ => inps_sim (fun b => ?_) _ []) _ []
    rw [← hf 0, ← hf 1, ← List.map_drop]
    refine fpr_sim hf _ _ _ (_, _) b (fun p => ?_) n 0 _ (_, _)
    simp only [← List.map_drop, pick_map, ← List.map_take, List.length_map, ← List.map_replicate, ← List.map_append]
    refine optD_sim hf _ _ _ (kid2_sim hf _ _ _ ?_)
    refine dig_sim hf _ _ fun x => ?_
    exact salted_sim hf _ x fun x => out2_sim hf _ x (out2_sim hf _ [p.1, p.2] (.ret []))
end sim
def Top.term (bv : Nat → Nat) (t : Top) : Term := ⟨t.pg bv, t.pg bv, fun _ h => top_pg_sim h bv t⟩
/-! GF(2^256) = Q[Z]/(Z^2 + Z + X^121) -/
def trc : Nat → BitVec 128 → BitVec 128
  | 0, _ => 0#128
  | n + 1, a => a ^^^ trc n (Q.kmul a a)
theorem trc_eq : ∀ n a r, Q.iK a = r ^ 2 + r → Q.iK (trc n a) = r ^ 2 ^ n + r
  | 0, _, _, _ => by rw [trc, Q.iK_zero]; grind
  | n + 1, a, r, h => by rw [trc, Q.iK_xor, trc_eq n _ (r ^ 2) (by rw [Q.iK_mul, h]; grind), h, ← pow_mul, ← pow_succ']; grind
instance : _root_.Fact (∀ r : Q, r ^ 2 ≠ Q.of (2 ^ 121) + 1 * r) := ⟨fun r h => by
  have := trc_eq 128 (Q.of (2 ^ 121)) (Q.iK r) (by rw [pow_two, ← Q.i_mul, ← Q.i_add, ← pow_two, h]; exact congrArg Q.iK (show Q.of (2 ^ 121) = Q.of (2 ^ 121) + 1 * r + r by grind))
  rw [show trc 128 (Q.of (2 ^ 121)) = 1#128 by decide +kernel, Q.iK_one, Q.K_frob] at this; grind⟩
abbrev F2 := QuadraticAlgebra Q (Q.of (2 ^ 121)) 1
example : Field F2 := inferInstance
def φ (a : Q × Q) : F2 := ⟨a.1, a.2⟩
/-- d = dig(w; r), computed inside the log -/
def Dig (B : In × Out → Prop) (r : Nat) (w d : List Q) : Prop := d.length = 2 ∧ (digP (ctr r 6 0) (((fl w).length + 7) / 8) (ivD w.length) (fl w)).Runs B (dq d) ∧ 0 < w.length ∧ w.length ≤ 65536 ∧ r < 65536
variable {B : In × Out → Prop} {ϖ : Par} {π : BlakeCipher.Par} {n0 : Nat} {N : NF π n0}
theorem chain_run {t k p a} : ∀ n i l cv, cv.length = 2 → Rn B ϖ (chain (fun _ => t) n i l cv k) p a → ∃ d, d.length = 2 ∧ (digP t n (dq cv) (fl l)).Runs B (dq d) ∧ Rn B ϖ (k d) p a
  | 0, _, _, cv, e, h => ⟨cv, e, .ret, h⟩
  | n + 1, i, l, cv, _, h => by
    obtain ⟨y, m, h⟩ := call_inv h
    obtain ⟨d, e, r, h⟩ := chain_run n _ _ _ rfl h
    rw [dq_out] at r
    have z : ∀ l : List Q, D.of ((fl l).getD · 0) 0 = d2 ((l.take 4).getD 0 0) ((l.take 4).getD 1 0) ∧ D.of ((fl l).getD · 0) 4 = d2 ((l.take 4).getD 2 0) ((l.take 4).getD 3 0) := fun l => by
      have a : BitVec.extractLsb' 0 64 (0 : Q) = 0 := by decide
      have b : BitVec.extractLsb' 64 64 (0 : Q) = 0 := by decide
      match l with
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ => simp only [d2, List.take, List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, a, b]; exact ⟨rfl, rfl⟩
    refine ⟨d, e, .ask (y := y) ?_ ?_, h⟩
    · rw [(z l).1, (z l).2]; exact m
    · match l with
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ => exact r
theorem dig_run {r w k p a} (h : Rn B ϖ (dig r w k) p a) : ∃ d, Dig B r w d ∧ Rn B ϖ (k d) p a := by
  rw [dig] at h; split at h
  · obtain ⟨d, e, r, h⟩ := chain_run (t := ctr r 6 0) ((w.length + 3) / 4) 0 w [_, _] rfl h
    exact ⟨d, ⟨e, by rw [fl_len, show (2 * w.length + 7) / 8 = (w.length + 3) / 4 by omega]; exact r, ‹_›⟩, h⟩
  · simp only [Rn, nat, arith, dotV, cst, id, one_ne_zero, if_false] at h; cases h
/-- every format that the child serves is registered, with this layout -/
def Regd (N : NF π n0) (VT : Array (Array Q)) (c : Kid) : Prop := Std π c.rank ∧ ivD c.ns ∈ π.C0 ∧ 0 < c.ns ∧ after c.body = [] ∧ c.fds.length ≤ 128 ∧ ∀ fd ∈ c.fds, ∃ f kk, N.fd f = d2 fd.1 fd.2 ∧
  (∀ rd j, π.key (N.kx f rd j) = d2 fd.1 (fd.2 + kk rd j)) ∧ okH (N.ro f) (N.tbl f) kk n0 c.rank c.body 0 0 [] 0 false = true ∧ Tgd N f fd ∧ ∃ G C, Tag.tagK VT c.fds c.ns c.body G C = true
def Sel (c : Kid) (fd : Q × Q) (par : List Q) : Prop := c.fds = [fd] ∧ par = [] ∨ c.fds.length ≠ 1 ∧ ∃ w i, c.fds[i]? = some fd ∧ par = [w, fd.1, fd.2] ++ (List.range' 0 c.fds.length).map (fun j => if j = i then 1 else 0) ∧ ∀ j < c.fds.length, w.bit j = decide (j = i)
variable (B ϖ N)
/-- the child's tree accepts on the statement S, in one of its formats -/
def Acc (c : Kid) (par S : List Q) : Prop := ∃ fd f b, Sel c fd par ∧ N.fd f = d2 fd.1 fd.2 ∧ Ex B N f (iop ϖ.VT ϖ.tv c.ns c.body (par.drop 1).toArray 0 []) (N.fd f) [] 0 [] [] (S, b)
def fpv (nb : Bool) (w : Nat) (g : Q × Q) (b : List Q) : Nat → Nat → List Q → F2
  | 0, _, _ => 1
  | n + 1, i, s => (if nb → (b.getD (i / 128) 0).bit (i % 128) then φ g + φ (h0 s, h0 s.tail) else 1) * fpv nb w g b n (i + 1) (s.drop w)
def sv (K t x : List Q) (i : Nat) : Q := dotV (h0 (x.drop i) + h0 (K.drop (6 + i)) + 0) ((K.drop i).zip t)
def lo32 (x : Q) : Nat := BitVec.toNat x % 2 ^ 32
def JQ : Nat → List Q → Q × Q → Q × Q → Prop
  | 0, _, b, e => e = b
  | n + 1, s, b, e => JQ n (s.drop 4) b e ∨ b = (h0 s, h0 s.tail) ∧ JQ n (s.drop 4) (h0 (s.drop 2), h0 (s.drop 2).tail) e
def pb (i : Nat) : List Q := [ϖ.x i, ϖ.x (i + 1)]
def Cut (n : Nat) (S d : List Q) (o : Nat) : Prop := ∃ b, b.length = (n + 127) / 128 ∧ Dig B 256 (d ++ b) (pb ϖ o) ∧ φ (ϖ.x (o + 2), ϖ.x (o + 3)) = fpv true 2 (ϖ.x 1, ϖ.x 2) b n 0 S
/-- the meaning of one client -/
def Top.Sem : Top → Prop
  | .C c => ∃ par S d a b s, S.length = c.ns ∧ Acc B ϖ N c par S ∧ Dig B c.rank S d ∧ Dig B 1536 (d ++ [a, b]) s ∧ Dig B 1537 (pb ϖ 1 ++ s) (pb ϖ 3)
  | .H c n self => ∃ w e S, S.length = 4 * (n + 1) ∧ S.take 2 = pb ϖ 4 ∧ JQ n (S.drop 4) (h0 (S.drop 2), h0 (S.drop 2).tail) (ϖ.x 6, ϖ.x 7) ∧ (self → lo32 e < lo32 (ϖ.x 3)) ∧
      ((self → Q.bit w 1 → c.fds[1]? = some (ϖ.x 1, ϖ.x 2)) → ∃ par, Acc B ϖ N c (w :: par) ((if self then pb ϖ 1 ++ [e] else []) ++ S))
  | .m c => ∃ par S, S.length = c.ns ∧ Acc B ϖ N c par S ∧ Dig B c.rank S (pb ϖ 1)
  | .x c n => ∃ par S d, S.length = c.ns ∧ Acc B ϖ N c par S ∧ Dig B c.rank S d ∧ Cut B ϖ n S d 3
  | .s r ns n => ∃ S, S.length = ns ∧ Dig B r S (pb ϖ 3) ∧ Cut B ϖ n S (pb ϖ 3) 5
  | .S r ns n => ∃ (L : List (List Q × List Q)) (e : List Q), L.length = 15 ∧ (∀ x ∈ L, x.1.length = ns ∧ Dig B r x.1 x.2) ∧ e.length = 2 ∧ Dig B 2 (L.flatMap (·.2) ++ e) (pb ϖ 3) ∧
      Cut B ϖ (15 * n) (L.flatMap (·.1.take (2 * n))) (pb ϖ 3) 5
  | .v c n => ∃ par S b d t, S.length = c.ns - 2 ∧ Acc B ϖ N c par (pb ϖ 1 ++ S) ∧ b.length = (if n = 1 then 0 else (n + 127) / 128) ∧
      Dig B (256 + c.rank) (b ++ List.replicate (b.length % 2) 0 ++ pick 4 2 n S ++ par.take 1) d ∧ t.length = 5 ∧
      Dig B 512 (sv ((List.range' 7 8).map ϖ.x) t d 0 :: sv ((List.range' 7 8).map ϖ.x) t d 1 :: t) (pb ϖ 3) ∧ φ (ϖ.x 5, ϖ.x 6) = fpv (n ≠ 1) 4 (0, 0) b n 0 (S.drop 2)
  | .y c n w tw z c2 salt => ∃ par S b d, S.length = c.ns - 2 ∧ Acc B ϖ N c par (pb ϖ 1 ++ S) ∧ b.length = (if n = 1 then 0 else (n + 127) / 128) ∧
      (z → Dig B (c.rank - 15) (pick (w + 4 + tw) w n S) (pb ϖ 3)) ∧ (∀ c' ∈ c2, ∃ par, Acc B ϖ N c' par (pick (w + 4 + tw) w n S)) ∧
      Dig B (256 + c.rank) (b ++ List.replicate (b.length % 2) 0 ++ pick (w + 4 + tw) 2 n (S.drop w) ++ par.take 1) d ∧
      (if salt then ∃ t, t.length = 2 ∧ Dig B 512 (d ++ t) (pb ϖ (3 + 2 * z.toNat)) else d = pb ϖ (3 + 2 * z.toNat)) ∧
      φ (ϖ.x (3 + 2 * z.toNat + 2), ϖ.x (3 + 2 * z.toNat + 3)) = fpv (n ≠ 1) (w + 4 + tw) (0, 0) b n 0 (S.drop (w + 2))
def Top.Ok (VT : Array (Array Q)) : Top → Prop
  | .m c | .x c _ | .C c => Regd N VT c
  | .H c n self => Regd N VT c ∧ n < 127 ∧ c.ns = 3 * self.toNat + 4 * (n + 1) ∧ ∃ q u, c.fds = [q, u] ∧ (self = false → u = q)
  | .s .. | .S .. => True
  | .v c _ => Regd N VT c ∧ 2 ≤ c.ns
  | .y c n w tw _ c2 _ => Regd N VT c ∧ c.ns = 2 + n * (w + 4 + tw) ∧ ∀ c' ∈ c2, Regd N VT c' ∧ c'.ns = n * w
variable {B ϖ N}
theorem childS_inv {c fd par S k p a} (R : Regd N ϖ.VT c) (s : Sel c fd par) (l : S.length = c.ns) (h : Rn B ϖ (childS c fd par S k) p a) :
    ∃ d t p', Acc B ϖ N c par S ∧ Dig B c.rank S d ∧ Rn B ϖ (k d t) p' a := by
  obtain ⟨d, g, h⟩ := dig_run h
  obtain ⟨r1, r2, r3, r4, -, r⟩ := R
  obtain ⟨f, kk, e, hk, o, ht, G, C, tg⟩ := r fd (s.elim (fun x => by simp [x.1]) fun ⟨_, _, _, x, _⟩ => List.mem_of_getElem? x)
  obtain ⟨z, t, x, -, y⟩ := dig_res r1.d (fl S) (by rw [fl_len]; omega) (l ▸ r2) g.2.1
  have u : (toQ ((halves (z :: t)).flatMap D.l)).take S.length = S := by
    rw [y, ← List.take_append_drop (fl S).length (List.map _ _), show List.take (fl S).length _ = fl S from List.ext_getElem (by simp; omega) fun i a b => by simp [List.getD, b], toQ_fl, List.take_left]
  obtain ⟨b, s', p, x, h⟩ := body_ex r1 hk ht c.body _ ⟨_, true, fd, #[], S, d, _, [], []⟩ _ 0 [] false [] G (l ▸ Tag.tagK_ok tg (s.imp (fun x => ⟨x.1, by rw [x.2]; rfl⟩) fun ⟨n, _, _, _, x, _⟩ => ⟨n, _, by rw [x]; rfl, by simp⟩)) o ⟨rfl, rfl⟩ g.1 ⟨_, x, rfl⟩ u nofun h
  rw [r4] at h
  exact ⟨d, _, p, ⟨fd, f, b, s, e, by rw [e, ← l]; exact x⟩, g, h⟩
theorem child_inv {c fd par S k p a} (R : Regd N ϖ.VT c) (s : Sel c fd par) (l : S.length = c.ns) (h : Rn B ϖ (child c fd par S k) p a) :
    ∃ d p', Acc B ϖ N c par S ∧ Dig B c.rank S d ∧ Rn B ϖ (k d) p' a := have ⟨d, _, p, x⟩ := childS_inv (k := fun d _ => k d) R s l h; ⟨d, p, x⟩
theorem out2_inv {i x k p a} (l : x.length = 2) (h : Rn B ϖ (out2 i x k) p a) : x = pb ϖ i ∧ Rn B ϖ k p a := by
  obtain ⟨u, h⟩ := enf_inv (x := x.getD 0 0) (y := ϖ.x i) h
  obtain ⟨v, h⟩ := enf_inv (x := x.getD 1 0) (y := ϖ.x (i + 1)) h
  refine ⟨?_, h⟩
  match x, l, u, v with | [_, _], _, u, v => rw [pb, ← u, ← v]; rfl
theorem com_inv {i k p a} (h : Rn B ϖ (com i k) p a) : ∃ p', Rn B ϖ (k (ϖ.x i)) p' a :=
  have ⟨u, p, h⟩ := inp_inv h; have ⟨e, h⟩ := enf_inv (x := u) (y := ϖ.x i) h; ⟨p, e ▸ h⟩
theorem sum2_inv {x y c k p a} (h : Rn B ϖ (sum2 x y c k) p a) : Rn B ϖ (k (x + y + c)) p a := (show 1 * x + (1 * y + c) = x + y + c by ring) ▸ h
theorem dot_inv {ps c k p a} (h : Rn B ϖ (.op (.dot ps c) k) p a) : Rn B ϖ (k [dotV c ps]) p a := h
theorem enf0 {c k p a} (h : Rn B ϖ (.op (.enf [] c) k) p a) : Rn B ϖ (k []) p a := by
  simp only [Rn, nat, arith] at h; by_cases q : dotV c [] = 0
  · rwa [if_pos q] at h
  · rw [if_neg q] at h; cases h
theorem seal_inv {K t x i k p a} (h : Rn B ϖ (sealK K t x i k) p a) : Rn B ϖ (k (sv K t x i)) p a := by
  rw [sealK] at h; have h := dot_inv (sum2_inv h); have h := dot_inv (sum2_inv h)
  have : ∀ (c : Q) ps, h0 [dotV (c + h0 [dotV (cst 0) (List.tail ps)] + 0) (ps.take 1)] = dotV c ps := fun c ps => by
    cases ps with
    | nil => exact (add_zero _).trans (add_zero _)
    | cons y l => show y.1 * y.2 + (c + dotV 0 l + 0) = y.1 * y.2 + dotV c l; rw [add_zero, ← dotV_add, add_zero]
  rw [sv, ← this]; exact h
theorem m2_inv {x y k p a} (h : Rn B ϖ (m2 x y k) p a) : ∃ r, φ r = φ x * φ y ∧ Rn B ϖ (k r) p a :=
  ⟨(x.1 * y.1 + (x.2 * (Q.of (2 ^ 121) * y.2 + 0) + 0), x.1 * y.2 + (x.2 * (1 * y.1 + (1 * y.2 + 0)) + 0)), by ext <;> simp [φ] <;> ring, h⟩
theorem lists_inv {r ns n k a} : ∀ m d s p, Rn B ϖ (lists r ns n m d s k) p a → ∃ (L : List (List Q × List Q)) (p : _), L.length = m ∧ (∀ x ∈ L, x.1.length = ns ∧ Dig B r x.1 x.2) ∧
    Rn B ϖ (k (d ++ L.flatMap (·.2)) (s ++ L.flatMap (·.1.take (2 * n)))) p a
  | 0, _, _, p, h => ⟨[], p, rfl, nofun, by simpa [lists] using h⟩
  | m + 1, d, s, p, h => by
    obtain ⟨t, p, l, h⟩ := inps_inv _ _ _ h
    obtain ⟨x, y, h⟩ := dig_run h
    obtain ⟨L, p, u, v, h⟩ := lists_inv m _ _ _ h
    exact ⟨(t, x) :: L, p, by simp [u], List.forall_mem_cons.2 ⟨⟨l, y⟩, v⟩, by simpa using h⟩
theorem pick_len {α} {w l} (h : l ≤ w) : ∀ n (s : List α), s.length = n * w → (pick w l n s).length = n * l
  | 0, _, _ => by simp [pick]
  | n + 1, s, e => by rw [Nat.succ_mul] at e ⊢; rw [pick, List.length_append, pick_len h n _ (by simp; omega), List.length_take]; omega
variable {bv} (hb : bitOk ϖ.VT bv = true)
include hb
theorem bitv_inv {b i k p a} (h : Rn B ϖ (bitv bv b i k) p a) : Rn B ϖ (k (if (b.getD (i / 128) 0).bit (i % 128) then 1 else 0)) p a := by
  simp only [bitOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hb
  have j := Nat.mod_lt i (show 0 < 128 by omega)
  have : 1 * vw ϖ.VT (bv (i % 128)) (b.getD (i / 128) 0) + 0 = if (b.getD (i / 128) 0).bit (i % 128) then 1 else 0 := by
    rw [one_mul, add_zero, vw, if_neg (hb _ j).1]
    refine (Q.apl_congr _ _ (hb _ j).2).trans ((apl_sum ..).trans ?_)
    rw [Finset.sum_eq_single (i % 128) (fun i _ n => by simp [n]) fun n => absurd (Finset.mem_range.2 j) n, if_pos rfl]
  exact this ▸ h
theorem obit_inv {nb b i k p a} (h : Rn B ϖ (obit bv nb b i k) p a) : Rn B ϖ (k (if nb then if (b.getD (i / 128) 0).bit (i % 128) then 1 else 0 else 1)) p a := by
  cases nb; exacts [h, bitv_inv hb h]
theorem fpr_inv {nb w g b k p a} : ∀ n i s x, Rn B ϖ (fpr bv nb w g b n i s x k) p a → ∃ r, φ r = φ x * fpv nb w g b n i s ∧ Rn B ϖ (k r) p a
  | 0, _, _, x, h => ⟨x, (mul_one _).symm, h⟩
  | n + 1, i, s, x, h => by
    rw [fpr] at h
    have h := obit_inv hb h
    have h := sum2_inv h
    have h := sum2_inv h
    have h := dot_inv h
    have h := dot_inv h
    have h := sum2_inv h
    obtain ⟨y, e, h⟩ := m2_inv h
    obtain ⟨r, u, h⟩ := fpr_inv n _ _ _ h
    refine ⟨r, ?_, h⟩
    rw [u, e, fpv, mul_assoc]; congr 2
    cases nb <;> cases (b.getD (i / 128) 0).bit (i % 128) <;> ext <;> simp [φ, h0, dotV, cst, add_assoc, CharTwo.add_self_eq_zero] <;> rfl
theorem cut_inv {n S d o p a} (h : Rn B ϖ (cut bv (ϖ.x 1, ϖ.x 2) n S d o) p a) : Cut B ϖ n S d o := by
  obtain ⟨b, p, l, h⟩ := inps_inv _ _ _ h
  obtain ⟨c, g, h⟩ := dig_run h
  obtain ⟨q, h⟩ := out2_inv g.1 h
  rw [q] at g
  obtain ⟨r, e, h⟩ := fpr_inv hb _ _ _ _ h
  have := (out2_inv rfl h).1
  simp only [pb, List.cons.injEq] at this
  exact ⟨b, l, g, by rw [← this.1, ← this.2.1]; exact e.trans (one_mul _)⟩
theorem hot_inv {w k p a} : ∀ l i s x, i + l.length ≤ 128 → s = 0 ∨ s = 1 → Rn B ϖ (hot bv w l i s x k) p a → ∃ s' x', Rn B ϖ (k s' x') p a ∧
    (s' = s ∧ x' = x ∧ (∀ j < l.length, w.bit (i + j) = false) ∨ s = 0 ∧ ∃ t q, l[t]? = some q ∧ x' = (x.1 + q.1, x.2 + q.2) ∧ ∀ j < l.length, w.bit (i + j) = decide (j = t))
  | [], _, s, x, _, _, h => ⟨s, x, h, .inl ⟨rfl, rfl, nofun⟩⟩
  | q :: l, i, s, x, n, e, h => by
    have h := bitv_inv hb h
    simp only [List.length_cons] at n
    rw [show i / 128 = 0 by omega, show i % 128 = i by omega, List.getD_cons_zero] at h
    have sh : ∀ {g : Nat → Bool}, w.bit i = g 0 → (∀ j < l.length, w.bit (i + 1 + j) = g (j + 1)) → ∀ j < (q :: l).length, w.bit (i + j) = g j := fun a b j c => by
      cases j with
      | zero => exact a
      | succ j => rw [← b j (by simpa using c)]; congr 1; omega
    cases c : w.bit i <;> rw [c] at h
    · have h : Rn B ϖ (hot bv w l (i + 1) s x k) p a := by simpa [Rn, nat, arith, dotV, cst, sum2, formV, vw, h0] using h
      obtain ⟨s', x', h, u | ⟨u, t, r, v, y, z⟩⟩ := hot_inv l _ _ _ (by omega) e h
      · exact ⟨s', x', h, .inl ⟨u.1, u.2.1, sh (g := fun _ => false) c u.2.2⟩⟩
      · exact ⟨s', x', h, .inr ⟨u, t + 1, r, v, y, sh (g := fun j => decide (j = t + 1)) (by simp [c]) (by simpa using z)⟩⟩
    · obtain ⟨rfl, h⟩ := enf_inv (x := s) (y := 0) h
      have h : Rn B ϖ (hot bv w l (i + 1) 1 (x.1 + q.1, x.2 + q.2) k) p a := by simpa [Rn, nat, arith, dotV, cst, sum2, formV, vw, h0] using h
      obtain ⟨s', x', h, u | u⟩ := hot_inv l _ _ _ (by omega) (.inr rfl) h
      · exact ⟨s', x', h, .inr ⟨rfl, 0, q, rfl, u.2.1, sh (g := fun j => decide (j = 0)) (by simp [c]) (by simpa using u.2.2)⟩⟩
      · exact absurd u.1 one_ne_zero
theorem bits_inv {w k p a t} : ∀ n i x, i + n ≤ 128 → (∀ j < i + n, w.bit j = decide (j = t)) → Rn B ϖ (bits bv w n i x k) p a → Rn B ϖ (k (x ++ (List.range' i n).map fun j => if j = t then 1 else 0)) p a
  | 0, _, _, _, _, h => by simpa [bits] using h
  | n + 1, i, x, b, c, h => by
    have h := bitv_inv hb h
    rw [show i / 128 = 0 by omega, show i % 128 = i by omega, List.getD_cons_zero, c i (by omega)] at h
    simpa [List.range'_succ] using bits_inv n _ _ (by omega) (fun j u => c j (by omega)) h
theorem fmt_inv {c k p a} (R : Regd N ϖ.VT c) (h : Rn B ϖ (fmt bv c k) p a) : ∃ fd par p', Sel c fd par ∧ Rn B ϖ (k fd par) p' a := by
  unfold fmt at h; split at h
  · next q e => exact ⟨q, [], p, .inl ⟨e, rfl⟩, h⟩
  · next ne =>
    obtain ⟨w, p, h⟩ := inp_inv h
    obtain ⟨s, x, h, u⟩ := hot_inv hb (w := w) _ 0 0 (0, 0) (by simpa using R.2.2.2.2.1) (.inl rfl) h
    obtain ⟨e, h⟩ := enf_inv (y := 1) h
    obtain u | ⟨-, t, q, u, v, z⟩ := u
    · exact absurd (u.1.symm.trans e) zero_ne_one
    · simp only [zero_add] at v z; subst v; exact ⟨_, _, p, .inr ⟨fun l => (List.length_eq_one_iff.1 l).elim ne, w, t, u, rfl, z⟩, bits_inv hb (w := w) _ 0 _ (by simpa using R.2.2.2.2.1) (by simpa using z) h⟩
omit hb in
theorem optD_inv {z r w k p a} (h : Rn B ϖ (optD z r w k) p a) : (z → Dig B r w (pb ϖ 3)) ∧ Rn B ϖ (k ()) p a := by
  cases z; exact ⟨nofun, h⟩
  obtain ⟨d, y, h⟩ := dig_run h
  exact ⟨fun _ => (out2_inv y.1 h).1 ▸ y, (out2_inv y.1 h).2⟩
omit hb in
theorem salted_inv {z x k p a} (l : x.length = 2) (h : Rn B ϖ (salted z x k) p a) : ∃ y p, y.length = 2 ∧ (if z then ∃ t, t.length = 2 ∧ Dig B 512 (x ++ t) y else x = y) ∧ Rn B ϖ (k y) p a := by
  cases z; exact ⟨x, p, l, rfl, h⟩
  obtain ⟨t, p, l, h⟩ := inps_inv _ _ _ h
  obtain ⟨x, y, h⟩ := dig_run h
  exact ⟨x, p, y.1, ⟨t, l, y⟩, h⟩
theorem kid2_inv {c S k p a} (R : ∀ c' ∈ c, Regd N ϖ.VT c' ∧ S.length = c'.ns) (h : Rn B ϖ (kid2 bv c S k) p a) : (∀ c' ∈ c, ∃ par, Acc B ϖ N c' par S) ∧ ∃ p, Rn B ϖ (k ()) p a := by
  cases c; exact ⟨nofun, p, h⟩
  rw [kid2] at h
  obtain ⟨fd, par, p, s, h⟩ := fmt_inv hb (R _ rfl).1 h
  obtain ⟨_, p, x, -, h⟩ := child_inv (R _ rfl).1 s (R _ rfl).2 h
  exact ⟨fun _ m => by cases m; exact ⟨par, x⟩, p, h⟩
theorem bit1_inv {w i k p a} (l : i < 128) (h : Rn B ϖ (bitv bv [w] i k) p a) : Rn B ϖ (k (if w.bit i then 1 else 0)) p a := by
  have h := bitv_inv hb h; rwa [show i / 128 = 0 by omega, show i % 128 = i by omega, List.getD_cons_zero] at h
theorem less_inv {e s : Q} {k p a} : ∀ n i, i + n ≤ 128 → Rn B ϖ (less bv e s n i (if BitVec.toNat s % 2 ^ i < BitVec.toNat e % 2 ^ i then 1 else 0) k) p a →
    Rn B ϖ (k (if BitVec.toNat s % 2 ^ (i + n) < BitVec.toNat e % 2 ^ (i + n) then 1 else 0)) p a
  | 0, _, _, h => h
  | n + 1, i, l, h => by
    rw [less] at h; have h := bit1_inv hb (by omega) h; have h := bit1_inv hb (by omega) h; have h := sum2_inv h; have h := sum2_inv h; have h := dot_inv h
    rw [← Nat.add_assoc, Nat.add_right_comm]; refine less_inv n _ (by omega) ?_; convert h using 2; symm
    have x := Nat.mod_lt (BitVec.toNat s) (Nat.two_pow_pos i); have y := Nat.mod_lt (BitVec.toNat e) (Nat.two_pow_pos i)
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ← Nat.toNat_testBit, ← Nat.toNat_testBit, show Nat.testBit _ i = s.bit i from rfl, show Nat.testBit (BitVec.toNat e) i = e.bit i from rfl]
    revert x y; clear h; generalize BitVec.toNat s % 2 ^ i = u; generalize BitVec.toNat e % 2 ^ i = v; generalize 2 ^ i = m; intro x y
    cases s.bit i <;> cases e.bit i <;> by_cases c : u < v <;> simp [h0, dotV, c, CharTwo.add_self_eq_zero, show u < v + m by omega, show ¬ u + m < v by omega]
omit hb in
theorem jn_inv {t : Bool} {b x y k p a} (h : Rn B ϖ (jn (if t then 1 else 0) b x y k) p a) : (t → b = x) ∧ Rn B ϖ (k (if t then y else b)) p a := by
  rw [jn] at h; have h := sum2_inv h; cases t
  · exact ⟨nofun, by simpa [Rn, nat, arith, dotV, cst, sum2, formV, vw, h0] using h⟩
  · obtain ⟨e, h⟩ := enf_inv (y := 0) h; have h := dot_inv (sum2_inv h)
    exact ⟨fun _ => CharTwo.add_eq_zero.1 (add_zero (b + x) ▸ e), (show h0 [dotV b [(1, b + y + 0)]] = y by simp [h0, dotV, add_right_comm, CharTwo.add_self_eq_zero]) ▸ h⟩
theorem joins_inv {w k p a} : ∀ n i s b, i + n ≤ 128 → Rn B ϖ (joins bv w n i s b k) p a → ∃ e, JQ n s b e ∧ Rn B ϖ (k e) p a
  | 0, _, _, b, _, h => ⟨b, rfl, h⟩
  | n + 1, i, s, b, l, h => by
    rw [joins] at h; obtain ⟨u, h⟩ := jn_inv (bit1_inv hb (by omega) h); obtain ⟨v, h⟩ := jn_inv h
    obtain ⟨e, j, h⟩ := joins_inv n _ _ _ (by omega) h
    refine ⟨e, ?_, h⟩; revert u v j; cases w.bit i <;> intro u v j
    exacts [.inl j, .inr ⟨Prod.ext (u rfl) (v rfl), j⟩]
theorem depth_inv {z d k p a} (h : Rn B ϖ (depth bv z d k) p a) : ∃ e p, (z → lo32 e < lo32 d) ∧ Rn B ϖ (k (if z then [e] else [])) p a := by
  cases z; exact ⟨0, p, nofun, h⟩
  obtain ⟨e, p, h⟩ := inp_inv h
  obtain ⟨u, h⟩ := enf_inv (y := 1) (less_inv hb (e := d) (s := e) 32 0 (by omega) (by simp only [pow_zero, Nat.mod_one, lt_irrefl, if_false]; exact dot_inv h))
  exact ⟨e, p, fun _ => by_contra fun c => zero_ne_one ((if_neg c).symm.trans u), h⟩
theorem top_sem {t : Top} {p a} (R : t.Ok N ϖ.VT) (h : Rn B ϖ (t.pg bv) p a) : t.Sem B ϖ N := by
  cases t <;> rw [Top.pg] at h
  · obtain ⟨fd, par, p, s, h⟩ := fmt_inv hb R h
    obtain ⟨S, p, l, h⟩ := inps_inv _ _ _ h
    obtain ⟨d, t, p, x, y, h⟩ := childS_inv R s l h
    obtain ⟨u, p, lu, h⟩ := inps_inv _ _ _ h
    obtain ⟨v, g, h⟩ := dig_run h
    obtain ⟨e, h⟩ := out2_inv lu h
    obtain ⟨z, j, h⟩ := dig_run h
    exact ⟨par, S, d, _, _, v, l, x, y, g, e ▸ (out2_inv j.1 h).1 ▸ j⟩
  · next c n z =>
    obtain ⟨r1, r2, r3, q, u, r4, r5⟩ := R
    obtain ⟨w, p, h⟩ := inp_inv h
    obtain ⟨p, h⟩ := com_inv h; obtain ⟨p, h⟩ := com_inv h
    have h := bit1_inv hb (w := w) (by omega) h; have h := bit1_inv hb (w := w) (by omega) h; have h := sum2_inv h
    have o : ∀ {a b : Bool} {g q k p r}, a = !b → Rn B ϖ (own1 z (if a then 1 else 0) (if b then 1 else 0) g q k) p r → Rn B ϖ (k (if b && z then g else q)) p r := fun {a b g q k p r} e h => by
      subst e; cases b <;> cases z <;> simpa [own1, Rn, nat, arith, dotV, cst, formV, vw, h0] using h
    have e : w.bit 0 = !w.bit 1 := by revert h; cases w.bit 0 <;> cases w.bit 1 <;> simp [Rn, nat, arith, dotV, CharTwo.add_self_eq_zero] <;> nofun
    have h := enf0 h; have h := o e h; have h := o e h; have h := dot_inv h; have h := dot_inv h
    obtain ⟨p, h⟩ := com_inv h
    obtain ⟨d, p, hd, h⟩ := depth_inv hb h
    obtain ⟨S, p, l, h⟩ := inps_inv _ _ _ h
    obtain ⟨v, p, h⟩ := inp_inv h
    obtain ⟨b, j, h⟩ := joins_inv hb _ _ _ _ (by omega) h
    obtain ⟨a1, h⟩ := out2_inv (by simp; omega) h; obtain ⟨a2, h⟩ := out2_inv rfl h
    simp only [pb, List.cons.injEq] at a2
    refine ⟨w, d, S, l, a1, a2.1 ▸ a2.2.1 ▸ j, hd, fun t => ?_⟩
    refine (child_inv r1 (.inr ⟨by simp [r4], w, (w.bit 1).toNat, ?_, ?_, ?_⟩) (by rw [r3]; cases z <;> simp [l] <;> omega) h).elim fun _ ⟨_, x, _⟩ => by cases z <;> exact ⟨_, x⟩
    · revert t; rw [r4]; cases z <;> cases w.bit 1 <;> simp [h0, dotV, r5]
    · rw [r4, e]; cases w.bit 1 <;> rfl
    · rw [r4]; intro i m; match i, m with
      | 0, _ => rw [e]; cases w.bit 1 <;> rfl
      | 1, _ => cases w.bit 1 <;> rfl
  · obtain ⟨fd, par, p, s, h⟩ := fmt_inv hb R h
    obtain ⟨S, p, l, h⟩ := inps_inv _ _ _ h
    obtain ⟨d, p, x, y, h⟩ := child_inv R s l h
    exact ⟨par, S, l, x, (out2_inv y.1 h).1 ▸ y⟩
  · obtain ⟨fd, par, p, s, h⟩ := fmt_inv hb R h
    obtain ⟨p, h⟩ := com_inv h; obtain ⟨p, h⟩ := com_inv h
    obtain ⟨S, p, l, h⟩ := inps_inv _ _ _ h
    obtain ⟨d, p, x, y, h⟩ := child_inv R s l h
    exact ⟨par, S, d, l, x, y, cut_inv hb h⟩
  · obtain ⟨p, h⟩ := com_inv h; obtain ⟨p, h⟩ := com_inv h
    obtain ⟨S, p, l, h⟩ := inps_inv _ _ _ h
    obtain ⟨d, y, h⟩ := dig_run h
    obtain ⟨q, h⟩ := out2_inv y.1 h
    rw [q] at y h
    exact ⟨S, l, y, cut_inv hb h⟩
  · obtain ⟨p, h⟩ := com_inv h; obtain ⟨p, h⟩ := com_inv h
    obtain ⟨L, p, u, v, h⟩ := lists_inv _ _ _ _ h
    obtain ⟨e, p, l, h⟩ := inps_inv _ _ _ h
    obtain ⟨d, y, h⟩ := dig_run h
    obtain ⟨q, h⟩ := out2_inv y.1 h
    rw [q] at y h
    exact ⟨L, e, u, v, l, y, cut_inv hb h⟩
  · next c n =>
    obtain ⟨fd, par, p, s, h⟩ := fmt_inv hb R.1 h
    obtain ⟨p, h⟩ := com_inv h; obtain ⟨p, h⟩ := com_inv h
    obtain ⟨S, p, l, h⟩ := inps_inv _ _ _ h
    have := R.2
    obtain ⟨_, p, x, -, h⟩ := child_inv R.1 s (by simp; omega) h
    obtain ⟨b, p, lb, h⟩ := inps_inv _ _ _ h
    obtain ⟨r, e, h⟩ := fpr_inv hb _ _ _ _ h
    obtain ⟨d, g, h⟩ := dig_run h
    obtain ⟨t, p, lt, h⟩ := inps_inv _ _ _ h
    obtain ⟨K, p, lk, h⟩ := inps_inv _ _ _ h
    simp only [List.nil_append] at h e g
    have h := seal_inv h; have h := seal_inv h
    obtain ⟨y, u, h⟩ := dig_run h
    obtain ⟨a0, h⟩ := out2_inv u.1 h; obtain ⟨a1, h⟩ := out2_inv rfl h; obtain ⟨a2, h⟩ := out2_inv (by simp [lk]) h; obtain ⟨a3, h⟩ := out2_inv (by simp [lk]) h
    obtain ⟨a4, h⟩ := out2_inv (by simp [lk]) h; obtain ⟨a5, -⟩ := out2_inv (by simp [lk]) h
    have k : K = (List.range' 7 8).map ϖ.x := by
      match K, lk, a2, a3, a4, a5 with | [_, _, _, _, _, _, _, _], _, a2, a3, a4, a5 => cases a2; cases a3; cases a4; cases a5; rfl
    simp only [pb, List.cons.injEq] at a1
    rw [a0, k] at u
    exact ⟨par, S, b, d, t, l, x, lb, g, lt, u, by rw [← a1.1, ← a1.2.1]; exact e.trans (one_mul _)⟩
  · next c n w tw z c2 salt =>
    obtain ⟨fd, par, p, s, h⟩ := fmt_inv hb R.1 h
    obtain ⟨p, h⟩ := com_inv h; obtain ⟨p, h⟩ := com_inv h
    obtain ⟨S, p, l, h⟩ := inps_inv _ _ _ h
    have := R.2.1
    obtain ⟨_, p, x, -, h⟩ := child_inv R.1 s (by simp; omega) h
    obtain ⟨b, p, lb, h⟩ := inps_inv _ _ _ h
    obtain ⟨r, e, h⟩ := fpr_inv hb _ _ _ _ h
    simp only [List.nil_append] at h e
    obtain ⟨y, h⟩ := optD_inv h
    obtain ⟨u, p, h⟩ := kid2_inv hb (fun c' m => ⟨(R.2.2 _ m).1, (pick_len (by omega) _ _ (by omega)).trans (R.2.2 _ m).2.symm⟩) h
    obtain ⟨d, g, h⟩ := dig_run h
    obtain ⟨t, p, lt, v, h⟩ := salted_inv g.1 h
    obtain ⟨et, h⟩ := out2_inv lt h
    rw [et] at v
    have := (out2_inv rfl h).1
    simp only [pb, List.cons.injEq] at this
    exact ⟨par, S, b, d, l, x, lb, y, u, g, v, by rw [← this.1, ← this.2.1]; exact e.trans (one_mul _)⟩
omit hb in
/-- Rows => meaning: a client that satisfies the rows and claims of a validated program, with its calls in the log. -/
theorem client_sem {σ P} {A : Adv σ} {s tv} {t : Top} (h : check P A s (t.pg bv) = true) (hb : bitOk P.view bv = true) (R : t.Ok N P.view) (W : Client) (pub : Nat → Q)
    (r : P.Sat (wd W pub)) (c : P.Tru tv (wd W pub)) (hB : ∀ c d, P.ct[ctq P.inb c]? = some d → B (gate (W.cal c) d)) : t.Sem B ⟨P.view, tv, pub⟩ N :=
  have ⟨_, x⟩ := check_sound (v := t.term bv) h W pub r c B hB; top_sem (ϖ := ⟨P.view, tv, pub⟩) (t := t) hb R x
#print axioms client_sem
end TowerProofs.SlotProgramsModel
