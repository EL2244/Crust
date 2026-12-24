import TowerProofs.BodyAgreement
import TowerProofs.ReferenceTranscripts
import TowerProofs.LeafVerifierTranscript
/-! agree = true: an accepted transcript of the body's tree satisfies the reference checks. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option maxRecDepth 20000
namespace TowerProofs.ReferenceVerifier
open TowerProofs.SlotProgramsModel TowerProofs.BlakeCipher
variable {VT : Array (Array Q)} {vid : Array Q → Nat × Q} {w : Nat → Q} {tv : Nat → List (List Q) → Q}
local notation "ee" => ev (atom VT w)
theorem apl_map {g : Q → Q} (a : ∀ x y, g (x + y) = g x + g y) (z : g 0 = 0) (m x) : ∀ n, g (Q.apl m x n) = Q.apl (fun i => g (m i)) x n
  | 0 => z
  | n + 1 => by rw [Q.apl, Q.apl, ← apl_map a z m x n]; split; exacts [a .., rfl]
theorem mat_get (f) {i} (h : i < 128) : (mat f).getD i 0 = f i := by simp [mat, h]
structure Fr (VT : Array (Array Q)) : Prop where
  i : ∀ j < 128, im VT 0 j = Q.of (2 ^ j)
  f : ∀ j < 128, ∀ x, ap VT j x = x ^ 2 ^ j
  c : ∀ x : Q, x ^ 2 ^ 128 = x
theorem fr_ok (h : frOk VT = true) : Fr VT := by
  simp only [frOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have s : ∀ j < 128, ∀ x, ap VT ((j + 1) % 128) x = ap VT j x * ap VT j x := fun j c x => (Q.apl_congr x _ (h j c).2).trans (apl_sq ..)
  have f : ∀ j < 128, ∀ x, ap VT j x = x ^ 2 ^ j := fun j => by
    induction j with
    | zero => exact fun _ x => ((Q.apl_congr x _ fun j c => (h j c).1).trans (Q.apl_id x)).trans (pow_one x).symm
    | succ j ih => exact fun c x => by rw [pow_succ, pow_mul, pow_two, ← ih (by omega), ← s j (by omega), Nat.mod_eq_of_lt c]
  exact ⟨fun j c => (h j c).1, f, fun x => by rw [pow_succ 2 127, pow_mul, pow_two, ← f 127 (by omega), ← s 127 (by omega)]; exact (f 0 (by omega) x).trans (pow_one x)⟩
theorem each_ok {f} {g : Q → Q} (a : ∀ x y, g (x + y) = g x + g y) (z : g 0 = 0) (h : ∀ e x, f e = some x → x.2 * atom VT w x.1 = g (e.2 * atom VT w e.1)) : ∀ l r, each f l = some r → ee r = g (ee l)
  | [], _, e => by cases e; exact z.symm
  | x :: l, r, e => by
    simp only [each, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨y, p, t, q, e⟩ := e; cases e; rw [ev, ev, a, h _ _ p, each_ok a z h l t q]
section
variable (F : Fr VT)
include F
theorem at_eq {n} (h : n ≠ 0) {u} (c : u < 4096) : atom VT w (n - (n - 1) % 4096 + u) = ap VT u (w ((n - 1) / 4096)) := by
  rw [atom, if_neg (by omega), vw_ap fun x => (F.f 0 (by omega) x).trans (pow_one x)]; congr 1; omega; congr 1; omega
theorem at_self {n} (h : n ≠ 0) : atom VT w n = ap VT ((n - 1) % 4096) (w ((n - 1) / 4096)) := by rw [← at_eq F h (by omega)]; congr 1; omega
theorem vterm_ok (M e x) (h : vterm VT vid M e = some x) : x.2 * atom VT w x.1 = Q.apl (M.getD · 0) (e.2 * atom VT w e.1) 128 := by
  unfold vterm at h; split at h
  · next c => cases h; simp [c, atom]
  · next c =>
    simp only at h; generalize hN : (if (e.1 - 1) % 4096 = 0 ∧ e.2 = 1 then M else _) = N at h
    · obtain ⟨d, h⟩ := Option.ite_none_right_eq_some.1 h
      cases h; simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at d
      rw [at_eq F c d.1, at_self F c]
      refine ((apl_map (mul_add _) (mul_zero _) _ _ _).trans (Q.apl_congr (m' := (N.getD · 0)) _ _ fun i b => ?_)).trans ?_
      · rw [d.2 i b]; split; next q => rw [q, one_mul]; rfl
        rfl
      · rw [← hN]; split
        · next q => rw [q.1, q.2, one_mul, F.f 0 (by omega), pow_zero, pow_one]
        · exact (Q.apl_congr _ _ fun i b => mat_get _ b).trans (apl_map (g := fun x => Q.apl (M.getD · 0) (e.2 * x) 128) (fun x y => by rw [mul_add, Q.apl_add]) (by rw [mul_zero, Q.apl_zero]) _ _ _).symm
theorem view_each {M l r} (h : each (vterm VT vid M) l = some r) : ee r = Q.apl (M.getD · 0) (ee l) 128 := each_ok (g := fun x => Q.apl (M.getD · 0) x 128) (fun _ _ => Q.apl_add ..) (Q.apl_zero ..) (vterm_ok F M) _ _ h
theorem app_ok {v l r} (h : app VT vid v l = some r) : ee r = vw VT v (ee l) := by
  have i := fun x => (F.f 0 (by omega) x).trans (pow_one x)
  unfold app at h; split at h
  · next j =>
    refine each_ok (vw_add v) (vw_zero v) (fun e x h => ?_) _ _ h
    rw [vw_ap i, F.f v j, mul_pow]; simp only [fterm] at h; split at h
    · next c => cases h; simp [c, atom, sq_eq]
    · next c =>
      split at h
      · next d =>
        cases h; rw [at_eq F c (by omega), at_self F c, F.f _ d, F.f _ (by omega), sq_eq, ← pow_mul, ← pow_add]; congr 1
        generalize (e.1 - 1) % 4096 = u at d; by_cases q : u + v < 128
        · rw [Nat.mod_eq_of_lt q]
        · conv_rhs => rw [show u + v = (u + v) % 128 + 128 by omega, pow_add, pow_mul, F.c]
      · obtain ⟨y, p, rfl⟩ := Option.map_eq_some_iff.1 h
        rw [mul_assoc, vterm_ok F _ _ _ p, one_mul, sq_eq, ← F.f v j (atom VT w e.1)]; rfl
  · split at h
    · next c => cases h; exact (view_ok 1 v l (.inr c)).trans (one_mul _)
    · rw [vw_ap i]; exact view_each F h
theorem formS_ok (c) : ∀ ts r, formS VT vid c ts = some r → ee r = formV VT c (ts.map fun t => (t.1, t.2.1, ee t.2.2))
  | [], _, e => by cases e; simp [ev, atom, formV]
  | t :: l, r, e => by
    simp only [formS, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨y, p, u, q, e⟩ := e; cases e; rw [ev_append, ev_scale, app_ok F p, formS_ok c l u q]; rfl
end
/-- tables read their factors extended by zeros -/
def Zx (tv : Nat → List (List Q) → Q) : Prop := ∀ t f f', List.Forall₂ (fun a b => ∀ i, a.getD i 0 = b.getD i 0) f f' → tv t f = tv t f'
theorem trim_ok : ∀ (l : List Fm) i, ((trim l).map ee).getD i 0 = (l.map ee).getD i 0
  | [], _ => rfl
  | x :: l, i => by
    have := trim_ok l; simp only [trim]; split
    · next c =>
      rw [c.2] at this
      cases i with
      | zero => rw [c.1]; rfl
      | succ n => exact this n
    · cases i; rfl; exact this _
theorem Zx.trim (z : Zx tv) (t) (f : List (List Fm)) : tv t ((f.map trim).map (List.map ee)) = tv t (f.map (List.map ee)) := z _ _ _ (by induction f with | nil => exact .nil | cons x _ ih => exact .cons (trim_ok x) ih)
def Fact.ok (VT : Array (Array Q)) (tv : Nat → List (List Q) → Q) (w : Nat → Q) : Fact → Nat → Prop
  | .row r, n => w n = r.v (atom VT w) | .div a b, n => w n = ev (atom VT w) a * (ev (atom VT w) b)⁻¹ | .tab t f, n => w n = tv t (f.map (List.map (ev (atom VT w))))
  | .zero r, _ => r.v (atom VT w) = 0 | .nz b, _ => ev (atom VT w) b ≠ 0 | .spl b, n => ev (atom VT w) (cell n) = ev (atom VT w) b
def KB.ok (VT : Array (Array Q)) (tv : Nat → List (List Q) → Q) (w : Nat → Q) (k : KB) : Prop := ∀ x ∈ k.K, x.1.ok VT tv w x.2
theorem KB.ok.find {k : KB} (h : k.ok VT tv w) {x r} (e : k.find x = some r) : x.ok VT tv w r := by
  unfold KB.find at e; split at e
  · next y m => split at e; next c => cases e; exact c ▸ h y (Array.mem_of_getElem? m)
                cases e
  · cases e
theorem KB.ok.cel {k : KB} (h : k.ok VT tv w) (x) : ee (k.cel x) = ee x := by unfold KB.cel; cases e : k.find (.spl x); rfl; exact h.find e
theorem KB.ok.put {k : KB} (h : k.ok VT tv w) {x r} (e : x.ok VT tv w r) : (k.put x r).ok VT tv w := fun y m => (Array.mem_push.1 m).elim (h y) fun c => c ▸ e
theorem name_ok {k : KB} (h : k.ok VT tv w) {x r} (e : x.ok VT tv w r) (u : ∀ q, x.ok VT tv w q → w q = w r) : (name k r x).1.map ee = [w r] ∧ (name k r x).2.ok VT tv w := by
  unfold name; split
  · next q c => exact ⟨by simp [ev_pl, u q (h.find c)], h⟩
  · exact ⟨by simp [ev_pl], h.put e⟩
theorem ar_ok (F : Fr VT) (Z : Zx tv) {th} {k : KB} (h : k.ok VT tv w) {r x o} (i : SlotProgramsModel.Ins Fm) (a : arith ⟨VT, tv, x⟩ (i.map ee) = some o) (p : ∀ y, o = [y] → w r = y) : (ar VT vid th k r i).1.map ee = o ∧ (ar VT vid th k r i).2.ok VT tv w := by
  cases i <;> simp only [Ins.map, arith, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at a <;> simp only [ar]
  · next ts c =>
    refine ⟨?_, h⟩; subst a
    cases e : formS VT vid c ts; simp [ev_pl, p _ rfl]; simp [ev_nf, formS_ok F _ _ _ e]
  · next ps c =>
    have v := (p _ a.symm).trans (nrm_val rfl ps c).symm
    rw [← a, ← p _ a.symm]; split
    · next q => exact ⟨by rw [v, Row.v, q.1]; rfl, h⟩
    · exact name_ok h v fun q e => e.trans v.symm
  · exact ⟨a.2, h.put ((nrm_val rfl _ _).trans a.1)⟩
  · rw [← a.2, ← p _ a.2.symm]; exact name_ok (h.put (x := .nz _) a.1) (p _ a.2.symm) fun q e => e.trans (p _ a.2.symm).symm
  · have v := (p _ a.symm).trans (Z.trim ..).symm; rw [← a, ← p _ a.symm]; exact name_ok h v fun q e => e.trans v.symm
  · exact ⟨by simp [ev_pl, ← a, p _ a.symm], h⟩
theorem split_ok {k : KB} (h : k.ok VT tv w) : ∀ f r s, split k f r = some s → s.v (atom VT w) = r.v (atom VT w)
  | f + 1, r, s, e => by
    simp only [split] at e; split at e
    · obtain ⟨q, a, b⟩ := Option.bind_eq_some_iff.1 e
      rw [split_ok h f _ _ b]; generalize r.ps.length - _ = n at a
      have := v_add (w := atom VT w) ⟨r.ps.take n, r.c⟩ ⟨r.ps.drop n, []⟩
      rw [Row.add, List.take_append_drop, List.append_nil] at this
      rw [this, ← show w q = _ from h.find a, Row.v, ev_nf, ev_append, add_comm, dotV_add, ev_pl, add_comm]; rfl
    · cases e; rfl
section
variable {ptr : Tm → Nat} {k : KB} {V : Array Fm}
local notation "ρ" => fun v => ev (atom VT w) (Array.getD V v [])
def Memo.ok (VT : Array (Array Q)) (tv : Nat → List (List Q) → Q) (w : Nat → Q) (V : Array Fm) (m : Memo) : Prop := ∀ x ∈ m.M, ev2 tv (fun v => ev (atom VT w) (V.getD v [])) x.1 = (ev (atom VT w) x.2, [])
def Sp (VT : Array (Array Q)) (tv : Nat → List (List Q) → Q) (w : Nat → Q) (V : Array Fm) (t : Tm) (f : Memo → Option (Val × Memo)) : Prop := ∀ m y, m.ok VT tv w V → f m = some y →
  ev2 tv (fun v => ev (atom VT w) (V.getD v [])) t = (y.1.1.v (atom VT w), y.1.2.map (List.map (ev (atom VT w)))) ∧ y.2.ok VT tv w V
theorem memo_ok {t f} (h : ∀ m y, m.ok VT tv w V → f m = some y → ev2 tv ρ t = (ee y.1, []) ∧ y.2.ok VT tv w V) : Sp VT tv w V t fun m => memo ptr t m f := fun m y o e => by
  simp only [memo] at e; split at e
  · next x c => split at e; next q => cases e; exact ⟨@of_decide_eq_true _ (withPtrEqDecEq _ _ _) q ▸ o x (Array.mem_of_getElem? c), o⟩
                cases e
  · obtain ⟨z, a, e⟩ := Option.bind_eq_some_iff.1 (bnd_eq .. ▸ e); cases e
    exact ⟨(h m z o a).1, fun x c => (Array.mem_push.1 c).elim ((h m z o a).2 x) fun c => c ▸ (h m z o a).1⟩
theorem Sp.lin {t f m y} (h : Sp VT tv w V t f) (o : m.ok VT tv w V) (e : lin (f m) = some y) : (ev2 tv ρ t).1 = ee y.1 ∧ y.2.ok VT tv w V := by
  obtain ⟨z, a, b⟩ := Option.bind_eq_some_iff.1 ((bnd_eq ..).symm.trans e)
  split at b
  · next q => cases b; exact ⟨by rw [(h m z o a).1, Row.v, q]; rfl, (h m z o a).2⟩
  · cases b
variable (F : Fr VT) (Z : Zx tv) (K : k.ok VT tv w)
include F Z K
theorem sev_ok (t) : Sp VT tv w V t (sev VT vid ptr k V t) := by
  induction t with
  | var n => intro m y o e; cases e; exact ⟨rfl, o⟩
  | con c => intro m y o e; cases e; exact ⟨by simp [ev2, Row.v, dotV, ev_nf, ev, atom], o⟩
  | pair a b r i j l =>
    intro m y o e; simp only [sev, bnd_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at e; obtain ⟨x, p, y, q, z, u, e⟩ := e; cases e
    have p := i.lin o p; have q := j.lin p.2 q; have u := l _ _ q.2 u; exact ⟨by rw [ev2, p.1, q.1, u.1]; rfl, u.2⟩
  | ent a r i l =>
    intro m y o e; simp only [sev, bnd_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at e; obtain ⟨x, p, z, u, e⟩ := e; cases e
    have p := i.lin o p; have u := l _ _ p.2 u; exact ⟨by rw [ev2, p.1, u.1]; cases z.1.2 <;> rfl, u.2⟩
  | sep r l =>
    intro m y o e; simp only [sev, bnd_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at e; obtain ⟨z, u, e⟩ := e; cases e
    have u := l _ _ o u; exact ⟨by rw [ev2, u.1]; rfl, u.2⟩
  | add a b i j =>
    refine memo_ok fun m y o e => ?_; simp only [bnd_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at e; obtain ⟨x, p, y, q, e⟩ := e; cases e
    have p := i.lin o p; have q := j.lin p.2 q; exact ⟨by rw [ev2, p.1, q.1, ev_nf, ev_append], q.2⟩
  | sc c a i =>
    refine memo_ok fun m y o e => ?_; simp only [bnd_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at e; obtain ⟨x, p, e⟩ := e; cases e
    have p := i.lin o p; exact ⟨by rw [ev2, p.1, ev_nf, ev_scale], p.2⟩
  | frob j a i =>
    refine memo_ok fun m y o e => ?_; simp only [bnd_eq, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e; obtain ⟨x, p, c, y, q, e⟩ := e; cases e
    have p := i.lin o p; exact ⟨by rw [ev2, p.1, ev_nf, app_ok F q, K.cel, vw_ap fun x => (F.f 0 (by omega) x).trans (pow_one x), F.f j c, sq_eq], p.2⟩
  | view M a i =>
    refine memo_ok fun m y o e => ?_; simp only [bnd_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at e; obtain ⟨x, p, y, q, e⟩ := e; cases e
    have p := i.lin o p; exact ⟨by rw [ev2, p.1, ev_nf, view_each F q, K.cel], p.2⟩
  | div a b i j =>
    refine memo_ok fun m y o e => ?_; simp only [bnd_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at e; obtain ⟨x, p, y, q, r, u, e⟩ := e; cases e
    have p := i.lin o p; have q := j.lin p.2 q; exact ⟨by rw [ev2, p.1, q.1, ev_pl, show w r = _ from K.find u], q.2⟩
  | dot a i =>
    refine memo_ok fun m y o e => ?_; simp only [bnd_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at e; obtain ⟨x, p, r, q, e⟩ := e
    have p := i _ _ o p; have q := (split_ok K _ _ _ q).trans (nrm_val rfl ..); rw [ev2, p.1]; split at e
    · next n u => cases e; exact ⟨by rw [ev_pl, show w n = _ from K.find u, q], p.2⟩
    · obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 e; cases e; exact ⟨by rw [← show r.v _ = x.1.1.v _ from q, Row.v, c]; rfl, p.2⟩
  | tab t a i =>
    refine memo_ok fun m y o e => ?_; simp only [bnd_eq, Option.bind_eq_bind, Option.bind_eq_some_iff] at e; obtain ⟨x, p, r, u, e⟩ := e; cases e
    have p := i _ _ o p; exact ⟨by rw [ev2, p.1, ev_pl, show w r = _ from K.find u, Z.trim], p.2⟩
theorem sevs_ok : ∀ l u m y, m.ok VT tv w V → sevs VT vid ptr k V l u m = some y → l.map (den tv ρ) = u.map ee ∧ y.ok VT tv w V
  | [], [], _, _, o, e => by cases e; exact ⟨rfl, o⟩
  | t :: l, x :: u, m, y, o, e => by
    simp only [sevs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at e; obtain ⟨z, p, rfl, q⟩ := e
    have p := (sev_ok F Z K t).lin o p; have q := sevs_ok l u _ _ p.2 q; exact ⟨congrArg₂ (· :: ·) p.1 q.1, q.2⟩
end
variable {π : BlakeCipher.Par} {n0 : Nat} {B : Rows.In × Rows.Out → Prop} {N : NF π n0} {f : N.X}
/-- the transcript is consistent with the calls in B; x = the words under the statement's digest (table 1) -/
def Hs (B : Rows.In × Rows.Out → Prop) (N : NF π n0) (f : N.X) (x : List TowerField.K × List Q) : List Ev → Rows.D → List TowerField.K → Nat → List Nat → List Rows.D → Prop
  | [], _, _, _, _, _ => True
  | .w q :: t, st, pe, rd, off, rts => Hs B N f x t st (pe ++ fl [q]) rd off rts
  | .skip n :: t, st, pe, rd, off, rts => ∃ m, m.length = 2 * n ∧ Hs B N f x t st (pe ++ m) rd off rts
  | .com :: t, st, pe, rd, off, rts => ∃ r o, pe.length = 4 * o ∧ Hs B N f x t st (pe ++ r.l) rd (off ++ [o]) (rts ++ [r])
  | .coin G cs :: t, st, pe, rd, off, rts => ∃ hs pad z y, Fl π B (N.tg f rd) st hs z ∧ hs.flatMap Rows.D.l = pe ++ pad ∧ B (z, y) ∧ off = N.ro f rd ∧ (∀ c, Agree B N f rd z y c → Dec G cs c) ∧ Hs B N f x t (low y) [] (rd + 1) [] rts
  | .read l i ws :: t, st, pe, rd, off, rts => (∃ r u, rts[l]? = some r ∧ Opn π B (N.tb f l) i r u ∧ (toQ u).take ws.length = ws ∧ if l = 1 then (u, ws) = x else u.length = 8 * ((ws.length + 3) / 4)) ∧ Hs B N f x t st pe rd off rts
def SE.c (w : Nat → Q) : SE → Ev
  | .w x => .w (ev w x) | .skip n => .skip n | .com => .com | .coin o => .coin 0 (o.map (ev w)) | .read l j b ws => .read l (pos j (b.map (ev w))) (ws.map (ev w))
theorem toQ_len : ∀ n (u : List TowerField.K), u.length = 2 * n → (toQ u).length = n ∧ fl (toQ u) = u
  | 0, [], _ => ⟨rfl, rfl⟩
  | n + 1, a :: b :: u, h => have ⟨x, y⟩ := toQ_len n u (by simp at h; omega); ⟨congrArg (· + 1) x, by show _ :: _ :: fl (toQ u) = _; rw [y, lo_q2, hi_q2]⟩
theorem reads_inv {l nb k st pe rd off rts a} : ∀ r acc, Ex B N f (reads l nb r acc k) st pe rd off rts a → ∃ L : List (List Q), List.Forall₂ (fun i ws => ws.length = nb ∧ ∃ r u, rts[l]? = some r ∧ Opn π B (N.tb f l) i r u ∧
    (toQ u).take nb = ws ∧ u.length = 8 * ((nb + 3) / 4)) r L ∧ Ex B N f (k (acc ++ L.flatten)) st pe rd off rts a
  | [], _, h => ⟨[], .nil, by simpa [reads] using h⟩
  | i :: r, acc, h => by
    cases h with | read a b h =>
    beta_reduce at h; split at h; cases h
    next c =>
    obtain ⟨L, x, h⟩ := reads_inv r _ h; have c := not_not.1 c
    exact ⟨_ :: L, .cons ⟨by rw [List.length_take, (toQ_len (4 * ((nb + 3) / 4)) _ (by omega)).1]; omega, _, _, a, b, rfl, c⟩ x, by simpa using h⟩
theorem regs_ok {a o b : List Q} (h : a ++ o <+: b) : (regs a.length o.length).map (ev (atom VT (b.getD · 0))) = o := by
  obtain ⟨t, rfl⟩ := h
  exact List.ext_getElem (by simp [regs]) fun i c d => by simp [regs, ev_pl, List.getElem?_append_right, List.getElem?_append_left d, d]
theorem sqz_get (c : Fin n0 → Rows.Out) : ∀ k j, j + k ≤ n0 → ((List.range' j k).flatMap (sqz c)).length = 4 * k ∧ ∀ i < 4 * k, ((List.range' j k).flatMap (sqz c)).getD i 0 = (sqz c (j + i / 4)).getD (i % 4) 0
  | 0, _, _ => ⟨rfl, nofun⟩
  | k + 1, j, h => by
    have l : (sqz c j).length = 4 := by rw [sqz, dif_pos (by omega)]; rfl
    have ⟨a, b⟩ := sqz_get c k (j + 1) (by omega)
    rw [List.range'_succ, List.flatMap_cons]
    refine ⟨by rw [List.length_append]; omega, fun i u => ?_⟩
    by_cases v : i < 4
    · rw [List.getD_append _ _ _ _ (by omega)]; congr 2 <;> omega
    · rw [List.getD_append_right _ _ _ _ (by omega), l, b _ (by omega), show j + 1 + (i - 4) / 4 = j + i / 4 by omega, show (i - 4) % 4 = i % 4 by omega]
variable (hex : ∀ rd z y, ∃ c, Agree B N f rd z y c)
include hex
theorem ex_pre {ns a} : ∀ p e nr S st pe rd off rts, Ex B N f (iop VT tv ns p e nr S) st pe rd off rts a → e.toList <+: a.2 ∧ (nost p = true → a.1 = S) := by
  have ap : ∀ {e : Array Q} {o b : List Q} {P : Prop}, (e ++ o).toList <+: b ∧ P → e.toList <+: b ∧ P := fun h => ⟨(List.prefix_append _ _).trans (by simpa using h.1), h.2⟩
  intro p; induction p with
  | nil => intro e nr S st pe rd off rts h; cases h
  | cons i p ih =>
    intro e nr S st pe rd off rts h
    cases i <;> simp only [iop] at h
    · split at h; exacts [ap (ih _ _ _ _ _ _ _ _ h), nomatch h]
    · cases h
    · cases h
    · cases h; exact ⟨List.prefix_refl _, fun _ => rfl⟩
    · cases h with | send _ _ h => exact ap (ih _ _ _ _ _ _ _ _ h)
    · cases h with | commit _ _ _ h => exact ih _ _ _ _ _ _ _ _ h
    · cases h with | send _ _ h => exact ih _ _ _ _ _ _ _ _ h
    · cases h with | commit _ _ _ h => cases h with | read _ _ h => beta_reduce at h; split at h; cases h; exact ⟨(ap (ih _ _ _ _ _ _ _ _ h)).1, nofun⟩
    · cases h with | coin _ _ _ h => exact ap (ih _ _ _ _ _ _ _ _ (h _ (hex ..).choose_spec))
    · obtain ⟨_, -, h⟩ := reads_inv _ _ h; exact ap (ih _ _ _ _ _ _ _ _ h)
theorem walk_ok (F : Fr VT) (Z : Zx tv) {th ns a} : ∀ p e X nr k S st pe rd off rts, Ex B N f (iop VT tv ns p e nr S) st pe rd off rts a → X.toList.map (ev (atom VT (a.2.getD · 0))) = e.toList → KB.ok VT tv (a.2.getD · 0) k →
    (walk VT vid th ns n0 p X nr k).2.ok VT tv (a.2.getD · 0) ∧ ∃ x, ∀ x', (nr ≤ 1 → x' = x) → Hs B N f (x', a.1) ((walk VT vid th ns n0 p X nr k).1.map (SE.c (atom VT (a.2.getD · 0)))) st pe rd off rts := by
  intro p; induction p with
  | nil => intro e X nr k S st pe rd off rts h; cases h
  | cons i p ih =>
    intro e X nr k S st pe rd off rts h hX K
    have sz : X.size = e.toList.length := by simpa using congrArg List.length hX
    have g : ∀ r, ev (atom VT (a.2.getD · 0)) (X.getD r []) = e.getD r 0 := fun r => by
      simp only [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, ← hX, List.getElem?_map]; cases X.toList[r]? <;> rfl
    have rg : ∀ {o : List Q} {n nr S st pe rd off rts}, Ex B N f (iop VT tv ns p (e ++ o) nr S) st pe rd off rts a → List.length o = n → (regs X.size n).map (ev (atom VT (a.2.getD · 0))) = o :=
      fun h l => sz ▸ l ▸ regs_ok (by simpa using (ex_pre hex _ _ _ _ _ _ _ _ _ h).1)
    have nx : ∀ {o : List Q} {y : List Fm}, y.map (ev (atom VT (a.2.getD · 0))) = o → (X ++ y).toList.map (ev (atom VT (a.2.getD · 0))) = (e ++ o).toList := fun h => by rw [Array.toList_appendList, Array.toList_appendList, List.map_append, hX, h]
    cases i <;> simp only [iop] at h <;> simp only [walk]
    · next i =>
      split at h
      · next o c =>
        have := ar_ok (vid := vid) (r := X.size) (th := th) F Z K (i.map (X.getD · [])) (by simpa only [Ins.map_map, g] using c) fun y u => by subst u; simpa [regs, ev_pl] using rg h rfl
        exact ih _ _ _ _ _ _ _ _ _ _ h (nx this.1) this.2
      · cases h
    · cases h
    · cases h
    · exact ⟨K, [], fun _ _ => trivial⟩
    · cases h with | send m l h =>
      have t := toQ_len 1 m l; have r := rg h t.1
      refine (ih _ _ _ _ _ _ _ _ _ _ h (nx r) K).imp_right fun ⟨x, u⟩ => ⟨x, fun y v => ?_⟩
      rw [← t.2, ← r] at u; exact u y v
    · cases h with | commit r o l h => exact (ih _ _ _ _ _ _ _ _ _ _ h hX K).imp_right fun ⟨x, u⟩ => ⟨x, fun y v => ⟨r, o, l, u y fun c => v (by omega)⟩⟩
    · cases h with | send m l h => exact (ih _ _ _ _ _ _ _ _ _ _ h hX K).imp_right fun ⟨x, u⟩ => ⟨x, fun y v => ⟨m, l, u y v⟩⟩
    · split; exact ⟨K, [], fun _ _ => trivial⟩
      next c =>
      obtain ⟨rfl, c'⟩ := not_not.1 c
      cases h with | commit r o l h => cases h with | read b d h =>
      beta_reduce at h; split at h; cases h
      have t := rg h (List.length_take_of_le (by omega))
      exact (ih _ _ _ _ _ _ _ _ _ _ h (nx t) K).imp_right fun ⟨x, u⟩ => ⟨_, fun y v => ⟨r, o, l, ⟨_, _, b, d, by rw [t, List.length_take_of_le (by omega)], Prod.ext (v le_rfl).symm (t.trans ((ex_pre hex _ _ _ _ _ _ _ _ _ h).2 c').symm)⟩, u y nofun⟩⟩
    · next u =>
      split; exact ⟨K, [], fun _ _ => trivial⟩
      cases h with | coin a1 a2 a3 h =>
      have t := fun c d => rg (h c d) (n := 2 + 4 * u.length) (by rw [List.length_append, (sqz_get c.2 _ 0 (by omega)).1]; rfl)
      obtain ⟨c, d⟩ := hex rd _ _
      refine (ih _ _ _ _ _ _ _ _ _ _ (h c d) (nx (t c d)) K).imp_right fun ⟨x, v⟩ => ⟨x, fun y z => ⟨_, _, _, _, a1, a2, a3, rfl, fun c d => ⟨nofun, ?_⟩, v y z⟩⟩
      have s := sqz_get c.2 u.length 0 (by omega)
      rw [t c d]; refine List.ext_getElem (by simp) fun i b _ => ?_
      rw [List.getElem_map, List.getElem_range, List.getElem_eq_getD 0]; simp only [cw, true_or, if_true]; rw [List.length_append, s.1] at b; change i < 2 + _ at b; split
      · exact List.getD_append _ _ _ _ ‹_›
      · rw [List.getD_append_right _ _ _ _ (Nat.le_of_not_lt ‹_›)]; exact (s.2 (i - 2) (by omega)).trans (by rw [Nat.zero_add])
    · next l nw qs _ =>
      split; exact ⟨K, [], fun _ _ => trivial⟩
      next c =>
      obtain ⟨L, R, h⟩ := reads_inv _ _ h
      have pr : e.toList ++ L.flatten <+: a.2 := by simpa using (ex_pre hex _ _ _ _ _ _ _ _ _ h).1
      have : ∀ {y t} (qs : List (Qy Nat)) L j (pre : List Q), List.Forall₂ (fun i ws => ws.length = nw ∧ ∃ r u, rts[l]? = some r ∧ Opn π B (N.tb f l) i r u ∧ (toQ u).take nw = ws ∧ u.length = 8 * ((nw + 3) / 4))
          (qs.map fun q => pos q.j (q.st.map fun s => e.getD s.1 0)) L → pre.length = X.size + nw * j → pre ++ L.flatten <+: a.2 → L.flatten.length = nw * qs.length ∧ (Hs B N f y t st pe rd off rts →
          Hs B N f y (((qs.zipIdx j).map fun q => SE.read l q.1.j (q.1.st.map fun s => X.getD s.1 []) (regs (X.size + nw * q.2) nw)).map (SE.c (atom VT (a.2.getD · 0))) ++ t) st pe rd off rts) := fun qs => by
        induction qs with
        | nil => intro L j pre R _ _; cases R; exact ⟨rfl, id⟩
        | cons q qs ih =>
          intro L j pre R e1 e2; cases R with | @cons _ ws _ L r R =>
          rw [List.flatten_cons, ← List.append_assoc] at e2
          have := ih L (j + 1) _ R (by rw [List.length_append, e1, r.1]; ring) e2
          have z := regs_ok (VT := VT) ((List.prefix_append _ _).trans e2); rw [e1, r.1] at z
          exact ⟨by rw [List.flatten_cons, List.length_append, this.1, r.1, List.length_cons]; ring, fun h => ⟨by simpa only [z, r.1, if_neg c, List.map_map, Function.comp_def, g] using r.2, this.2 h⟩⟩
      have this := fun {y t} => this (y := y) (t := t) qs L 0 _ R sz.symm pr
      exact (ih _ _ _ _ _ _ _ _ _ _ h (nx (rg h (this (y := ([], [])) (t := [])).1)) K).imp_right fun ⟨x, u⟩ => ⟨x, fun y v => List.map_append ▸ this.2 (u y v)⟩
omit hex
/-- the reference instructions hold, with all hashes in B -/
def Hi (B : Rows.In × Rows.Out → Prop) (N : NF π n0) (f : N.X) (tv : Nat → List (List Q) → Q) (ρ : Nat → Q) (x : List TowerField.K × List Q) : List Ins → Rows.D → List TowerField.K → Nat → List Nat → List Rows.D → Prop
  | [], _, _, _, _, _ => True
  | .snd v n :: l, st, pe, rd, off, rts => Hi B N f tv ρ x l st (pe ++ fl (vals ρ v n)) rd off rts
  | .lag n :: l, st, pe, rd, off, rts => ∃ m, m.length = 2 * n ∧ Hi B N f tv ρ x l st (pe ++ m) rd off rts
  | .com :: l, st, pe, rd, off, rts => ∃ r o, pe.length = 4 * o ∧ Hi B N f tv ρ x l st (pe ++ r.l) rd (off ++ [o]) (rts ++ [r])
  | .stm nr v n :: l, st, pe, rd, off, rts => ∃ r o, pe.length = 4 * o ∧ (∃ u, (rts ++ [r])[nr]? = some u ∧ Opn π B (N.tb f nr) 0 u x.1 ∧ (toQ x.1).take n = vals ρ v n ∧ x.2 = vals ρ v n) ∧ Hi B N f tv ρ x l st (pe ++ r.l) rd (off ++ [o]) (rts ++ [r])
  | .coin G v n :: l, st, pe, rd, off, rts => ∃ hs pad z y, Fl π B (N.tg f rd) st hs z ∧ hs.flatMap Rows.D.l = pe ++ pad ∧ B (z, y) ∧ off = N.ro f rd ∧
      (∀ c, Agree B N f rd z y c → (∀ i < G, (cw 0 c 1).bit i = false) ∧ ∀ i < n, cw 1 c i = ρ (v + i)) ∧ Hi B N f tv ρ x l (low y) [] (rd + 1) [] rts
  | .opn t nw qs v :: l, st, pe, rd, off, rts => (∀ q ∈ qs.zipIdx, (∀ b ∈ q.1.2.map (den tv ρ), b = 0 ∨ b = 1) ∧ ∃ r u, rts[t]? = some r ∧ Opn π B (N.tb f t) (pos q.1.1 (q.1.2.map (den tv ρ))) r u ∧ (toQ u).take nw = vals ρ (v + nw * q.2) nw ∧ u.length = 8 * ((nw + 3) / 4)) ∧
      Hi B N f tv ρ x l st pe rd off rts
  | .chk t :: l, st, pe, rd, off, rts => den tv ρ t = 0 ∧ Hi B N f tv ρ x l st pe rd off rts
  | .nz t :: l, st, pe, rd, off, rts => den tv ρ t ≠ 0 ∧ Hi B N f tv ρ x l st pe rd off rts
variable {x : List TowerField.K × List Q} {ptr : Tm → Nat} {k : KB} {V : Array Fm}
local notation "ρ" => fun v => ev (atom VT w) (Array.getD V v [])
theorem hs_w {t st rd off rts} : ∀ (l : List Fm) pe, Hs B N f x ((l.map SE.w ++ t).map (SE.c (atom VT w))) st pe rd off rts → Hs B N f x (t.map (SE.c (atom VT w))) st (pe ++ fl (l.map ee)) rd off rts
  | [], _, h => (List.append_nil _).symm ▸ h
  | y :: l, pe, h => by have := hs_w l _ h; rwa [List.append_assoc, ← fl_append] at this
theorem hs_skip {t st rd off rts} : ∀ n pe, Hs B N f x ((List.replicate n (SE.skip 1) ++ t).map (SE.c (atom VT w))) st pe rd off rts → ∃ m, m.length = 2 * n ∧ Hs B N f x (t.map (SE.c (atom VT w))) st (pe ++ m) rd off rts
  | 0, _, h => ⟨[], rfl, by simpa using h⟩
  | n + 1, pe, ⟨m, l, h⟩ => have ⟨u, a, h⟩ := hs_skip n _ h; ⟨m ++ u, by rw [List.length_append]; omega, List.append_assoc .. ▸ h⟩
theorem hs_pad {st rd off rts} : ∀ (s : List SE) pe, Hs B N f x (s.map (SE.c (atom VT w))) st pe rd off rts → ∃ m, Hs B N f x ((unpad s).map (SE.c (atom VT w))) st (pe ++ m) rd off rts
  | .w _ :: s, _, h | .skip _ :: s, _, ⟨_, _, h⟩ => have ⟨_, h⟩ := hs_pad s _ h; ⟨_, List.append_assoc .. ▸ h⟩
  | [], _, h | .com :: _, _, h | .coin _ :: _, _, h | .read .. :: _, _, h => ⟨[], by rw [List.append_nil]; exact h⟩
theorem pfx_ok {a s m y} (h : pfx a s m = some y) : s = a ++ y.1 ∧ y.2 = m := by
  obtain ⟨c, e⟩ := Option.ite_none_right_eq_some.1 h; cases e; exact ⟨by conv_lhs => rw [← List.take_append_drop a.length s, c], rfl⟩
theorem sl_ok (v n) : (sl' V v n).map ee = vals ρ v n := List.map_map
variable (F : Fr VT) (Z : Zx tv) (K : k.ok VT tv w)
include F Z K
theorem rds_ok {t nw v st pe rd off rts} (c : t ≠ 1) : ∀ qs s m y, m.ok VT tv w V → rds VT vid ptr k V t nw v qs s m = some y → Hs B N f x (s.map (SE.c (atom VT w))) st pe rd off rts →
    (∀ q ∈ qs, (∀ b ∈ q.1.2.map (den tv ρ), b = 0 ∨ b = 1) ∧ ∃ r u, rts[t]? = some r ∧ Opn π B (N.tb f t) (pos q.1.1 (q.1.2.map (den tv ρ))) r u ∧ (toQ u).take nw = vals ρ (v + nw * q.2) nw ∧ u.length = 8 * ((nw + 3) / 4)) ∧ y.2.ok VT tv w V ∧
      Hs B N f x (y.1.map (SE.c (atom VT w))) st pe rd off rts
  | [], _, _, _, o, e, h => by cases e; exact ⟨nofun, o, h⟩
  | q :: qs, .read _ _ b _ :: s, m, y, o, e, ⟨⟨r, u, a1, a2, a3, a4⟩, h⟩ => by
    obtain ⟨⟨rfl, rfl, rfl, bb⟩, e'⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨z, p, e⟩ := Option.bind_eq_some_iff.1 e'
    have p := sevs_ok F Z K _ _ _ _ o p; have := rds_ok c qs s _ _ p.2 e h
    rw [if_neg c] at a4; simp only [List.length_map, sl', List.length_range'] at a3 a4
    refine ⟨List.forall_mem_cons.2 ⟨?_, this.1⟩, this.2⟩
    rw [p.1, ← sl_ok, sl']
    exact ⟨List.forall_mem_map.2 fun y m => bit_ok (List.all_eq_true.1 bb y m), r, u, a1, a2, a3, a4⟩
theorem al_ok : ∀ l s m st pe rd off rts, m.ok VT tv w V → al VT vid ptr k V l s m = true → Hs B N f x (s.map (SE.c (atom VT w))) st pe rd off rts → Hi B N f tv ρ x l st pe rd off rts
  | [], _, _, _, _, _, _, _, _, _, _ => trivial
  | i :: l, s, m, st, pe, rd, off, rts, o, e, h => by
    rw [al] at e; split at e; swap; cases e
    next y a =>
    have ih := fun st pe rd off rts o => al_ok l y.1 y.2 st pe rd off rts o e
    cases i <;> simp only [al1, Option.ite_none_right_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff] at a
    · obtain ⟨rfl, q⟩ := pfx_ok a; exact ih _ _ _ _ _ (q ▸ o) (sl_ok (V := V) .. ▸ hs_w _ _ h)
    · next G v n =>
      obtain ⟨p, h⟩ := hs_pad _ _ h
      split at a; swap; cases a
      next u t q =>
      obtain ⟨⟨a1, a2, a3, a4, a5⟩, a⟩ := Option.ite_none_right_eq_some.1 a; cases a
      rw [q] at h; obtain ⟨hs, pad, z, y, b1, b2, b3, b4, b5, h⟩ := h
      refine ⟨hs, _, z, y, b1, b2.trans (List.append_assoc ..), b3, b4, fun c d => ?_, ih _ _ _ _ _ o h⟩
      have g : ∀ j < u.length, ee (u.getD j []) = cw 0 c j := fun j b => by
        have := congrArg (·[j]?) (b5 c d).2; simpa [b] using this
      obtain ⟨r, a5⟩ := Option.isSome_iff_exists.1 a5; obtain ⟨t, a5, a6⟩ := Option.bind_eq_some_iff.1 a5
      refine ⟨fun i b => ?_, fun i b => ?_⟩
      · have := KeccakPrograms.apl_sel (m := ((mat fun i => if i < G then Q.of (2 ^ i) else 0).getD · 0)) (j := i) (s := i) (cw 0 c 1) 128 fun j e => by
          rw [mat_get _ e]; split
          · exact (BitVec.getLsbD_ofNat ..).trans (by simp [Nat.testBit_two_pow, show i < 128 by omega])
          · rw [decide_eq_false (by omega)]; exact BitVec.getLsbD_zero
        rw [← g 1 (by omega), ← view_each F a5, show ee t = 0 from K.find a6, decide_eq_true (by omega), g 1 (by omega)] at this
        exact this.symm.trans BitVec.getLsbD_zero
      · have := congrArg (·[i]?) a4; simp only [sl', List.getElem?_map, List.getElem?_range b, List.getElem?_range' b, Option.map_some, Option.some.injEq, Nat.one_mul] at this
        beta_reduce; rw [this, g _ (by by_cases n = 1 <;> simp_all <;> (try split) <;> omega)]; simp [cw, show G ≠ 0 by omega]
    · obtain ⟨rfl, q⟩ := pfx_ok a; obtain ⟨r, u, b, h⟩ := h; exact ⟨r, u, b, ih _ _ _ _ _ (q ▸ o) h⟩
    · obtain ⟨rfl, a⟩ := a; obtain ⟨rfl, q⟩ := pfx_ok a; obtain ⟨r, u, b, ⟨c, d, c1, c2, c3, rfl⟩, h⟩ := h
      exact ⟨r, u, b, ⟨c, c1, c2, by simpa [sl', vals, Function.comp_def] using c3, sl_ok ..⟩, ih _ _ _ _ _ (q ▸ o) h⟩
    · obtain ⟨rfl, q⟩ := pfx_ok a; obtain ⟨u, b, h⟩ := hs_skip _ _ h; exact ⟨u, b, ih _ _ _ _ _ (q ▸ o) h⟩
    · have := rds_ok F Z K a.1 _ _ _ _ o a.2 h; exact ⟨this.1, ih _ _ _ _ _ this.2.1 this.2.2⟩
    · obtain ⟨z, p, r, q, u, t, a⟩ := a; cases a; have p := sev_ok F Z K _ _ _ o p
      exact ⟨by rw [den, p.1]; exact ((split_ok K _ _ _ q).trans (nrm_val rfl ..)).symm.trans (K.find t), ih _ _ _ _ _ p.2 h⟩
    · obtain ⟨z, p, u, t, a⟩ := a; cases a; have p := (sev_ok F Z K _).lin o p
      exact ⟨by rw [den, p.1]; exact K.find t, ih _ _ _ _ _ p.2 h⟩
omit F Z K
theorem agree_sound (hex : ∀ rd z y, ∃ c, Agree B N f rd z y c) (Z : Zx tv) {th ns body ref} {par : List Q} {st a} (h : agree VT vid th ptr V ns n0 par.length body ref = true)
    (e : Ex B N f (iop VT tv ns body par.toArray 0 []) st [] 0 [] [] a) : ∃ r x, vals r 0 par.length = par ∧ Hi B N f tv r (x, a.1) ref st [] 0 [] [] := by
  simp only [agree, Bool.and_eq_true, decide_eq_true_eq] at h
  have p := regs_ok (VT := VT) (a := []) (ex_pre hex _ _ _ _ _ _ _ _ _ e).1
  obtain ⟨K, x, u⟩ := walk_ok (vid := vid) (th := th) hex (fr_ok h.1.1) Z _ _ (regs 0 par.length).toArray _ {} _ _ _ _ _ _ e p fun _ m => by simp at m
  exact ⟨_, x, (sl_ok ..).symm.trans (h.1.2 ▸ p), al_ok (fr_ok h.1.1) Z K _ _ _ _ _ _ _ _ (fun _ m => by simp at m) h.2 (u x fun _ => rfl)⟩
#print axioms agree_sound
end TowerProofs.ReferenceVerifier
