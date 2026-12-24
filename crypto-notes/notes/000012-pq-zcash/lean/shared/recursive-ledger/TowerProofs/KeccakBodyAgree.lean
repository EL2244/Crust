import TowerProofs.NlVerifier
import TowerProofs.AgreeSound
/-! agreeK = true: a transcript accepted by the tree of a generated body is accepted by the tree of the reference. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxRecDepth 20000
namespace TowerProofs.ReferenceVerifier
open TowerProofs.SlotProgramsModel TowerProofs.FamilyFormats
open TowerProofs.KeccakPrograms (e lo hi rdz lanes tail allAr)
variable {π : FamilyFormats.Par}
abbrev TK (π : FamilyFormats.Par) := IOP St (Cell0 π) (List TowerField.K) (List Q × List Q)
open Classical in
noncomputable def finK (nh : Nat) (cks : List Ins) (a : List Q × List Q) : TK π := if ∃ hs : List TowerField.K, hs.length = nh ∧ Holds (fun _ _ => 0) ((a.2 ++ hs.map e).getD · 0) cks then .ret a else .rej
/-- messages, coins and reads, then all checks at once; output: statement, variables -/
noncomputable def treeK (ncap : Nat) (evs : List KeccakPrograms.HI) (nh : Nat) (cks : List Ins) : TK π := (KeccakPrograms.iop #[] ncap evs #[] 0 [] 0 default).bind (finK nh cks)
def Ln (l : List Q) : Prop := ∀ x ∈ l, ∃ u, x = e u
theorem Ln.app {v : Array Q} {l : List Q} (a : Ln v.toList) (b : Ln l) : Ln (v ++ l).toList := by rw [Array.toList_appendList]; exact List.forall_mem_append.2 ⟨a, b⟩
theorem sz_app (v : Array Q) (l : List Q) : (v ++ l).size = v.size + l.length := by rw [← Array.length_toList, Array.toList_appendList, List.length_append, Array.length_toList]
theorem ln_rdz (z) : ∀ l o, Ln (rdz z l o)
  | [], _ => nofun
  | some _ :: l, _ => ln_rdz z l _
  | none :: l, _ => List.forall_mem_cons.2 ⟨⟨_, rfl⟩, ln_rdz z l _⟩
theorem ln_lanes (y) : Ln (lanes y) := fun _ m => have ⟨_, h⟩ := List.mem_ofFn.1 m; ⟨_, h.symm⟩
theorem Ln.ex : ∀ {l}, Ln l → ∃ hs : List TowerField.K, hs.map e = l
  | [], _ => ⟨[], rfl⟩
  | _ :: _, h => have ⟨u, a⟩ := h _ (.head _); have ⟨r, b⟩ := Ln.ex fun x m => h x (.tail _ m); ⟨u :: r, by rw [a, ← b]; rfl⟩
variable {B : St × St → Prop} {N : KFm π} {f : N.X} {VB VT : Array (Array Q)} {vid : Array Q → Nat × Q}
theorem strip_ok {nc p m a} {F : _ → TK π} (H : ∀ (v : Array Q) nz cap sj sd st zs rts, v.size = m → Ln v.toList → Ex B N f (KeccakPrograms.iop VB nc p v nz cap sj sd) st zs rts a → F (cap.take 4, v.toList) = .ret (a.1, a.2.take m)) :
    ∀ evs body (v : Array Q) nz cap sj sd st zs rts, strip evs body v.size = some (p, m) → Ln v.toList → Ln cap → Ex B N f (KeccakPrograms.iop VB nc body v nz cap sj sd) st zs rts a →
      Ex B N f ((KeccakPrograms.iop #[] nc evs v nz cap sj sd).bind F) st zs rts (a.1, a.2.take m) := by
  intro evs; induction evs with
  | nil => intro body v nz cap sj sd st zs rts s l _ x; cases s; rw [KeccakPrograms.iop, IOP.bind, H _ _ _ _ _ _ _ _ rfl l x]; exact .ret
  | cons i evs ih =>
    intro body v nz cap sj sd st zs rts s l c x
    unfold strip at s; split at s <;> rename_i q <;> (try cases q) <;> (try simp only [Option.ite_none_right_eq_some, reduceCtorEq] at s) <;> simp only [KeccakPrograms.iop] at x ⊢
    · obtain ⟨rfl, s⟩ := s
      cases x with
      | free m x => beta_reduce at x; split at x <;> cases x
      | step a1 a2 a3 a4 x =>
        beta_reduce at a4; split_ifs at a4 with u w w <;> cases a4 <;>
          exact .step (n' := 0) (n'' := 0) a1 a2 a3 (by simp only [u, w, if_true, if_false]; rfl) fun y g => ih _ _ _ _ _ _ _ _ _ s l (List.forall_mem_append.2 ⟨c, ln_rdz _ _ _⟩) (x y g)
    · obtain ⟨rfl, s⟩ := s
      split at x; cases x
      next n => rw [if_neg n]; exact ih _ _ _ _ _ _ _ _ _ (by rwa [sz_app, List.length_take_of_le (Nat.not_lt.1 n)]) (l.app fun y m => c y (List.mem_of_mem_take m)) c x
    · obtain ⟨rfl, s⟩ := s
      cases x with
      | free m x => cases x
      | step a1 a2 a3 a4 x =>
        beta_reduce at a4; split at a4 <;> cases a4
        next n => exact .step (n'' := 0) a1 a2 a3 (if_neg n).symm fun y g => ih _ _ _ _ _ _ _ _ _ (by rwa [sz_app, sz_app, (KeccakPrograms.rdz_ok ..).1, KeccakPrograms.lanes, List.length_ofFn]) ((l.app (ln_rdz _ _ _)).app (ln_lanes _)) c (x y g)
    · exact ih _ _ _ _ _ _ _ _ _ (by rwa [sz_app, KeccakPrograms.lanes, List.length_ofFn]) (l.app (ln_lanes _)) c x
    · obtain ⟨⟨rfl, rfl, rfl⟩, s⟩ := s
      cases x with | read a1 a2 a3 a4 x =>
      beta_reduce at x; split at x; cases x
      next n => exact .read a1 a2 a3 a4 (by
        beta_reduce; rw [if_neg n]; exact ih _ _ _ _ _ _ _ _ _ (by rwa [sz_app, List.length_map, List.length_take_of_le (Nat.not_lt.1 n)]) (l.app (List.forall_mem_map.2 fun _ _ => ⟨_, rfl⟩)) c x)
theorem iop_tail {nc nz cap sj sd st zs rts a} : ∀ p v, allAr p = true → Ex B N f (KeccakPrograms.iop VB nc p v nz cap sj sd) st zs rts a → ∃ E, tail VB p v = some E ∧ a = (cap.take 4, E.toList)
  | [], v, _, x => by cases x; exact ⟨v, rfl, rfl⟩
  | .ar i :: p, v, o, x => by
    simp only [allAr, Bool.and_eq_true] at o
    cases i
    case inp => rw [KeccakPrograms.iop] at x; split at x <;> cases x; exact ⟨_, ‹_›, rfl⟩
    case mux => exact iop_tail p _ o.2 x
    all_goals simp only [KeccakPrograms.iop, tail] at x ⊢; split at x; exact iop_tail p _ o.2 x; cases x
theorem tail_pre {E} : ∀ p (v : Array Q), allAr p = true → tail VB p v = some E → v.toList <+: E.toList
  | [], _, _, h => by cases h; exact List.prefix_refl _
  | .ar i :: p, v, o, h => by
    simp only [allAr, Bool.and_eq_true] at o
    have ap : ∀ y : List Q, tail VB p (v ++ y) = some E → v.toList <+: E.toList := fun y h => (List.prefix_append _ y).trans (by simpa using tail_pre p _ o.2 h)
    cases i <;> simp only [tail] at h <;> first | exact ap _ h | (split at h; exact ap _ h; cases h)
theorem sh64 (b : TowerField.K) : Q.of (2 ^ 64) * e b = q2 0 b := by
  have t : ∀ i < 64, Q.of (2 ^ 64) * Q.of (2 ^ i) = Q.of (2 ^ (64 + i)) := by decide +kernel
  rw [← Q.apl_id (e b), ← Q.apl_id (q2 0 b), apl_map (mul_add _) (mul_zero _), ← KeccakPrograms.apl_hi, e, ← KeccakPrograms.apl_lo]
  exact Q.apl_congr _ _ fun i _ => by split; exact t i ‹_›; rfl
variable {w : Nat → Q} (F : Fr VT) (LO : ∀ u, ap VT 128 (e u) = e u)
include LO in
theorem lane_at {r u} (h : w r = e u) : atom VT w (4096 * r + 129) = e u := by
  rw [atom, if_neg (by omega), show (4096 * r + 129 - 1) % 4096 = 128 by omega, show (4096 * r + 129 - 1) / 4096 = r by omega, h]; exact LO u
include F in
theorem formK_ok (c) : ∀ ts r, formK VB VT vid c ts = some r → ev (atom VT w) r = formV VB c (ts.map fun t => (t.1, t.2.1, ev (atom VT w) t.2.2))
  | [], _, e => by cases e; simp [ev, atom, formV]
  | t :: l, r, e => by
    simp only [formK, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨y, p, u, q, e⟩ := e; cases e; rw [ev_append, ev_scale, formK_ok c l u q, List.map_cons, formV, vw]; congr 2
    split at p <;> simp only [*, if_true, if_false]
    · cases p; rfl
    · exact view_each F p
include F LO
theorem walkK_ok {E : Array Q} : ∀ p (v : Array Q) (X : Array Fm) h k, allAr p = true → tail VB p v = some E → X.toList.map (ev (atom VT (E.toList.getD · 0))) = v.toList → KB.ok VT (fun _ _ => 0) (E.toList.getD · 0) k →
    Ln (List.map (ev (atom VT (E.toList.getD · 0))) h) → (walkK VB VT vid p X h k).2.ok VT (fun _ _ => 0) (E.toList.getD · 0) ∧ Ln ((walkK VB VT vid p X h k).1.map (ev (atom VT (E.toList.getD · 0))))
  | [], _, _, _, _, _, _, _, K, l => ⟨K, l⟩
  | .ar i :: p, v, X, h, k, o, t, hX, K, l => by
    simp only [allAr, Bool.and_eq_true] at o
    have sz : X.size = v.toList.length := by simpa using congrArg List.length hX
    have g : ∀ r, ev (atom VT (E.toList.getD · 0)) (X.getD r []) = v.getD r 0 := fun r => by
      simp only [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, ← hX, List.getElem?_map]; cases X.toList[r]? <;> rfl
    have rg : ∀ {y : List Q}, tail VB p (v ++ y) = some E → (regs X.size y.length).map (ev (atom VT (E.toList.getD · 0))) = y := fun h => sz ▸ regs_ok (by simpa using tail_pre p _ o.2 h)
    have nx : ∀ {o : List Q} {y : List Fm}, y.map (ev (atom VT (E.toList.getD · 0))) = o → (X ++ y).toList.map (ev (atom VT (E.toList.getD · 0))) = (v ++ o).toList := fun h => by
      rw [Array.toList_appendList, Array.toList_appendList, List.map_append, hX, h]
    simp only [regs, List.map_map, Function.comp_def, ev_pl] at rg
    have ak := fun y c => ar_ok (vid := vid) (r := X.size) (th := 999999999) (x := fun _ => 0) (o := y) F (fun _ _ _ _ => rfl) K (i.map (X.getD · [])) c
    simp only [Ins.map_map, g] at ak
    cases i <;> simp only [tail] at t <;> simp only [walkK]
    case inp =>
      have a := lane_at (w := (E.toList.getD · 0)) LO (List.cons.inj (rg t)).1
      exact walkK_ok p _ _ _ _ o.2 t (nx (by simp only [lane, List.map_cons, List.map_nil, ev, a, one_mul, add_zero])) K (List.map_append ▸ List.forall_mem_append.2 ⟨l, by
        simp only [lane, List.map_cons, List.map_nil, ev, a, one_mul, add_zero]; exact List.forall_mem_singleton.2 ⟨_, rfl⟩⟩)
    case mux x _ _ =>
      have a := lane_at (w := (E.toList.getD · 0)) LO (List.cons.inj (rg t)).1; have b := lane_at (w := (E.toList.getD · 0)) LO (List.cons.inj (List.cons.inj (rg t)).2).1
      refine walkK_ok p _ _ _ _ o.2 t (nx (by simp only [lane, List.map_cons, List.map_nil, ev, a, b, one_mul, add_zero])) (K.put ?_) l
      simp only [Fact.ok, cell, ev, a, b, g, one_mul, add_zero, sh64]; rw [e, q2_add]; simpa [lo, hi] using q2_eta (v.getD x 0)
    case form ts c =>
      refine walkK_ok p _ _ _ _ o.2 t (nx ?_) K l
      cases q : formK VB VT vid c _
      · exact congrArg (· :: []) ((ev_pl _).trans (List.cons.inj (rg t)).1)
      · simp only [Option.map_some, Option.getD_some, List.map_cons, List.map_nil, ev_nf, formK_ok F _ _ _ q, List.map_map, Function.comp_def, g]
    all_goals
      split at t; swap; cases t
      next y c =>
      have := ak y c fun z u => by subst u; exact (List.cons.inj (rg t)).1
      exact walkK_ok p _ _ _ _ o.2 t (nx this.1) this.2 l
omit LO in
theorem al_holds {tv ptr V} {k : KB} (Z : Zx tv) (K : k.ok VT tv w) : ∀ l m, (l.all fun | .chk _ | .nz _ => true | _ => false) = true → m.ok VT tv w V → al VT vid ptr k V l [] m = true → Holds tv (fun v => ev (atom VT w) (V.getD v [])) l
  | [], _, _, _, _ => ⟨nofun, nofun⟩
  | i :: l, m, c, o, x => by
    rw [al] at x; split at x; swap; cases x
    next y a =>
    rw [List.all_cons, Bool.and_eq_true] at c
    cases i <;> (try cases c.1) <;> simp only [al1, Option.bind_eq_bind, Option.bind_eq_some_iff] at a
    · obtain ⟨z, p, r, q, u, t, a⟩ := a; cases a; have p := sev_ok F Z K _ _ _ o p; have h := al_holds Z K l _ c.2 p.2 x
      exact ⟨fun s n => (List.mem_cons.1 n).elim (fun n => by cases n; rw [den, p.1]; exact ((split_ok K _ _ _ q).trans (nrm_val rfl ..)).symm.trans (K.find t)) (h.1 s), fun s n => h.2 s ((List.mem_cons.1 n).resolve_left nofun)⟩
    · obtain ⟨z, p, u, t, a⟩ := a; cases a; have p := (sev_ok F Z K _).lin o p; have h := al_holds Z K l _ c.2 p.2 x
      exact ⟨fun s n => h.1 s ((List.mem_cons.1 n).resolve_left nofun), fun s n => (List.mem_cons.1 n).elim (fun n => by cases n; rw [den, p.1]; exact K.find t) (h.2 s)⟩
omit F LO
theorem agreeK_pre {ptr body evs nh cks nc st a} (h : agreeK VB VT vid ptr body evs nh cks = true) (x : Ex B N f (KeccakPrograms.iop VB nc body #[] 0 [] 0 default) st [] [] a) :
    ∃ b, b <+: a.2 ∧ Ex B N f (treeK nc evs nh cks) st [] [] (a.1, b) := by
  unfold agreeK at h; split at h; swap; cases h
  next p m s =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨_, List.take_prefix _ _, strip_ok (fun v nz cap sj sd st zs rts z l x => ?_) _ _ #[] _ _ _ _ _ _ _ s nofun nofun x⟩
  obtain ⟨E, t, rfl⟩ := iop_tail _ _ h3 x
  have LO : ∀ u, ap VT 128 (e u) = e u := fun u => (Q.apl_congr _ _ fun i c => of_decide_eq_true (List.all_eq_true.1 h2 i (List.mem_range.2 c))).trans ((KeccakPrograms.apl_lo (fun i => Q.of (2 ^ i)) u).trans (Q.apl_id _))
  have pr := tail_pre _ _ h3 t
  have hX : ((List.range m).map lane).map (ev (atom VT (E.toList.getD · 0))) = v.toList := List.ext_getElem (by simp [z]) fun i a b => by
    obtain ⟨u, y⟩ := l _ (List.getElem_mem b); obtain ⟨r, q⟩ := pr
    simp only [List.getElem_map, List.getElem_range, lane, ev, one_mul, add_zero, y]
    exact lane_at LO (by rw [← q, List.getD_append _ _ _ _ b, ← y]; exact List.getD_eq_getElem _ _ b)
  obtain ⟨K, n⟩ := walkK_ok (vid := vid) (fr_ok h1) LO p v ((List.range m).map lane).toArray [] {} h3 t hX (fun _ m => by simp at m) nofun
  obtain ⟨hs, y⟩ := n.ex
  rw [finK, if_pos, ← z]; exact congrArg (fun l => IOP.ret (_, l)) (List.prefix_iff_eq_take.1 pr)
  refine ⟨hs, by simpa [h4] using congrArg List.length y, ?_⟩
  have := al_holds (fr_ok h1) (fun _ _ _ _ => rfl) K _ _ h5 (fun _ m => by simp at m) h6
  rw [y, ← hX, ← List.map_append]; convert this using 2
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getD_eq_getD_getElem?, List.getElem?_toArray]; cases (_ ++ _ : List Fm)[(_ : Nat)]? <;> rfl
theorem agreeK_sound {ptr body evs nh cks nc st a} (h : agreeK VB VT vid ptr body evs nh cks = true) (x : Ex B N f (KeccakPrograms.iop VB nc body #[] 0 [] 0 default) st [] [] a) :
    ∃ b, Ex B N f (treeK nc evs nh cks) st [] [] (a.1, b) := (agreeK_pre h x).imp fun _ y => y.2
#print axioms agreeK_sound
@[simp] theorem den_sm {tv ρ} (l) : den tv ρ (sm l) = (l.map (den tv ρ)).sum := by
  have : ∀ l, ((halve l).map (den tv ρ)).sum = (l.map (den tv ρ)).sum := fun l => by induction l using halve.induct <;> simp_all [halve, add_assoc]
  rw [sm, den_sum]; generalize l.length.log2 = n; induction n with
  | zero => rfl
  | succ n ih => rw [Nat.repeat, this, ih]
end TowerProofs.ReferenceVerifier
