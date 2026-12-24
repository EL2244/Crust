import TowerProofs.SealTopByteCheck
import TowerProofs.SmallSealSoundness
import TowerProofs.LeafFromBytes
/-! The seal from bytes: places of the lanes, format, the test of Good, and its values on machine words. -/
set_option synthInstance.maxSize 4000
namespace TowerProofs.GSeal.ImagePinning
open ReferenceVerifier SliceQuantum KeccakPrograms.ByteWires
/-- a lane is free, constant, or an earlier lane plus a constant; nh = hints. Gives places, constants, their number -/
def places (R : Raw) (nh : ℕ) : Array (Option ℕ) × Array TowerField.K × ℕ := Id.run do
  let nc := R.P.ncall; let nl := min ((nc + (nh + 11) / 12 + 63) / 64) 128 * 1600; let fr := NOL - 1
  let mut sr := (Array.range nl).map fun i => if i / 25 < nc ∨ i % 25 < 24 ∧ 12 * (i / 25 - nc) + i % 25 / 2 < nh then fr else NOL
  let mut fo : Array (Option (ℕ × TowerField.K)) := .replicate nl none; let mut ka : Array TowerField.K := .replicate nl 0
  for (p, x) in R.fx.toList.zip R.P.fx do for h in [0, 1] do
    let l := [p[2 * h]!, p[2 * h + 1]!, p[4 + h]!].filter (· ≠ NOL); let mut a := (l.filter (· % 2 = 0)).map (· / 2); let mut o := (l.filter (· % 2 = 1)).map (· / 2); let mut c := if h = 0 then KeccakPrograms.lo x.2.2 else KeccakPrograms.hi x.2.2
    if let ([u], [q]) := (a, o) then match fo.getD q none with
      | none => fo := fo.setIfInBounds q (some (u, c))
      | some y => a := [u, y.1]; c := c ^^^ y.2; o := []
    if o = [] ∧ 0 < a.length ∧ a.length ≤ 2 then
      let hi := a.foldl max 0; let lo := if a.length = 2 then a.foldl min NOL else NOL
      if sr.getD hi 0 = fr ∧ lo ≠ hi then sr := sr.setIfInBounds hi lo; ka := ka.setIfInBounds hi c
  let mut ps : Array (Option ℕ) := #[]; let mut n := 0
  for (s, i) in sr.zipIdx do
    if s = fr then ps := ps.push (some n); n := n + 1 else ps := ps.push (ps.getD s none); ka := ka.setIfInBounds i (ka.getD i 0 ^^^ ka.getD s 0)
  return (ps, ka, n)
variable (m : ByteArray) (i ni : ℕ) (k : Vk) (z : Array (Option ℕ) × Array TowerField.K × ℕ)
/-- m = section 0, k = vk0 of the leaf program, z = places, ni = items a slot -/
def vsOf : Vs := let u := fun j => ByteImages.r32 m (240 * i + 4 * j); let hb := min (u 4) 6; let NU := (z.2.2 + 32 * 2 ^ hb - 1) / 2 ^ (5 + hb); let kb := u 3 / 128 * NU * 2 ^ (hb - 2); let LN := max 8 (lg kb - 1)
  let f := fmtS m k.P.ncall i; let s := fun l => ((List.range' 1 l).map fun j => u (12 + 8 * j)).sum; let d := 2 ^ min (s (f.lv.length - 1)) 40
  ⟨{ k with f := { f with LN, ns := ni * f.ns, nU := z.1.size / 1600, mf := (kb * 256 + d - 1) / d, lv := f.lv.zipIdx.map fun x => { x.1 with lk := LN + 5 - s x.2 } } }, hb, NU, lg (NU * 2 ^ (5 + hb)), (z.1.getD · none), (z.2.1.getD · 0)⟩
instance (s : Vs) : Decidable s.Num := by unfold Vs.Num; infer_instance
instance (s : Vs) : Decidable s.Bd := by unfold Vs.Bd; infer_instance
abbrev q0 (s : Vs) : ReferenceVerifier.Lv := s.k.f.lv.headD ⟨0, 0, 0, 0, 0, 0, 0⟩
def coreL (s : Vs) (ps : Array (Option ℕ)) : List Bool := let k := s.k; let f := k.f
  [k.schedB, decide (f.X ≤ 12 ∧ f.gg + 3 + k.NRB ≤ 32 ∧ f.neu ≤ f.nU ∧ f.gg + 1 ≤ f.LN ∧ f.ns = k.ni * 2 ^ (f.gg + 4) ∧ 0 < f.neu ∧ k.LC ≤ 16 ∧ 0 < k.P.az.length), decide s.Num, decide s.Bd, ps.all (·.all (· < 2 ^ s.PB))]
def goodL (s : Vs) (ps : Array (Option ℕ)) (c : (LvC ⊕ UdC) × List LvC) : List Bool := let f := s.k.f; decide (0 < f.lv.length ∧ (q0 s).fb = 1 ∧ ReferenceVerifier.Bot f (q0 s) f.lv.tail c.2 c.1) :: coreL s ps
attribute [local irreducible] Vk.schedB in
theorem core_of {s : Vs} {ps} (e : s.PS = (ps.getD · none)) (cb : s.k.f.CB = cbQ) (h : (coreL s ps).all id = true) : s.Core := by
  simp only [coreL, List.all_cons, List.all_nil, id, Bool.and_eq_true, decide_eq_true_eq, and_true] at h
  obtain ⟨b, d, n, o, p⟩ := h
  refine ⟨⟨cb, Vk.sched_of _ b, d⟩, n, o, fun i y u => ?_⟩
  rw [e, Option.mem_def] at u; dsimp only at u; rw [Array.getD_eq_getD_getElem?] at u
  cases v : ps[i]? <;> rw [v] at u <;> cases u
  simpa using Array.all_eq_true_iff_forall_mem.mp p _ (Array.mem_of_getElem? v)
attribute [local irreducible] ReferenceVerifier.Bot in
theorem good_of {s : Vs} {ps c} (e : s.PS = (ps.getD · none)) (con : s.k.f.CB = cbQ ∧ ∀ i < 4, lcQ.TH i = s.k.f.th i ∧ lcQ.RV i = s.k.f.v i) (h : (goodL s ps c).all id = true) : s.GoodU (q0 s) s.k.f.lv.tail c.1 c.2 := by
  simp only [goodL, List.all_cons, id, Bool.and_eq_true, decide_eq_true_eq] at h
  have o := core_of e con.1 h.2
  exact ⟨⟨⟨by have := h.1.1; revert this; unfold q0; cases s.k.f.lv <;> simp, h.1.2⟩, con, o.k.sch, o.k.num⟩, o.num, o.bd, o.ps⟩
theorem vs_good {c} (h : (goodL (vsOf m i ni k z) z.1 c).all id = true) : (vsOf m i ni k z).GoodU (q0 (vsOf m i ni k z)) (vsOf m i ni k z).k.f.lv.tail c.1 c.2 := good_of rfl ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩ h
/-- the levels with uniform queries: all but the last fixed, the last seeded -/
def lus (s : Vs) : List VO.Lu := let f := s.k.f; let e := (f.lv.getLastD (q0 s)).lk
  f.lv.zipIdx.map fun x => ⟨x.1.fb + if x.2 = 0 then 6 else 0, x.1.lk + 4, x.1.np, f.mf * 2 ^ (x.1.lk - e), x.1.t, x.1.nco * 2 ^ x.1.lk - 1, x.1.gq, x.1.gf, ByteImages.r32 m (240 * i + 72 + 32 * x.2) - 1⟩
instance (f L p) : Decidable (VO.Ct f L p) := by unfold VO.Ct VO.Nm; infer_instance
instance (f L p) : Decidable (VO.Cs f L p) := by unfold VO.Cs VO.Nm; infer_instance
instance decU (f Z) : ∀ r L, Decidable (VO.Up f Z L r)
  | [], _ => by unfold VO.Up; infer_instance
  | u :: r, _ => have := decU f Z r u.1; by unfold VO.Up; infer_instance
def goodP (s : Vs) (ps : Array (Option ℕ)) (L Z : VO.Lu × LvC) (r : List (VO.Lu × LvC)) : List Bool :=
  decide (VO.Ct s.k.f L.1 L.2 ∧ L.1.R = 7 ∧ L.1.np = 13 ∧ L.1.nv = s.k.f.LN + 9) :: decide (VO.Cs s.k.f Z.1 Z.2) :: decide (VO.Up s.k.f Z.1 L.1 r) :: coreL s ps
theorem goodP_of {s : Vs} {ps L Z r} (e : s.PS = (ps.getD · none)) (cb : s.k.f.CB = cbQ) (h : (goodP s ps L Z r).all id = true) : s.GoodP L Z r := by
  simp only [goodP, List.all_cons, id, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨core_of e cb h.2.2.2, ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2.1⟩, h.2.2.1⟩
/-- any table function, seen on machine words -/
def lift (tv : ℕ → List (List Q) → Q) (t : ℕ) (f : List (List W)) : W := W.ψ (tv t (f.map (List.map W.φ)))
theorem lift_ok (tv t f) : W.φ (lift tv t f) = tv t (f.map (List.map W.φ)) := W.φψ _
/-! tables that share one run: tv t F = out t F (core (F.take n)); core is run once for equal arguments -/
section
variable {σ : Type} (n : ℕ) (core : List (List Q) → σ) (out : ℕ → List (List Q) → Thunk σ → Q) (ρ : ℕ → Q)
def stepC (s : Array W × List (List ℕ) × Thunk σ) (x : Op) : Array W × List (List ℕ) × Thunk σ := match s, x with
  | (v, k, r), .tab t f => let F := f.map (List.map fun i => W.φ (v.getD i 0))
    if f.take n = k then (v.push (W.ψ (out t F r)), k, r) else let r' := Thunk.mk fun _ => core (F.take n); let y := W.ψ (out t F r')
      if n ≤ f.length ∧ (f.take n).all (·.all (· < v.size)) then (v.push y, f.take n, r') else (v.push y, k, r)
  | (v, c), x => (v.push (x.ev (fun _ _ => 0) ρ v), c)
def testC (p : Array Op × List (ℕ × Bool)) : Bool := let v := (p.1.foldl (stepC n core out ρ) (#[], [], .mk fun _ => core [])).1; p.2.all fun c => let y := v.getD c.1 0; decide (y.h = 0 ∧ y.l = 0) = c.2
theorem testC_eq (p) : testC n core out ρ p = test (lift fun t F => out t F (.mk fun _ => core (F.take n))) ρ p := by
  have : ∀ (l : List Op) v k r, (∀ a ∈ k, ∀ i ∈ a, i < v.size) → (r = .mk fun _ => core (k.map (List.map fun i => W.φ (v.getD i 0)))) →
      (l.foldl (stepC n core out ρ) (v, k, r)).1 = l.foldl (fun v x => v.push (x.ev (lift fun t F => out t F (.mk fun _ => core (F.take n))) ρ v)) v := fun l => by
    induction l with
    | nil => exact fun _ _ _ _ _ => rfl
    | cons x l ih =>
      intro v k r a b
      have ih := fun y k r (a : ∀ a ∈ k, ∀ i ∈ a, i < v.size) (b : r = .mk fun _ => core (k.map (List.map fun i => W.φ (v.getD i 0)))) => ih (v.push y) k r (fun c m i u => by rw [Array.size_push]; exact (a c m i u).trans (Nat.lt_succ_self _))
        (b.trans (congrArg (fun z => Thunk.mk fun _ => core z) (List.map_congr_left fun c m => List.map_congr_left fun i u => by simp [Array.getElem?_push, (a c m i u).ne])))
      cases x with
      | tab t f =>
        have e0 : (f.map (List.map (v.getD · 0))).map (List.map W.φ) = f.map (List.map fun i => W.φ (v.getD i 0)) := by rw [List.map_map]; exact List.map_congr_left fun _ _ => List.map_map ..
        rw [List.foldl_cons, List.foldl_cons, Op.ev, lift, e0, stepC]
        split_ifs with e g
        · subst e b; rw [← List.map_take]; exact ih _ _ _ a rfl
        · exact ih _ _ _ (by simpa using g.2) (by rw [List.map_take])
        · exact ih _ _ _ a b
      | _ => exact ih _ _ _ a b
  unfold testC test slp; rw [← Array.foldl_toList, ← Array.foldl_toList, this _ #[] [] (.mk fun _ => core []) nofun rfl]
end
def coreS (s : Vs) (F : List (List Q)) : Option Vs.Res := let a := (F.getD · []); let Z := (a 0).toArray; VP.run (VP.gd Z) (s.back (a 1).reverse (s.ents (a 2) (a 3)) ((a 4).headD 0)) s.sched 0
def outS (s : Vs) (t : ℕ) (F : List (List Q)) (r : Thunk (Option Vs.Res)) : Q := match r.get with | none => 1 | some o => if t = 0 then 0 else if t = 1 then o.v else s.wt o (F.getD 5 [])
theorem testS_ok {s : Vs} {ρ ptr pa l} (h : testC 5 (coreS s) (outS s) ρ (cps ptr pa l {} []) = true) : Holds s.tv ρ l := by
  rw [testC_eq] at h
  refine (?_ : _ = s.tv) ▸ test_ok (lift_ok _) h
  funext t F; simp only [outS, coreS, Vs.tv, Thunk.get, List.getD_eq_getElem?_getD, List.getElem?_take, Nat.reduceLT, if_true]; rfl
#print axioms testS_ok
#print axioms vs_good
#print axioms goodP_of
end TowerProofs.GSeal.ImagePinning
