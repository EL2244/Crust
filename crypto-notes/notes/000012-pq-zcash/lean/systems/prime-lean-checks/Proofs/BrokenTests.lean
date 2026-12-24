import Proofs.Paid
import Proofs.CoinedFree
import Proofs.ArchiveHistoryLaws
import HostPrograms.Attacks
/-! A harm contradicts the claims; the Bool tests imply the statements on broken variants. -/
namespace PrimeDesign
theorem page_of {B : List Page} {r : Res} (h : B.map (fun g => (g.ht, g.b)) = r.ch.bodies) {b} (hb : b ∈ r.ch.bodies) : ∃ g ∈ B, (g.ht, g.b) = b :=
  List.mem_map.mp (h ▸ hb)
theorem rks_len {c E L} {g : Page} (h : Spelled E L (g.ok c) ()) : g.b.eff.rks.length = g.lines.length := by
  have := ok_self h.1
  generalize (g.ok c).log E = L' at this
  simp only [Page.ok, ok_bind, ok_need] at this
  obtain ⟨l, h1, _, _, _, _, _, _, _, _, _, _, e, _⟩ := this
  rw [e]; exact (ok_mapM.mp h1).len.symm
theorem loses_not (hist M k) : Loses hist M k → ¬ SafeBy hist M := fun ⟨c, E, acc, bs, D, N, r, hc, _, hw, hx, n1, n2, n3, d⟩ S => by
  obtain ⟨B, F, K, A⟩ := ((S c E acc bs D N r hc hw hx).2.resolve_left n1).resolve_left n2
  replace A := A.resolve_left n3
  cases k with
  | inflates => exact absurd F.pool.2 (Int.not_le.mpr d)
  | twice => obtain ⟨x, hx, d⟩ := d; exact absurd (F.dbl x hx) (Nat.not_le.mpr d)
  | steals =>
    obtain ⟨x, hx, a, ha, so, _, b, hb, hit, no⟩ := d
    obtain ⟨g, hg, rfl⟩ := page_of F.pagesOk.1 hb
    obtain ⟨_, m, e1⟩ := List.mem_map.mp (((F.named x hx).2.2 g hg).mp hit)
    obtain ⟨y, hy, hs, rfl⟩ := mem_spent.mp m
    replace e1 : y.o = x.o := e1
    obtain ⟨w, hw⟩ := AuthorityProofs.zip_mem' (l := g.b.eff.rks) (by have := rks_len (F.pagesOk.2 g hg); omega) hy
    obtain ⟨_, _, _, _, h⟩ := (A.used g hg a).1 (false, w) (.inl ⟨_, hw, hs, e1 ▸ ha, rfl⟩)
    obtain ⟨p, ⟨hp, e, _⟩, _⟩ := h so
    exact no p hp e
  | replays => obtain ⟨p, hp, a, d⟩ := d; exact absurd (K.single p hp (.inl a)) (Nat.not_le.mpr d)
  | overcharges =>
    obtain ⟨p, hp, b, hb, x, hx, e, d⟩ := d; obtain ⟨g, hg, rfl⟩ := page_of F.pagesOk.1 hb
    exact absurd (K.fold p hp g hg x hx e).2.1 (Nat.not_le.mpr d)
  | late =>
    obtain ⟨p, hp, b, hb, x, hx, e, d⟩ := d; obtain ⟨g, hg, rfl⟩ := page_of F.pagesOk.1 hb
    exact absurd ((K.cancel p hp g hg).1 x hx e) (Nat.not_le.mpr d)
  | diverts => obtain ⟨p, hp, _, y, hy, _, j, hj, d⟩ := d; exact d (K.own p hp y hy j hj)
theorem fools_not (ck k) : Fools ck k → ¬ SeenBy ck := fun ⟨Q, c, E, acc, bs, D, N, r, as, ss, hc, _, hw, hx, hs, sub, n1, n2, n3, d⟩ S => by
  obtain ⟨B, F, T, _, _, O⟩ := (((S Q c E acc bs D N r as ss hc hw hx hs sub).resolve_left n1).resolve_left n2).resolve_left n3
  cases k with
  | fee => obtain ⟨z, hz, b, hb, e, d⟩ := d; exact absurd (T z hz b hb e).1.2.2.2 (Int.not_le.mpr d)
  | name => obtain ⟨y, hy, z, hz, e, d⟩ := d; exact absurd (O y hy z hz e) (Nat.not_le.mpr d)
  | lost =>
    obtain ⟨z, hz, b, hb, one, e, nil, x, hx, f, v, d⟩ := d
    obtain ⟨g, hg, m⟩ := List.mem_flatMap.mp ((F.named x hx).1.mp f)
    have eg : (g.ht, g.b) = b := List.mem_singleton.mp (one ▸ F.pagesOk.1 ▸ List.mem_map_of_mem hg)
    obtain ⟨_, ks, ps, P, _, e1, _, _, h, _⟩ := (T z hz b hb e).2 g hg eg
    rw [nil, List.map_nil, List.map_eq_nil_iff] at e1
    rw [e1, List.append_nil] at P
    subst eg
    rcases (h _ (P.subset m)).1 with h | ⟨s, hs, h⟩
    · exact absurd v (by rw [show x.o.v = 0 from h]; decide)
    · exact d s hs h
theorem not_mints : ¬ Mints take := fun ⟨c, E, acc, bs, D, N, r, iss, s, hc, _, hw, hx, e, hs, n1, n2, d⟩ => by
  have q : coins iss bs N.safe = coinsBy take iss bs >>= fun s => pure (s, []) := by rw [e]; rfl
  have := CoinSets.coined_of histFile_ok c E acc bs D N r iss s [] hc hw hx (by rw [q, run_ok hs]; rfl)
  rw [q, log_ok hs] at this
  simp only [show ∀ x : (List Coin × List Coin) × List W, (pure x : Pg _).log E = [] from fun _ => rfl, List.append_nil] at this
  exact absurd ((this.resolve_left n1).resolve_left n2).2.2.1 (Int.not_le.mpr d)
namespace KernelDemo
theorem cx_ok : cx.Ok := by unfold Cfg.Ok; decide
theorem loses_of {hist hist' : Cfg → Hist} (e1 : hist = hist') {M M' : Variant} (e2 : M = M') {k} (p : Pg (List Str × Dag (hist' cx) × Named))
    (h : (go p).1.any (loses cx (hist' cx) (M' cx _) k)) : Loses hist M k := by
  subst e1 e2
  obtain ⟨d, _, h⟩ := (Option.any_eq_true _ _).mp h
  simp only [loses, meets_ok, decide_eq_true_eq] at h
  obtain ⟨r, hr, a1, a2, a3⟩ := h
  obtain ⟨n1, n2, n3⟩ := clean_ok a1
  refine ⟨cx, E, all, _, _, _, r, cx_ok, rfl, hr, fun s hs _ _ _ _ _ => a2 hs, n1, n2, n3, ?_⟩
  cases k <;> simp only [done, go_eq, decide_eq_true_eq, Option.any_eq_true] at a3
  case steals => obtain ⟨x, hx, ⟨a, _⟩, hy, rfl, h⟩ := a3; exact ⟨x, hx, a, hy, h⟩
  all_goals exact a3
theorem mints_of {hist : Cfg → Hist} (e1 : histFile = hist) {tk} (p : Pg (List Str × Dag (hist cx) × Named))
    (h : (go p).1.any (mints cx (hist cx) tk)) : Mints tk := by
  subst e1
  obtain ⟨d, _, h⟩ := (Option.any_eq_true _ _).mp h
  simp only [mints, meets_ok, decide_eq_true_eq] at h
  obtain ⟨r, hr, s, hs, a1, a2, a0, a3⟩ := h
  exact ⟨cx, E, all, _, _, _, r, ten, s, cx_ok, rfl, hr, fun s hs _ _ _ _ _ => a2 hs, a0, hs, (tidy_ok a1).1, (tidy_ok a1).2, a3⟩
theorem fools_of {hist : Cfg → Hist} (e1 : histFile = hist) {ck k} (p : Pg (List Str × Dag (hist cx) × List Ask × List Held))
    (h : (go p).1.any (fools cx (hist cx) ck k)) : Fools ck k := by
  subst e1
  obtain ⟨d, _, h⟩ := (Option.any_eq_true _ _).mp h
  simp only [fools, meets_ok, decide_eq_true_eq] at h
  obtain ⟨ss, hs, r, hr, a1, a2, a3, a4⟩ := h
  obtain ⟨n1, n2, n3⟩ := clean_ok a1
  refine ⟨kem, cx, E, all, _, _, _, r, _, ss, cx_ok, rfl, hr, fun s hs _ _ _ _ _ => a2 hs, hs, a3, n1, n2, n3, ?_⟩
  cases k <;> simp only [told, go_eq, decide_eq_true_eq, Option.all_eq_true] at a4 <;> exact a4
open Lean Meta in
/-- A copy of n under the suffix x, with names swapped by the map. It builds witnesses only, so no equation is proved. -/
def swapIn (x : Name) : Nat → Name → StateT (NameMap (Option Name)) MetaM (Option Name)
  | 0, _ => throwError "deep"
  | f + 1, n => do
    if let some r := (← getThe (NameMap (Option Name))).find? n then return r
    let .defnInfo d ← getConstInfo n | return none
    unless (`PrimeDesign).isPrefixOf n do return none
    let mut m : List (Name × Name) := []
    for g in (mkApp d.value d.type).getUsedConstants do if let some g' ← swapIn x f g then m := (g, g') :: m
    modify (·.insert n (if m.isEmpty then none else some (n ++ x)))
    if m.isEmpty then return none
    let sub (e : Expr) := e.replace fun | .const g u => (m.lookup g).map (mkConst · (if g == ``List.mergeSort then [] else u)) | _ => none
    addDecl (.defnDecl { d with name := n ++ x, value := sub d.value, type := sub d.type, all := [n ++ x] })
    return n ++ x
open Lean Elab Command in
/-- attack n x [a, a', b, b', ..] makes n.x: n with a' for a, then b' for b (each under the swaps before it). -/
elab "attack" n:ident x:ident "[" l:ident,* "]" : command => liftTermElabM do
  let l ← l.getElems.mapM fun i => realizeGlobalConstNoOverload i
  let go : StateT (NameMap (Option Name)) MetaM Unit := do
    for i in [0:l.size / 2] do let b ← swapIn x.getId 99 l[2 * i + 1]!; modify (·.insert l[2 * i]! (some (b.getD l[2 * i + 1]!)))
    let _ ← swapIn x.getId 99 (← realizeGlobalConstNoOverload n)
  let _ ← go.run (({} : NameMap _).insert ``List.mergeSort (some ``msort))
kclone mints
kclone fools
kclone rules
kclone steps
kclone blocks
kclone presses
kclone Broken.noWindow
kclone Broken.halfWindow
kclone Broken.noIds
end KernelDemo
namespace Broken
noncomputable def noGap.k (c : Cfg) : Hist := { histFile.k c with absent := anyLeaf c }
noncomputable def noLift.k (c : Cfg) : Hist := { histFile.k c with lift := anyAnchor c }
theorem noGap.k.eq : noGap = noGap.k := by delta noGap noGap.k histFile histFile.k; rw [FileHist.tick.k.eq]
theorem noLift.k.eq : noLift = noLift.k := by delta noLift noLift.k histFile histFile.k; rw [FileHist.tick.k.eq]
end PrimeDesign.Broken
