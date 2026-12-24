import ShortReads
import TaggedHash
import RecursiveNode.StampStatement
/-! whole_node and the end of the recursive design (hash signer only) for ANY word type and Ops that fit a Mode, with short reads. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.TenWordLedger
open LedgerRules.ChainCircuits LedgerRules.Safe List Fam LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness
variable {W β : Type} [DecidableEq W]
structure Fit (o : Ops W) (M : Mode W β) : Prop where
  num : Safe.NumInj o
  ord : Gap.Ord o.lt
  split : ∀ P : Par, P.Ok → Split o P true
  two : ChainCircuits.Two o
  ok : M.Ok
  z : zero o = M.z
  H : ∀ t xs, t < 65 ∨ 68 < t → o.H t xs = M.H0 t xs
/-- Q, or the primitive calls behind the clear calls and at most two units hold a collision or a preimage of 0 -/
def OrDirty {U : Type} (M : Mode W β) (B : List (Safe.Call W)) (us : List U) (f : U → List (Safe.Call W)) (Q : Prop) : Prop :=
  Q ∨ ∃ J : List U, J ⊆ us ∧ J.length ≤ 2 ∧ ¬ M.Clean ((B ++ J.flatMap f).flatMap M.cs)
def Dom (l : List (Safe.Call W)) : Prop := ∀ a ∈ l, (a.1 < 65 ∨ 68 < a.1) ∧ a.1 < 2047
variable {o : Ops W} {M : Mode W β} (ft : Fit o M)
theorem Dom.tg {l : List (Safe.Call W)} (h : Tg l) : Dom l := fun a m => by have := h a m; unfold ledgerTag at this; omega
theorem Dom.t2 {l : List (Safe.Call W)} (h : T2 l) : Dom l := fun a m => by have := h a m; omega
include ft in
theorem Fit.nc {D} (d : Dom D) (c : M.Clean (D.flatMap M.cs)) : NC o.H (zero o) D :=
  have n := Mode.red ft.ok (fun a m => (d a m).2) c
  ⟨fun a m b k e => n.inj a m b k (by rwa [← ft.H _ _ (d a m).1, ← ft.H _ _ (d b k).1]), fun a m => by rw [ft.H _ _ (d a m).1, ft.z]; exact n.nz a m⟩
include ft in
theorem dirty {U B us f Q} (h : OrBad (U := U) o.H (zero o) B us f Q) (hB : Dom B) (hf : ∀ u ∈ us, Dom (f u)) : OrDirty M B us f Q :=
  h.imp_right fun ⟨J, s, l, _, q, _⟩ => ⟨J, s, l, fun c => by
    rw [find_none.2 (ft.nc (forall_mem_append.2 ⟨hB, forall_mem_flatMap.2 fun u m => hf u (s m)⟩) c)] at q; cases q⟩
variable {P : Par} (a : Nat) {v : Nat → Dial}
abbrev hs (x : Dial) (P : Par) : Hist := h2 P false true x.d x.m x.R
theorem runS {Q} {x y : Dial} {vs s} (r : Run o (upP P Q) (upH (hs x P) (hs y (upP P Q))) vs s) : Run o (upP P Q) (hs y (upP P Q)) vs s := by
  induction r with
  | nil => exact .nil
  | snoc _ f e ih => exact .snoc ih f e
def slotS {Hs} (x : Dial) (N : Sound o (upP P x.par) Hs) : Safe.Slot o (upP P x.par) Hs :=
  have e : (upP P x.par).vt.on = true → ∃ y : U × Nat, (upP P x.par).vt = virtLock y.1 y.2 := by
    show x.par.vt.on = true → ∃ y : U × Nat, x.par.vt = _
    unfold Dial.par; cases x.u; exact nofun; exact fun _ => ⟨_, rfl⟩
  ⟨N, fun q r => VirtSlotLock.aC o r q, fun q e r => VirtSlotLock.vC o r q e, fun h => (e h).elim fun _ g => (Slot.u N g).va h, fun h => (e h).elim fun _ g => (Slot.u N g).vg h⟩
def fam (k : DialOk P v) : Fam o P (hs (v 0) P) where
  p t := (v t).par
  h t := hs (v t) (upP P (v t).par)
  Au t := quorum (v t).r a
  N t :=
    let N := h2_sound o ft.two (k.each t).1 (v t).d (v t).m (v t).R ft.ord ft.num (ft.split _ (k.each t).1)
    slotS (v t) ⟨N.cut, N.nfC, N.chkC, N.fileC, N.exp, N.nf_tag, N.nf_inj, fun r nc f z => (N.once (runS r) nc f z).imp
      fun R mk b n sn ps rows a1 a2 a3 a4 a5 a6 => R mk b n sn ps rows a1 a2 a3 a4 a5 (runS a6)⟩
  nf _ := rfl
  ok t := (k.each t).1
variable {a} (k : DialOk P v) {Ver : W × W → Prop} {X : List (Ub W)} {Ln : Lane W} {ch : List (Blk W × List (Mt W))} {s : St W (Win W × Ch W)} {B : List (Safe.Call W)} {hon : Hon W}
theorem sc (t) : ((fam ft a k).N t).sc.core.Tg :=
  ⟨fun _ _ => Tg_pair (t := DomainTagNumber.nf) Tg_nil, fun _ _ => aC_tg _ _, fun _ _ _ => Tg_app.2 ⟨aC_tg _ _, by unfold VirtSlotLock.lfC VirtSlotLock.wC; tg⟩, fun _ _ _ _ => Tg_nil⟩
/-- the end-node theorem with o and short reads in place of opsQuadK and hQuad -/
theorem whole_node (tr : AllTrue (fam ft a k) Ver X) (hB : Dom B) (ho : hon.Ok a (fam ft a k)) (h : NodeO o P (hs (v 0) P) (fam ft a k).sch Ln ch s) :
    let F := fam ft a k; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ hon.calls a F J)
    (NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → Safe.Fresh ch ∧
      ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, ∀ f ∈ y.1.facts o (F.at' r.length) y.2.2, Backed F X r.length f) →
    OrDirty M (clear2 F ch) X (cl2 F) (OrDirty M C X (cl1 a F) (hon.Safe o P (hs (v 0) P) a Ver J ch)) := by
  intro F J C g
  have fm : ∀ c : Safe.Call W, (c.1 = 64 ∨ 69 ≤ c.1 ∧ c.1 ≤ 71) → (c.1 < 65 ∨ 68 < c.1) ∧ c.1 < 2047 := fun c h => by omega
  refine dirty ft ((node_end_two_lists (Sg := SgQ o a 1 Ver (C ++ X.flatMap (cl1 a F))) k.base.1 ft.num (B ++ hon.calls a F J) (cl1 a F) (cl2 F) h fun nc =>
    ⟨(g nc).1, fun l r e y my f mf => ((g nc).2 l r e y my f mf).cover fun e x m mx => ?_⟩).imp fun w => dirty ft (w.imp fun w => Hon.safe ho (Hon.words ho
      (fun _ q => mem_append_left _ (mem_append_right _ (mem_append_right _ q))) (by omega) w)) ?_ fun x _ => .tg ?_) (fun c m => ?_) fun x m c q => ?_
  · obtain ⟨l, r, u⟩ := tr _ e m x mx
    refine ⟨Option.isSome_of_eq_some r, fun p w e1 e2 => ?_⟩
    obtain ⟨_, _⟩ := x; cases e1; cases e2
    exact (true_quorum ⟨nc, ft.num, F.ok _⟩ (k.each _).2 r u fun _ q =>
      mem_append_right _ (mem_flatMap.2 ⟨_, m, mem_append_right _ (mem_flatMap.2 ⟨_, mx, q⟩)⟩)).2 _ _ rfl rfl
  · exact forall_mem_append.2 ⟨Dom.tg (clear_tg (fun _ _ => Tg_nil) _), forall_mem_append.2 ⟨hB, Dom.tg (Hon.tg (sc ft k) _ _)⟩⟩
  · cases x
    · exact Tg_app.2 ⟨Un.tg (sc ft k _) _, Tg_flat (authC_tg a)⟩
    · show Tg (liftC _ _); unfold liftC LedgerRules.ChainCircuits.ancC; tg
  · obtain ⟨t, _, m⟩ := mem_flatMap.1 (mem_eraseDups.1 m)
    exact fm c (h2_family o (d := 0) _ _ [] c (mem_append_left _ m))
  · obtain ⟨t, hr, e, ps, rs, _, q⟩ := cl2_ok _ tr m q
    exact fm c (h2_family o (two := false) (fun _ => []) 0 _ c (mem_append_right _ q))
/-- For the hash signer (a < 64): if every stamp has a finite derivation by pay, null, sgx, rl and nodes of ANY Cfg, with signatures checked by sg, and the chain is fresh when the clear calls are clean, then the ledger is safe, or the calls of a derivation, or the clear calls and at most two units, hold a collision or a preimage of 0 -/
theorem rec_end {sg : W → W → Bool} (tr : AllTrue (fam ft a k) (fun p => sg p.1 p.2) X) (hB : Dom B) (ho : hon.Ok a (fam ft a k)) (h : NodeO o P (hs (v 0) P) (fam ft a k).sch Ln ch s)
    {c} {Q : List (Nat × Pack W × RecursiveSoundness.Ev W)} (ha : a < 64) (cv : ∀ l r, l :: r <:+ ch → ∀ p ∈ l.1, ∃ e, (r.length, p, e) ∈ Q) :
    let F := fam ft a k; let J := P.x ch.length + 2; let C := clear1 F ch ++ (B ++ hon.calls a F J); let no : W → W → Bool := fun _ _ => false
    (NC o.H (zero o) (C ++ X.flatMap (cl1 a F)) → Safe.Fresh ch) →
    (∀ q ∈ Q, let t := q.1; let e := q.2.2; let H := upH (hs (v 0) P) (F.h t); 2 ^ a ≤ (v t).r ∧ e.Ok o (F.at' t) H sg no no a 1 c q.2.1 ∧
      Cov t (e.l.flatMap (·.base)) (Signed o (F.at' t) H sg a 1 (e.own o (F.at' t) c q.2.1 ++ e.l.flatMap (·.calls o a 1)) (v t).r) X) →
    (∃ q ∈ Q, OrDirty M (q.2.2.own o (F.at' q.1) c q.2.1) q.2.2.l (·.calls o a 1) False) ∨
    OrDirty M (clear2 F ch) X (cl2 F) (OrDirty M C X (cl1 a F) (hon.Safe o P (hs (v 0) P) a (fun p => sg p.1 p.2) J ch)) :=
  fun f g => Classical.or_iff_not_imp_left.2 fun n => whole_node ft k tr hB ho h fun nc => ⟨f nc, fun l r e y m z q => by
    obtain ⟨p, u, m⟩ := mem_flatten.1 m; obtain ⟨_, u⟩ := cv l r e p u; obtain ⟨g1, g2, c⟩ := g _ u
    have h := (dirty ft (RecursiveSoundness.Ev.sound ((fam ft a k).ok _) ft.num ha ⟨g1, (k.each _).2⟩ g2) (.t2 own_t2) fun s _ => .t2 (st_t2 s)).resolve_right (fun b => n ⟨_, u, .inr b⟩) z (mem_flatMap.2 ⟨y, m, q⟩)
    cases z with
    | v x => obtain ⟨b, w, ls, m, l, e, -⟩ := h
             exact ⟨_, _, c.2.1 _ _ m, .head _, .inr ⟨x, b, ls, rfl, rfl, unlift_up ls _ ▸ e, fun _ q => c.1 _ (l q)⟩⟩
    | s y =>
      obtain ⟨u, m, g⟩ | ⟨_, -, g⟩ := h
      · obtain ⟨u, m⟩ := c.2.2 _ _ m g; exact ⟨_, _, m, .head _, .inl rfl⟩
      · cases g
    | d => exact (fact_vs q _ _ rfl).elim⟩
end LedgerRules.TenWordLedger
#print axioms LedgerRules.TenWordLedger.whole_node
#print axioms LedgerRules.TenWordLedger.rec_end
