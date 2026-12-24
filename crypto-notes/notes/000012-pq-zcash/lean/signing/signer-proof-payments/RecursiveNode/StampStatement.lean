import RecursiveNode.TruthSoundness
import RecursiveNode.StatementTree
import LedgerRules.RecursiveStatement
import LedgerRules.ProfileQuorumAuthority
import LedgerRules.ProfileWordEvents
import LedgerRules.SafePaid
/-! Soundness of a stamp of the recursive design on its statement: V held; S signed, or linked to a key whose rows verify. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits LedgerRules.Safe List
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {sg lk rr : W → W → Bool} {d : Nat} {alg : U} {t : Nat}
/-- Y holds the lifts, the V leaves, and rows for each S that has Sg -/
def Cov (t : Nat) (us : List (Step W)) (Sg : SPub W U → SWit W U Bool → Prop) (Y : List (Ub W)) : Prop := (∀ l ∈ lifts us, .inr l ∈ Y) ∧ (∀ x w, .v x w ∈ us → .inl (t, .inr (.v x, .v [] w)) ∈ Y) ∧
  ∀ y w, .s y w ∈ us → Sg y w → ∃ u, .inl (t, .inr (.s y, .s u)) ∈ Y
/-- such units exist and are true -/
theorem cov {F : Fam o P Hs} {D r} (e : F.Au t = quorum r d alg) : ∀ us : List (Step W), (∀ x w, .v x w ∈ us → (R o (F.at' t) (upH Hs (F.h t)) box (.v x) (.v [] w)).isSome) →
    ∃ Y, AllTrue F (fun p => sg p.1 p.2) Y ∧ Cov t us (Signed o (F.at' t) (upH Hs (F.h t)) sg d alg D r) Y
  | [], _ => ⟨[], nofun, nofun, nofun, nofun⟩
  | s :: us, h => by
    obtain ⟨Y, a, b1, b2, b3⟩ := cov (D := D) e us fun x w m => h x w (.tail _ m)
    have add : ∀ z l, R o (F.at' t) (upH Hs (F.h t)) (F.Au t) z.1 z.2 = some l → (∀ p ∈ l, sg p.1 p.2) → AllTrue F (fun p => sg p.1 p.2) (.inl (t, .inr z) :: Y) := fun z l p q _ _ m => by
      cases m with
      | head => exact forall_mem_singleton.2 ⟨l, p, q⟩
      | tail _ m => exact a _ _ m
    cases s with
    | n g rs w => exact ⟨(w.kids.map w.lw).map .inr ++ Y, fun _ _ m => a _ _ ((mem_append.1 m).resolve_left (by simp)), fun l m => mem_append.2 ((mem_append.1 m).imp mem_map_of_mem (b1 l)),
        fun x u m => mem_append_right _ (b2 x u (by simpa using m)), fun y u m z => (b3 y u (by simpa using m) z).imp fun _ => mem_append_right _⟩
    | v x w =>
      obtain ⟨l, p⟩ := Option.isSome_iff_exists.1 (h x w (.head _))
      refine ⟨_, add (.v x, .v [] w) l p (by cases (Option.ite_none_right_eq_some.1 p).2; simp), fun l m => .tail _ (b1 l m), fun x u m => ?_, fun y u m z => (b3 y u (by simpa using m) z).imp fun _ => .tail _⟩
      cases m with | head => exact .head _ | tail _ m => exact .tail _ (b2 x u m)
    | s y w =>
      by_cases z : Signed o (F.at' t) (upH Hs (F.h t)) sg d alg D r y w
      · obtain ⟨hd, rs, l, p, q, -⟩ := z
        refine ⟨_, add (.s y, .s _) l (e ▸ p) q, fun l m => .tail _ (b1 l m), fun x u m => .tail _ (b2 x u (by simpa using m)), fun y u m z => ?_⟩
        cases m with | head => exact ⟨_, .head _⟩ | tail _ m => exact (b3 y u m z).imp fun _ => .tail _
      · refine ⟨Y, a, b1, fun x u m => b2 x u (by simpa using m), fun y u m i => ?_⟩
        cases m with | head => exact absurd i z | tail _ m => exact b3 y u m i
def T2 (l : Cs W) : Prop := ∀ a ∈ l, a.1 < 64 ∨ 128 ≤ a.1 ∧ a.1 < 2000
theorem T2.of {l : Cs W} (h : Tc l) : T2 l := fun a m => by have : _ ∨ a.1 = 1031 ∨ a.1 = 1034 := h a m; omega
theorem core_t2 (w : Gw W) : T2 (coreC o d alg w) := forall_mem_cons.2 ⟨by simp [okC], fun a m => ((show Tg (polC o d alg w.t w.kr w.hv :: Safe.rowC o _) by unfold polC Safe.rowC; tg) a m).imp_right fun h => ⟨h.1, Nat.lt_trans h.2 (by decide)⟩⟩
theorem st_t2 (s : StStep W) : T2 (s.calls o d alg) := forall_mem_append.2 ⟨by
  cases s <;> simp only [StStep.own, cons_append, forall_mem_cons, forall_mem_append, forall_mem_flatMap, forall_mem_map]
  · nofun
  · exact ⟨by simp +decide, by simp [Gw.out, okC], .inl (by decide : DomainTagNumber.it < 64), core_t2 _⟩
  · exact ⟨by decide, by decide, ⟨⟨⟨⟨T2.of ups_tc, T2.of ups_tc⟩, core_t2 _⟩, T2.of tree_tc⟩, T2.of tree_tc⟩, fun _ _ => ⟨by decide, by simp [Lf.dl], nofun⟩⟩
  · exact ⟨by decide, by decide, nofun⟩
  · exact ⟨by decide, T2.of chain_tc, fun _ _ => by decide⟩
  · exact ⟨by decide, by decide, ⟨⟨T2.of ups_tc, T2.of tree_tc⟩, T2.of tree_tc⟩, fun _ _ => ⟨by decide, by simp [Le.dl], nofun⟩⟩
  · have r : ∀ q, T2 (raC o q) := fun _ => forall_mem_append.2 ⟨T2.of chain_tc, forall_mem_map.2 fun _ _ => by simp⟩
    have g : ∀ {l : Cs W}, Tg l → T2 l := fun h a m => (h a m).imp_right fun h => ⟨h.1, Nat.lt_trans h.2 (by decide)⟩
    refine ⟨by decide, by decide, by decide, ⟨⟨⟨T2.of ups_tc, T2.of tree_tc⟩, T2.of tree_tc⟩, fun _ _ => ⟨by decide, by simp [Le.dl], nofun⟩⟩, ?_⟩
    simp only [Hu.calls, Hu.okC, polC, cons_append, forall_mem_cons, forall_mem_append]
    exact ⟨by decide, by decide, by decide, by decide, by decide, ⟨⟨⟨T2.of ups_tc, r _⟩, r _⟩, g (by unfold Hu.lkC; tg)⟩, g (by unfold Hu.lfC; tg)⟩, T2.of (Tc_flat.2 fun s _ => step_tc s)⟩
theorem Ev.below {e : Ev W} {c} : (∀ x ∈ e.ls.flatten, Below o (e.tr o c).2 x (e.tr o c).1) ∧ ∀ x ∈ e.dr, Below o (e.tr o c).2 (o.H 1051 [x.1, x.2]) (e.tr o c).1 := by
  refine ⟨fun x m => (parts_op x m).trans ?_ fun _ z => .tail _ (mem_append_left _ z), fun x m => ?_⟩ <;> simp only [Ev.tr] <;> split
  · exact .refl
  · exact .l false (.head _) .refl
  · simp_all
  · exact .r false (.head _) (chain_op _ _ (subset_append_right ..) _ (.tail _ (mem_map.2 ⟨x, m, rfl⟩)))
variable (o) in
def auC (l : List (List W × List (Rb W))) : Cs W := l.flatMap fun x => (DomainTagNumber.au, x.1) :: Safe.rowC o x.2
variable (o P Hs sg d alg) in
/-- every S leaf is signed, on the calls of au -/
def Files (au : List (List W × List (Rb W))) (l : List (StStep W)) : Prop := ∀ y w, .baseStep (.s y w) ∈ l → ∀ r, 2 ^ d ≤ r ∧ r < 2 ^ 64 → Signed o P Hs sg d alg (auC o au) r y w
variable (o P) in
def Ev.own (e : Ev W) (c : Nat) (p : Pack W) : Cs W := (DomainTagNumber.it, [(e.tr o c).1, e.a]) :: (e.tr o c).2 ++ (els2 o P e.kw p).flatMap (·.2) ++ (e.dr.map (fun x => (1051, [x.1, x.2])) ++ auC o e.au)
theorem own_t2 {e : Ev W} {c p} : T2 (e.own o P c p) := by
  simp only [T2, Ev.own, els2, unit2, cons_append, forall_mem_cons, forall_mem_append, forall_mem_flatMap, forall_mem_map]
  refine ⟨by decide, ⟨T2.of (by simp [Ev.tr, parts, full, list]), fun _ _ => ⟨⟨fun f m => ?_, fun f m => ?_⟩, T2.of tree_tc⟩⟩, fun _ _ => by decide, fun a m => let ⟨x, _, m⟩ := mem_flatMap.1 m
    ((show Tg ((DomainTagNumber.au, x.1) :: Safe.rowC o x.2) by unfold Safe.rowC; tg) a m).imp_right fun h => ⟨h.1, Nat.lt_trans h.2 (by decide)⟩⟩ <;> cases f
  any_goals exact (fact_vs m _ _ rfl).elim
  · exact .inl (by decide : DomainTagNumber.DV < 64)
  · exact .inl (by decide : DomainTagNumber.DS < 64)
  · exact .inl (by decide : DomainTagNumber.DV < 64)
  · simp only [word2]; split
    · simp
    · exact .inl (by decide : DomainTagNumber.DS < 64)
variable (o P Hs sg lk rr d alg) in
/-- Check passed on a derivation: one anchor, the root is derived, bundles are listed, each kw shown has rows that the checker verified or that were absorbed -/
def Ev.Ok (e : Ev W) (c : Nat) (p : Pack W) : Prop := valid o P Hs sg d alg lk rr e.l ∧ Files o P Hs sg d alg e.au e.l ∧ (∀ y ∈ p, y.2.2 = e.a) ∧ o.H DomainTagNumber.it [(e.tr o c).1, e.a] ∈ e.l.map (·.root o) ∧
  (els2 o P e.kw p).map (·.1) ⊆ e.ls.flatten ∧ ∀ y k, e.kw y = some k → rr (itemS (val o) y) k ∨ (itemS (val o) y, k) ∈ e.dr
/-- on the statement: V held; S Signed, or linked to a kw whose rows verify -/
theorem Ev.sound (hP : P.Ok) (nj : ChainCircuits.NumInj o) (hd : d < 64) {r c p} (hr : 2 ^ d ≤ r ∧ r < 2 ^ 64) {e : Ev W} (h : e.Ok o P Hs sg lk rr d alg c p) : OrBad o.H (zero o) (e.own o P c p) e.l (·.calls o d alg)
    (∀ f ∈ p.facts o P, HeldSig o P Hs box (e.l.flatMap (·.base)) (Signed o P Hs sg d alg (e.own o P c p ++ e.l.flatMap (·.calls o d alg)) r) (fun f k => lk f k && rr f k) e.kw f) := orBad fun nc f mf => by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h; obtain ⟨y, my, mf⟩ := mem_flatMap.1 mf; rw [h3 y my] at mf
  have s := RecursiveSoundness.sound (K := e.kw) hd nj hP hr nc h1 (fun u i _ j => mem_append_right _ (mem_flatMap.2 ⟨u, i, j⟩)) (fun y w m => let ⟨a, b, j, n, q, u, v⟩ := h2 y w m r hr; have i : auC o e.au ⊆ e.own o P c p ++ e.l.flatMap (·.calls o d alg) := fun _ z => mem_append_left _ (mem_append_right _ (mem_append_right _ z))
    ⟨a, b, j, n, q, i u, fun _ z => i (v z)⟩) (.head _) h4
  have b := fun x (m : Below o (e.tr o c).2 x (e.tr o c).1) => m.trans (D := e.own o P c p ++ e.l.flatMap (·.calls o d alg)) .refl fun _ z => mem_append_left _ (mem_append_left _ (mem_append_left _ (.tail _ z)))
  have m : unit2 o e.kw (y.1.facts o P e.a) ∈ els2 o P e.kw p := h3 y my ▸ mem_map_of_mem my
  have g := s.1 y.1 (fun _ z => mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨_, m, z⟩)))) (b _ (Ev.below.1 _ (h5 (mem_map_of_mem m)))) f mf
  cases f with
  | s y => exact g.imp_right fun ⟨k, p, q⟩ => ⟨k, p, Bool.and_eq_true_iff.2 ⟨q, (h6 y k p).elim id fun m =>
      s.2 _ _ (mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_map_of_mem m)))) (b _ (Ev.below.2 _ m))⟩⟩
  | _ => exact g
end
end LedgerRules.RecursiveRows.RecursiveSoundness
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.Ev.sound
#print axioms LedgerRules.RecursiveRows.RecursiveSoundness.cov
