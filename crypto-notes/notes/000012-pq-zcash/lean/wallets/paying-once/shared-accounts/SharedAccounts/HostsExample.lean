import SharedAccounts.HostIssueSlots
import SharedAccounts.FoundingExample
/-! Instances of slots, host_issue, ready on the founding scenes' chain (deposit, F, empty, payment to a slot address); deletions. g = 1, tag 250. -/
namespace LedgerRules.Safe.SetupScenes
open LedgerRules.ChainCircuits LedgerRules.Safe.Demo List Fam
set_option maxRecDepth 100000
/-- a: 128 a place past n; 129 a far slot over the whole list; 130 a far slot on the screen, a near one in the string; 152 a host with the card of a cut sitting; hs: a host issues -/
def scRows (hs : Bool) (off a : Nat) : Option Sc := do
  let s ← if a = 152 then scene 152 152 else scene 0 0
  let P := dev off; let c3 := s.ch.tail; let kF := pakV o (avkF o P0 2 s.w.t s.w.lv s.w.vf) s.w.vf
  let p0 ← plan [] hot (pay kk [] [((kF 0).pk o P0, 10), ((kF 1).pk o P0, 11), ((hot 1).pk o P0, 60), ((hot 2).pk o P0, 9)] (-100) 10 ((hot 0).pk o P0) 2)
  let pt := if a = 129 then ((arch o P0 HS c3).find o P0 3 (HS.Nf (val o) s.mk0 0)).getD [] else s.pt
  let X := (val o).climb DomainTagNumber.nd (HS.Nf (val o) s.mk0 0) pt
  let k : U := if a = 129 ∨ a = 130 then 7 else 1; let k' : U := if a = 129 then 7 else 1; let p := if a = 128 then 5 else 2
  let sh ← if hs then issue o P HS 2 250 s.x k p 15 s.vf s.mk0 0 pt else shwDevice o P HS 2 250 11 s.x s.en k p 15 s.vf s.mk0 0 pt
  let p3 ← plan c3 hot (pay kk [(1, ← p0.dr.outs[2]?)] [(sh.1, 50)] 0 10 ((hot 0).pk o P0) 0)
  let r3 ← prv c3 hot p3 (Au.sign o 1 1)
  let y ← r3.1.head?
  guard (sh.2 == fpS o P 250 sh.1 k' X && hostOkPast o P X ((wbOf o P0 (lk r3.2) y.1 y.2.2 3 0).vw 0).rt s.L k'.toNat 1)
  pure { s with ch := [r3.1] :: c3, X := s.X ++ r3.2, pk := sh.1, X0 := X, pt, y, n := ← p3.dr.outs[0]? }
/-- 0 refused; 1 mined, on the list that a restored seed derives; 2 mined and on no list -/
def outSeed (hs : Bool) (off a : Nat) : Nat := match (scRows hs off a).filter Sc.valid with
  | none => 0
  | some s => if (s.ch.flatMap (·.flatten)).any fun b => (opn o 2 xm (findKey o 12) b.1.toHd).any fun u =>
      (watch 1 u.lv.length 1 3).any fun j => s.n.pk == (pakV o (u.avk o 2) (u.vr o) j).pk o P0 then 1 else 2
theorem del_slots : [false, true].all (fun hs => outSeed hs 0 0 == 1 && [152, 128, 129, 130].all fun a => outSeed hs 0 a == 0 && outSeed hs a a == 2) = true := by decide +kernel
variable (s : Sc)
def Sc.pre2 : Bool := s.valid && s.js.all (fun h => (join o P0 KL 3 2 h.1 h.2).isSome && Small (h.2.card o P0 KL 2 h.1)) &&
  s.Lf.all (fun f => pressFd o P0 KL 2 f.1.sd xm chkO f.1.q f.1.b f.1.nk == some f.2 &&
    (opn o 2 xm (findKey o f.1.sd) f.1.q.hd).all fun u => Small (u.card o KL 2 f.1.sd) && ¬ TagForged o 2 s.iss f.1.sd (u.card o KL 2 f.1.sd)) && s.Lg.isEmpty
abbrev Sc.W (E : List (Call Nat)) := World FF (s.D ++ E) 3 2 xm KL (leaves o P0 s.ch) (views o P0 s.ch) s.Z [] s.iss (· ∈ s.bad) s.Lg s.Lf
variable {s}
/-- prem, with more calls listed -/
theorem world {t : BT Nat} {E} (h : s.pre2 = true) (n : t.ok kk (s.D ++ E) = true) : s.W E := by
  simp only [Sc.pre2, Sc.valid, Bool.and_eq_true, all_eq_true, any_eq_true, beq_iff_eq, decide_eq_true_eq, contains_iff_mem, Option.any_eq_true, Option.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨ch, u⟩, tr⟩, v⟩, js⟩, lf⟩, lg⟩ := h
  obtain ⟨st, ch⟩ := runCh_ok kk HS ch
  have c : Cx o P0 (s.D ++ E) := ⟨BT.nc n, kk.num, P0_ok⟩
  have bD : s.B ⊆ s.D ++ E := fun _ a => mem_append_left _ (mem_append_left _ (mem_append_right _ a))
  simp only [Sc.B, append_subset] at bD
  obtain ⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, _⟩, _⟩, _⟩, _⟩ := bD
  let G := SgL o 2 (VerLists (· ∈ s.bad) s.Lg s.Lf) (s.D ++ E)
  have t1 : ∀ y ∈ s.X, True1 o P0 HS Au G y := fun y m => by
    obtain ⟨l, e, g⟩ := tr y m
    refine ⟨Option.isSome_of_eq_some e, ?_⟩
    obtain ⟨f, w⟩ := y
    rintro x w' ⟨⟩ ⟨⟩
    refine (true_quorumL c (by decide) e (fun y q => ?_) fun _ q => b1 (mem_flatMap.2 ⟨_, m, q⟩)).2 _ _ rfl rfl
    simpa [Sc.ver, VerLists, or_assoc] using g y q
  have wd : ∀ f ∈ s.X.map (·.1), Wd Au NS G (s.D ++ E) (lk s.X) f := fun f m => by
    obtain ⟨x, mx, ex⟩ := mem_map.1 m
    cases q : s.X.find? (·.1 == f) with
    | none => simpa [ex] using find?_eq_none.1 q x mx
    | some y =>
      have e : y.1 = f := by simpa using find?_some q
      have my := mem_of_find?_eq_some q
      exact ⟨y.2, by simp only [lk, q]; rfl, e ▸ (t1 y my).1, e ▸ fun _ a => mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, a⟩)), e ▸ (t1 y my).2⟩
  have e : (s.ch.map fun b => ((b, lk s.X, 0) : WBlk Nat)).map (·.1) = s.ch := by simp [Function.comp_def]
  have H := link (N := NS) c (e.symm ▸ ch) (e.symm ▸ fun _ a => mem_append_left _ (mem_append_left _ (mem_append_left _ a))) (fun l m y my f mf => by
      obtain ⟨b, mb, rfl⟩ := mem_map.1 m; exact wd f (v b mb y my f mf))
    (by rw [← pairwise_map (f := WB.b) (R := fun y z => y.coin ≠ 0 → y.coin ≠ z.coin), mkZ_b, e]; exact u)
  rw [e] at H
  refine ⟨c, fun sd x m => ?_, by decide, by simp [lg], fun x m => ⟨⟨chkO, (lf x m).1⟩, fun y q => ⟨fun _ a => b3 (mem_flatMap.2 ⟨x, m, by simpa [q] using a⟩), ((lf x m).2 y q).1⟩⟩,
    H.fam c, by simp [lg], fun f m u q => ((lf f m).2 u q).2⟩
  obtain ⟨j, mj0, rfl⟩ := mem_map.1 m
  obtain ⟨mj, q⟩ := mem_filter.1 mj0
  obtain rfl : j.1 = sd := by simpa using q
  have w := append_subset.1 (show _ ⊆ s.D ++ E from fun _ a => b2 (mem_flatMap.2 ⟨j, mj, a⟩))
  obtain ⟨⟨x, en⟩, q⟩ := Option.isSome_iff_exists.1 (js j mj).1
  exact ⟨w.1, (js j mj).2, .inr ⟨j.2, en, (join_ok P0_ok q).1 ▸ q, w.2⟩⟩
def Sc.E (s : Sc) : List (Call Nat) := [(250, [s.pk, (val o).n 1, s.X0])]
def Sc.sl (s : Sc) : Bool := s.pre2 && (shwDevice o P0 HS 2 250 11 s.x s.en 1 2 15 s.vf s.mk0 s.e s.pt == some (s.pk, fpS o P0 250 s.pk 1 s.X0) && Small s.x && s.x ∈ s.iss 11 &&
    ¬ TagForged o 2 s.iss 11 s.x && s.X0 == (val o).climb DomainTagNumber.nd (HS.Nf (val o) s.mk0 s.e) s.pt && s.Lf.length == 2) &&
  (!s.x.single && s.x.vr == o.H DomainTagNumber.vr [s.vf, s.mk0] && s.pt.length == P0.dI + P0.dH && s.X0 == AppendTrees.root2 (nd o DomainTagNumber.nd) (zero o) P0.dH P0.dI ((leaves o P0 s.ch).take 2)) &&
  s.Z.any fun z => 0 < z.c && hostOkPast o P0 s.X0 (z.vw 0).rt s.L 1 1 && z.b.leaves.contains (s.n.cm o) && s.n.pk == s.pk
def s2 : Option Sc := scRows false 0 0
def tbExtra : BT Nat := eval% (s2.map fun s => BT.of kk (s.D ++ s.E)).getD .nil
theorem s2_ok : s2.any (fun s => s.sl) = true := by decide +kernel
theorem s2_nc : s2.all (fun s => tbExtra.ok kk (s.D ++ s.E)) = true := by decide +kernel
attribute [local irreducible] mix Paid End
/-- INSTANCE: slots, host_issue and ready apply to a mined payment on place 2, counter 15, slot 1.
    Paid appears twice because it is derived once from slots and once from host_issue. -/
theorem inst_slots : ∃ s, s2 = some s ∧ s.W s.E ∧ s.Lf.length = 2 ∧ (∃ z ∈ s.Z, s.n.cm o ∈ z.b.leaves ∧
    (Paid FF (s.D ++ s.E) 3 2 xm KL s.Z s.iss 1 (· ∈ s.bad) s.Lf 11 s.x s.n.pk 1 z ∧ Paid FF (s.D ++ s.E) 3 2 xm KL s.Z s.iss 1 (· ∈ s.bad) s.Lf 11 s.x s.n.pk 1 z)) ∧
    ∃ R y, y.t < 2 ∧ End FF (s.D ++ s.E) 2 xm KL s.Z s.iss (· ∈ s.bad) s.Lf R y := by
  obtain ⟨s, e, h⟩ := (Option.any_eq_true _ _).mp s2_ok
  simp only [Sc.sl, Bool.and_eq_true, any_eq_true, beq_iff_eq, decide_eq_true_eq, contains_iff_mem, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨p, ⟨⟨⟨⟨sh, sm⟩, mi⟩, n0⟩, ex⟩, l2⟩, ⟨⟨sg, v⟩, pl⟩, rt⟩, z, mz, ⟨⟨lt, ho⟩, pd⟩, pk⟩ := h
  have w := world p ((Option.all_eq_true _ _).mp s2_nc s e)
  have bD : s.B ⊆ s.D ++ s.E := fun _ a => mem_append_left _ (mem_append_left _ (mem_append_right _ a))
  simp only [Sc.B, append_subset] at bD
  obtain ⟨⟨⟨_, b5⟩, b6⟩, _⟩ := bD
  have f : (250, [s.pk, (val o).n 1, s.X0]) ∈ s.D ++ s.E := mem_append_right _ (.head _)
  have b := b5
  simp only [shwC, cons_subset, append_subset] at b
  obtain ⟨J, _, _, _, y, _, yt, ye⟩ := ready w mi sg v b.1 b.2.1.2 b.2.2 pl (((climb_val ..).symm.trans ex.symm).trans rt)
  exact ⟨s, e, w, l2, ⟨z, mz, pd, pk ▸ (slots w sh n0 ⟨b5, sm⟩ rfl (ex ▸ f) f mz lt ho b6).2,
    pk ▸ host_issue w mi (Option.ite_none_right_eq_some.1 sh).2 b5 rfl (ex ▸ f) f mz lt ho b6⟩, _, y, yt, ye⟩
end LedgerRules.Safe.SetupScenes
#print axioms LedgerRules.Safe.SetupScenes.del_slots
#print axioms LedgerRules.Safe.SetupScenes.inst_slots
