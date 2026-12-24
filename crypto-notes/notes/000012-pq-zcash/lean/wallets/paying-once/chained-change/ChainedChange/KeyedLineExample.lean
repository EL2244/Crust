import ChainedChange.KeyedHostDevice
import ChainedChange.KeyedPaymentBounds
/-! Non-vacuity of the keyed-line theorems, kernel-checked, on storyK and its fork. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.LineRules List Fam
set_option maxRecDepth 100000
def sK (f : Bool) : Sk := match storyK f with | .ok s => s | _ => {}
def onl0 (h : Hd Nat) : Bool := h.memo != [99]
def jsC : List (Call Nat) := [0, 1, 5].flatMap fun j => (DomainTagNumber.key, [vr1, oo.num (1 : Nat), oo.num (j : Nat)]) :: keyC oo (pakV oo au1 vr1 j)
def fp1 : Call Nat := (243, [oo.num (1 + 2 ^ 64 * 1 + 2 ^ 128 * 1 + 2 ^ 192 * 1 : Nat), pkk 2 1, oo.H 242 [7]])
def DK (s : Sk) (st := false) := calls kO (((s.KL ++ s.OL).flatMap fun p => devC (NS kO).sc au1 p.1 ++ kC oo (KS' st) au1 p.1 p.2) ++ (jsC ++ [(136, [oo.H 243 fp1.2, (val oo).n 0]), fp1, (242, [7])] ++ ([1, 2, 3, 6].map hK).map (starC oo))) s.toScn
def ZK (s : Sk) := mkZ oo kO.P s.wb
def okK (s : Sk) (st := false) : Bool := s.KL.all (fun p => (sign oo kO.P box (fun _ _ => true) 1 p.1).isSome && p.1.tau.isNone && pass no (krule oo no false cfLine (KS' st) true au1 kx0 p.1 p.2) &&
    dtK p.2) && (s.log.all (fun y => y.1 != au1 || s.KL.any (·.1.msg oo kO.P == y.2) || s.OL.any (·.1.msg oo kO.P == y.2)) &&
  s.KL.all (fun p => onl0 p.1.hd && pass no (klive oo no false cfLine (KS' st) kO.P au1 vr1 kx0 (· == 5) [0, 1, 5] p.1 p.2)) &&
  s.OL.all fun p => (sign oo kO.P box (fun _ _ => true) 1 p.1).isSome && p.1.tau.isNone && offLine oo no cfLine p.1 p.2.sds && !onl0 p.1.hd)
/-- every premise of lineX, shownX, onceW, chanX, findX, deadX, keepX (OneX by oneD, a choice by khas) -/
structure GoodK (s : Sk) (st := false) : Prop where
  c : Cx oo kO.P (DK s st)
  H : (Fam.const box (NS kO) kO.ok).Ok (· ∈ s.log) (DK s st) (ChainCircuits.leaves oo kO.P s.ch) (views oo kO.P s.ch) (ZK s) []
  G : KLog oo false cfLine (KS' st) true kO.P (DK s st) (· ∈ s.log) au1 kx0 onl0 s.KL
  lv : ∀ p ∈ s.KL, LRun oo kO.P (DK s st) false cfLine (KS' st) au1 vr1 kx0 (· == 5) p
  one : ∀ x, OneX oo kO.P s.KL x (ZK s)
theorem goodK {s : Sk} {st} {t : BT Nat} (b : bareOk kO s.toScn = true) (n : t.ok kO (DK s st) = true) (k : okK s st = true) : GoodK s st := by
  obtain ⟨c, H⟩ := cok b n
  simp only [okK, Bool.and_eq_true, all_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none, beq_iff_eq] at k
  have u : ∀ p ∈ s.KL ++ s.OL, devC (NS kO).sc au1 p.1 ++ kC oo (KS' st) au1 p.1 p.2 ⊆ DK s st := fun p m _ y =>
    mem_append_left _ (mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨p, m, y⟩)))
  have js : jsC ⊆ DK s st := fun _ y => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ (mem_append_left _ y))))
  have pr : ∀ p ∈ s.KL, KRun oo false cfLine (KS' st) true (DK s st) au1 kx0 p := fun p m => by
    obtain ⟨⟨⟨⟨out, a⟩, b⟩, d⟩, _⟩ := k.1 p m
    have u := u p (mem_append_left _ m)
    exact ⟨⟨_, _, _, box, _, 1, out, kO.ok, kO_isD, a, (append_subset.1 u).1, rfl, b⟩, d, (append_subset.1 u).2⟩
  refine ⟨c, H.fam c, ⟨fun p m => ⟨pr p m, (k.2.1.2 p m).1⟩, fun m y => ?_⟩, fun p m => ⟨_, (k.2.1.2 p m).2, fun j mj => ⟨by revert j; decide, (cons_subset.1 (fsub js mj)).symm⟩⟩,
    fun _ => (H.fam c).oneD c (fun _ => kO_isD) pr (fun _ y => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ y)))) fun p m => (k.1 p m).2⟩
  have := k.2.1.1 _ y; simp only [bne_self_eq_false, Bool.false_or, Bool.or_eq_true, any_eq_true, beq_iff_eq] at this
  refine this.imp_right fun ⟨p, mp, e⟩ => ?_
  obtain ⟨⟨⟨⟨out, a⟩, b⟩, d⟩, g⟩ := k.2.2 p mp; have u := append_subset.1 (u p (mem_append_right _ mp))
  exact ⟨p.1, ⟨⟨_, _, _, box, _, 1, out, kO.ok, kO_isD, a, u.1, rfl, b⟩, _, d, (append_subset.1 u.2).2⟩, by simpa using g, e⟩
def tK : BT Nat := eval% BT.of kO (DK (sK false))
def tF : BT Nat := eval% BT.of kO (DK (sK true))
/-- mined moves on x -/
def cnt (s : Sk) (x : Nat) : Nat := (((ZK s).filter (·.ln au1 onl0)).flatMap fun z => ((s.KL.filter (·.1.hd == z.b.toHd)).flatMap (·.2.ms)).filter (KR.kx ·.1.2 == x)).length
theorem good_K : GoodK (sK false) ∧ ((ZK (sK false)).filter (·.ln au1 onl0)).length = 8 ∧ (sK false).KL.length + 10 * (sK false).OL.length = 19 ∧ [0, 1, 2, 6].map (cnt (sK false)) = [2, 4, 3, 1] :=
  ⟨goodK (t := tK) (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem good_F : GoodK (sK true) ∧ ((ZK (sK true)).filter (·.ln au1 onl0)).length = 4 ∧ [0, 1, 2, 6].map (cnt (sK true)) = [1, 2, 1, 0] :=
  ⟨goodK (t := tF) (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel, by decide +kernel⟩
def sS : Sk := match storyS with | .ok s => s | _ => {}
def tS : BT Nat := eval% BT.of kO (DK sS true)
theorem good_S : GoodK sS true ∧ (range 3).map (cnt sS) = [3, 1, 1] := ⟨goodK (t := tS) (by decide +kernel) (by decide +kernel) (by decide +kernel), by decide +kernel⟩
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.good_S
#print axioms LedgerRules.Safe.Demo.good_K
#print axioms LedgerRules.Safe.Demo.good_F
