import InputFree.BareBundles
import LedgerRules.SafeNonVacuity
/-! Non-vacuity of the bare-bundle rule, kernel-checked on a hash with collisions (lag 1). -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
section
variable {W : Type} [DecidableEq W] {k : Kit W}
theorem cok {s : Scn W} {B} {t : BT W} (b : bareOk k s = true) (n : t.ok k (calls k B s) = true) : Cx k.o k.P (calls k B s) ∧
    COk box (NS k) (· ∈ s.log) (calls k B s) (ChainCircuits.leaves k.o k.P s.ch) (views k.o k.P s.ch) (mkZ k.o k.P s.wb) := by
  obtain ⟨⟨st, ch⟩, u, t, v⟩ := bareOk_iff b
  have c : Cx k.o k.P (calls k B s) := ⟨BT.nc n, k.num, k.ok⟩
  have wd : ∀ f ∈ s.X.map (·.1), Wd box (NS k) (· ∈ s.log) (calls k B s) (lk s.X) f := fun f m => by
    obtain ⟨x, mx, ex⟩ := mem_map.1 m
    cases q : s.X.find? (·.1 == f) with
    | none => simpa [ex] using find?_eq_none.1 q x mx
    | some y =>
      have e : y.1 = f := by simpa using find?_some q
      have my := mem_of_find?_eq_some q
      exact ⟨y.2, by simp only [lk, q]; rfl, e ▸ (t y my).1, e ▸ fun _ a => mem_append_right _ (mem_flatMap.2 ⟨y, my, a⟩), e ▸ (t y my).2⟩
  have e : s.wb.map (·.1) = s.ch := by simp [Scn.wb, Function.comp_def]
  have cD : chainC (NS k).sc s.ch ⊆ calls k B s := fun _ a => mem_append_left _ (mem_append_left _ a)
  have H := link (ls := s.wb) c (e.symm ▸ ch) (e.symm ▸ cD) (fun l m y my f mf => by
      obtain ⟨b, mb, rfl⟩ := mem_map.1 m; exact wd f (v b mb y my f mf))
    (by rw [← pairwise_map (f := WB.b) (R := fun y z => y.coin ≠ 0 → y.coin ≠ z.coin), mkZ_b, e]; exact u)
  rw [e] at H; exact ⟨c, H⟩
end
/-- a deposit; two plans with no input (n = 2, n = 0), proved two epochs after the press; a spend at fee 0 -/
def storyG : Option (Scn Nat × Plan Nat × Pack Nat) := do
  let k := kitL; let Hs := HS k; let pk (sd j : Nat) := (key k sd j).pk k.o k.P
  let (p, s) ← Scn.plan k {} 1 (pay k [] [(pk 1 1, 60)] (-62) 2 (pk 1 0) 2)
  let (b, s) ← s.prove k Hs (nks k 1) p 1
  let (q, s) ← (s.mine [b]).plan k 1 (pay k [] [(pk 2 1, 0), (pk 2 2, 0)] 0 0 (pk 1 0) 0)
  let (e, s) ← s.plan k 2 (pay k [] [] 0 0 (pk 2 0) 0)
  let (r, s) ← s.plan k 1 (pay k [(1, ← p.dr.outs[0]?)] [(pk 2 1, 58)] 0 2 (pk 1 0) 0)
  let s := s.idle 9
  let (b1, s) ← s.prove k Hs (nks k 1) q 0
  let (b2, s) ← s.prove k Hs (nks k 2) e 0
  let (b3, s) ← s.prove k Hs (nks k 1) r 0
  pure (((s.mine [b1]).mine [b2]).mine [b3], q, b1)
def sG : Scn Nat := (storyG.map (·.1)).getD {}
abbrev DG := calls kitL [] sG
abbrev ZG := mkZ kitL.o kitL.P sG.wb
def tG : BT Nat := eval% BT.of kitL DG
/-- later tries of the mined plan, by a prover that skips the wallet's test: no witness, or the node refuses -/
def again (n : Nat) : Bool := storyG.any fun (s, q, _) => let s := s.idle n; let a := arch kitL.o kitL.P (HS kitL) s.ch
  (a.ancs.filter (10 ≤ ·.n)).any fun an => (proveWith kitL.o kitL.P (HS kitL) an (a.find kitL.o kitL.P an.n) ((HS kitL).build kitL.o (a.views.take an.n)) (fun _ => true) (nks kitL 1) q [] 0).any fun r =>
    (apply kitL.o kitL.P (HS kitL) a.st [r.1]).toBool
theorem good_G : Cx kitL.o kitL.P DG ∧ COk box (NS kitL) (· ∈ sG.log) DG (ChainCircuits.leaves kitL.o kitL.P sG.ch) (views kitL.o kitL.P sG.ch) ZG ∧
    ZG.map (fun z => (z.b.n, z.b.pairs.length, z.b.x, (z.sps kitL.o kitL.P).length, (z.ds kitL.o kitL.P).length)) =
      [(1, 1, 0, 0, 0), (2, 3, 2, 0, 1), (0, 1, 2, 0, 1), (2, 3, 2, 1, 0)] := by
  obtain ⟨c, H⟩ := cok (k := kitL) (s := sG) (B := []) (t := tG) (by decide +kernel) (by decide +kernel)
  exact ⟨c, H, by decide +kernel⟩
theorem once_G : again 0 = false ∧ again 3 = false ∧ again 9 = false := by decide +kernel
end LedgerRules.Safe.Demo
#print axioms LedgerRules.Safe.Demo.good_G
#print axioms LedgerRules.Safe.Demo.once_G
