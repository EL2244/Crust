import ChainedChange.DatedDummy
import LedgerRules.SafeNonVacuity
/-! Kit for kernel-checked instances. -/
namespace LedgerRules.Safe.Demo
open LedgerRules.ChainCircuits List
set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
section
variable {W : Type} [DecidableEq W] {k : Kit W}
theorem cok' {s : Scn W} {D} (b : bareOk k s = true) (c : Cx k.o k.P D) (cD : chainC (NS k).sc s.ch ⊆ D) (wD : s.X.flatMap (witC (NS k).sc) ⊆ D) :
    COk box (NS k) (· ∈ s.log) D (ChainCircuits.leaves k.o k.P s.ch) (views k.o k.P s.ch) (mkZ k.o k.P s.wb) := by
  obtain ⟨⟨st, ch⟩, u, t, v⟩ := bareOk_iff b
  have wd : ∀ f ∈ s.X.map (·.1), Wd box (NS k) (· ∈ s.log) D (lk s.X) f := fun f m => by
    obtain ⟨x, mx, ex⟩ := mem_map.1 m
    cases q : s.X.find? (·.1 == f) with
    | none => simpa [ex] using find?_eq_none.1 q x mx
    | some y =>
      have e : y.1 = f := by simpa using find?_some q
      have my := mem_of_find?_eq_some q
      exact ⟨y.2, by simp only [lk, q]; rfl, e ▸ (t y my).1, e ▸ fun _ a => wD (mem_flatMap.2 ⟨y, my, a⟩), e ▸ (t y my).2⟩
  have e : s.wb.map (·.1) = s.ch := by simp [Scn.wb, Function.comp_def]
  have H := link (ls := s.wb) c (e.symm ▸ ch) (e.symm ▸ cD) (fun l m y my f mf => by
      obtain ⟨b, mb, rfl⟩ := mem_map.1 m; exact wd f (v b mb y my f mf))
    (by rw [← pairwise_map (f := WB.b) (R := fun y z => y.coin ≠ 0 → y.coin ≠ z.coin), mkZ_b, e]; exact u)
  rw [e] at H; exact H
theorem cok {s : Scn W} {B} {t : BT W} (b : bareOk k s = true) (n : t.ok k (calls k B s) = true) : Cx k.o k.P (calls k B s) ∧
    COk box (NS k) (· ∈ s.log) (calls k B s) (ChainCircuits.leaves k.o k.P s.ch) (views k.o k.P s.ch) (mkZ k.o k.P s.wb) :=
  have c : Cx k.o k.P (calls k B s) := ⟨BT.nc n, k.num, k.ok⟩
  ⟨c, cok' b c (fun _ a => mem_append_left _ (mem_append_left _ a)) (subset_append_right ..)⟩
def Scn.pre (s : Scn W) : Scn W := { s with ch := s.ch.tail }
/-- a body of the last block is pending on the chain below -/
theorem anch_pre {ch : List (Blk W)} {z} (t : z.t + 1 = ch.length) (a : Anch k.o k.P (HS k) (ChainCircuits.leaves k.o k.P ch) (views k.o k.P ch) z) :
    Anch k.o k.P (HS k) (ChainCircuits.leaves k.o k.P ch.tail) (views k.o k.P ch.tail) z := fun j l => by
  obtain ⟨n, u, _, v, w, x⟩ := a j l
  cases ch with
  | nil => cases t
  | cons b ch =>
    have : n ≤ ch.length := by simp at t; omega
    simp only [ChainCircuits.leaves, views, reverse_cons, map_append, tail_cons] at w x ⊢
    rw [take_append_of_le_length (by simpa)] at w x
    exact ⟨n, u, by simpa, v, w, x⟩
variable (k)
def devs (s : Scn W) : List (Call W) := s.reqs.flatMap fun r => devC (NS k).sc (box.au k.o r.1) r.2
end
end LedgerRules.Safe.Demo
