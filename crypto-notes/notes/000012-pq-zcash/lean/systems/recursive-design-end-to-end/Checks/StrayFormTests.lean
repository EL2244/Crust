import WalkPrivacy.StrayFormBound
/-! Tests on stray_forms and the terms of ε*. -/
open Classical
noncomputable section
namespace PremiseChecks
open Reproofs Law MaskedHiding NodeHiding WalkPrivacy World
open PrunedLedger (Params Scheme Hash WForm Form Run)
open PrunedLedger.Forge
variable {U Q cap N : ℕ} [NeZero U] (P : Params) (S : Scheme ℕ) (H : Hash ℕ)
  {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob Wd Dg Seed Sd Tb Key ν Tabs Brk : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)
  (atom : ℕ → ν) (g : Test U) (s : Bool)

omit [NeZero U] in
/-- Why the bound needs its term for failed extraction: Ext.R holds for every Check if no list of tables counts as good,
and extraction then fails whenever 𝓜 outputs. -/
theorem extraction_free : ∃ x : Ext U (Coins Tau ν Ξ Wd N Q) Tau Td Bk Unit Unit, x.R P S H w ∧
    ∀ c sk, w.Fails P S H R atom g s x c sk ↔ (w.ends P S H R atom g s c sk).1.isFound := by
  refine ⟨⟨0, fun _ _ _ _ _ => False, fun _ _ _ _ _ => .inr (.inl ()), fun _ => False⟩, fun _ _ _ _ _ => False.elim, fun c sk => ?_⟩
  simp only [Fails, not_false_eq_true, and_true]
  generalize (w.ends P S H R atom g s c sk).1 = e
  cases e <;> simp [End.isFound]

omit [NeZero U] in
/-- IsBreak is free too: with a named break that is always one, extraction never fails and break is the same event -/
theorem break_free : ∃ x : Ext U (Coins Tau ν Ξ Wd N Q) Tau Td Bk Unit Unit, x.R P S H w ∧
    ∀ c sk, ¬ w.Fails P S H R atom g s x c sk ∧
      (w.Breaks P S H R atom g s x c sk ↔ (w.ends P S H R atom g s c sk).1.isFound) := by
  refine ⟨⟨0, fun _ _ _ _ _ => True, fun _ _ _ _ _ => .inr (.inl ()), fun _ => True⟩, fun _ _ _ _ _ _ _ _ _ => trivial,
    fun c sk => ⟨fun ⟨_, _, _, _, _, _, n⟩ => n trivial, ?_⟩⟩
  simp only [Breaks]
  generalize w.ends P S H R atom g s c sk = e
  obtain ⟨_ | _ | _, l⟩ := e <;> simp [finds, End.isFound]

/-- no branch of replies ends with a form -/
def Quiet : Dev U (End U Bk) → Prop | .ret e => e.isFound = false | .ask _ _ k => ∀ r, Quiet (k r)
theorem quiet_euf (h0 : ∀ a m, S.ver a m 0 = false) (f : End U Bk → List (Option ℕ) → Fin U × WForm)
    (hf : ∀ e l, e.isFound = false → (f e l).2.sw = []) (avk) (i) (o : Fin U → Fin N) (v r) (D : Dev U (End U Bk)) :
    Quiet D → ∀ l runs log, PrunedLedger.Forge.euf S r (embed P H S i o v ((D.names f l).names H S avk runs)) log = false := by
  induction D with
  | ret e =>
    intro q l runs log
    simp only [Dev.names, AdvY.names, embed]
    split_ifs
    · have : ∀ j, ((f e l).2.s j).sig = 0 := fun j => by rw [WForm.s, hf e l q]; rfl
      simp [PrunedLedger.Forge.euf, this, h0]
    · rfl
  | ask a x k ih =>
    intro q l runs log
    simp only [Dev.names, AdvY.names, embed]
    by_cases c : a = i
    · rw [if_pos c]
      cases toSign P H v x with
      | none => exact ih _ (q _) ..
      | some m => exact ih _ (q _) ..
    · rw [if_neg c]; exact ih _ (q _) ..

variable [NeZero N] [Finite ν] [Finite Tau] [Nonempty Tau] [Finite Wd] [Nonempty Wd]
/-- the forger's terms are not forced up: they are 0 if the machine never outputs, for any extractor -/
theorem terms_zero (x : Ext U (Coins Tau ν Ξ Wd N Q) Tau Td Bk Tabs Brk) (h0 : ∀ a m, S.ver a m 0 = false)
    (q : ∀ (c : Coins Tau ν Ξ Wd N Q) k, Quiet (w.M P S H R atom g s c k)) (i) :
    w.euf P S H R atom g s x i = 0 ∧ w.kprf P S H R atom g s x i = 0 := by
  have k : ∀ c o v a r, PrunedLedger.Forge.euf S r (PrunedLedger.Forge.forger P H S (fun k => (w.forger P S H R atom g s x c k).names H S (fun a => (k a).1) [])
      i (o : Fin U → Fin N) v a) [] = false := fun c o v a r =>
    quiet_euf P S H h0 _ (fun e l n => by cases e <;> first | rfl | cases n) _ i o _ r _ (q c _) _ _ _
  constructor <;> simp [World.euf, World.kprf, advEuf, advPrf, PrunedLedger.Forge.dist, k, pr, avgC, E_const]
end PremiseChecks
#print axioms PremiseChecks.extraction_free
#print axioms PremiseChecks.break_free
#print axioms PremiseChecks.terms_zero
