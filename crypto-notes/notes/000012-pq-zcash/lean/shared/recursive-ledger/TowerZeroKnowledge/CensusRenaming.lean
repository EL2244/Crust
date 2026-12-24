import TowerZeroKnowledge.CensusBuilders
/-! The census is unchanged when views are renamed to equal tables (ByteImages.ren under renOk). -/
namespace TowerProofs.PadCensus
open SlotProgramsModel
theorem cen_ren {P : Prog} {VT : Array (Array Q)} {μ : ℕ → ℕ} (h : ∀ l ∈ P.form, ∀ t ∈ l, ∀ i < 128, (VT.getD (μ t.2.1) #[]).getD i 0 = (P.view.getD t.2.1 #[]).getD i 0) (C H adv role prod sp s0 nx sl) :
    cenB { P with view := VT, form := P.form.map (List.map fun t => (t.1, μ t.2.1, t.2.2)) } C H adv role prod sp s0 nx sl = cenB P C H adv role prod sp s0 nx sl := by
  have g : ∀ j, (P.form.map (List.map fun t => (t.1, μ t.2.1, t.2.2))).getD j [] = (P.form.getD j []).map fun t => (t.1, μ t.2.1, t.2.2) := fun j => by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases P.form[j]? <;> rfl
  have f : ∀ k s, fm { P with view := VT, form := P.form.map (List.map fun t => (t.1, μ t.2.1, t.2.2)) } k s = (fm P k s).map fun t => (t.1, μ t.2.1, t.2.2) := fun _ _ => g _
  have r : ∀ k s, rd { P with view := VT, form := P.form.map (List.map fun t => (t.1, μ t.2.1, t.2.2)) } C H adv k s = rd P C H adv k s := fun k s => by
    simp only [rd, f, List.find?_map, Option.map_map]; rfl
  simp only [cenB, g, r, List.isEmpty_map]
  congr 2; refine congrArg _ (funext fun s => ?_)
  simp only [slot, r, f]
  congr 2; refine congrArg _ (funext fun k => congrArg (Option.all · _) (funext fun n => ?_))
  have m : ∀ t ∈ fm P k s, ∀ i < 128, (VT.getD (μ t.2.1) #[]).getD i 0 = (P.view.getD t.2.1 #[]).getD i 0 := fun t a => by
    unfold fm at a; rw [Array.getD_eq_getD_getElem?] at a
    cases e : P.form[(([P.sa, P.sb, P.sc, P.sx].getD k #[]).getD s 0)]? with
    | none => rw [e] at a; cases a
    | some l => rw [e] at a; exact h l (Array.mem_of_getElem? e) t a
  generalize fm P k s = l, 128 = z at m
  match l with
  | [] => rfl
  | [t] =>
    simp only [List.map_cons, List.map_nil]; congr 1; rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun i a => by rw [m t (by simp) i (List.mem_range.mp a)]
  | _ :: _ :: _ => rfl
#print axioms cen_ren
end TowerProofs.PadCensus
