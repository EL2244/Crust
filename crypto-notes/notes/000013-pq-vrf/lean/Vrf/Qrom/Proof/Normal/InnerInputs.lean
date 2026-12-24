import Vrf.Qrom.Proof.Normal.InnerClash
/-! # Part (e): the game from an oracle of inputs -/
noncomputable section
namespace Vrf.Qrom.Normal.Rows
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Tabled Attacker Code Tree Regs)
open Common hiding right low map_bind
open scoped ENNReal
set_option linter.unusedSectionVars false
open Quantum.Lifting (law_fixSide)
variable {Q G Z X Y In Aux Out Proof Leak SK α β σ : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type} {n r : ℕ}

/-! ## Calls inside the pools -/
def inside (M : Fin n → In → Prop) : (Q ⊕ Ask n In Aux Out) ⊕ Z → Prop
  | .inl (.inr (.output e)) | .inl (.inr (.peek (.inl (.inr e)))) => M e.1 e.2
  | .inl (.inr (.act (.prove i x _))) => M i x
  | .inl (.inr (.peek (.inr c))) => M c.2.1.1 c.2.1.2
  | _ => True
theorem restrict (ρ : Rules n In Aux Out Proof Leak SK) (g : (x : Q) → R x) (H : (z : Z) → V z) (M) {p}
    (hc : Law.Calls (fun c => !decide (inside M c)) p 0) (hP : Leaves (fun a => ∀ e ∈ a, M e.1.1 e.1.2) p) (s) :
    mean (lawWith (Quantum.Lifting.beside ((ρ.within fun _ _ => True).host g) H) p s) (fun y => ind ((ρ.within fun _ _ => True).Wins y)) ≤
      mean (lawWith (Quantum.Lifting.beside ((ρ.within M).host g) H) p s) fun y => ind ((ρ.within M).Wins y) := by
  refine mean_rel Eq ?_ ?_ hc hP rfl
  · rintro c s _ F F' m rfl hF
    refine le_of_eq_of_le (congrArg (mean · F) ?_) (mean_mono _ fun y _ => hF y.1 y.2 y.2 rfl)
    rcases c with (x | e | (⟨i, x, a⟩ | i) | (p | e) | c) | z <;> first | rfl | exact p.elim | skip
    all_goals
      replace m := not_not.1 (mt (fun h => by simpa using h : ¬ inside M _ → _) m)
      simp only [inside] at m
      simp only [Quantum.Lifting.beside, Rules.host, Rules.answer, Rules.at, Rules.within, m, if_true]
  · rintro a s _ h rfl
    exact ind_mono fun ⟨e, he, u, v⟩ => ⟨e, he, u, by simpa only [Rules.at, Rules.within, h e he, if_true] using v⟩
section Stays
variable {T : Set Y} {M : G → Prop} {P : β → Prop}
open Samples (Stays Routines Both)
theorem stays_bind {p : Prog (G ⊕ X) (Both RG X Y) α} {f : α → Prog (G ⊕ X) (Both RG X Y) β} (u : Stays T M (fun _ => True) p)
    (v : ∀ a, Stays T M P (f a)) : Stays T M P (p.bind f) := by
  induction p with
  | ret a => exact v a
  | draw d k ih => exact fun b => ih b (u b)
  | ask c k ih => rcases c with c | c; exacts [⟨u.1, fun b => ih b (u.2 b)⟩, fun y hy => ih y (u y hy)]
variable {h : (x : Q) → σ → Prog (G ⊕ X) (Both RG X Y) (R x × σ)} (hh : ∀ x s, Stays T M (fun _ => True) (h x s))
theorem routines_after {S : Regs} (p : Prog (G ⊕ X) (Both RG X Y) α) {k : α → Tree S (G ⊕ X) (Both RG X Y) β} (v : ∀ a, Routines T M (k a)) :
    Routines T M (Quantum.after p k) := by
  induction p with
  | ret a => exact v a
  | draw d k ih => exact ih
  | ask c k ih => rcases c with c | c; exacts [ih, fun y _ => ih y]
include hh
theorem stays_serve (p : Prog Q R α) (s) : Stays T M (fun _ => True) (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b s
  | ask x k ih => exact stays_bind (hh x s) fun y => ih y.1 y.2
theorem stays_tree {S : Regs} {last : α → σ → Prog (G ⊕ X) (Both RG X Y) β} (hl : ∀ a s, Stays T M P (last a s)) (t : Tree S Q R α) (s) :
    Stays T M P (t.serve h last s).skel ∧ Routines T M (t.serve h last s) := by
  induction t generalizing s with
  | ret a => exact ⟨by rw [Tree.serve, Quantum.skel_after]; exact (bind_ret _).symm ▸ hl a s, routines_after _ fun _ => trivial⟩
  | draw d k ih => exact ⟨fun b => (ih b s).1, fun b => (ih b s).2⟩
  | ask x k ih =>
    exact ⟨by rw [Tree.serve, Quantum.skel_after]; exact stays_bind (hh x s) fun y => (ih y.1 y.2).1, routines_after _ fun y => (ih y.1 y.2).2⟩
  | act m op k ih => exact ⟨fun b => (ih b s).1, fun b => (ih b s).2⟩
  | layer l f k ih => exact ⟨(ih s).1, fun x => stays_bind (stays_serve hh _ s) fun _ => trivial, (ih s).2⟩
end Stays

/-! ## The code around the attacker -/
variable {S : Scheme Q R} [Fintype S.In] [Nonempty S.In] [Fintype X] {plain : ∀ pk k u, NoDraw (S.eval pk k u)} {corrupt asked : Bool} {b : S.Leak}
/-- The table of the hash. -/
def hashOf {K U : Type} (k : Fin n → K) (H : K × X → U) (O : X → Fin n → U) (z : K × X) : U := (holder k z.1).elim (H z) (O z.2)
theorem translate (ρ : Rules n S.In S.Aux S.Out S.Proof S.Leak S.SK) (hc : ρ.corrupt = corrupt) (ha : ρ.asked = asked) (g : (x : Q) → R x)
    (H : S.PK × X → S.In) (O : X → Fin n → S.In) (k : Fin n → S.PK) (A) (s) (h₁ : s.2.1 = []) (h₂ : s.2.2 = []) :
    mean (lawWith ((ρ.through O).host (Math.join g (hashOf k H O))) (A k) s) (fun y => ind ((ρ.through O).Wins y ∧
      ∀ e ∈ y.1, ∀ x, (e.1.1, some x) ∈ y.2.2.2 → O x e.1.1 ≠ O e.1.2 e.1.1)) ≤
    mean (lawWith (Quantum.Lifting.beside (Quantum.Lifting.beside ((ρ.within fun _ _ => True).host g) H) O) ((fromInputs S X n r plain corrupt asked b).run A k) (s.1, [], []))
      fun y => ind ((ρ.within fun _ _ => True).Wins y) := by
  refine le_of_le_of_eq ?_ ((mean_lawWith_seq ..).trans (mean_lawWith_serve (σ := (Fin n → S.PK) × List (UserAct X S.Aux n × Bool)) ..)).symm
  refine mean_rel' (fun s t => t.1.1 = k ∧ t.2.1 = s.1 ∧ s.2.1 = t.1.2.filterMap markOf ∧
    t.2.2.2 = s.2.2.map fun m => (m.1, m.2.map (O · m.1))) ?_ ?_ _ ⟨rfl, rfl, h₁, by rw [h₂]; rfl⟩
  · rintro c ⟨κ, o, l⟩ ⟨⟨_, acts⟩, _, o', l'⟩ F F' ⟨rfl, rfl, h₁, h₂⟩ hF
    dsimp only at h₁ h₂
    subst h₁ h₂ hc ha
    rcases c with (x | z) | e | (⟨i, x, a⟩ | i) | (p | e) | c
    · simp only [under, fromInputs, left, via_call, lawWith_map, lawWith_call, Quantum.Lifting.beside, Rules.host, mean_pure, mean_map]
      exact hF _ _ _ ⟨rfl, rfl, rfl, rfl⟩
    · simp only [under, fromInputs, Rules.host, Math.join, hashOf, mean_pure, mean_map]
      cases holder _ z.1 <;> simp only [Option.elim, left, right, via_call, lawWith_map, lawWith_call, Quantum.Lifting.beside, mean_pure, mean_map] <;>
        exact hF _ _ _ ⟨rfl, rfl, rfl, rfl⟩
    · simp only [under, fromInputs, left, right, via_call, lawWith_map, lawWith_seq, lawWith_call, Quantum.Lifting.beside, Rules.host, Rules.answer, mean_pure,
        mean_map, mean_bind, Rules.at, Rules.within, Rules.through, if_true]
      exact hF _ _ _ ⟨rfl, rfl, rfl, rfl⟩
    · simp only [under, fromInputs, left, right, via_call, lawWith_map, lawWith_seq, lawWith_call, lawWith_pure, Quantum.Lifting.beside, Rules.host, Rules.answer, mean_pure,
        mean_map, mean_bind, Rules.within, Rules.through, if_true]
      refine mean_mono _ fun y _ => hF _ _ _ ⟨rfl, rfl, ?_, ?_⟩ <;> by_cases u : (y.1.1.isSome || ρ.asked) = true <;>
        simp only [note, List.filterMap_cons, markOf, u, if_true, Bool.false_eq_true, if_false, List.map_cons, Option.map_some]
    · simp only [under, fromInputs, left, right, via_call, lawWith_map, lawWith_call, Quantum.Lifting.beside, Rules.host, Rules.answer, mean_pure,
        mean_map, Rules.within, Rules.through]
      refine hF _ _ _ ⟨rfl, rfl, ?_, ?_⟩ <;> cases ρ.corrupt <;> rfl
    · exact p.elim
    · simp only [under, fromInputs, left, right, via_call, lawWith_map, lawWith_seq, lawWith_call, Quantum.Lifting.beside, Rules.host, Rules.answer, mean_pure,
        mean_map, mean_bind, Rules.at, Rules.within, Rules.through, if_true]
      exact hF _ _ _ ⟨rfl, rfl, rfl, rfl⟩
    · simp only [under, fromInputs, left, right, via_call, lawWith_map, lawWith_seq, lawWith_call, Quantum.Lifting.beside, Rules.host, Rules.answer, mean_pure,
        mean_map, mean_bind, Rules.at, Rules.within, Rules.through, if_true, true_or, and_true, ← Bool.decide_and, opened_iff (S := inner S X)]
      exact hF _ _ _ ⟨rfl, rfl, rfl, rfl⟩
  · rintro a ⟨κ, o, l⟩ ⟨⟨_, acts⟩, _, o', l'⟩ ⟨rfl, rfl, h₁, h₂⟩
    dsimp only at h₁ h₂
    subst h₁ h₂
    cases a with
    | none => simp [Rules.Wins]
    | some e =>
      simp only [fromInputs, Option.elim, lawWith_map, lawWith_call, Quantum.Lifting.beside, mean_map, mean_pure]
      refine ind_mono fun ⟨⟨_, rfl, u, v⟩, w⟩ => ⟨_, rfl, ?_, by simpa only [Rules.at, Rules.within, Rules.through, if_true] using v⟩
      rintro (h | h) <;> obtain ⟨⟨i, _ | x⟩, m, c⟩ := List.mem_map.1 h <;>
        simp only [Option.map_none, Option.map_some, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, and_false, and_true] at c
      · obtain ⟨rfl, c⟩ := c; exact w _ rfl x m c
      · subst c; exact u (.inr m)
end Vrf.Qrom.Normal.Rows
