import Vrf.Transparency.Statement.Verdicts
import Vrf.Transparency.Main.AesSystem
import Vrf.Transparency.Main.Correct
import Vrf.Transparency.Main.Rotatable
import Vrf.Transparency.Main.Simulator
import Vrf.Vole.Complete.Main
/-! # The proofs of an honest run verify -/
noncomputable section
namespace Vrf.Transparency
open Classical Common Vrf.Nizk Vrf.Vole Transparency.Lists
theorem Proven.verified {S Key Z P K : Type} {V : Z → Type} {rel : S → Key × Key → Prop} {Γ : System rel V P K} {z l}
    (h : Proven Γ z l) (a : Accepting Γ) : Verified Γ z l := by
  refine ⟨fun x m => ?_, ?_⟩
  · obtain ⟨⟨s, o⟩, i, e⟩ := List.mem_filterMap.1 m
    obtain ⟨π, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨_, r, p⟩ := h _ i
    exact a _ _ _ _ r p
  · clear h; induction l with
    | nil => rfl
    | cons x l ih => rcases x with ⟨s, _ | π⟩ <;> simpa [made, statements] using ih
theorem Accepting.pi {I : Type} {S W Z P K : I → Type} {V : (i : I) → Z i → Type} {rel : (i : I) → S i → W i → Prop}
    {Γ : (i : I) → System (rel i) (V i) (P i) (K i)} (h : ∀ i, Accepting (Γ i)) : Accepting (System.pi Γ) := by
  rintro z ⟨i, s⟩ w π ⟨w', e, r⟩ m
  have up {α : Type} (p : Prog (Z i) (V i) α) : fixed z ((part V i).up p) = fixed (fun x => z ⟨i, x⟩) p := by
    induction p with
    | ret a => rfl
    | draw l k ih => exact congrArg l.bind (funext ih)
    | ask x k ih => exact ih _
  simp only [System.pi, Option.mem_def.1 e, Option.elim_some, Vole.fixed_map, up, PMF.mem_support_map_iff] at m
  obtain ⟨o, m, e⟩ := m
  obtain ⟨π, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
  simpa [System.pi, pick, up] using h i _ s w' π r m
theorem joined_accepting {S W I : Type} {rel : S → W → Prop} {A : I → Piece rel} (h : ∀ i, Accepting (A i).Γ) :
    Accepting (joined A) := fun z s w π r m =>
  Accepting.pi (Γ := fun o => (orIdle A o).Γ) (fun o => by cases o; exacts [fun _ _ _ => nofun, h _]) z _ _ π ((toParts A).rel_wit s w r) m
theorem accepts : Accepts := fun F Key Pub U Y S I C e rel J p => joined_accepting fun i z s w π r m => by
  let U := ((J i).live F).use (((J i).live F).faithful e) (J i).π
  refine (congrArg _ (if_pos trivial)).trans (wholeAccepts _ _ _ _ _ _ _ (wrap F (((J i).live F).lists C)).z _ _ _ _ _ _ _ p.exact
    ((((J i).live F).fit e p.two).graded p) (.inl rfl) z (s, _) _ (U.honest' s w r _ ((PMF.mem_support_pure_iff ..).2 rfl)) π ?_)
  erw [Vole.fixed_bind, Theft.fixed_sample, PMF.pure_bind] at m
  exact m
theorem every {Y : Type} [Fintype Y] (Pk : Type) : ∃ T : Merkle.Tree Pk Y Unit Unit, T.Apart :=
  ⟨⟨fun _ => (), (), Finset.univ.toList.map fun y => (· = y)⟩, fun y y' h => by
    simpa [eq_comm] using h (· = y) (List.mem_map_of_mem (by simp))⟩
theorem Agreement.verdicts : Agreement.Verdicts := fun X S _ _ N _ c t ν D o b => by
  refine ⟨fun long e cut g A h r m => ?_, fun P e cut g A h r m => ?_⟩
  · obtain ⟨T, a⟩ := every (Y := Math.F320) (Alternating.Pub S Math.F320)
    exact ((Agreement.correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ N _ _ cut b g id id T (fun _ => ()) A).2 (Agreement.one_to_one.1 _ _ _ _) a h
      (fun _ _ _ => rfl) r m).1.verified (accepts _ _ _ _ _ _ _ _ _ _ _ (paddedSized c t).1)
  · obtain ⟨T, a⟩ := every (Y := Nets.Block) (Block.Pub S Nets.Block)
    exact ((Agreement.correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ N _ _ cut b g id id T (fun _ => ()) A).2 (Agreement.one_to_one.2 _ _ _ _ _ _) a h
      (fun _ _ _ => rfl) r m).1.verified (accepts _ _ _ _ _ _ _ _ _ _ _ (paddedSized c t).2.1)
theorem Anchored.verdicts : Anchored.Verdicts :=
  fun X S C Sd _ _ _ long N _ c t ν ν' D first o o' e H le cutA cut hidden b γ z A h₁ h₂ h₃ h₄ r m =>
  ((Anchored.correct _ _ _ _ _ _ _ _ _ _ _ N (Nets.cipher long) _ H γ z le cutA cut first hidden b A).2 setting h₁ h₂ h₃ h₄ r m).1.verified
    (accepts _ _ _ _ _ _ _ _ _ _ _ (paddedSized c t).1)
end Vrf.Transparency
