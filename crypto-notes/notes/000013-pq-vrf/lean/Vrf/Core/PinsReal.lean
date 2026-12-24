import Vrf.Core.Real
import Vrf.Core.Statement.PinsReal
/-! # Pins for the ring VRF, the tag and the committee: the theorems -/
namespace Vrf.Core
open Classical Common Quantum Table Designs Vrf.Ring
set_option exponentiation.threshold 800
theorem Designs.wrappers : Wrappers := by
  refine ⟨fun X G _ RG E x ε tb => ⟨fun B => ?_, fun U D => ?_⟩, fun _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl,
    Fintype.card_fin _, Fintype.card_fin _, ZMod.card _⟩
  · rw [sub_le_iff_le_add, ((landsIdeal X G RG E 0 0 0 0 tb).2 B).1]; exact Iff.rfl
  · rw [sub_le_iff_le_add, ((landsIdeal X G RG E 0 0 0 0 tb).1 U 0 D).1]; exact Iff.rfl
theorem Designs.branches : Branches := fun N K C Y _ _ _ _ _ _ => by
  refine ⟨⟨⟨rfl, fun t => ⟨fun z => (Functor.map_map (fun r => (r, t, ([] : List Unit))) (fun r => (r.1, t)) _).symm,
    fun _ => rfl, fun _ => rfl, fun _ _ => ⟨fun _ => rfl, rfl⟩⟩⟩,
    fun _ _ _ _ => ⟨rfl, fun _ => ⟨fun _ => rfl, fun z h => by cases z <;> first | exact (h _ rfl).elim | rfl, fun _ _ _ _ => rfl⟩⟩⟩,
    ⟨rfl, fun c s l => ⟨fun x k h => ?_, fun c' x k h => ?_, fun x => ?_, fun x => ?_, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩,
    fun i j x b => ⟨?_, ?_⟩⟩⟩, fun n t X Λ _ _ => ⟨⟨Λ.quorum, fun l k x => ?_, ?_, fun c s i => ?_, fun _ _ _ => rfl,
    fun _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩, fun _ _ _ _ => ⟨_, _, rfl, fun _ _ e => congrArg (Option.getD · _) e⟩,
    fun c s k x h => if_pos h, fun _ _ => ⟨fun _ => rfl, rfl⟩, fun _ _ _ _ _ => rfl⟩,
    ⟨rfl, fun c s m l => ⟨fun _ => Iff.rfl, fun z h => ?_, fun y => ⟨fun h => ⟨?_, ?_⟩, fun h e => ⟨?_, ?_⟩, fun h e => ?_⟩,
      fun _ _ => rfl, fun _ => rfl, fun _ _ => ⟨fun _ => ?_, rfl⟩⟩⟩⟩⟩
  · simp only [tied, if_neg h, Option.elim]
  · simp only [tied, if_neg (not_and_or.2 h), Option.elim]
  · simp only [tied, if_true, Option.elim]
  · simp only [tied, and_self, if_true, Option.elim, id]
  · by_cases h : j < l.length <;> simp [h]
  · by_cases h : j < l.length <;> simp [h]
  · show t ≤ Set.ncard _ ↔ _
    congr! 2; ext i; simp
  · exact (Functor.map_map ..).trans (bind_pure_comp ..).symm
  · exact congrArg pure (if_pos trivial)
  · simp only [h, Option.elim]
  · simp only [tied, and_self, if_true, Option.elim, h, not_false_eq_true]
  · simp only [tied, if_true, Option.elim, h, not_false_eq_true]
  · simp only [tied, and_self, if_true, Option.elim, h, not_true, if_false, if_neg e]; rfl
  · simp only [tied, if_true, Option.elim, h, not_true, if_false, if_neg e]; rfl
  · simp only [tied, and_self, if_true, Option.elim, h, not_true, if_false, if_pos e]; rfl
  · exact congrArg (fun f => pure ((some f, ()), _)) (funext fun y => by unfold Table.part; congr)
theorem pinsReal : Wrappers ∧ Branches := ⟨wrappers, branches⟩
theorem Designs.ofRing : OfRing := fun X M _ _ _ => by
  obtain ⟨o, H⟩ := asconRingMeets X M
  refine ⟨o, fun u => ⟨(H u).1, fun L hL U hU => ?_⟩⟩
  obtain ⟨-, plain, G⟩ := H u
  obtain ⟨a, b, c, d, e, f, g⟩ := G L hL U hU
  exact ⟨a, fun A s k => ⟨(b A s k).2.2.2, (b A s k).1, ⟨plain, ((b A s k).2.1 plain).1⟩, (b A s k).2.2.1⟩, c, d, e, f, g⟩
theorem Designs.ofTag : OfTag := by
  obtain ⟨a, b, c, d, e, f, -, g⟩ := tableTagMeets
  exact ⟨a, fun A => ⟨b A, c A⟩, d, e, f, fun q d h => by
    have := g q d h; rwa [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at this⟩
theorem Designs.ofLayouts : OfLayouts := fun n t N X K C Y _ _ _ _ _ _ _ _ _ _ Λ ht => by
  obtain ⟨⟨a, b, c, d, e, f, g, h⟩, i, ⟨j, k⟩, l⟩ := sharedCommitteeMeets.1 n t N X K C Y Λ ht
  refine ⟨a _, b, c _, d, e, f, g, h, i, j, k, fun x => ⟨_, fun c => ?_, l x⟩⟩
  refine Proof.Many.calls_fmap _ ?_
  refine (mul_one N).subst (motive := Law.Calls _ _) (Hop.calls_each fun x => ?_)
  exact ⟨le_rfl, fun _ => trivial⟩
/-- The text of `OfFive` at any types, so that the names of the types are compared with their values once. -/
private def Five (K C Y : Type) [Fintype K] [Nonempty K] [Fintype C] [Nonempty C] [Fintype Y] [Nonempty Y] [CommRing Y]
    (Λ : Layout 5 3 (10 * 2 ^ 20) (Fin (2 ^ 20))) : Prop :=
  let N := 10 * 2 ^ 20; let w := 2 ^ 64; let T := shared K C Y Λ; let ρ := sharedRules K C Y Λ; let E := rom N K C Y
  (∀ A, (Threshold.system ρ).chance E (Threshold.stalls ρ fun I => 3 ≤ I.ncard) A ≤ 1 / 2 ^ 232) ∧
  (∀ A, T.wrong E (sharedTruth K C Y Λ) A ≤ 1 / 2 ^ 232) ∧
  (∀ W p (A : Attacker Unit _ (Answer N K C Y) _), 0 ≤ p → (∀ c x, mass (unif Y) (W c x) ≤ p) → A.Caps Qrom.all 1 w w w →
    T.hits E W A.shadow ≤ 2 ^ 132 * p + 1 / 2 ^ 232) ∧
  Secrecy (sharedSim K C Y Λ) E w w w (1 / 2 ^ 62)
private theorem five {K C Y : Type} {_ : Fintype K} {_ : Nonempty K} {_ : Fintype C} {_ : Nonempty C} {_ : Fintype Y} {_ : Nonempty Y}
    {_ : CommRing Y} {N : ℕ} {Λ : Layout 5 3 N (Fin (2 ^ 20))} (H : N = 10 * 2 ^ 20 ∧ SharedSound K C Y Λ ∧ clash N K C ≤ 1 / 2 ^ 232 ∧
      SharedRare K C Y Λ ∧ work (2 ^ 64) (2 ^ 64) (2 ^ 64 + (N + 1)) ≤ 2 ^ 132 ∧ ∃ _ : Nonempty (Fin N),
      (sharedSim K C Y Λ).Still (fun _ => unif Y) 1 ∧ Secrecy (sharedSim K C Y Λ) (rom N K C Y) (2 ^ 64) (2 ^ 64) (2 ^ 64) (1 / 2 ^ 62)) :
    ∃ Λ, Five K C Y Λ := by
  obtain ⟨rfl, ⟨-, -, -, d, -, -, g, -⟩, c, r, w, _, -, s⟩ := H
  refine ⟨Λ, fun A => (d A).trans c, fun A => (g A).trans c, fun W p A p0 hW hA => (r _ _ _ W p A p0 hW hA).trans ?_, s⟩
  exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast w) p0) c
theorem Designs.ofFive : OfFive := (five sharedCommitteeMeets.2).elim fun Λ h =>
  ⟨Λ, (h : Five (Fin (2 ^ 256)) (Fin (2 ^ 768)) (ZMod (2 ^ 256)) Λ)⟩
theorem realRead : RealRead := ⟨ofRing, ofTag, ofLayouts, ofFive⟩
end Vrf.Core
