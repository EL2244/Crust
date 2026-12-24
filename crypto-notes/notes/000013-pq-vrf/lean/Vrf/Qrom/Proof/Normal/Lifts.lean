import Vrf.Qrom.Proof.Normal.Aside
import Quantum.Lift.Proof.Layers
/-! # The reductions on the outer hash around quantum attackers -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code Attacker)
open Common hiding right map_bind
open scoped ENNReal
theorem pseudorandomLifts : PseudorandomLifts := fun Q J Y En R S cell name μ A q d h N c s => by
  intro L mark
  have own {c} (one : ∀ x k, ¬ (hashed S Y cell name).mark x → Law.Calls c (L.host x k) 1) : L.Own _ c A.shadow N :=
    (Hop.owns _ _ _ _ _ _ _ _ L _ c _ N s).2.1 (fun _ m => m) N ⟨fun _ => le_rfl, fun x k m u =>
      Law.spends_of_calls (one x k u) (by omega) fun _ _ l => by omega, fun _ _ _ => trivial⟩
  have pro : L.Profile (hashed S Y cell name).mark S.mark (max · 1) := by
    rintro ((x | z) | e | a | p) k m <;> first | exact (Bool.false_ne_true m).elim | refine ⟨_, rfl, fun k => ?_⟩
    exacts [⟨rfl, le_max_left .., fun _ => trivial⟩, ⟨le_max_right .., fun _ => trivial⟩, ⟨rfl, le_max_left .., fun _ => trivial⟩]
  have := (Quantum.Lifting.lift _ _ _ _ _ _ _ _ A L _ S.mark q d h N (own ?_)).1 1 c ?_
  · refine ⟨fun i => (enters _ _ _ _ A _ 1 q d h c).1 i _ _ (fun _ u => u) ?_, one_mul h ▸ this.1, this.2,
      (Hop.passes _ _ _ _ _ _ _ _ L _ _ _ pro).2.1 _ N (own ?_)⟩
    · rintro ((x | z) | x) u <;> first | rfl | cases u
    · rintro ((x | z) | e | a | p) k m <;> try exact (m rfl).elim
      exacts [⟨le_rfl, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => trivial⟩]
  · rintro ((x | z) | e | a | p) k m <;> try exact (m rfl).elim
    exacts [⟨zero_le_one, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨zero_le_one, fun _ => trivial⟩]
  · rintro ((x | z) | e | a | p) k m <;> first | exact (Bool.false_ne_true m).elim | (refine ⟨_, ?_, rfl⟩; exact ⟨rfl, one_pos, fun _ => trivial⟩)
theorem mine_zero {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') (o c)
    (host : ∀ x s, ¬ o x → Law.Calls c (L.host x s) 0) (last : ∀ a s, Law.Calls c (L.last a s) 0) (p : Prog Q R α) (s n) :
    L.Mine o c p s n := by
  induction p generalizing s n with
  | ret a => exact Law.calls_mono (last a s) n.zero_le
  | draw l k ih => exact fun b _ => ih b s n
  | ask x k ih =>
    rw [Layer.Mine]; split_ifs with u
    exacts [fun r => ih r s n, Law.spends_of_calls (host x s u) n.zero_le fun r m _ => ih ..]
theorem biasLifts : BiasLifts := fun Q Y N α β R S μ m q d h => by
  refine ⟨fun χ A c => ?_, fun f A c => ?_⟩
  · have := (Quantum.Lifting.lift _ _ _ _ _ _ _ _ A (toClaims μ χ) _ all q d h 0 fun _ => mine_zero (toClaims μ χ) _ _ ?_ (fun _ _ => trivial) _ _ _).1 1 c ?_
    · refine ⟨(enters _ _ _ _ A _ 1 q d h c).1 () _ _ (fun _ u => u) ?_, by have := this.1; rwa [one_mul, zero_add] at this, this.2 ()⟩
      rintro ((x | z) | x) u <;> first | rfl | cases u
    · rintro (x | x) s u
      · exact (u rfl).elim
      · cases s; exacts [fun _ _ => trivial, trivial]
    · rintro ((x | z) | x) s u <;> first | exact (Bool.false_ne_true u).elim | (refine ⟨_, ?_, rfl⟩; exact ⟨rfl, one_pos, fun _ => trivial⟩)
  · have := (Quantum.Lifting.lift _ _ _ _ _ _ _ _ A (holding μ f) _ all q d h 0 fun _ => mine_zero (holding μ f) _ _ (fun _ _ u => (u rfl).elim)
      (fun _ _ => trivial) _ _ _).1 1 c ?_
    · exact ⟨(enters _ _ _ _ A _ 1 q d h c).1 () _ _ (fun _ u => u) fun _ _ => rfl, by have := this.1; rwa [one_mul, zero_add] at this, this.2 ()⟩
    · rintro (x | z) s - <;> (refine ⟨_, ?_, rfl⟩; exact ⟨rfl, one_pos, fun _ => trivial⟩)
end Vrf.Qrom.Normal
