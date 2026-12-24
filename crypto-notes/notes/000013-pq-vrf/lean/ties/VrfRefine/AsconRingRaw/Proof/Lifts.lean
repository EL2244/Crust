import VrfRefine.AsconRingRaw.Proof.Cells
import VrfRefine.AsconRing.Proof.GamesHonest
import VrfRefine.Raw.Proof.Lifts
/-! # Counts, and the lift of the reductions -/
noncomputable section
namespace VrfRefine.AsconRingRaw
open Aeneas Aeneas.Std Classical ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Core
open Common hiding Out
open VrfRefine.AsconRing hiding Family Owns Asks truth AnyKey Honest Secret tables logged reaches Unbiased
open VrfRefine.AsconRingHash hiding tables table back cut
open VrfRefine.AsconRingHash (tables)
open VrfRefine.Raw (Mean Under)
open Quantum (Code Attacker Same)
open Vrf.Qrom
variable {ω : setup.Outputs lanes In Bytes} {I C α β : Type} {RC : C → Type}
/-- The crate's calls as strings of a second bridge. -/
def calls (ω : setup.Outputs lanes In Bytes) : Raw.Bridge (Calls ω) Hashes :=
  ⟨Unit, _, (blocks ω).E, fun _ => unif _, (), run ω, fun y t => (·, t) <$> AsconRing.back ω y⟩
theorem turned_eq (A : Unit → Prog _ (Calls ω) α) : turned A () = (calls ω).layer.run A () := by
  rw [Raw.Proof.layer_run]
  exact congrArg (aside _) ((congrArg (Prod.fst <$> ·) (serve_still _ _ ())).trans (by rw [Functor.map_map, id_map'])).symm
theorem turn_same (A : I → Prog _ (Two (Calls ω) RC) α) (i) : turn (A i) = (calls ω).turn A i := by
  rw [Raw.Proof.turn_eq]
  refine congrArg (aside _) (((congrArg (Prod.fst <$> ·) (serve_still _ _ ())).trans (by rw [Functor.map_map, id_map'])).symm.trans
    (congrArg (fun h => Prod.fst <$> (A i).serve h ()) (funext₂ fun x t => ?_)))
  rcases x with y | c
  · exact (via_map ..).symm.trans (congrArg (Prog.via · _) (funext fun z => by cases z <;> rfl))
  · rfl
theorem reads_of {Q : Type} {R : Q → Type} {o} {p : Prog Q R α} {n} (h : NoDraw p) (c : p.Calls o n) : Reads all o p n := by
  induction p generalizing n with
  | ret => trivial
  | draw => exact h.elim
  | ask x k ih => exact ⟨rfl, c.1, fun r => ih r (h r) (c.2 r)⟩
theorem calls_still : (calls ω).Still 2 3 := fun y t => by
  have n : NoDraw (AsconRing.back ω y) := by
    rcases y with (z | y) | a
    exacts [fun _ => trivial, Hop.noDraw_via (Blocks.noDraw_back blocks_exact y) (by rintro (_ | _) _ <;> trivial), fun _ => trivial]
  have c : (AsconRing.back ω y).Calls Sum.isLeft 2 :=
    .of_le (by rintro (_ | _) e; exacts [rfl, nomatch e]) (AsconRing.back_calls (o := all) y (fun _ => .inl le_rfl) (fun _ _ => one_le_two) fun _ _ => one_le_two)
  refine ⟨_, reads_of n c, Raw.Proof.plain_iff (reads_of n (.of_le (by rintro (_ | _) _ <;> rfl) (c.or (o₂ := Sum.isRight) (b := 1) ?_))), rfl⟩
  rcases y with (z | y) | a
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · refine Prog.Calls.via (k := 1) (m := 1) (o := Sum.isRight) (fun z => ?_) ((calls_up _).bind (b := 1) fun _ => ⟨le_rfl, fun _ => trivial⟩)
    rcases z with _ | _ <;> exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
theorem same_layer {J Q G : Type} {R : Q → Type} {RG : G → Type} {A A' : I → Prog Q R α} (e : ∀ i, Same (A i) (A' i))
    (L : Layer I R α J RG β) (j) : Same (L.run A j) (L.run A' j) :=
  ((Proof.plays I J Q G α β R RG fun _ => true).2.2.2.2 A A' e).2 L j
theorem sends_turn {S Q : Type} {B : S → Type} {R : Q → Type} (b : Raw.Bridge B R) {A : I → Prog _ (Two B RC) α} {n}
    (h : Sends Sum.isLeft A n) : Sends Sum.isLeft (b.turn A) n := fun i => by
  have e {X : Type} : (fun x : X ⊕ C => !x.isLeft) = onSide all := funext fun x => by cases x <;> rfl
  rw [e, ← one_mul n]
  exact (Raw.Proof.lifts _ _ _ _ (b.beside RC) I α).1 _ _ 1 A n (((Raw.Proof.lifts _ _ _ _ b I α).2.1 C RC).2 all) (fun i => e ▸ h i) i
theorem relay_played {Q : Type} {R : Q → Type} [∀ x, Nonempty (R x)] [Nonempty β] {M : Vrf.Core.Ring Q R} (w : Wire M) {U y k n j q d h} (f : α → β)
    (hw : ∀ l x m π, (w.write l x m π).Calls (fun _ => true) k) {p : w.Player R U α} (u : Played Sum.isLeft Sum.isLeft j q d h p)
    (s : Sends Sum.isLeft p n) : Played Sum.isLeft Sum.isLeft j q d (k * n + h) ((w.relay U y f).run p) := by
  have : ∀ x, Nonempty (Two R (w.Reply U) x) := fun x => by
    rcases x with _ | _ | (_ | _) | p
    exacts [inferInstance, ⟨none⟩, ⟨none⟩, ⟨none⟩, p.elim]
  have := around _ _ _ _ _ _ _ _ _ (w.relay U y f) _ _ Sum.isLeft Sum.isLeft _ _ _ _ 1 0 (k * n) 0 u (fun x s e => ?_)
    (fun i => Quantum.Lifting.own_of_calls (m := (!·.isLeft)) (fun x e => by simpa using e) (fun x s e => ?_) (s _) _) fun _ _ => trivial
  · rwa [mul_one, one_mul, zero_add, add_zero] at this
  · rcases x with x | _
    exacts [⟨call (R := Two R (M.system U y).Reply) (.inl x), ⟨rfl, le_rfl, fun _ => trivial⟩, rfl⟩, nomatch e]
  · rcases x with x | x
    · exact absurd rfl e
    · exact ((Wire.pass_calls (o := Sum.isLeft) (j := 0) hw (fun _ => le_rfl) x).mono (zero_add k).le).map.law
theorem hash_small {S : Setup} {ℓ X M} (z : S.Hash ℓ X M) : Finite ((S.digests ℓ X M).Ans z) ∧ Nonempty ((S.digests ℓ X M).Ans z) :=
  ⟨inferInstance, inferInstance⟩
instance (z) : Finite (Hashes z) := by
  rcases z with ((_ | _) | z) | _
  exacts [inferInstance, inferInstance, (hash_small z).1, inferInstance]
instance (z) : Nonempty (Hashes z) := by
  rcases z with ((_ | _) | z) | _
  exacts [inferInstance, inferInstance, (hash_small z).2, inferInstance]
theorem write_all (l x m π) : (strings.write l x m π).Calls (fun _ => true) (nv + 18) :=
  (write_calls (j := 1) (k := 1) (fun _ => le_rfl) (fun _ => le_rfl) l x m π).mono (by omega)
theorem counts : Counts := fun κ L => by
  refine ⟨fun _ _ _ _ _ => owns, fun _ _ _ _ _ _ _ _ _ => asks, fun hL α β _ _ j q d h => ⟨fun A u => ?_, fun U y n f A u s => ?_⟩⟩
  all_goals have st := (Raw.Proof.reads _ _ _ _ _ _ _ _ (singles (κ := κ) hL).1).2.2.1
  · obtain ⟨A₁, u₁, e₁⟩ := (((Raw.Proof.lifts _ _ _ _ _ Unit α).2.2 _ _ st).2 Empty (fun _ => Unit)).2.2 j q d h |>.1 A u
    obtain ⟨A₂, u₂, e₂⟩ := (((Raw.Proof.lifts _ _ _ _ _ Unit α).2.2 _ _ calls_still).2 Empty (fun _ => Unit)).2.2 _ q d _ |>.1 A₁ u₁
    rw [mul_one, one_mul] at u₂
    exact ⟨A₂, u₂, turned_eq _ ▸ Prog.Same.trans (same_layer e₁ _ ()) (e₂ ())⟩
  · have : ∀ c, Nonempty (strings.Reply U c) := fun c => by
      rcases c with _ | (_ | _) | p
      exacts [⟨none⟩, ⟨none⟩, ⟨none⟩, p.elim]
    obtain ⟨A₁, u₁, e₁⟩ := (((Raw.Proof.lifts _ _ _ _ _ _ α).2.2 _ _ st).2 _ (strings.Reply U)).2.2 j q d h |>.2 A u
    obtain ⟨A₂, u₂, e₂⟩ := (((Raw.Proof.lifts _ _ _ _ _ _ α).2.2 _ _ calls_still).2 _ (strings.Reply U)).2.2 _ q d _ |>.2 A₁ u₁
    rw [mul_one, one_mul] at u₂
    have p := plays (Fin U → strings.PK) _ α (Two Hashes (strings.Reply U)) Sum.isLeft Sum.isLeft (j * 2) q d (2 * h)
    have p₁ := (p.2.2.2.2 _ (p.1 A₂ _ u₂ (fun _ e => e) fun _ e => e)).2.1 _ id _ fun i => Prog.Same.trans (same_layer e₁ _ i) (e₂ i)
    rw [onto, funext (turn_same _)]
    have r := relay_played strings (y := y) f write_all p₁ (sends_turn _ (sends_turn _ s))
    exact Raw.Proof.caps_of_played r
end VrfRefine.AsconRingRaw
