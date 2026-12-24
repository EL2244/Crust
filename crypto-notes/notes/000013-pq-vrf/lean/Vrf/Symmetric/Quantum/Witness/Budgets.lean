import Vrf.Symmetric.Statement.AsconQuantum
import Vrf.Symmetric.Ideal.Witness.Budgets
import Vrf.Symmetric.Proof.Drawn
/-! # The budgets admit a quantum player, and a call of the permutation gets Ascon's -/
noncomputable section
namespace Vrf.Symmetric.Quantum.Witness
open Common hiding right Block
open Classical Vrf.Core Qrom Function AsconVrf _root_.Vrf.Symmetric.Ideal.Witness
variable {In Z Q : Type} {V : Z → Type} {R : Q → Type}
/-- One query on the hashes of an input under two public keys. -/
def hashing (D : Told (Ans direct In) V) (Y : Type) (x : In) : (D.outputs Y).Player Prop := fun _ =>
  sums (fun i => .inl (.inl (.inl (.inr ((0, 0, if i = 0 then 0 else 1), x))))) fun _ => bit
/-- One query on both directions of the permutation at 0. -/
def turning (S : System Q R) : Calling S := fun _ => sums (fun i => .inr (i = 0, 0)) fun _ => bit
/-- Each player meets its budget at one query in one layer, and does not meet it at one classical call with no layer. A request counts. -/
def Budgets : Prop :=
  (∀ (In Z Y : Type) (V : Z → Type) [Nonempty Y] [∀ z, Nonempty (V z)] (D : Told (Ans direct In) V) [Nonempty D.F.PK] x,
    Meets (hashing D Y x) 1 1 0 0 ∧ (∀ q n, ¬ Meets (hashing D Y x) q 0 1 n) ∧
    ∀ c q d h, ¬ Meets (D := D) (Y := Y) (fun _ => (fun _ => True) <$> right (call c)) q d h 0) ∧
  ∀ (Q : Type) (R : Q → Type) (S : System Q R) [Nonempty S.Pub], (turning S).Meets 1 1 0 0 ∧
    ((∀ c, Nonempty (Two R S.Reply c)) → ∀ q n, ¬ (turning S).Meets q 0 1 n) ∧
    ∀ c q d h, ¬ Calling.Meets (S := S) (fun _ => (fun _ => True) <$> left (right (call c))) q d h 0
theorem budgets : Budgets := by
  refine ⟨fun In Z Y V _ _ D _ x => ⟨⟨fun _ => (sums_holds ..).1 fun _ => rfl, fun _ => calls_sums fun _ => rfl⟩,
    fun q n b => (sums_holds ..).2 ?_ ?_ (fun _ => ⟨rfl, bit_onto⟩) _ _ _ (.inr rfl) (b.1 fun _ => Classical.arbitrary _),
    fun c q d h b => absurd (b.2 fun _ => Classical.arbitrary _).1 (by simp)⟩,
    fun Q R S _ => ⟨⟨fun _ => (sums_holds ..).1 fun _ => rfl, fun _ => calls_sums fun _ => rfl⟩, fun ne q n b => (sums_holds ..).2
      (Sum.rec ne fun _ => ⟨(0 : Block)⟩) (by simp) (fun _ => ⟨rfl, bit_onto⟩) _ _ _ (.inr rfl) (b.1 (Classical.arbitrary _)),
      fun c q d h b => absurd (b.2 (Classical.arbitrary _)).1 (by simp)⟩⟩
  · exact fun
      | .inl (.inl (.inl z)) => let ⟨r, _⟩ := (law direct In z).support_nonempty; ⟨r⟩
      | .inl (.inl (.inr z)) => inferInstanceAs (Nonempty (V z)) | .inl (.inr _) => inferInstanceAs (Nonempty Y)
      | .inr (.output _) | .inr (.act (.corrupt _)) => ⟨none⟩ | .inr (.act (.prove ..)) => ⟨none, ()⟩ | .inr (.peek p) => p.elim
  · simp
/-- A call of the permutation gets the answer of Ascon's, in either direction, and all else is passed on. -/
def Computes : Prop := ∀ (Q : Type) (R : Q → Type) (S : System Q R) a (f : Block → S.Player Prop) k,
  (Calling.real (fun k => right (call a) >>= fun y => left (f y k)) k).Same (f (both Ascon.P a) k)
theorem computes : Computes := fun _ _ _ a f k =>
  (Prog.Same.sample_pure (both Ascon.P a) fun y => drawn _ (left (f y k))).trans (drawn_left .. ▸ .refl _)
end Vrf.Symmetric.Quantum.Witness
