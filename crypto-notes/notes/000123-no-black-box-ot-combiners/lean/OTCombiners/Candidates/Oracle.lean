import OTCombiners.Background.Queries
import OTCombiners.Background.Protocols
/-!
# The ideal OT (Definition 5.1)

The number `n` counts the coins in an input, so the paper's length is `n + 2`. The index `none` belongs to requests, and
the index `some u` to the replies to the request `u`. The empty string stands for `⊥`.
-/
noncomputable section
namespace OTCombiners

/-- Two bits and `n` coins. In a request the first bit is the choice. -/
abbrev Input (n : ℕ) := (Bool × Bool) × Tape n

/-- A request or a reply. It is three times as long as its preimage. -/
abbrev Word (n : ℕ) := Tape (3 * n + 6)

/-- One candidate at one length: an injection for each index. -/
abbrev IdealOT (n : ℕ) := Option (Word n) → Input n ↪ Word n

variable {n : ℕ}

theorem card_input : Fintype.card (Input n) = 2 ^ (n + 2) := by simp [pow_add, mul_comm]

theorem card_word : Fintype.card (Word n) = (2 ^ (n + 2)) ^ 3 := by
  rw [← pow_mul, show (n + 2) * 3 = 3 * n + 6 by omega]
  simp

instance : Nonempty (Input n ↪ Word n) := Function.Embedding.nonempty_of_card_le <| by
  rw [card_input, card_word]
  exact Nat.le_self_pow (by omega) _

instance : TopologicalSpace (IdealOT n) := ⊥
instance : DiscreteTopology (IdealOT n) := ⟨rfl⟩
instance : MeasurableSpace (IdealOT n) := ⊤
instance : DiscreteMeasurableSpace (IdealOT n) := ⟨fun _ => trivial⟩

/-- The bit of `w` that `x` chooses. -/
def select (x w : Input n) : Bool := if x.1.1 then w.1.2 else w.1.1

def Input.bits (x : Input n) : Bitstring := x.1.1 :: x.1.2 :: List.ofFn x.2

inductive Query (n : ℕ)
  | msg (index : Option (Word n)) (x : Input n)
  | out (x : Input n) (y : Word n)
  | inv (index : Option (Word n)) (y : Word n)

open Classical in
/-- The bit that has the property `P`, or `⊥` if there is none. -/
def theBit (P : Bool → Prop) : Bitstring := if P true then [true] else if P false then [false] else []

open Classical in
def IdealOT.answer (π : IdealOT n) (mayInvert : Prop) : Query n → Bitstring
  | .msg τ x => List.ofFn (π τ x)
  | .out x y => theBit fun b => ∃ w, π (some (π none x)) w = y ∧ select x w = b
  | .inv τ y => if h : mayInvert ∧ ∃ x, π τ x = y then h.2.choose.bits else []

/-! ## Many candidates and lengths -/

variable {ι K : Type} {len : ι → ℕ}

/-- A family of ideal OTs. In the end `ι` is the set of all pairs of a candidate and a length. -/
abbrev World (len : ι → ℕ) := ∀ i, IdealOT (len i)

/-- All the injections are independent and uniform. -/
abbrev randomWorld : MeasureTheory.Measure (World len) := .infinitePi fun _ => ProbabilityTheory.uniformOn Set.univ

/-- The paper's `Msg` and `Out`, and its `Inv` for the members of the family that satisfy `mayInvert`. -/
def oracle (mayInvert : ι → Prop) (π : World len) (q : Σ i, Query (len i)) : Bitstring :=
  (π q.1).answer (mayInvert q.1) q.2

theorem isLocallyConstant_oracle (mayInvert : ι → Prop) (q : Σ i, Query (len i)) :
    IsLocallyConstant (oracle mayInvert · q) :=
  (IsLocallyConstant.of_discrete fun π : IdealOT _ => π.answer (mayInvert q.1) q.2).comp_continuous
    (continuous_apply q.1)

/-- The same oracles, together with a random oracle `H` on a set `K`. -/
def withHash (mayInvert : ι → Prop) (w : World len × (K → Bool)) : (Σ i, Query (len i)) ⊕ K → Bitstring :=
  Sum.elim (oracle mayInvert w.1) fun v => [w.2 v]

/-- At the security parameter `κ` there are at most `t` messages, and each message and the output are computed with at
most `t` queries to `Msg`, `Out` and `H`. -/
structure FewQueries {s : Shape} (P : World len × (K → Bool) → OT s) (κ t : ℕ) : Prop where
  messages : s.messages κ ≤ t
  next : ∀ v, s.Allows κ v → Computes (withHash fun _ => False) (fun w => (P w).next v) t
  output : ∀ v, s.Allows κ v → Computes (withHash fun _ => False) (fun w => (P w).output v) t

end OTCombiners
