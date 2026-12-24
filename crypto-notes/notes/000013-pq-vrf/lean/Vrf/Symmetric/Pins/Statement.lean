import Vrf.Symmetric.Many.Statement.Ascon
import Vrf.Symmetric.Statement.DeltaBridge
import Vrf.Symmetric.Statement.NamedQuantum
import Vrf.Symmetric.Sharp.Statement
/-! # Statements that fix the wrappers, the games and the budgets of the frame -/
noncomputable section
namespace Vrf.Symmetric.Pins
open Classical Common Vrf.Core Function
open Vole (val)
variable {Q K : Type} {A : Q → Type}

/-! ## The scheme of a frame, on each table g -/
/-- The statement that the tables give. -/
def stated {G Z W : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) (g : (c : G ⊕ Z) → Two RG V c) (pk : F.PK) (x : F.In)
    (y : F.Val) : F.St :=
  ⟨pk, x, y, val g (F.read pk), val (fun c => g (.inl c)) (F.point pk x), val (fun c => g (.inl c)) (F.extra pk x y)⟩
/-- The verifier accepts the value y if and only if the proof passes for the statement of (pk, x, y). The output is then H′(pk, x, y).
The owner's value is F(k, h), and its proof is the prover's for this statement. -/
def Verify : Prop := EachFrame fun F _ Γ => ∀ g pk x y π, let s := stated F g pk x y; let own := fun z => g (.inr z)
  fixed g ((F.core Γ).verify pk x (y, π)) = (fixed own (Γ.verify s π)).map (if · then some y else none) ∧
  (∀ (Y : Type) (H : (F.PK × F.In) × F.Val → Y), fixed (fun | .inl c => g c | .inr z => H z) ((F.scheme Γ Y).verify pk x (y, π)) =
    (fixed own (Γ.verify s π)).map (if · then some (H ((pk, x), y)) else none)) ∧
  ∀ k, fixed g ((F.core Γ).eval pk k x) = .pure (some (F.fn k s.h)) ∧ (y = F.fn k s.h → fixed g ((F.core Γ).prove pk k x ()) =
    (fixed own (Γ.prove s (val (fun c => g (.inl c)) (F.witness s k)))).map fun r => ((r.map (y, ·), ()), k))
/-- The true value is that of each key that opens pk, if these keys are one function, and there is none if no key opens pk. -/
def Truth : Prop := EachFrame fun F _ _ => ∀ g pk x y, let s := stated F g pk x y
  (∀ k, F.opens pk s.d k → ¬ val g (F.twice pk) → val g (F.truth.at' pk x) = some (F.fn k s.h)) ∧
  ((∀ k, ¬ F.opens pk s.d k) → val g (F.truth.at' pk x) = none) ∧
  ∀ k k', F.opens pk s.d k → F.opens pk s.d k' → F.fn k s.h ≠ F.fn k' s.h → val g (F.twice pk)
/-- A proof opens its own input for its own user, also if none comes. Another input, or the same input of another user, stays fresh. -/
def Opens : Prop := EachFrame fun F _ Γ => ∀ (Y : Type) m i x r, let l : (Many.users F m Γ Y).Log := [⟨.act (.prove i x ()), r⟩]
  ¬ System.Fresh l (i, x) ∧ (∀ e, e ≠ (i, x) → System.Fresh l e) ∧
  (∀ e, System.Fresh (S := Many.users F m Γ Y) [⟨.act (.corrupt i), none⟩] e) ∧
  ∀ pk k, (Many.users F m Γ Y).act pk (.corrupt i) k = pure (none, k)

/-! ## The games on keys -/
/-- An early guess must name the input and the value that a later request shows. -/
def Early : Prop := ∀ (Q K : Type) (A : Q → Type) (C : Keyed Q A K) x y x' y',
  (C.Early [⟨.output x, some y⟩, ⟨.act (.inr (x', y')), ()⟩] ↔ x' = x ∧ y' = y) ∧ ¬ C.Early [⟨.act (.inr (x', y')), ()⟩, ⟨.output x', some y⟩] ∧
  (C.Early [⟨.output x, some y⟩, ⟨.act (.inr (x, y)), ()⟩, ⟨.output x', some y'⟩] ↔ x' ≠ x)
/-- A list with no call wins if it holds the offset, and one test tells the games apart if it names the offset. -/
def Lists : Prop := ∀ (Q K : Type) (A : Q → Type) (C : Keyed Q A K) E,
  (∀ w, C.listing E (fun _ => pure w) = E.Pr ((C.offset ·.2 ∈ w) <$> C.keygen)) ∧
  ∀ ν η g, C.telling E ν η (fun _ => (·.isSome = true) <$> right (call (R := C.tested.Reply) (.peek g))) = E.Pr ((C.offset ·.2 = g) <$> C.keygen)
/-- A player against one owner, as a player against a crowd of one. -/
def alone (C : Keyed Q A K) (B : C.values.guessing.Player (List K)) : (C.crowd 1).values.guessing.Player (List (Fin 1 × K)) := fun pk =>
  List.map (0, ·) <$> (B (pk 0)).via fun
    | .inl c => left (call c) | .inr (.output x) => right (call (R := (C.crowd 1).values.guessing.Reply) (.output (0, x)))
    | .inr (.act (.inr g)) => right (call (R := (C.crowd 1).values.guessing.Reply) (.act (.inr ((0, g.1), g.2))))
    | .inr (.act (.inl a)) => a.elim | .inr (.peek p) => p.elim
/-- A crowd of one is one owner. -/
def Alone : Prop := ∀ (Q K : Type) (A : Q → Type) (C : Keyed Q A K) E,
  (∀ B, C.listingAny 1 E (alone C B) = C.listing E B) ∧ ∀ good, C.flawed 1 good E = E.Pr ((¬ good ·.2) <$> C.keygen)
/-- A listed offset or a test counts for the owner that it names alone, and a guess at another owner's value does not count. -/
def Owners : Prop := ∀ (Q K : Type) (A : Q → Type) (C : Keyed Q A K) m E (i : Fin m) g,
  C.listingAny m E (fun _ => pure [(i, g)]) = E.Pr ((fun y => C.offset (y.2 i) = g) <$> (C.crowd m).keygen) ∧
  (∀ ν η, C.tellingAny m E ν η (fun _ => (·.isSome = true) <$> right (call (R := (C.testedAny m).Reply) (.peek (i, g)))) =
    E.Pr ((fun y => C.offset (y.2 i) = g) <$> (C.crowd m).keygen)) ∧
  (∀ j x y, (C.crowd m).Early [⟨.output (i, x), some y⟩, ⟨.act (.inr ((j, x), y)), ()⟩] ↔ j = i) ∧
  ∀ pk : Fin m → C.PK, (Injective pk → holder pk (pk i) = some i) ∧ ∀ p, (∀ j, pk j ≠ p) → holder pk p = none
/-- If all owners show one public key, two of them are flawed for certain, also with good keys. -/
def Twins : Prop := ∀ (Q K : Type) (A : Q → Type) (C : Keyed Q A K) E p m, Leaves (·.1 = p) C.keygen → C.flawed (m + 2) (fun _ => True) E = 1

/-! ## Budgets -/
section
open AsconVrf
variable {In Z M N Pub J : Type} {R : ((Hash In ⊕ Z) ⊕ J) ⊕ M ⊕ N → Type}
/-- One call of the proof's oracles, or one request, is counted, and no other call. -/
def Spent : Prop := ∀ (In Z M N Pub J : Type) [Nonempty Pub] (R : ((Hash In ⊕ Z) ⊕ J) ⊕ M ⊕ N → Type) c u n,
  Spends (fun _ : Pub => call (R := R) c) u n ↔ ((c matches .inl (.inl (.inr _))) → 1 ≤ u) ∧ ((c matches .inr (.inl _)) → 1 ≤ n)
/-- The marks in the games on a permutation, and the budgets with no quantum query. -/
def Marks : Prop := ∀ (Z Z' In : Type) (V : Z → Type) (V' : Z' → Type) (X : Keys.Expand T V') (e : (z : Z') → Prog Z V (V' z)),
  let S := (keyedOn X In e).tested
  (∀ a, onP (S := S) (.inl (.inr a)) ∧ ¬ onH (S := S) (.inl (.inr a))) ∧ (∀ g, onP (S := S) (.inr (.peek g))) ∧
  (∀ s, onH (S := S) (.inl (.inl (.inl (.inl (.point s)))))) ∧ (∀ z, onH (S := S) (.inl (.inl (.inl (.inr z))))) ∧
  (∀ x, onH (S := S) (.inr (.output x)) ∧ requests (S := S) (.inr (.output x)) ∧ ¬ S.mark (.inr (.output x))) ∧
  (∀ g, guesses (S := (keyedOn X In e).values.guessing) (.inr (.act (.inr g)))) ∧
  ∀ c h u n, (∀ z, Nonempty (V z)) → (Budget (S := S) (fun _ => call c) 0 0 h 0 0 u n ↔ (onP c → 1 ≤ h) ∧ (onH c → 1 ≤ u) ∧ (requests c → 1 ≤ n))
/-- The classical budget of a mode is the budget with no quantum query. -/
def Classical : Prop := ∀ (Z G K α : Type) (V : Z → Type) (RG : G → Type) (M : Ideal.Mode V RG K) (S : System M.Call M.Ans) (B : S.Player α) h u n,
  (∀ x, Nonempty (Two M.Ans S.Reply x)) → (Ideal.Mode.Spends B h u n ↔ Ideal.Mode.Budget B 0 0 h 0 0 u n)
end
end Vrf.Symmetric.Pins
