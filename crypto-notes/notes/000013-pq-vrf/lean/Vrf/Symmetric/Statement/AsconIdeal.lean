import Vrf.Symmetric.Statement.Ascon
import Vrf.Symmetric.Ideal.Statement
import Vrf.Math.Ascon.Main
/-! # The Ascon mode on an ideal permutation (designs/d-symmetric/proofs.md, section 4)

The listing and telling games of the Ascon VRF, with its permutation as an oracle. At Ascon's own permutation they are the
games of the frame. The bounds are for an ideal permutation, and for one user. -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Common Vrf.Core Vrf.Ascon Matrix Qrom
open Keys (Key lift place half)
variable {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') (In : Type) (e : (z : Z') → Prog Z V (V' z))

abbrev Calls (Z : Type) := (Hash In ⊕ Z) ⊕ Bool × Block
abbrev OnP : Calls In Z → Type := Two (Two (Ans X In) V) fun _ => Block
/-- Key and value call a permutation P, and P₁₁ is P with its last round undone. -/
@[reducible] def keyedOn : Keyed _ (OnP (V := V) X In) (Vole.Bits (Fin 128)) :=
  let P (a : Block) : Prog _ (OnP (V := V) X In) Block := call (R := OnP X In) (.inr (true, a))
  { PK := PK, Key := Key, In := In, Val := Block, offset := offset
    keygen := do
      let s ← sample (unif _); let k ← sample (unif Key)
      let z := back 11 1 (← P ((← left (run e (X.hash _ (.point s)))) + place k))
      let p₁ := half 0 z + (← left (run e (X.hash _ (.first s) >>= fun d => right (X.x₁ d)))) *ᵥ lift k
      let p₂ := half 1 z + (← left (run e (X.hash _ (.second s p₁) >>= fun d => right (X.x₂ d)))) *ᵥ lift k
      pure ((s, p₁, p₂), k)
    value := fun pk k x => do (· + mask k) <$> P ((← left (left (call (R := Ans X In) (.inr (pk, x))))) + place k) }
/-- A player that computes Ascon's permutation itself. -/
def computed {M α : Type} {RM : M → Type} (p : Prog (Calls In Z ⊕ M) (Two (OnP (V := V) X In) RM) α) :
    Prog ((Hash In ⊕ Z) ⊕ M) (Two (Two (Ans X In) V) RM) α :=
  p.via fun | .inl (.inl c) => left (call c) | .inl (.inr a) => pure (both Ascon.P a) | .inr m => right (call m)
/-- At Ascon's permutation the two games are those of the frame. -/
def AtAscon : Prop := ∀ (Z Z' : Type) (V : Z → Type) (V' : Z' → Type) (X : Keys.Expand T V') (In : Type)
  (e : (z : Z') → Prog Z V (V' z)) he h₁ h₂ (E : Env _ (Two (Ans X In) V)),
  let C := (frame X In e he h₁ h₂).keyed; let E' := beside E (.fixed (both Ascon.P))
  (∀ B, (keyedOn X In e).listing E' B = C.listing E fun pk => computed X In (B pk)) ∧
  ∀ ν η B, (keyedOn X In e).telling E' ν η B = C.telling E ν η fun pk => computed X In (B pk)

/-- Random hashes, any side world, and an ideal permutation. -/
def idealWorld (E : Env Z V) : Env _ (OnP (V := V) X In) := beside (beside (.random (law X In)) E) (idealPerm Block)
/-- The chance that three keys have one image under the stacked matrices of a uniform public key. -/
def fat (E : Env Z V) : ℝ := (beside (.random (law X In)) E).Pr do
  let d ← sample (unif PK) >>= fun pk => run e (X.read _ pk)
  pure (∃ y₁ y₂, 2 < {k | d.2.1 *ᵥ lift k = y₁ ∧ d.2.2 *ᵥ lift k = y₂}.ncard)
section Marks
variable {X In} {S : System _ (OnP (V := V) X In)}
/-- Calls of P and tests; hashes of seeds and inputs to points, and requests; requests; guesses. -/
def onP : Calls In Z ⊕ S.Ask → Bool | .inl (.inr _) | .inr (.peek _) => true | _ => false
def onH : Calls In Z ⊕ S.Ask → Bool
  | .inl (.inl (.inl (.inl (.point _)))) | .inl (.inl (.inl (.inr _))) | .inr (.output _) => true | _ => false
def requests : Calls In Z ⊕ S.Ask → Bool | .inr (.output _) => true | _ => false
def guesses : Calls In Z ⊕ S.Ask → Bool | .inr (.act _) => true | _ => false
structure Budget {α : Type} (B : S.Player α) (q d h q' d' u n : ℕ) : Prop where
  (perm : ∀ pk, Counted S.mark onP 1 q d h (B pk)) (hash : ∀ pk, Counted S.mark onH 1 q' d' u (B pk))
  ask : ∀ pk, Law.Calls requests (B pk) n
end Marks
/-- The load of a block: 256 keys for a value and two for the public key. -/
def load : ℝ := 258 / 2 ^ 136
/-- Two values agree on 192 bits, four inputs on 184 bits, or two inputs on all. -/
def rare (n : ℕ) (W : ℝ) : ℝ := n.choose 2 / 2 ^ 192 + W ^ 4 / 2 ^ 552 + W ^ 2 / 2 ^ 320
/-- A claim for each expansion of the matrices and each side world. -/
def EachWorld (C : ∀ {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (X : Keys.Expand T V') (In : Type),
    ((z : Z') → Prog Z V (V' z)) → Env Z V → Prop) : Prop :=
  ∀ (Z Z' : Type) (V : Z → Type) (V' : Z' → Type) (X : Keys.Expand T V') (In : Type) (e : (z : Z') → Prog Z V (V' z)) (E : Env Z V),
    (∀ z, NoDraw (e z)) → (∀ d, NoDraw (X.x₁ d)) → (∀ d, NoDraw (X.x₂ d)) → Whole E → C X In e E
/-- **Listing,** with free counts. -/
def Listing : Prop := EachWorld fun X In e E => ∀ (B : (keyedOn X In e).values.guessing.Player (List _)) q d h q' d' u n (g g' : ℕ),
  Budget B q d h q' d' u n → (∀ pk, Law.Calls guesses (B pk) g) → (∀ pk, Leaves (·.length ≤ g') (B pk)) →
  (keyedOn X In e).listing (idealWorld X In E) B ≤ Ideal.split q d h n load 0 + rare n (work q' d' (u + 2 : ℕ)) + fat X In e E +
    g / 2 ^ 320 + g' / 2 ^ 128
/-- **Telling,** with free counts. -/
def Telling : Prop := EachWorld fun X In e E => ∀ (B : (keyedOn X In e).tested.Player Prop) q d h q' d' u n,
  Budget B q d h q' d' u n → (keyedOn X In e).telling (idealWorld X In E) (unif _) (unif _) B ≤
    min (Ideal.split q d h n load 0) (Ideal.rounds q d h n load 0) + rare n (work q' d' (u + 2 : ℕ)) + fat X In e E
/-- Three keys rarely share an image, for matrices from the hashes and for AES-256 in counter mode. -/
def Thin : Prop := ∀ In : Type,
  (∀ (Z : Type) (V : Z → Type) (E : Env Z V), fat direct In (·.elim) E ≤ 1 / 2 ^ 234) ∧
  ∀ P : Vole.Cipher.Params, fat expand In (shared P) (Vole.Cipher.ideal P) ≤ 1 / 2 ^ 234
/-- **The quantum figure,** where W bounds the work on P and tests, and that on hashes. Each request ends a layer, so W ≥ 4q(n + 1). -/
def Telling128 : Prop := EachWorld fun X In e E => ∀ (B : (keyedOn X In e).tested.Player Prop) q d h q' d' u n (W : ℝ),
  Budget B q d h q' d' u n → n ≤ 2 ^ 64 → work q (max d (n + 1)) h ≤ W → work q' d' (u + 2 : ℕ) ≤ W → W ≤ 2 ^ 128 →
  fat X In e E ≤ 1 / 2 ^ 234 → (keyedOn X In e).telling (idealWorld X In E) (unif _) (unif _) B ≤ 
    √(8.07 * W / 2 ^ 128) + (W / 2 ^ 138) ^ 4 + 1 / 2 ^ 62

/-! ## The 128-bit form -/
def putHom (a : Fin 5) : Ascon.Key Math.F2 →+ Block := .mk' (Ascon.put a) fun _ _ => by
  funext i; simp only [Ascon.put, Pi.add_apply]; split_ifs <;> simp
/-- The value is P(h + (0, k, 0, 0)) + Λ(0, 0, 0, k), and the public key is a seed with the value at its hash. -/
@[reducible] def short (In : Type) {Z : Type} (V : Z → Type) :
    Ideal.Mode (Z := Math.Bits 128 ⊕ (Math.Bits 128 × Block) × In) (fun _ => Block) V (Ascon.Key Math.F2) :=
  let out : Ascon.Key Math.F2 →+ Block := (AddMonoidHom.mk' lin lin_add).comp (putHom 3)
  { X := Block, Key := Ascon.Key Math.F2, S := Math.Bits 128, R := Block, In := In, inn := putHom 1, out := out, offset := id
    seedAt := .inl, inputAt := fun pk x => .inr (pk, x), block := fun _ v => v, counts := fun _ => true
    commit := fun s k => .ask (.inl (.inl (.inl s))) fun c : Block => .ask (.inr (true, c + putHom 1 k)) fun y : Block => .ret (y + out k)
    target := fun pk => pure fun k => pk.2 - out k }
/-- The general bounds apply with a load of 2/2^128, so a call of P costs 4/2^128. -/
def Short : Prop := ∀ (In Z : Type) (V : Z → Type) (E : Env Z V), let M := short In V
  M.Ok (fun _ => unif Block) ∧ M.Load 2 1 (2 / 2 ^ 128) ∧ M.Guess (1 / 2 ^ 128) ∧ M.fat (fun _ => unif Block) E 1 = 0 ∧
    ∀ n W, M.rare 2 n W ≤ n.choose 2 / 2 ^ 192 + W ^ 3 / 2 ^ 384 + W ^ 2 / 2 ^ 320
end Vrf.Symmetric.AsconVrf
