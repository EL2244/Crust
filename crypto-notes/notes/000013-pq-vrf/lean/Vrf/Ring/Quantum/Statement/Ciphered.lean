import Vrf.Ring.Quantum.Statement.Extract
import Vrf.Qrom.Statement.Hide
/-! # The inverse calls, from a keyed cipher

A circuit cannot invert a random oracle. It can replace the commitments by the blocks of a cipher on commitments, keyed by the salt and the
leaf, and invert these. A finder does not notice: the two worlds differ only at seeds that share their commitment. -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom Vrf.Vole Fintype
open Quantum (Tabled)
section
variable (F : Whole) (e : F.Seed ↪ F.Com)
/-- A salt and a leaf. -/
abbrev LeafPlace := F.z.Salt × Σ i, Idx (F.G.n i)
abbrev WithInverse : Pt F.R F.X ⊕ Inverse F.ops → Type := Two Pt.Ans fun _ => F.Seed
/-- Random oracles, and the oracle that inverts their commitments. -/
def inverting : Env _ (WithInverse F) := answeredBy (.random Pt.law) fun | .inl z => call z | .inr c => invertCom F.ops c
/-- A commitment is the cipher's block at the seed, which `e` pads, and an inverse call is one inverse call of the cipher. -/
def byCipher : (c : Pt F.R F.X ⊕ Inverse F.ops) → Prog ((LeafPlace F × Bool × F.Com) ⊕ Pt F.R F.X) (Two (fun _ => F.Com) Pt.Ans) (WithInverse F c)
  | .inl (.leaf σ i j s) => .ask (.inl ((σ, ⟨i, j⟩), true, e s)) fun c => .ask (.inr (.leaf σ i j s)) fun t => .ret (c, t.2)
  | .inl z => .ask (.inr z) .ret
  | .inr c => .ask (.inl ((c.1, c.2.1), false, c.2.2)) fun y => .ret (if h : ∃ s, e s = y then h.choose else default)
/-- An ideal cipher, called in both directions, beside random oracles. -/
def keyedLeaves : Env _ (WithInverse F) := answeredBy (Core.beside (Core.idealCipher (LeafPlace F) F.Com) (.random Pt.law)) (byCipher F e)
end
/-- Marks the calls of the first family of the side world. -/
def onMiddle {Z P G : Type} : Z ⊕ P ⊕ G → Bool | .inr (.inl _) => true | _ => false
/-- **The move to a cipher,** for any counted program and any event, at ε = |Seed|/|Com| a point, in the additive form and both root forms. -/
def Ciphered : Prop := ∀ (F : Whole) (e : F.Seed ↪ F.Com) (W : Ideal.World) (G α : Type) (RG : G → Type) (E : Env G RG)
    (B : Prog (W.Z ⊕ _ ⊕ G) (Two W.R (Two (WithInverse F) RG)) α) (φ : W.Ω → α → Prop) (j q d h : ℕ),
  Tabled E Qrom.all → Counted Qrom.all onMiddle j q d h B → let ε : ℝ := card F.Seed / card F.Com
  Quantum.Textbook.Close (chanceBy W (Core.beside (inverting F) E) fun ω => φ ω <$> B) (chanceBy W (Core.beside (keyedLeaves F e) E) fun ω => φ ω <$> B)
    (2 * √(j * q * d * ε)) (h * ε)
/-- **The finders on a cipher,** for the Ascon table. For an attacker with `q` queries in `d` layers, `h` calls and `n` claims, each term ε
at a finder is at most (√ε' + √(W/2^128))², where ε' is the same term beside the cipher. The cipher's world holds tables. -/
def KeyedFinders : Prop := ∀ (S : Setup) (X M Y : Type) [Fintype X] [Fintype Y] [Nonempty Y] (W₀ : Ideal.World)
    (L : (S.scheme X M W₀).Listed) (e : S.Seed ↪ S.Com) (P : Prog _ _ (List (L.vrf Y).Claim)) (q d h n : ℕ),
  S.Small → Leaves (·.length ≤ n) P → Counted Qrom.all Scheme.onProof 1 q d h P →
  let R := S.scheme X M W₀; let O := S.opener X M W₀; let E := O.side (.random Pt.law)
  let E' := Core.beside (keyedLeaves (S.whole X M) e) (Scheme.outerHash X Ring.Block Y)
  let lift (ε' : ℝ) := (√ε' + √(Core.work q d (h + n * (S.nv X M + leafCount S.G)) / 2 ^ 128)) ^ 2
  Tabled E' Qrom.all ∧ qstray R.T E (L.strayer O P) ≤ lift (qstray R.T E' (L.strayer O P)) ∧
  qcoll R.F E (L.collider O P) ≤ lift (qcoll R.F E' (L.collider O P))
/-- On the cipher a call costs two calls at most, so a counted program keeps its slots and layers with routines twice as long. -/
def CipherLift : Prop := ∀ (F : Whole) (e : F.Seed ↪ F.Com), (∀ c, Reads Qrom.all Qrom.all (byCipher F e c) 2) ∧
  ∀ (α : Type) (B : Prog _ (WithInverse F) α) j q d h, Counted Qrom.all Qrom.all j q d h B →
    Counted Qrom.all Qrom.all (j * 2) q d (2 * h) (B.via (byCipher F e))

end Vrf.Ring
