import Vrf.Hash.SelfSalt.Statement
/-! # Witnesses, broken schemes and pins -/
noncomputable section
namespace Vrf.Hash.SelfSalt
open Classical Common Quantum.Textbook Vrf.Core
variable {X Msg : Type} {w q : ℕ} [Fact (w ≤ 32)] (e : Point w Msg ↪ X)

/-- Two places of a list with one entry, if there are any. -/
def twins {V : Type} (y : Fin q → V) : Option (Fin q × Fin q) :=
  if h : ∃ c : Fin q × Fin q, c.1 ≠ c.2 ∧ y c.1 = y c.2 then some h.choose else none
/-- Hashes q values b i for slot j + 1, and computes a key backwards from two with one answer. -/
def lastFork (j : ℕ) (b : Fin q → Str w) : Code X (Key w × List (List (Move (Str w)))) := do
  let y ← each q fun i => step (oracle e) 0 (j + 1) 0 (b i)
  (twins y).elim (pure (⟨0, 0, 0⟩, [])) fun c => do
    let x ← fill (step (oracle e) 0) 0 j (y c.1) 0
    pure (⟨0, x.getD 0 0, x.getD 1 0⟩, [b c.1, b c.2].map fun z => (x.drop 2 ++ [z]).map .next)
/-- **The catch.** The exception in Theorem 4 is needed: 2^68 hashes, and one for each earlier slot, give a slot of the
owner's choice two values. No message enters. -/
def Catch : Prop := ∀ (X Msg : Type) (e : Point 17 Msg ↪ X), Nonempty (Fin (2 ^ 68) ↪ Str 17) ∧ ∀ j (b : Fin (2 ^ 68) ↪ Str 17),
  Calls (lastFork e j b) (2 ^ 68 + j) ∧
  1 / 3 ≤ presents (check (oracle e)) (skips · ≤ 0) (fun C => ¬ (values C j).Subsingleton) (lastFork e j b)
/-- The step of the plain chain ignores the previous value. A key is a salt and x(0). -/
def plainCheck (k : Half × Str w) : List (Str w) → Code X (Option (List (Str w))) := plain (step (oracle e) k.1 · 0) 0 k.2
/-- Makes q chains of two slots, and a key from two with one head. -/
def plainFork (b : Fin q → Str w) : Code X ((Half × Str w) × List (List (Str w))) := do
  let x ← each q fun i => step (oracle e) 0 2 0 (b i); let y ← each q fun i => step (oracle e) 0 1 0 (x i)
  pure ((twins y).elim ((0, 0), []) fun c => ((0, y c.1), [[x c.1, b c.1], [x c.2, b c.2]]))
/-- **The plain 128-bit chain loses the game of Theorem 4** in 2^65 hashes, where the self-salting chain of that width keeps
a bound below 2^-54. -/
def PlainBreaks : Prop := pairBound 16 (2 ^ 65) + heavy 16 (2 ^ 65 + 32) ≤ 1 / 2 ^ 54 ∧
  ∀ (X Msg : Type) (e : Point 16 Msg ↪ X), Nonempty (Fin (2 ^ 64) ↪ Str 16) ∧ ∀ b : Fin (2 ^ 64) ↪ Str 16,
    Calls (plainFork e b) (2 ^ 65) ∧ 1 / 5 ≤ presents (plainCheck e) (fun _ => True) (¬ Sound ·) (plainFork e b)
/-- Soundness allows two last values and 31 of them. It refuses a fork that goes on, and 32 last values. A follower that
checks nothing loses at no cost, and a refused run wins nothing. A jump over k + 1 slots counts k + 1. -/
def Pins : Prop := Sound {[0], [1]} ∧ ¬ Sound {[0, 0], [1]} ∧ ¬ Sound {[0, 0], [0, 1], [0, 0, 0]} ∧
  Sound {h | ∃ x < 31, h = [0, x]} ∧ ¬ Sound {h | ∃ x < 32, h = [0, x]} ∧
  (∀ X, presents (X := X) (fun (_ : Unit) h => pure (some h)) (fun _ => True) (¬ Sound ·) (pure ((), [[0, 0], [1]])) = 1) ∧
  (∀ X, presents (X := X) (fun (_ : Unit) (_ : Unit) => pure (none : Option (List ℕ))) (fun _ => True) (fun _ => True)
    (pure ((), [()])) = 0) ∧ skips [[Move.jump 2 0 0, .next 0], [.jump 0 0 0]] = 4
/-- The games of Theorem 4 and of the outsider use the scheme's follower, the game on pairs checks its three steps, and a bound
covers all programs and all quantum attackers at their counts. -/
def Wired : Prop := (∀ (w : ℕ) [Fact (w ≤ 32)] (X Msg : Type) (e : Point w Msg ↪ X) s,
    forks e s = presents (check (oracle e)) (skips · ≤ s) (¬ Sound ·) ∧ outsider e = intrudes e (check (oracle e)) ∧
    ∀ A : Code X (Pair w), both e A = (rom X).Pr do
      let p ← A; let u ← step (oracle e) p.ρ p.j p.a p.b; let u' ← step (oracle e) p.ρ p.j p.a p.b'
      let a ← step (oracle e) p.ρ (p.j + 1) p.b p.c; pure (p.b ≠ p.b' ∧ u = u' ∧ a = p.a)) ∧
  ∀ (I X α : Type) (game : (I → Code X α) → ℝ) x b b', Keeps game x b b' ↔ (∀ A q, (∀ i, Calls (A i) q) → game A ≤ b (q + x)) ∧
    ∀ (A : Alg I X Node α) q d h, Queries A q d h → game A.shadow ≤ b' (q + h + x)
/-- The bytes a, a + 1, … -/
def run (n a : ℕ) : Str n := fun i => Fin.ofNat 256 (a + i)
/-- The strings that `F` and `out` of ref.py pass to SHA-256 on these arguments. -/
def Vectors : Prop :=
  Point.bytes (.link (run 16 0) (ix 0x01020304) (run 17 20) (run 17 40)) =
    [102, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 1, 2, 3, 4,
     20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36,
     40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] ∧
  Point.bytes (.output ⟨run 16 0, run 17 20, run 17 40⟩ (ix 0x100001) (run 17 60) [7, 8, 9]) =
    [121, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
     20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36,
     40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56,
     0, 16, 0, 1, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 0, 0, 0, 0, 0, 0, 0, 3, 7, 8, 9]
/-- The ideal of the bias game has content. One output in a set T, at a fixed key, slot and datum, is allowed with 31 times
the mass of T, and not with less than that mass. At two slots of one key the factor stays 31. -/
def Menu : Prop := ∀ (w m L : ℕ) (D : Type) [Fintype D] (i : Fin m) (t : Fin L) (d : D) (T : Set Node),
  let want (_ : Fin m → Key w) (_ : Node) (l : List (Shown m L D)) := ∃ y ∈ T, (i, t, d, y) ∈ l
  Allowed L want (31 * mass (unif Node) T) ∧ (∀ ε, Allowed L want ε → mass (unif Node) T ≤ ε) ∧ ∀ t', t < t' →
    Allowed L (fun k β l => want k β l ∧ ∃ y ∈ T, (i, t', d, y) ∈ l) (31 * mass (unif Node) T ^ 2)
/-- The quantified types have members, and messages can name key, beacon and datum. -/
def Inhabited : Prop := Nonempty (Point 17 Bytes ↪ Bytes) ∧ (∀ X w m D, Nonempty (Owner X w m D)) ∧
  (∀ w, Nonempty (Pair w) ∧ Nonempty (Key w) ∧ Nonempty (Move (Str w))) ∧
  ∀ (m : ℕ) (D : Type), ∃ inp : Fin m → Node → D → Fin m × Node × D,
    ∀ i β d i' β' d', inp i β d = inp i' β' d' → i = i' ∧ β = β' ∧ d = d'
end Vrf.Hash.SelfSalt
