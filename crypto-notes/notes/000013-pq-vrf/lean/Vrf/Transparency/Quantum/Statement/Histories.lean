import Vrf.Transparency.Quantum.Statement.Audit
import Vrf.Transparency.Statement.Rooted
/-! # Theorem 3 against quantum queries

The games are those of `Vrf.Transparency.Anchored`. Nothing is extracted, and few keys are not assumed: a public key or a seal that
two keys open counts as a failure of binding once the server names it. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Anchored
variable {X Key S F Sh C Sd A P N : Type} [Field F] [AddCommGroup Sh] {n : ℕ} (c : Cipher Key F Sh) (H : Hash X S F C Sd)

/-- The key `k` gives the value `x.2` at the point `x.1`. -/
def gives (x : F × F) (k : Key) : Prop := c.E k x.1 = x.2
/-- The entries that the two clients rebuild. -/
def seen (o : Fork X Key S F Sh C A P n) : List (Placed S F C) :=
  (o.a.rebuilt c H o.x (o.g o.j).pk ++ o.a'.rebuilt c H o.x (o.g o.j').pk).map (·.1)
/-- The points that must bind a key: the public key of each generation, and the seal `t` of each entry that a client opens. -/
def bound (o : Fork X Key S F Sh C A P n) : List (F × F) :=
  (List.finRange (n + 1)).map (fun j => (H.seed ((o.g j).pk.odd, (o.g j).pk.seed), (o.g j).pk.c)) ++
  (seen c H o).map fun a => (H.points a.1 a.2.1 1, a.2.2.t)
/-- Each client's entry against all entries. -/
def clashes (o : Fork X Key S F Sh C A P n) : List (Placed S F C × Placed S F C) :=
  seen c H o ×ˢ (seen c H o ++ (List.finRange (n + 1)).flatMap fun j => (o.g j).entries.map ((o.g j).pk, ·))
def Clash (x : Placed S F C × Placed S F C) : Prop := x.1 ≠ x.2 ∧ H.digest x.1 = H.digest x.2
/-- With paths: these, and each client's paths against the true ones. -/
def rootedClashes (T : Merkle.Tree (Pk S F) F F N) (o : Rooted X Key S F Sh C A P N n) :
    List (Placed S F C × Placed S F C ⊕ Merkle.Break (Pk S F) F F N) := (clashes c H o.toFork).map .inl ++
  (T.against (o.g o.j).pk ((o.g o.j).leaves H o.e) o.pk o.paths ++
    T.against (o.g o.j').pk ((o.g o.j').leaves H o.e') o.pk' o.paths').map .inr

/-- **Theorem 3.** The server makes `q` queries for challenges in `d` rounds and `h` classical ones. It wins with at most the
chances of a false statement, of a point with two keys and of a collision, and the work times the error on sums. With a system
that is sound against `q'`, `d'` and `h'` queries to its oracles, the first term is `ε`. -/
def Theorem3 : Prop := ∀ (X Key S F Sh C Sd A P K Z G N : Type) [Field F] [Fintype F] [AddCommGroup Sh] [Fintype Sd] [Nonempty Sd]
    (V : Z → Type) (R : G → Type) (c : Cipher Key F Sh) (H : Hash X S F C Sd) (T : Merkle.Tree (Pk S F) F F N)
    (Γ : System (c.rel (S := S)) V P K) (d₀ : Anchored.Says S F Sh × P) (E : Env G R) (E₀ : Env Z V) (εs : ℝ) (n links q d h : ℕ),
  let W := beside (beside E (.random fun _ : Closing S F C A => unif ((Fin 4 → F) × Sd))) E₀
  let sums := work q d (h + n + 1) * εs
  Setting F Sh → (∀ s π, NoDraw (Γ.verify s π)) → Whole E → Whole E₀ → 0 ≤ εs → c.Sums links εs →
  (∀ B, Counted Qrom.all (· matches .inl (.inr _)) 1 q d h B →
    let rest := doubles (gives c) W (bound c H <$> B) + W.Pr ((·.isSome) <$> collider (clashes c H) (Clash H) B) + sums
    forks (n := n) c H Γ W B links ≤ Γ.sound W (liar c.rel d₀ (·.proofs) B) + rest ∧
    ∀ ε q' d' h', Sound Γ E₀ ε → Counted Qrom.all Sum.isRight 1 q' d' h' B → forks c H Γ W B links ≤ ε q' d' h' + rest) ∧
  (T.Apart → ∀ B, Counted Qrom.all (· matches .inl (.inr _)) 1 q d h B →
    let rest := doubles (gives c) W ((bound c H ·.toFork) <$> B) +
      W.Pr ((·.isSome) <$> collider (rootedClashes c H T) (Sum.elim (Clash H) T.Holds) B) + sums
    Rooted.forks (n := n) c H T Γ W B links ≤ Γ.sound W (liar c.rel d₀ (·.proofs) B) + rest ∧
    ∀ ε q' d' h', Sound Γ E₀ ε → Counted Qrom.all Sum.isRight 1 q' d' h' B → Rooted.forks c H T Γ W B links ≤ ε q' d' h' + rest)
end Vrf.Transparency.Post
