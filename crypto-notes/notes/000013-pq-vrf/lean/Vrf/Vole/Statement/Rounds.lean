import Vrf.Vole.Statement.Claims
/-! # Lucky challenges

The algebra in Theorems 1 and 2 of designs/d-symmetric/proofs.md. No oracle is in
sight. A first message fixes a set P of points, each a challenge with its tags. Each lucky set reads P and the transcript
before its challenge, and nothing else. -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Fintype

/-- The share of the values with E. -/
def portion {α : Type} [Fintype α] (E : α → Prop) : ℝ := Nat.card {a // E a} / card α
abbrev Point (S : Shape) := S.Chal × S.Tags
variable {S : Shape}
/-- The tags of the witness, the pads and the masks of the degree check lie on a line with slopes u. -/
def OnLine (A : Set (Point S)) (u v : S.Tags) : Prop := ∀ p ∈ A,
  p.2.1 = S.lift p.1 • u.1 + v.1 ∧ ∀ k, p.2.2 (.inl k) = S.lift p.1 * u.2 (.inl k) + v.2 (.inl k)
/-- The slopes of the witness and the pads, if the points lie on a line. -/
def slope (A : Set (Point S)) : S.Wit ⊕ S.Pad → S.K := if h : ∃ u v, OnLine A u v then h.choose.1 else 0
/-- For three points, the combination that cancels 1 and Δ. -/
def cancel (T : Finset (Point S)) (y : Point S → S.K) : S.K := ∑ p ∈ T, (∑ p' ∈ T.erase p, S.lift p'.1) * y p

namespace Rel
variable (R : Rel S.K S.Wit S.Pad) (s : R.St) (m : R.M0)
/-- The vector Q(Δ) at a point. -/
def column (p : Point S) : R.Col → S.K :=
  Sum.elim p.2.1 (Sum.elim (fun k => p.2.2 (.inl k)) fun k => homog 2 (R.quad s m k) p.2.1 (S.lift p.1))
/-- Three points of Q are not collinear, and their images are. -/
def LuckyLine (P : Set (Point S)) (M : R.Mat) : Prop := ∃ T : Finset (Point S), T.card = 3 ∧ ↑T ⊆ P ∧
  (∃ k, cancel T (R.column s m · k) ≠ 0) ∧ ∀ r, cancel T (fun p => ∑ k, M r k * R.column s m p k + p.2.2 (.inr r)) = 0
/-- The points that pass the line check. -/
def passLine (P : Set (Point S)) (M : R.Mat) (α β : Fin S.ln → S.K) : Set (Point S) :=
  {p ∈ P | p.1 ≠ 0 ∧ R.beta s m M α p.2 (S.lift p.1) = β}
variable {R} in
/-- A challenge of a further round lets the slope escape. A is the set of points that passed the line check. -/
def Doom.LuckyAsk {ε : ℝ} (D : R.Doom ε) (s : R.St) (m : R.M0) (A : Set (Point S)) (l : List (R.Ch × R.Msg)) (c : R.Ch) : Prop :=
  0 < l.length ∧ l.length ≤ R.more ∧ D.doomed s m (slope A) l ∧ ∃ a, ¬ D.doomed s m (slope A) ((c, a) :: l)
/-- The slope fails a constraint, and the combination vanishes. -/
def LuckyChi (A : Set (Point S)) (l : List (R.Ch × R.Msg)) (χ : R.NH → S.K) : Prop :=
  (∃ k, R.high s m l k (slope A) ≠ 0) ∧ R.batch s m l χ (slope A) = 0
end Rel
/-- The challenges of points that pass the degree check for φ. -/
def passLast (A : Set (Point S)) (φ : (S.Wit ⊕ S.Pad → S.K) → S.K) (a : Fin S.dm → S.K) (a0 : S.K) : Set S.Chal :=
  {c | ∃ q, (c, q) ∈ A ∧ Rel.const φ a q (S.lift c) = a0}
/-- The challenge passes, and few do. -/
def LuckyLast (A : Set (Point S)) (φ : (S.Wit ⊕ S.Pad → S.K) → S.K) (a : Fin S.dm → S.K) (a0 : S.K) (c : S.Chal) : Prop :=
  c ∈ passLast A φ a a0 ∧ (passLast A φ a a0).ncard ≤ max 2 (S.dm + 1)

/-- **The shares.** The last call reads both hashes of a counter. Each share is at most roundErr. -/
def Shares : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (ε n : ℝ) (D : R.Doom ε) s m (P A : Set (Point S)) l φ a a0
  (z : Sizes), P.ncard ≤ n →
  let e₁ := portion fun y : R.Mat × R.Ch => R.LuckyLine s m P y.1
  let e₂ := portion (D.LuckyAsk s m A l)
  let e₃ := portion (R.LuckyChi s m A l)
  let e₄ := portion fun y : Fin z.den × S.Chal => y.1.val < z.num ∧ LuckyLast A φ a a0 y.2
  e₁ ≤ n ^ 3 / 6 / card S.K ^ S.ln ∧ e₂ ≤ max 0 ε ∧ e₃ ≤ 1 / card S.K ∧
  portion (LuckyLast A φ a a0) ≤ max 2 (S.dm + 1) / card S.Chal ∧ e₄ ≤ max 2 (S.dm + 1) / card S.Chal * (z.num / z.den) ∧
  max (max e₁ e₂) (max e₃ e₄) ≤ roundErr S z n ε

/-! ## A run on a table -/
namespace Chain
variable {R : Rel S.K S.Wit S.Pad} {Z Salt F : Type} {V : Z → Type} (C : Chain R V Salt F) (g : (z : Z) → V z)
  (s : R.St) (σ : Salt) (f : F) (q : S.Tags) (π : C.Later)
/-- The digests and challenges of the verifier's run. -/
def h₁ : C.D := val g (C.first s σ f π.m0)
def c₁ : R.Mat × R.Ch := val g (C.one (C.h₁ g s σ f π))
def β : Fin S.ln → S.K := R.beta s π.m0 (C.c₁ g s σ f π).1 π.α q (S.lift π.c)
/-- The digest and the list after r further rounds. -/
def stage : ℕ → C.D × List (R.Ch × R.Msg)
  | 0 => (val g (C.second (C.h₁ g s σ f π) π.α (C.β g s σ f q π) π.m1), [((C.c₁ g s σ f π).2, π.m1)])
  | r + 1 => let y := stage r
    if h : r < R.more then (val g (C.next (R.more - 1 - r) y.1 (π.msgs ⟨r, h⟩)),
      (val g (C.ask (R.more - 1 - r) y.1), π.msgs ⟨r, h⟩) :: y.2) else y
def χ : R.NH → S.K := val g (C.chi (C.stage g s σ f q π R.more).1)
def φ : (S.Wit ⊕ S.Pad → S.K) → S.K := R.batch s π.m0 (C.stage g s σ f q π R.more).2 (C.χ g s σ f q π)
def a₀ : S.K := Rel.const (C.φ g s σ f q π) π.a q (S.lift π.c)
def h₃ : C.D := val g (C.third (C.stage g s σ f q π R.more).1 π.a (C.a₀ g s σ f q π))
variable (P : Set (Point S))
def passed : Set (Point S) := R.passLine s π.m0 P (C.c₁ g s σ f π).1 π.α (C.β g s σ f q π)
/-- Some challenge of the run is lucky. -/
def Lucky {ε : ℝ} (D : R.Doom ε) : Prop := let A := C.passed g s σ f q π P
  R.LuckyLine s π.m0 P (C.c₁ g s σ f π).1 ∨
  (∃ r < R.more, let y := C.stage g s σ f q π r; D.LuckyAsk s π.m0 A y.2 (val g (C.ask (R.more - 1 - r) y.1))) ∨
  R.LuckyChi s π.m0 A (C.stage g s σ f q π R.more).2 (C.χ g s σ f q π) ∨
  LuckyLast A (C.φ g s σ f q π) π.a (C.a₀ g s σ f q π) π.c
end Chain
/-- The verifier's run has these digests. -/
def Replays : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z Salt F : Type) (V : Z → Type) (C : Chain R V Salt F) g s σ f q π,
  val g (C.replay s σ f q π) = C.h₃ g s σ f q π ∧
  (val g (C.accepts s σ f q π) = true ↔ π.c ≠ 0 ∧ val g (C.last (C.h₃ g s σ f q π) π.ctr) = some π.c)
/-- **Runs with no luck.** In an accepted run whose point lies in P, a challenge is lucky, or else the points
that pass the line check lie on a line and have two challenges, and the slope meets all constraints and does not fail. -/
def Unlucky : Prop := ∀ (S : Shape) (R : Rel S.K S.Wit S.Pad) (Z Salt F : Type) (V : Z → Type) (C : Chain R V Salt F) g s σ f q π
  (ε : ℝ) (D : R.Doom ε) (P : Set (Point S)), Function.Injective S.lift → R.Graded (S.dm + 1) → (π.c, q) ∈ P → π.c ≠ 0 →
  let A := C.passed g s σ f q π P; let c := (C.c₁ g s σ f π).2
  (¬ C.Lucky g s σ f q π P D → (∃ u v, OnLine A u v ∧ u.1 = slope A) ∧ (∃ p ∈ A, ∃ p' ∈ A, p.1 ≠ p'.1) ∧
    (∀ k, R.quad s π.m0 k (slope A) = 0) ∧ (∀ k, R.high s π.m0 (C.stage g s σ f q π R.more).2 k (slope A) = 0) ∧
    ¬ D.Fails s π.m0 c π.m1 (slope A)) ∧
  (D.Fails s π.m0 c π.m1 (slope A) → C.Lucky g s σ f q π P D) ∧ (D.False s π.m0 π.m1 → C.Lucky g s σ f q π P D)

/-- The string of group i: the sum of its leaves' strings and its correction. -/
def groupString (e : S.Leaves S.Seed) (t : S.Tapes) (fix : S.Fix) (i : {i // S.lead i}) : Bits S.Wit :=
  ∑ j, (Shape.share e t i j).1 + Sum.elim (0 : Bits S.Head) (fix.1 i)
/-- The last step of Theorem 1. Two points from the same leaves lie on a line whose slope is Boolean. Then the slope is
the string of each group in which their challenges differ. -/
def SlopeIsString : Prop := ∀ (S : Shape) (e : S.Leaves S.Seed) (t : S.Tapes) (fix : S.Fix) (c c' : S.Chal) z z' u v,
  Function.Injective S.lift → let pt c z : Point S := (c, tags (corrected (rows e t c) fix c) z)
  OnLine {pt c z, pt c' z'} u v → (∀ k, u.1 (.inl k) ^ 2 = u.1 (.inl k)) →
  ∀ p, c p ≠ c' p → u.1 = up (groupString e t fix ⟨p.1.1, p.2⟩) fun a => u.1 (.inr a)
end Vrf.Vole
