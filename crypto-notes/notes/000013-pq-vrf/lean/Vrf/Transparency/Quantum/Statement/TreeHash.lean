import Vrf.Transparency.Quantum.Statement.Histories
import Vrf.Select.Statement.Select
/-! # The tree's hash as a random oracle

The server queries the hash in superposition. A named program runs it, rebuilds the paths by classical calls, and prints the two
points of a break. So the terms for the tree's hash in the audit take the bound on collisions. -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Nizk Vrf.Core Vrf.Qrom Merkle Agreement
variable {Pk Y D N : Type}

/-- Code that calls the hash, and the points that it hashed with their values. -/
abbrev Hashing (Pk Y D N : Type) := Prog (Point Pk Y D N) fun _ => N
abbrev Seen (Pk Y D N : Type) := List (Point Pk Y D N × N)
/-- All points of a list. -/
def hashAll {A : Type} (l : List A) : Prog A (fun _ => N) (List (A × N)) := l.mapM fun a => (a, ·) <$> call a
section
variable (zero : N) (bits : List (Y → Bool))
def bottomBy (π : Path Y D N) : Hashing Pk Y D N (N × Seen Pk Y D N) := match π.leaf, π.other with
  | some d, _ => do let w ← call (Point.wrap d); let v ← call (Point.leaf π.y w); pure (v, [(.leaf π.y w, v), (.wrap d, w)])
  | none, some o => do let v ← call (Point.leaf o.1 o.2); pure (v, [(.leaf o.1 o.2, v)])
  | none, none => pure (zero, [])
def climbBy (π : Path Y D N) : List ((Y → Bool) × N) → Hashing Pk Y D N (N × Seen Pk Y D N)
  | [] => bottomBy zero π
  | (b, s) :: l => do
    let r ← climbBy π l; let a := if b π.y then Point.node s r.1 else .node r.1 s; let v ← call a; pure (v, (a, v) :: r.2)
/-- The points of a path, as the client hashes them. -/
def pointsBy (pk : Pk) (π : Path Y D N) : Hashing Pk Y D N (Seen Pk Y D N) := do
  let r ← climbBy zero π (bits.zip π.sibs); let v ← call (Point.root pk r.1); pure ((.root pk r.1, v) :: r.2)
def nodeBy : List (Y → Bool) → List (Y × D) → Hashing Pk Y D N N
  | _, [] => pure zero
  | _, [a] => do call (Point.leaf a.1 (← call (Point.wrap a.2)))
  | [], _ => pure zero
  | b :: bs, l => do call (Point.node (← nodeBy bs (l.filter (!b ·.1))) (← nodeBy bs (l.filter (b ·.1))))
/-- The true path. -/
def pathBy (y : Y) : List (Y → Bool) → List (Y × D) → Hashing Pk Y D N (Path Y D N)
  | _, [] => pure ⟨y, none, [], none⟩
  | _, [a] => if a.1 = y then pure ⟨y, some a.2, [], none⟩ else (fun w => ⟨y, none, [], some (a.1, w)⟩) <$> call (Point.wrap a.2)
  | [], _ => pure ⟨y, none, [], none⟩
  | b :: bs, l => do
    let π ← pathBy y bs (l.filter (b ·.1 = b y)); let s ← nodeBy zero bs (l.filter (b ·.1 ≠ b y)); pure { π with sibs := s :: π.sibs }
/-- A client's path, and the true path for its label. -/
def againstBy (pk : Pk) (l : List (Y × D)) (pk' : Pk) (π : Path Y D N) : Hashing Pk Y D N (Seen Pk Y D N) := do
  pure ((← pointsBy zero bits pk' π) ++ (← pointsBy zero bits pk (← pathBy zero π.y bits l)))
/-- Two points with one value, or a point with the empty value, and `x₀` twice if there is none. -/
def pair {X : Type} (x₀ : X) (l : List (X × N)) : X × X :=
  if h : ∃ x : _ × _, x.1 ∈ l ∧ x.2 ∈ l ∧ (x.1.1 ≠ x.2.1 ∧ x.1.2 = x.2.2 ∨ x.1.2 = zero) then (h.choose.1.1, h.choose.2.1) else (x₀, x₀)
variable {Q α : Type} {A : Q → Type}
/-- Run the server, hash the points that `f` names, and print a pair. -/
def pairFinder {X : Type} (x₀ : X) (f : α → Prog X (fun _ => N) (List (X × N))) (B : Prog (X ⊕ Q) (Two (fun _ => N) A) α) :
    Prog (X ⊕ Q) (Two (fun _ => N) A) (X × X) :=
  B >>= fun o => pair zero x₀ <$> left (f o)
end
/-- The mean over all hashes. -/
def overHashes {X : Type} [Fintype X] [Fintype N] (f : (X → N) → ℝ) : ℝ := ∑ g, f g / Fintype.card (X → N)
/-- `x` is at most the chance of the finder, which keeps the server's quantum queries and adds `k` classical calls. -/
def Within {X Q α : Type} {A : Q → Type} [Fintype N] [Nonempty N] (W : Env Q A) (a : Q → Bool) (zero : N) (x₀ : X) (q d h k : ℕ) (x : ℝ)
    (f : α → Prog X (fun _ => N) (List (X × N))) (B : Prog (X ⊕ Q) (Two (fun _ => N) A) α) : Prop := let F := pairFinder zero x₀ f B
  x ≤ breaks W zero F ∧ Counted (Sum.elim all a) Sum.isLeft 1 q d (h + k) F ∧
    x ≤ (work q d (h + k + 3) ^ 2 + work q d (h + k + 3)) / Fintype.card N

/-- **The terms for the tree's hash,** for labels of `t` bits and trees of at most `m` leaves. -/
def TreeHash : Prop := ∀ (G U Y Pub Pk D N Z P : Type) (R : G → Type) (V : Z → Type) [Fintype (Point Pk Y D N)] [Fintype N] [Nonempty N]
    (zero : N) (bits : List (Y → Bool)) (x₀ : Point Pk Y D N) (W : Env (G ⊕ Z) (Two R V)) a (q d h m : ℕ), Quantum.Tabled W a →
  let t := bits.length
  let T (g : Point Pk Y D N → N) : Tree Pk Y D N := ⟨g, zero, bits⟩
  (∀ B, Counted (Sum.elim all a) Sum.isLeft 1 q d h B →
    Within W a zero x₀ q d h (2 * (t + 3)) (overHashes fun g => W.Pr ((·.isSome) <$> Twice.collider (U := U) (Pub := Pub) (P := P) (T g) (Select.given g B)))
      (fun o => do pure ((← pointsBy zero bits o.a.1 o.a.2) ++ (← pointsBy zero bits o.a'.1 o.a'.2))) B) ∧
  ∀ B, Counted (Sum.elim all a) Sum.isLeft 1 q d h B → Leaves (fun o => (o.leaves o.e).length ≤ m ∧ (o.leaves o.e').length ≤ m) B →
    Within W a zero x₀ q d h (2 * (2 * (t + 3) + (t + 2) * m)) (overHashes fun g => W.Pr ((·.isSome) <$> Run.collider (U := U) (Pub := Pub) (P := P) (T g) (Select.given g B)))
      (fun o => do pure ((← againstBy zero bits (o.pk o.e) (o.leaves o.e) o.a.1 o.a.2) ++
        (← againstBy zero bits (o.pk o.e') (o.leaves o.e') o.a'.1 o.a'.2))) B

section
open Anchored
variable {X Key S F Sh C Sd A P : Type} [Field F] [AddCommGroup Sh] {n : ℕ} (c : Cipher Key F Sh) (H : Anchored.Hash X S F C Sd)
/-- The entries of a chain with their digests. -/
def followBy (x : X) (p : Anchored.Pk S F) : F → F → List (Opening Key C) → Prog (Placed S F C) (fun _ => F) (List (Placed S F C × F))
  | _, _, [] => pure []
  | y, d, o :: l => do
    let a := rebuild c H x p y d o; let v ← call a
    ((a, v) :: ·) <$> followBy x p (c.E o.r (H.points p y 4)) (if o.kind = .carried then d else v) l
def rebuiltBy (x : X) (p : Anchored.Pk S F) : Answer Key S F C → Prog (Placed S F C) (fun _ => F) (List (Placed S F C × F))
  | .absent _ => pure []
  | .present y d chain past => do
    pure ((← hashAll (past.reverse.map fun a => rebuild c H x a.1 a.2.1 a.2.2.1 a.2.2.2)) ++ (← followBy c H x p y d chain))
/-- The entries that the clients rebuild, and all audited entries. -/
def entriesBy (o : Fork X Key S F Sh C A P n) : Prog (Placed S F C) (fun _ => F) (List (Placed S F C × F)) := do
  pure ((← rebuiltBy c H o.x (o.g o.j).pk o.a) ++ (← rebuiltBy c H o.x (o.g o.j').pk o.a') ++
    (← hashAll ((List.finRange (n + 1)).flatMap fun j => (o.g j).entries.map ((o.g j).pk, ·))))
def opened' : Answer Key S F C → ℕ | .absent _ => 0 | .present _ _ chain past => past.length + chain.length
/-- The clients' paths, each with the true one. -/
def pathsBy (zero : N) (bits : List (F → Bool)) (o : Rooted X Key S F Sh C A P N n) : Hashing (Anchored.Pk S F) F F N (Seen (Anchored.Pk S F) F F N) := do
  pure ((← o.paths.mapM (againstBy zero bits (o.g o.j).pk ((o.g o.j).leaves H o.e) o.pk)).flatten ++
    (← o.paths'.mapM (againstBy zero bits (o.g o.j').pk ((o.g o.j').leaves H o.e') o.pk')).flatten)
end
open Anchored in
/-- **The terms for the hashes of Theorem 3.** The term splits into digests and trees. Each hash is a random oracle in turn, for
at most `m` entries in all and `p` paths for each client. The digest reads an entry through a finite code, one to one on epochs below `top`. -/
def HistoryHash : Prop := ∀ (X Key S F Sh C Sd A P N Q : Type) [Field F] [Fintype F] [AddCommGroup Sh] (R : Q → Type) (n : ℕ)
    (c : Cipher Key F Sh) (H : Anchored.Hash X S F C Sd) (W : Env Q R) a (q d h m p : ℕ), Quantum.Tabled W a →
  let trees (T : Tree (Anchored.Pk S F) F F N) (o : Rooted X Key S F Sh C A P N n) := ∃ b, .inr b ∈ rootedClashes c H T o ∧ T.Holds b
  let size (o : Fork X Key S F Sh C A P n) := opened' o.a + opened' o.a' + ∑ j, (o.g j).entries.length
  (∀ T o, (∃ b ∈ rootedClashes c H T o, Sum.elim (Clash H) T.Holds b) ↔ (∃ x ∈ clashes c H o.toFork, Clash H x) ∨ trees T o) ∧
  (∀ (I : Type) [Fintype I] (enc : Placed S F C → I) (top : ℕ) x₀ B, Set.InjOn enc {x | x.2.2.epoch < top} →
    Counted (Sum.elim all a) Sum.isLeft 1 q d h B → Leaves (size · ≤ m) B →
    Within W a 0 x₀ q d h m (overHashes fun g => let H' := { H with digest := g ∘ enc }
      W.Pr ((fun o => ∃ x ∈ clashes c H' o, Clash H' x ∧ x.1.2.2.epoch < top ∧ x.2.2.2.epoch < top) <$> Select.given g B))
      (fun o => List.map (Prod.map enc id) <$> (entriesBy c H o).via fun x => call (enc x)) B) ∧
  ∀ [Fintype (Point (Anchored.Pk S F) F F N)] [Fintype N] [Nonempty N] zero bits x₀ B, Counted (Sum.elim all a) Sum.isLeft 1 q d h B →
    Leaves (fun o => size o.toFork ≤ m ∧ o.paths.length ≤ p ∧ o.paths'.length ≤ p) B → let t := bits.length
    Within W a zero x₀ q d h (2 * (p * (2 * (t + 3) + (t + 2) * m)))
      (overHashes fun g => W.Pr (trees ⟨g, zero, bits⟩ <$> Select.given g B)) (pathsBy H zero bits) B
/-- With `10^11` leaves and labels of 320 bits the finder adds under `2^46` calls, and for 256-bit values the bound is below
`2^-15` up to the work `2^120`. -/
def TreeFigure : Prop := 2 * (2 * (320 + 3) + (320 + 2) * 10 ^ 11) + 3 ≤ 2 ^ 46 ∧
  ∀ W : ℝ, 0 ≤ W → W ≤ 2 ^ 120 → (W ^ 2 + W) / 2 ^ 256 ≤ 1 / 2 ^ 15
end Vrf.Transparency.Post
