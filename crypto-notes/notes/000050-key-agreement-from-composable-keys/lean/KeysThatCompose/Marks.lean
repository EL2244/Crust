import KeysThatCompose.Background.Groups
import Shared.Algebra.Groups.Alternating

/-!
# A mark that a key can hide (Section 3.1)

Bob publishes a tuple of `20 n` plaintexts. A coordinate gets a *mark* when that one block is encrypted under the cycle
of the first three letters. Keys that fix these three letters commute with marks, and are meant to hide them. Letters
and coordinates are numbered from zero.
-/

noncomputable section
namespace KeysThatCompose
open Complexity Cryptography Finset

/-- The places of Bob's tuple. -/
abbrev Coordinate (n : ℕ) : Type := Fin (20 * n)

abbrev Tuple (n : ℕ) (X : Type) : Type := Coordinate n → X

/-- The cycle of the first three letters. -/
def cycle (n : ℕ) : Key n :=
  if h : 2 < n then Equiv.Perm.threeCycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, h⟩ else 1

variable {n : ℕ} {X : Type} [MulAction (Key n) X]

/-- The mark on coordinate `i`. It acts on a tuple coordinate by coordinate. -/
def mark (i : Coordinate n) : Tuple n (Key n) := Pi.mulSingle i (cycle n)

theorem mark_apply (i k : Coordinate n) : mark i k = if k = i then cycle n else 1 := Pi.mulSingle_apply ..

open Classical in
/-- The coordinates whose blocks are changed by a mark. -/
def changed (w : Tuple n X) : Finset (Coordinate n) := {i | cycle n • w i ≠ w i}

/-- Marks change at least `2 n` blocks of the tuple. -/
def Full (w : Tuple n X) : Prop := 2 * n ≤ #(changed w)

/-! ## Plaintexts that are already encrypted at random -/

section
variable {G Y : Type} [Group G] [MulAction G Y] {μ : Law Y}

variable (G) in
/-- The distribution does not change when its samples are encrypted. -/
def Invariant (μ : Law Y) : Prop := ∀ g : G, μ.map (g • ·) = μ

theorem invariant_randomEncryption [Finite G] (x : Y) : Invariant G (randomEncryption G x) := fun g =>
  (law_congr fun h => smul_smul g h x).trans (law_comp (law_mul_left g) (· • x))

/-- Independent samples may each be encrypted under a key of their own. -/
theorem Invariant.iid {ι : Type} [Finite ι] (h : Invariant G μ) : Invariant (ι → G) (μ.iid ι) := fun g =>
  (Law.pi_map (fun _ => μ) fun i x => g i • x).symm.trans (congrArg Law.pi (funext fun i => h (g i)))

/-- An encrypted sample is independent of the key. So if an event is likely for a random key and a sample encrypted
under it, then it is as likely for some fixed key and a plain sample. -/
theorem Invariant.exists_le_pr (h : Invariant G μ) (keys : Law G) (E : G → Y → Prop) :
    ∃ g, (μ.ex fun x => keys.pr fun g => E g (g • x)) ≤ μ.pr (E g) := by
  classical
  refine (keys.exists_ex_le fun g => μ.pr (E g)).imp fun _ => le_of_eq_of_le ?_
  simp only [Law.pr_eq]
  rw [Law.ex_comm]
  exact keys.ex_congr fun g => congrArg (Law.ex · fun x => if E g x then 1 else 0) (h g)

end

/-! ## Seeing the marks -/

/-- For each coordinate `i`, an observer is shown a tuple `y i`, such as Bob's tuple with or without the mark on `i`. -/
abbrev Shown (n : ℕ) (X : Type) : Type := Coordinate n → Tuple n X

/-- An observer knows Bob's tuple `w` and is shown `y`. Her response `φ w y` is, say, an acceptance probability. -/
abbrev Observer (n : ℕ) (X β : Type) : Type := Tuple n X → Shown n X → β

/-- The observer is shown `y i` only under random marks before `i` and a random key that fixes the first three letters,
so these make no difference to her. -/
structure IsMasked (φ : Observer n X ℝ) : Prop where
  mark : ∀ w y i, ∀ k < i, φ w (Function.update y i (mark k • y i)) = φ w y
  key : ∀ w y i (d : Key n), (∀ p : Fin n, p.val < 3 → d p = p) → φ w (Function.update y i (d • y i)) = φ w y

/-- Every coordinate outside `S` is shown with its mark. -/
def markedOutside (w : Tuple n X) (S : Finset (Coordinate n)) (i : Coordinate n) : Tuple n X :=
  if i ∈ S then w else mark i • w

/-- The observer notices whenever `n - 3` or more of the marks that change a block are left out. -/
def SeesMarks (φ : Observer n X ℝ) (ε : ℝ) (w : Tuple n X) : Prop :=
  ∀ S ⊆ changed w, n - 3 ≤ #S → ε ≤ |φ w (markedOutside w ∅) - φ w (markedOutside w S)|

/-! ## Running time -/

section
variable {α : Type} {e : α → Tree} {n : α → ℕ} {X : α → Type} [∀ a, Coded (X a)] [∀ a, MulAction (Key (n a)) (X a)]

@[ptime] theorem ptime_threeCycle {x y z : ∀ a, Fin (n a)} (hn : PTime e n) (hx : PTime e x) (hy : PTime e y)
    (hz : PTime e z) : PTime e fun a => Equiv.Perm.threeCycle (x a) (y a) (z a) := by
  unfold Equiv.Perm.threeCycle
  ptime

@[ptime] theorem ptime_cycle (hn : PTime e n) : PTime e fun a => cycle (n a) := by
  unfold cycle
  ptime

@[ptime] theorem ptime_mark {i : ∀ a, Coordinate (n a)} (hn : PTime e n) (hi : PTime e i) :
    PTime e fun a => mark (i a) := by
  show PTime e fun a k => mark (i a) k
  simp only [mark_apply]
  ptime

@[ptime] theorem ptime_changed {w : ∀ a, Tuple (n a) (X a)} (hX : PAction e (fun a => Key (n a)) X) (hn : PTime e n)
    (hw : PTime e w) : PTime e fun a => changed (w a) := by
  unfold changed
  ptime

end
end KeysThatCompose
