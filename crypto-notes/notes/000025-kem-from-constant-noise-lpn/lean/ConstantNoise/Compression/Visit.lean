import ConstantNoise.Compression.Coins
import ConstantNoise.Compression.Exact

/-! # A visit behaves as with exact digits

We go through the definition of a visit, and replace each use of the coins by a fresh sample. What remains is `exactVisit`. -/

noncomputable section
namespace ConstantNoise.Compression
open Finset Classical
variable {α : Type} {a b d g l reads reads' draws draws' : ℕ}

/-! ## What a visit draws -/

theorem draws_forcedRows (t : Fin l → ℤ) : Draws (wholePieces (8 * l)) 0
    (fun s => (univ.filter fun i : Fin l => s.byte 6 i < (t i).natAbs, s.skip (8 * l))) (forcedRows t) :=
  ((Draws.bytes (bits := 6) (by omega) fun i coin => decide (coin < (t i).natAbs)).map fun x => univ.filter (x ·)).congr
    (fun s => by simp only [decide_eq_true_eq]) rfl

theorem draws_free (g : ℕ) : Draws (wholePieces g) 0 (fun s => (reverse (s.unread.take g), s.skip g)) (unif (Str g)) :=
  ((Draws.read g).map reverse).congr (fun _ => rfl) law_reverse

theorem draws_leftBiases (t : Fin (l + l) → ℤ) : Draws (wholePieces (8 * l)) 0
    (fun s => (fun i => roundWith (front t i * back t i) 64 (s.byte 6 i), s.skip (8 * l))) (leftBiases t) :=
  (Draws.bytes (bits := 6) (by omega) fun i => roundWith (front t i * back t i) 64).congr (fun _ => rfl) <|
    congrArg Law.pi (funext fun i => congrArg (Law.map · (roundWith (front t i * back t i) 64)) (law_num 6))

/-- How a visit finds the scaled biases of the right child, after the left child has returned `u`. -/
def drawRightBiases (u : Str l) (t : Fin (l + l) → ℤ) (s : CoinState) : (Fin l → ℤ) × CoinState :=
  let bound (i : Fin l) := digitBound (u i) (front t i) (back t i)
  let digits := s.digits (l / 32) fun i => if h : i < l then bound ⟨i, h⟩ else 1
  (fun i => roundWith (4096 * (signed (u i) (front t i) + back t i)) (bound i) (digits.1 i), digits.2)

theorem draws_rightBiases (whole : 32 ∣ l) {u : Str l} {t : Fin (l + l) → ℤ} (scaled : Scaled t)
    (possible : 0 < (leftBiases t).ex fun t₁ => density t₁ u) : Draws 0 (l / 32) (drawRightBiases u t) (rightBiases u t) := by
  let bound (i : Fin l) := digitBound (u i) (front t i) (back t i)
  have digits := Draws.digits (l := l) (l / 32) (by omega) (b := fun i => if h : i < l then bound ⟨i, h⟩ else 1) fun i => by
    split
    · exact ⟨digitBound_pos scaled possible _, (digitBound_spec (scaled _) (scaled _) _).2.1⟩
    · omega
  refine (digits.map fun x i => roundWith (4096 * (signed (u i) (front t i) + back t i)) (bound i) (x i)).congr
    (fun _ => rfl) ?_
  simp only [digitsBelow, rightBiases, bound, Fin.is_lt, dite_true, rightBias, rounded, Law.pi_map]

/-! ## Rules for visits -/

/-- Whatever computation comes after it, `visit` is as good as drawing its parts y from `exact` and returning the word
`returned y`. -/
def Visits (reads draws : ℕ) (visit : CoinState → Option (Str g × Str l × CoinState)) (exact : Law (Option (Str g)))
    (returned : Str g → Str l) : Prop :=
  ∀ (ρ : Type) (reads' draws' : ℕ) (run : Option (Str g × Str l × CoinState) → ρ) (ideal : Option (Str g) → Law ρ),
    ideal none = .pure (run none) →
    (∀ y, some y ∈ exact.support → Yields reads' draws' (fun s => run (some (y, returned y, s))) (ideal (some y))) →
      Yields (reads + reads') (draws + draws') (fun s => run (visit s)) (exact.bind ideal)

namespace Visits
variable {visit visit' : CoinState → Option (Str g × Str l × CoinState)} {exact : Law (Option (Str g))}
  {returned returned' : Str g → Str l}

theorem congr (h : Visits reads draws visit exact returned) (visits : ∀ s, visit s = visit' s)
    (words : ∀ y, returned y = returned' y) : Visits reads draws visit' exact returned' :=
  funext words ▸ funext visits ▸ h

theorem finish (result : Option (Str g)) (returned : Str g → Str l) :
    Visits 0 0 (fun s => result.map fun y => (y, returned y, s)) (.pure result) returned := by
  intro ρ reads draws run ideal abort later
  rw [Nat.zero_add, Nat.zero_add, Law.pure_bind]
  cases result with
  | none => rw [abort]; exact Yields.const (run none)
  | some y => exact later y (by simp)

theorem after {step : CoinState → α × CoinState} {μ : Law α} {visit : α → CoinState → Option (Str g × Str l × CoinState)}
    {exact : α → Law (Option (Str g))} (h : Draws reads draws step μ)
    (h' : ∀ x ∈ μ.support, Visits reads' draws' (visit x) (exact x) returned) :
    Visits (reads + reads') (draws + draws') (fun s => visit (step s).1 (step s).2) (μ.bind exact) returned := by
  intro ρ _ _ run ideal abort later
  rw [Nat.add_assoc, Nat.add_assoc]
  exact h ρ _ _ (fun p => run (visit p.1 p.2)) (fun x => (exact x).bind ideal) fun x first =>
    h' x first ρ _ _ run ideal abort fun y second => later y (Law.mem_support_bind.2 ⟨x, first, second⟩)

/-- The two children of an inner node. -/
theorem both {left : CoinState → Option (Str a × Str l × CoinState)} {first : Law (Option (Str a))} {u : Str a → Str l}
    {right : Str l → CoinState → Option (Str b × Str l × CoinState)} {second : Str l → Law (Option (Str b))}
    {u' : Str b → Str l} (h : Visits reads draws left first u)
    (h' : ∀ y, some y ∈ first.support → Visits reads' draws' (right (u y)) (second (u y)) u') :
    Visits (reads + reads') (draws + draws')
      (fun s => (left s).bind fun (y, u, s) => (right u s).map fun (y', u', s) => (Fin.append y y', merge u u', s))
      (andThen first fun y => second (u y)) fun y => merge (u (front y)) (u' (back y)) := by
  intro ρ _ _ run ideal abort later
  rw [Nat.add_assoc, Nat.add_assoc, andThen, Law.bind_bind]
  let join (y : Str a) (u : Str l) (r : Option (Str b × Str l × CoinState)) :=
    r.map fun (y', u', s) => (Fin.append y y', merge u u', s)
  refine h ρ _ _ (fun r => run (r.bind fun (y, u, s) => join y u (right u s))) _ abort fun y mem => ?_
  refine h' y mem ρ _ _ (fun r => run (join y (u y) r)) (fun r => ideal (r.map (Fin.append y))) abort fun y' mem' => ?_
  have rest := later (Fin.append y y') (Law.mem_support_bind.2 ⟨some y, mem, Law.mem_support_map.2 ⟨some y', mem', rfl⟩⟩)
  simp only [front_append, back_append] at rest
  exact rest

/-- At the root, only the parts are kept. -/
theorem yields (h : Visits reads draws visit exact returned) : Yields reads draws (fun s => (visit s).map (·.1)) exact :=
  h _ 0 0 (Option.map (·.1)) .pure rfl fun y _ => .const (some y)

end Visits

/-! ## The tree -/

/-- The coins that a visit reads directly. -/
def coinsRead : {d : ℕ} → Tree d → ℕ
  | d, .plain => wholePieces (8 * positions d)
  | d, .coded μ => wholePieces (8 * positions d) + wholePieces (bandColumns μ (positions d))
  | d + 1, .inner left right => wholePieces (8 * positions d) + coinsRead left + coinsRead right

/-- The number of draws of 32 digits in a visit. -/
def drawsMade : {d : ℕ} → Tree d → ℕ
  | d + 1, .inner left right => drawsMade left + (positions d / 32 + drawsMade right)
  | _, .plain | _, .coded _ => 0

theorem plain_visits (Z : Str l) (t : Fin l → ℤ) : Visits (wholePieces (8 * l)) 0
    (fun s => let e : Str l := fun i => if s.byte 7 i < 64 - t i then 1 else 0; some (Z + e, e, s.skip (8 * l)))
    ((biasedWord t).map fun e => some (Z + e)) (Z + ·) := by
  refine (Visits.after (Draws.bytes (bits := 7) (by omega) fun i coin => if coin < 64 - t i then (1 : F2) else 0)
    fun e _ => .finish (some (Z + e)) (Z + ·)).congr (fun s => ?_) fun _ => rfl
  simp only [Option.map_some, Complexity.LinearBits.add_add_cancel_left]

theorem coded_visits (G : Fin l → Str g) (o Z : Str l) (t : Fin l → ℤ) : Visits (wholePieces (8 * l) + wholePieces g) 0
    (fun s =>
      let forced := univ.filter fun i : Fin l => s.byte 6 i < (t i).natAbs
      let s := s.skip (8 * l)
      let z := solveForced G forced (fun i => Z i + o i + forcedValue (t i)) (reverse (s.unread.take g))
      if Dependent G forced then none else some (reverse z, fun i => Z i + o i + G i ⬝ᵥ z, s.skip g))
    ((forcedRows t).bind fun forced => law (codedPart G o Z t forced)) (Z + codedWord G o ·) := by
  refine (Visits.after (draws_forcedRows t) fun forced _ => .after (draws_free g) fun free _ =>
    .finish (codedPart G o Z t forced free) (Z + codedWord G o ·)).congr (fun s => ?_) fun _ => rfl
  simp only [codedPart]
  split
  · rfl
  · simp only [Option.map_some, codedWord, reverse_reverse, ← add_assoc]
    rfl

/-- **A visit behaves as with exact digits.** -/
theorem visits_exactVisit (β : Tape) (node : Tree d) (o : Tape) (Z) {t : Fin (positions d) → ℤ} (scaled : Scaled t) :
    Visits (coinsRead node) (drawsMade node) (node.visit β o Z t) (exactVisit β node (o.take _) Z t)
      (Z + nodeWord β node (o.take _) ·) := by
  induction node generalizing o with simp only [coinsRead, drawsMade, exactVisit, nodeWord]
  | plain => exact (plain_visits Z t).congr (fun s => by rw [Tree.visit]; rfl) fun _ => rfl
  | @coded d μ =>
    rw [take_tape_take (b := (Tree.coded μ).offsetsLength) (le_wholePieces (positions d))]
    exact (coded_visits (bandMatrix β μ _) (o.take _) Z t).congr (fun s => by rw [Tree.visit]; rfl) fun _ => rfl
  | @inner d left right ihl ihr =>
    have first := Visits.after (draws_leftBiases (l := positions d) t) fun t₁ mem => ihl o (front Z + back Z) (scaled.left mem)
    have second (u) (possible) := Visits.after (draws_rightBiases (u := u) (by rw [positions_eq]; omega) scaled possible)
      fun t₂ mem => ihr (o.drop left.offsetsLength) (back Z) (scaled.right mem)
    -- The left child never returns an impossible word, so the bounds of the digits are positive.
    have likely := DensityAtMost.bind fun t₁ mem => exactVisit_density β left (o.take _) (front Z + back Z) (scaled.left mem)
    have both := first.both
      (right := fun u s => right.visit β (o.drop left.offsetsLength) (back Z) (drawRightBiases u t s).1 (drawRightBiases u t s).2)
      (second := fun u => (rightBiases u t).bind (exactVisit β right ((o.drop left.offsetsLength).take _) (back Z)))
      fun y mem => second _ (likely.pos mem)
    simp only [Nat.zero_add] at both
    exact both.congr (fun s => by rw [Tree.visit]; rfl) fun y => (add_merge Z _ _).symm

end ConstantNoise.Compression
