import ConstantNoise.Compression.Biases
import ConstantNoise.Compression.Solving

/-! # The compression with exact digits

The paper couples Compress with an ideal process. Here the same facts take the form of an inequality. The parts y that a visit
writes stand for a noise word, and no y is more likely than this word is under independent bits with the given biases
(`exactVisit_density`). We prove this for the two kinds of leaves, and then go up the tree with the polar step. -/

noncomputable section
namespace ConstantNoise.Compression
open Finset Classical
variable {α : Type} {a b d g l : ℕ}

/-! ## Laws that may abort -/

/-- Apart from aborts, the law `visit` has at most the density `p` with respect to the uniform law. -/
def DensityAtMost (visit : Law (Option (Str g))) (p : Str g → ℝ) : Prop :=
  ∀ φ : Str g → ℝ, (∀ y, 0 ≤ φ y) → visit.ex (·.elim 0 φ) ≤ (unif _).ex fun y => p y * φ y

/-- Write one part and then another, unless one of the two aborts. -/
def andThen (first : Law (Option (Str a))) (second : Str a → Law (Option (Str b))) : Law (Option (Str (a + b))) :=
  first.bind fun result => result.elim (.pure none) fun y => (second y).map (Option.map (Fin.append y))

namespace DensityAtMost
variable {visit : Law (Option (Str g))} {p q : Str g → ℝ}

theorem congr (h : DensityAtMost visit p) (same : ∀ y, p y = q y) : DensityAtMost visit q := funext same ▸ h

theorem bind {μ : Law α} {visit : α → Law (Option (Str g))} {p : α → Str g → ℝ}
    (h : ∀ x ∈ μ.support, DensityAtMost (visit x) (p x)) : DensityAtMost (μ.bind visit) fun y => μ.ex fun x => p x y := by
  intro φ nonneg
  refine (μ.ex_mono_support fun x mem => h x mem φ nonneg).trans_eq ?_
  rw [Law.ex_comm]
  exact Law.ex_congr _ fun y => Law.ex_mul_const ..

protected theorem andThen {first : Law (Option (Str a))} {second : Str a → Law (Option (Str b))} {p : Str a → ℝ}
    {q : Str a → Str b → ℝ} (h : DensityAtMost first p) (h' : ∀ y, DensityAtMost (second y) (q y)) :
    DensityAtMost (andThen first second) fun y => p (front y) * q (front y) (back y) := by
  intro φ nonneg
  let rest (y : Str a) := (unif _).ex fun y' => q y y' * φ (Fin.append y y')
  have le (y) : (second y).ex (·.elim 0 fun y' => φ (Fin.append y y')) ≤ rest y := h' y _ fun _ => nonneg _
  calc _ ≤ first.ex (·.elim 0 rest) := by
        refine first.ex_mono ?_
        rintro (_ | y)
        · exact le_rfl
        · exact ((second y).ex_congr fun r => by cases r <;> rfl).trans_le (le y)
    _ ≤ (unif _).ex fun y => p y * rest y :=
        h rest fun y => le_trans (Law.ex_nonneg _ _ fun r => by cases r <;> simp [nonneg]) (le y)
    _ = _ := by
        rw [ex_unif_append]
        refine Law.ex_congr _ fun y => (Law.ex_const_mul ..).symm.trans (Law.ex_congr _ fun y' => ?_)
        simp only [front_append, back_append, mul_assoc]

theorem pos (h : DensityAtMost visit p) {y : Str g} (possible : some y ∈ visit.support) : 0 < p y := by
  by_contra! zero
  have nonneg (y' : Str g) : (0 : ℝ) ≤ if y' = y then 1 else 0 := by positivity
  refine (Law.mass_pos possible).not_ge (le_trans ?_ ((h _ nonneg).trans (Law.ex_le_const _ fun y' => ?_)))
  · exact visit.pr_le_ex (fun r => by cases r <;> simp [nonneg]) (by simp)
  · split_ifs with same <;> simp [same, zero]

theorem pr_le (h : DensityAtMost visit p) (E : Option (Str g) → Prop) :
    visit.pr E ≤ ((unif _).ex fun y => p y * if E (some y) then 1 else 0) + visit.mass none := by
  refine le_trans ?_ (add_le_add (h _ fun _ => by positivity) le_rfl)
  rw [Law.mass, Law.pr, Law.pr, ← Law.ex_add]
  refine visit.ex_mono ?_
  rintro (_ | y)
  · by_cases aborted : E none <;> simp [aborted]
  · simp

end DensityAtMost

/-! ## Leaves -/

theorem plain_density (Z : Str l) {t : Fin l → ℤ} (scaled : Scaled t) :
    DensityAtMost ((biasedWord t).map fun e => some (Z + e)) fun y => density t (Z + y) := by
  intro φ _
  rw [Law.ex_map, ex_biasedWord scaled, ← ex_unif_comp (law_add_left Z) fun y => density t (Z + y) * φ y]
  simp only [Complexity.LinearBits.add_add_cancel_left, Option.elim_some, le_rfl]

/-- A position of scaled bias `t` is forced with probability |t| / 64. -/
def isForced (t : ℤ) : Law Bool := law fun coin : Str 6 => decide (num coin < t.natAbs)

def forcedValue (t : ℤ) : F2 := if t < 0 then 1 else 0

theorem ex_isForced {t : ℤ} (h : |t| ≤ 64) (φ : Bool → ℝ) :
    (isForced t).ex φ = (t.natAbs * φ true + (64 - t.natAbs) * φ false) / 64 := by
  rw [abs_le] at h
  calc _ = (unif (Str 6)).ex fun coin => if num coin < t.natAbs then φ true else φ false :=
        Law.ex_congr (unif (Str 6)) fun coin => by by_cases lt : num coin < t.natAbs <;> simp [lt]
    _ = _ := by rw [ex_num_lt (by omega)]; norm_num

/-- Forcing a bit with probability |t| / 64, and leaving it uniform otherwise, gives it the bias t / 64. -/
theorem forced_or_uniform {t : ℤ} (h : |t| ≤ 64) (e : F2) :
    ((isForced t).ex fun forced => if forced then if e = forcedValue t then 2 else 0 else 1) = bitDensity t e := by
  rw [ex_isForced h, Nat.cast_natAbs]
  rcases lt_or_ge t 0 with sign | sign <;> rcases e.eq_zero_or_one with rfl | rfl <;>
    simp [forcedValue, bitDensity, signed, sign, abs_of_neg, abs_of_nonneg, not_lt.2] <;> ring

/-- Each row is chosen independently, by its own coin. -/
def chosenRows (coins : Fin l → Law Bool) : Law (Finset (Fin l)) := (Law.pi coins).map fun x => univ.filter (x ·)

def forcedRows (t : Fin l → ℤ) : Law (Finset (Fin l)) := chosenRows fun i => isForced (t i)

theorem ex_forcedRows {t : Fin l → ℤ} (scaled : Scaled t) (e : Str l) :
    ((forcedRows t).ex fun forced => ∏ i ∈ forced, if e i = forcedValue (t i) then 2 else 0) = density t e := by
  simp only [forcedRows, chosenRows, Law.ex_map, prod_filter]
  rw [Law.ex_pi_prod _ fun i (forced : Bool) => if forced then if e i = forcedValue (t i) then 2 else 0 else 1]
  exact prod_congr rfl fun i _ => forced_or_uniform (scaled i) _

/-- The word that the part `y` stands for, at a coded leaf with the matrix `G` and the offset `o`. -/
def codedWord (G : Fin l → Str g) (o : Str l) (y : Str g) : Str l := o + fun i => G i ⬝ᵥ reverse y

/-- The part that a coded leaf writes, for these forced positions and free entries. -/
def codedPart (G : Fin l → Str g) (o Z : Str l) (t : Fin l → ℤ) (forced : Finset (Fin l)) (free : Str g) : Option (Str g) :=
  if Dependent G forced then none else some (reverse (solveForced G forced (fun i => Z i + o i + forcedValue (t i)) free))

theorem coded_density (G : Fin l → Str g) (o Z : Str l) {t : Fin l → ℤ} (scaled : Scaled t) :
    DensityAtMost ((forcedRows t).bind fun forced => law (codedPart G o Z t forced))
      fun y => density t (Z + codedWord G o y) := by
  refine (DensityAtMost.bind fun forced _ φ nonneg => ?_).congr fun y => ex_forcedRows scaled (Z + codedWord G o y)
  by_cases dependent : Dependent G forced
  · simp only [ex_law, codedPart, ite_eq_left dependent, Option.elim_none, Law.ex_const]
    exact Law.ex_nonneg _ _ fun z => mul_nonneg (prod_nonneg fun _ _ => by positivity) (nonneg _)
  simp only [ex_law, codedPart, ite_eq_right dependent, Option.elim_some]
  rw [ex_solveForced dependent _ fun z => φ (reverse z), ← ex_unif_comp law_reverse]
  have equation : ∀ Z o Gz v : F2, Gz = Z + o + v ↔ Z + (o + Gz) = v := by decide
  simp only [reverse_reverse, codedWord, Pi.add_apply, equation]
  exact le_rfl

/-! ## The tree -/

variable (β : Tape)

/-- Expand, with the offsets of this node as a string. -/
def nodeWord : {d : ℕ} → (node : Tree d) → Str node.offsetsLength → Str node.partsLength → Str (positions d)
  | _, .plain, _, y => y
  | d, .coded μ, o, y => codedWord (bandMatrix β μ (positions d)) ((tape o).take _) y
  | _, .inner left right, o, y => merge (nodeWord left (front o) (front y)) (nodeWord right (back o) (back y))

theorem expand_eq_nodeWord (node : Tree d) (o : Tape) (y) : node.expand β o y = nodeWord β node (o.take _) y := by
  induction node generalizing o with simp only [Tree.expand, nodeWord]
  | plain => rfl
  | @coded d μ => exact congrArg (codedWord (bandMatrix β μ (positions d)) · y) (take_tape_take (le_wholePieces _) o).symm
  | inner left right ihl ihr => exact congrArg₂ merge (ihl _ _) (ihr _ _)

/-- The parts that a visit writes, if its digits are exactly uniform. -/
def exactVisit : {d : ℕ} → (node : Tree d) → (o : Str node.offsetsLength) → (Z : Str (positions d)) →
    (t : Fin (positions d) → ℤ) → Law (Option (Str node.partsLength))
  | d, .plain, _, Z, t => (biasedWord t).map fun e => some (Z + e : Str (positions d))
  | d, .coded μ, o, Z, t =>
    (forcedRows t).bind fun forced => law (codedPart (bandMatrix β μ (positions d)) ((tape o).take _) Z t forced)
  | _, .inner left right, o, Z, t =>
    andThen ((leftBiases t).bind (exactVisit left (front o) (front Z + back Z))) fun y =>
      (rightBiases (front Z + back Z + nodeWord β left (front o) y) t).bind (exactVisit right (back o) (back Z))

theorem add_merge (Z : Str (l + l)) (u u' : Str l) : Z + merge u u' = merge (front Z + back Z + u) (back Z + u') := by
  rw [merge_add, merge_split]

/-- **No output is too likely.** -/
theorem exactVisit_density (node : Tree d) (o Z) {t : Fin (positions d) → ℤ} (scaled : Scaled t) :
    DensityAtMost (exactVisit β node o Z t) fun y => density t (Z + nodeWord β node o y) := by
  induction node with simp only [exactVisit, nodeWord]
  | plain => exact plain_density Z scaled
  | coded μ => exact coded_density _ _ Z scaled
  | inner left right ihl ihr =>
    have first := DensityAtMost.bind fun t₁ mem => ihl (front o) (front Z + back Z) (scaled.left mem)
    have second (u) := DensityAtMost.bind fun t₂ mem => ihr (back o) (back Z) (scaled.right (u := u) mem)
    refine (first.andThen fun y => second _).congr fun y => ?_
    exact (density_merge scaled _ _).symm.trans (congrArg (density t) (add_merge Z _ _).symm)

end ConstantNoise.Compression
