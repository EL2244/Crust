import LossyFunctions.Hybrids.Blind
import LossyFunctions.Hybrids.Pseudorandom

/-!
# Where the blank rows come from

Lemma 7.3. Among `2 ^ ℓ` rows, two secret ones can be made blank without the change being noticed. This is done only
once, and the two rows then serve for all the others in turn. The blank symbol is an ordinary value.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Function Regime

section
variable {Z W Y : Type} [DecidableEq Z]

open Classical in
/-- The table `g` with the rows in `B` made blank. -/
def blankRows (B : Z → Prop) (blank : Y) (g : Z × W → Y) (x : Z × W) : Y := if B x.1 then blank else g x

/-- The table `h` with `r` in row `z`. -/
def withRow (h : Z × W → Y) (z : Z) (r : W → Y) (x : Z × W) : Y := if x.1 = z then r x.2 else h x

/-- Beside the row `z` that is being worked on, the table has two blank rows. -/
structure TwoBlankRows (h : Z × W → Y) (blank : Y) (z z₀ z₁ : Z) : Prop where
  distinct : z ≠ z₀ ∧ z ≠ z₁ ∧ z₀ ≠ z₁
  first : ∀ w, h (z₀, w) = blank
  second : ∀ w, h (z₁, w) = blank

end

section
variable {W Y : Type} {ℓ : ℕ} {B : Str ℓ → Prop} {z : Str ℓ} (blank : Y) (g g' : Str ℓ × W → Y)

/-- The first `j` rows of `g'` and the remaining rows of `g`, with the rows in `B` made blank. -/
def mixedRows (B : Str ℓ → Prop) (blank : Y) (g g' : Str ℓ × W → Y) (j : ℕ) : Str ℓ × W → Y :=
  blankRows B blank fun x => if num x.1 < j then g' x else g x

theorem mixedRows_succ_of_blank (hz : B z) : mixedRows B blank g g' (num z + 1) = mixedRows B blank g g' (num z) := by
  funext x
  have : num x.1 = num z ↔ x.1 = z := num_injective.eq_iff
  simp only [mixedRows, blankRows]
  grind

theorem withRow_mixedRows (hz : ¬ B z) :
    (withRow (mixedRows B blank g g' (num z)) z fun w => g (z, w)) = mixedRows B blank g g' (num z) ∧
      (withRow (mixedRows B blank g g' (num z)) z fun w => g' (z, w)) = mixedRows B blank g g' (num z + 1) := by
  constructor <;>
  · funext ⟨z', w⟩
    have : num z' = num z ↔ z' = z := num_injective.eq_iff
    simp only [mixedRows, blankRows, withRow]
    grind

end

variable [Regime] [Attackers] [HasGenerator] {u ℓ s : Scale} {W Y : Index → Type} [∀ i, Bits (W i)] [∀ i, Bits (Y i)]
  {F : ∀ i, (Str (ℓ i) × W i → Y i) → ℝ} {g g' : ∀ i, Str (ℓ i) × W i → Y i}

/-- **Lemma 7.3.** It is enough to compare two tables after at least two rows have been made blank in both. -/
theorem near_of_blank_rows (uℓ : u ≪ ℓ) (le : ℓ ≤ s) (hF : Observer s F) (blank : ∀ i, Y i) (hg : Small s g)
    (hg' : Small s g') (h : ∀ (B : ∀ i, Str (ℓ i) → Prop) (z₀ z₁ : ∀ i, Str (ℓ i)), Small s B →
      (∀* i, B i (z₀ i) ∧ B i (z₁ i) ∧ z₀ i ≠ z₁ i) →
      (fun i => F i (blankRows (B i) (blank i) (g i))) ~[u] fun i => F i (blankRows (B i) (blank i) (g' i))) :
    (fun i => F i (g i)) ~[u] fun i => F i (g' i) := by
  obtain ⟨G, hG, trigger⟩ := exists_trigger uℓ
  -- The two blank rows are a secret row `a` and its complement.
  have erase {g : ∀ i, Str (ℓ i) × W i → Y i} (hg : Small s g) :
      (fun i => F i (g i)) ~[u] fun i => (unif (Str (ℓ i))).ex fun a =>
        F i (blankRows (fun z => G i z = G i a ∨ G i (z + 1) = G i a) (blank i) (g i)) :=
    (trigger (fun i secret => F i (blankRows (fun z => secret z ∨ secret (z + 1)) (blank i) (g i)))
      fun p hp => (hF _ (by small)).mono le).congr
        (fun i => congrArg (F i) (funext fun x => by simp [blankRows])) fun _ => rfl
  refine (erase hg).trans (.trans (.ex _ fun a => h _ a (fun i => a i + 1) (by small) ?_) (erase hg').symm)
  filter_upwards [ℓ.two_le] with i two
  refine ⟨.inl rfl, .inr (by rw [LinearBits.add_add_cancel_right]), fun e => ?_⟩
  simpa using congrFun e ⟨0, by omega⟩

/-- It is enough to turn one table into the other a row at a time, with two blank rows at hand. -/
theorem near_row_by_row (uℓ : u ≪ ℓ) (le : ℓ ≤ s) (hF : Observer s F) (blank : ∀ i, Y i) (hg : Small s g)
    (hg' : Small s g') (row : ∀ (h : ∀ i, Str (ℓ i) × W i → Y i) (z z₀ z₁ : ∀ i, Str (ℓ i)), Small s h →
      (∀* i, TwoBlankRows (h i) (blank i) (z i) (z₀ i) (z₁ i)) →
      (∀ i x, h i x = blank i ∨ h i x = g i x ∨ h i x = g' i x) →
      (fun i => F i (withRow (h i) (z i) fun w => g i (z i, w))) ~[ℓ]
        fun i => F i (withRow (h i) (z i) fun w => g' i (z i, w))) :
    (fun i => F i (g i)) ~[u] fun i => F i (g' i) := by
  refine near_of_blank_rows uℓ le hF blank hg hg' fun B z₀ z₁ hB rows => .mono ?_ uℓ.le
  refine (Near.chain (s := ℓ) (m := fun i => 2 ^ ℓ i) (fun i j => F i (mixedRows (B i) (blank i) (g i) (g' i) j))
    (by small) fun j hj => ?_).congr (by simp [mixedRows]) (by simp [mixedRows, num_lt])
  obtain ⟨z, hz⟩ : ∃ z : ∀ i, Str (ℓ i), ∀* i, num (z i) = j i := ⟨fun i => bin _ (j i), hj.mono fun _ => num_bin⟩
  rcases large.em fun i => B i (z i) with isBlank | notBlank
  · exact .of_eventuallyEq ((hz.and isBlank).mono fun i h => by rw [← h.1, mixedRows_succ_of_blank _ _ _ h.2])
  refine (row (fun i => mixedRows (B i) (blank i) (g i) (g' i) (num (z i))) z z₀ z₁ (by small) ?_ ?_).of_sub_eq ?_
  · filter_upwards [rows, notBlank] with i ⟨h₀, h₁, ne⟩ notBlank
    exact ⟨⟨fun e => notBlank (e ▸ h₀), fun e => notBlank (e ▸ h₁), ne⟩, fun _ => ite_eq_left h₀, fun _ => ite_eq_left h₁⟩
  · intro i x
    simp only [mixedRows, blankRows]
    split_ifs <;> simp
  · filter_upwards [hz, notBlank] with i hz notBlank
    obtain ⟨before, after⟩ := withRow_mixedRows (blank i) (g i) (g' i) notBlank
    rw [before, after, hz]

end LossyFunctions
