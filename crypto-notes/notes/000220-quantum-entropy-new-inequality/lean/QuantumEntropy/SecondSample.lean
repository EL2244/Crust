import QuantumEntropy.Construction
import QuantumEntropy.Repetition

/-!
# A state with good spares has a second sample

First, the three properties make a second sample, by the basic inequalities alone (Sections 3.3 and 6.3). Then the construction is
applied to many repetitions of a purification of the state. The result, `exists_secondSample`, contains both the approximate copy
lemma and its economical form for 28 systems.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Finset
set_option linter.unusedSectionVars false
variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V] {s : V → ℕ} {B : Finset V} {𝓦 : Finset (Finset V)}
  {h : Finset V → ℝ} {err : ℝ}

/-- Up to `err`, the table `S` has the entropies `h` together with a second sample of the labels outside `B`. Only the sets of
labels in `𝓦` are imitated. The last condition is (6.6): the second sample reveals little more about the first than `B` does. -/
structure IsSecondSample (B : Finset V) (𝓦 : Finset (Finset V)) (S : Finset (V ⊕ V) → ℝ) (h : Finset V → ℝ) (err : ℝ) :
    Prop where
  first : ∀ W ∈ 𝓦, |S (unprimed W) - h W| ≤ err
  second : ∀ X ⊆ Bᶜ, ∀ Y ⊆ B, X ∪ Y ∈ 𝓦 → |S (primed X ∪ unprimed Y) - h (X ∪ Y)| ≤ (4 * Y.card + 1) * err
  independent : h univ - h B - (4 * B.card + 2) * err ≤ condEntropy S (unprimed Bᶜ) (primed Bᶜ ∪ unprimed B)

/-- A table that imitates `N` repetitions, divided by `N`, imitates one. -/
theorem IsSecondSample.div {S : Finset (V ⊕ V) → ℝ} {N : ℝ} (pos : 0 < N) (sample : IsSecondSample B 𝓦 S (N * h ·) (N * err)) :
    IsSecondSample B 𝓦 (S · / N) h err := by
  have scale {x y z : ℝ} (le : |x - N * y| ≤ N * z) : |x / N - y| ≤ z := by
    rwa [div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀' pos]
  refine ⟨fun W hW => scale (sample.first W hW),
    fun X hX Y hY mem => scale ((sample.second X hX Y hY mem).trans_eq (mul_left_comm _ _ _)), ?_⟩
  rw [condEntropy, ← sub_div, le_div_iff₀ pos]
  exact le_of_eq_of_le (by ring) sample.independent

/-! ## Three properties make a second sample -/

/-- The originals with labels in `W`, in the first half or in the mirror half. -/
def Naming.originalsIn (n : Naming α s) (side : Bool) (W : Finset V) : Finset (α × Bool) := W.image fun v => (n.sys v 1, side)

theorem Naming.originalsIn_false (n : Naming α s) (W : Finset V) : n.originalsIn false W = sides (n.row W fun _ => 1) ∅ := by
  rw [n.row_eq_image n.inRange, originalsIn]
  ext ⟨x, _ | _⟩ <;> simp [mem_sides]

theorem Naming.originalsIn_true (n : Naming α s) (W : Finset V) : n.originalsIn true W = sides ∅ (n.row W fun _ => 1) := by
  rw [n.row_eq_image n.inRange, originalsIn]
  ext ⟨x, _ | _⟩ <;> simp [mem_sides]

/-- The systems that are kept: v₁ is renamed v, and its mirror image v′. -/
def Naming.samples (n : Naming α s) : V ⊕ V → α × Bool := Sum.elim (fun v => (n.sys v 1, false)) fun v => (n.sys v 1, true)

theorem Naming.samples_injective (n : Naming α s) : n.samples.Injective :=
  Function.LeftInverse.injective (g := fun x => bif x.2 then .inr (n.label x.1) else .inl (n.label x.1)) <| by
    rintro (v | v) <;> simp [samples, n.label_sys]

namespace ThreeProperties
variable {n : Naming α s} {S : Finset (α × Bool) → ℝ} (three : ThreeProperties n B 𝓦 S h err)
include three

theorem originals {W : Finset V} (hW : W ∈ 𝓦) (side : Bool) : |S (n.originalsIn side W) - h W| ≤ err := by
  have both := three.marginals W hW (n.row W fun _ => 1) ⟨by indices n, fun v hv => .inl (by indices n)⟩
  cases side
  exacts [n.originalsIn_false W ▸ both.1, n.originalsIn_true W ▸ both.2]

/-- Equation (6.5): in either half, an original with a label in `B` has two good copies, its mirror image and its first spare. -/
theorem copies {v : V} (hv : v ∈ B) (single : {v} ∈ 𝓦) (side : Bool) :
    condEntropy S {(n.sys v 1, side)} {(n.sys v 1, !side)} ≤ 2 * err ∧
      condEntropy S {(n.sys v 1, side)} {(n.sys v 2, side)} ≤ 2 * err := by
  have close (J : Finset α) (sub : J ⊆ {n.sys v 1, n.sys v 2}) (some : n.sys v 1 ∈ J ∨ n.sys v 2 ∈ J) (side : Bool) :
      |S (J.image (·, side)) - h {v}| ≤ err := by
    have both := three.marginals _ single J ⟨by indices n, fun w hw => mem_singleton.1 hw ▸ some⟩
    cases side
    · rw [show J.image (·, false) = sides J ∅ by ext ⟨x, _ | _⟩ <;> simp [mem_sides]]; exact both.1
    · rw [show J.image (·, true) = sides ∅ J by ext ⟨x, _ | _⟩ <;> simp [mem_sides]]; exact both.2
  have mirror := (abs_le.1 (close {n.sys v 1} (by simp) (by simp) (!side))).1
  have spare := (abs_le.1 (close {n.sys v 2} (by simp) (by simp) side)).1
  have pair := (abs_le.1 (close {n.sys v 1, n.sys v 2} subset_rfl (by simp) side)).2
  have agree := three.agreement v hv
  rw [show sides {n.sys v 1} {n.sys v 1} = {(n.sys v 1, side), (n.sys v 1, !side)} by
    ext ⟨x, _ | _⟩ <;> cases side <;> simp [mem_sides]] at agree
  simp only [image_insert, image_singleton] at mirror spare pair
  simp only [condEntropy, ← insert_eq]
  constructor <;> linarith

variable (basic : Basic S) (singles : ∀ v ∈ B, {v} ∈ 𝓦) (nonneg : 0 ≤ err)
include basic singles nonneg

/-- So the originals with labels in `B` can be exchanged for their mirror images. -/
theorem exchange {Y : Finset V} (hY : Y ⊆ B) (X : Finset V) (side : Bool) :
    S (n.originalsIn side Y ∪ n.originalsIn true X) ≤
      S (n.originalsIn (!side) Y ∪ n.originalsIn true X) + 2 * Y.card * (2 * err) := by
  have copies {v} (hv : v ∈ Y) := three.copies (hY hv) (singles v (hY hv))
  refine basic.replace (by linarith) card_image_le card_image_le
    (forall_mem_image.2 fun v hv _ => ⟨_, mem_union_left _ (mem_image_of_mem _ hv), (copies hv side).1⟩)
    (forall_mem_image.2 fun v hv => ⟨_, ?_, (copies hv (!side)).2⟩)
  clear copies
  cases side <;> simp only [Bool.not_false, Bool.not_true, n.originalsIn_false, n.originalsIn_true] <;> indices n

/-- Equation (6.6): the whole mirror half reveals little more about A₁ than B₁ does, and it contains copies of B₁. -/
theorem independent : h univ - h B - (4 * B.card + 2) * err ≤
    condEntropy S (n.originalsIn false Bᶜ) (n.originalsIn true Bᶜ ∪ n.originalsIn false B) := by
  have twice : 0 ≤ 2 * err := by linarith
  have more := basic.condEntropy_anti (X := n.originalsIn false Bᶜ) (Y := n.originalsIn true Bᶜ ∪ n.originalsIn false B)
    (J := n.originalsIn false B ∪ sides (n.glued B) univ) (by rw [n.originalsIn_true]; sets)
    (by simp only [n.originalsIn_false, Naming.glued]; indices n)
  have alone := basic.union_le (X := n.originalsIn false B) (J := sides (n.glued B) univ) twice
    (forall_mem_image.2 fun v hv _ => ⟨_, by simp [mem_sides], (three.copies hv (singles v hv) false).1⟩)
  have together := basic.le_union (X := n.originalsIn false B) (J := n.originalsIn false Bᶜ ∪ sides (n.glued B) univ) twice
    (forall_mem_image.2 fun v hv =>
      ⟨_, by simp only [n.originalsIn_false, Naming.glued]; indices n, (three.copies hv (singles v hv) false).2⟩)
  obtain ⟨upper, lower⟩ := three.independence
  rw [show sides (n.row Bᶜ (fun _ => 1) ∪ n.glued B) univ = n.originalsIn false Bᶜ ∪ sides (n.glued B) univ by
    rw [n.originalsIn_false]; sets] at lower
  rw [condEntropy, union_left_comm] at more
  have few : (n.originalsIn false B).card * (2 * err) ≤ B.card * (2 * err) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 card_image_le) twice
  linarith

/-- The originals and their mirror images are a first and a second sample. -/
theorem isSecondSample : IsSecondSample B 𝓦 (fun X => S (X.image n.samples)) h err := by
  have first (W) : (unprimed W).image n.samples = n.originalsIn false W := image_image
  have second (W) : (primed W).image n.samples = n.originalsIn true W := image_image
  refine ⟨fun W hW => first W ▸ three.originals hW false, fun X _ Y hY mem => ?_, ?_⟩
  · have mirror := abs_le.1 (three.originals mem true)
    rw [show n.originalsIn true (X ∪ Y) = n.originalsIn true Y ∪ n.originalsIn true X from
      (image_union _ _).trans (union_comm _ _)] at mirror
    have there := three.exchange basic singles nonneg hY X false
    have back := three.exchange basic singles nonneg hY X true
    simp only [Bool.not_false, Bool.not_true] at there back
    rw [image_union, first, second, union_comm, abs_le]
    constructor <;> linarith [mirror.1, mirror.2]
  · simpa only [condEntropy, image_union, first, second] using three.independent basic singles nonneg

end ThreeProperties

/-! ## From a state to the setting of the construction -/

variable {size : V → ℕ}

/-- The names of the systems of a purified state. The member `⟨v, i⟩` of a family is v_{i+1}. The systems `(x, true)` together
are the paper's purifying system. Gluing will double all of these once more. -/
def standardNaming (even : ∀ v, size v = 2 * s v) (three_le : ∀ v, 3 ≤ s v) : Naming (Families size × Bool) s where
  label x := x.1.1
  index x := bif x.2 then 0 else x.1.2 + 1
  sys v i := (⟨v, min (i - 1) (size v - 1), by have := even v; have := three_le v; omega⟩, false)
  label_sys _ _ := rfl
  index_sys v i _ _ := by have := even v; simp only [Bool.cond_false]; omega
  index_le := by rintro ⟨⟨v, i⟩, _ | _⟩ <;> simp [← even v]
  sys_eq := by
    rintro ⟨⟨v, i⟩, _ | _⟩ named
    · exact congrArg (fun i => ((⟨v, i⟩ : Families size), false)) (Fin.ext (by simp only [Bool.cond_false]; omega))
    · cases named
  three_le := three_le

theorem CopiesUpTo.nonneg [Nonempty V] {S : Finset (Families size) → ℝ} {ε : ℝ} (copies : CopiesUpTo S ε) (basic : Basic S)
    (three_le : ∀ v, 3 ≤ size v) : 0 ≤ ε := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have := three_le v
  let i : Fin (size v) := ⟨0, by omega⟩
  let j : Fin (size v) := ⟨1, by omega⟩
  let k : Fin (size v) := ⟨2, by omega⟩
  linarith [basic.weak_monotonicity {⟨v, i⟩} {⟨v, j⟩} {⟨v, k⟩} (by simp [i, j]) (by simp [i, k]) (by simp [j, k]),
    copies v i j (by simp [i, j]), copies v i k (by simp [i, k])]

/-- Enough repetitions of a purification of `ρ` form a setting, for any η above ε and any error `e`. -/
theorem exists_setting [Nonempty V] (even : ∀ v, size v = 2 * s v) (three_le : ∀ v, 3 ≤ s v) (ρ : State (Families size))
    {ε η e : ℝ} (copies : CopiesUpTo ρ.entropy ε) (above : ε < η) (he : 0 < e) :
    ∃ (N : ℕ) (σ : Setting (fun x => Fin N → Double (fun a => Fin (ρ.dim a)) x) (standardNaming even three_le)),
      1 ≤ N ∧ σ.e = e ∧ σ.η = N * η ∧ σ.h = fun W => N * ρ.entropy (originals W) := by
  have hε : 0 ≤ ε := copies.nonneg ρ.basic fun v => by have := even v; have := three_le v; omega
  have hδ : 0 < (η - ε) / 2 := by linarith
  obtain ⟨Ω, unit, purifies⟩ := ρ.exists_purification
  obtain ⟨ω, hω⟩ := exists_state_of_pure unit
  have large : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ^ (-(N * η)) ≤ e ^ 4 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (-Real.logb 2 (e ^ 4) / η)] with N many
    rw [← Real.le_logb_iff_rpow_le one_lt_two (pow_pos he 4), neg_le]
    exact (div_le_iff₀ (hε.trans_lt above)).1 many
  obtain ⟨N, typical, large, pos⟩ :=
    ((eventually_hasTypicalProjectors unit hδ he).and (large.and (Filter.eventually_ge_atTop 1))).exists
  refine ⟨N, { Ω := repeated Ω N, S := (N * pureEntropy Ω ·), ε := N * ε, δ := N * ((η - ε) / 2), η := N * η, e, typical, large
               basic := (hω ▸ ω.basic).smul N.cast_nonneg
               copies := ?_
               ε_nonneg := mul_nonneg N.cast_nonneg hε
               δ_nonneg := mul_nonneg N.cast_nonneg hδ.le
               η_eq := by ring }, pos, rfl, rfl, funext fun W => ?_⟩
  · rintro ⟨⟨v, i⟩, _ | _⟩ ⟨⟨w, j⟩, _ | _⟩ ne (rfl : v = w) hi hj
    · have := mul_le_mul_of_nonneg_left (copies v i j fun same => ne (same ▸ rfl)) N.cast_nonneg
      simpa only [condEntropy, ← purifies, image_union, image_singleton, mul_sub] using this
    all_goals simp [standardNaming] at hi hj
  · rw [← purifies]
    refine congrArg (N * pureEntropy Ω ·) (Finset.ext ?_)
    rintro ⟨x, _ | _⟩ <;> simp [Naming.mem_row, standardNaming, originals]

/-- **A state with good spares has a second sample**, for any layout. The number `t` bounds half the size of a family. -/
theorem exists_secondSample [Nonempty V] (L : Layout s B 𝓦) {t : ℕ} (even : ∀ v, size v = 2 * s v) (three_le : ∀ v, 3 ≤ s v)
    (largest : ∀ v, s v ≤ t) (ρ : State (Families size)) {ε : ℝ} (copies : CopiesUpTo ρ.entropy ε)
    (above : Fintype.card V * (16 * t + 33) * ε < err) :
    ∃ (N : ℕ) (ω : State (V ⊕ V)), 1 ≤ N ∧ IsSecondSample B 𝓦 (ω.entropy · / N) (fun W => ρ.entropy (originals W)) err := by
  have labels : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have loss : (0 : ℝ) < Fintype.card V * (16 * t + 33) := mul_pos labels (by positivity)
  have steps : (0 : ℝ) < 𝓦.card + 3 + Fintype.card V * (9 * t + 5) :=
    add_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) three_pos) (mul_pos labels (by positivity))
  -- Purify and repeat.
  obtain ⟨N, σ, pos, he, hη, hh⟩ :=
    exists_setting even three_le ρ copies ((lt_div_iff₀' loss).2 above) (div_pos one_half_pos steps)
  -- Flatten, test and glue.
  obtain ⟨ξ, three⟩ := σ.exists_threeProperties L largest (by rw [he, mul_div_cancel₀ _ steps.ne'])
  -- Keep the originals and their mirror images.
  have sample := three.isSecondSample ξ.basic L.singleton_mem (mul_nonneg loss.le σ.η_nonneg)
  obtain ⟨ω, hω⟩ := ξ.exists_restriction (standardNaming even three_le).samples_injective
  rw [← funext hω, hh, hη, mul_left_comm, mul_div_cancel₀ _ loss.ne'] at sample
  exact ⟨N, ω, pos, sample.div (Nat.cast_pos.2 pos)⟩

end QuantumEntropy
