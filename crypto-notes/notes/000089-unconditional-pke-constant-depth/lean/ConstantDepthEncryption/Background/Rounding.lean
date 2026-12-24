import ConstantDepthEncryption.Background.Samplers
import Shared.Complexity.Bits.Binary
import Shared.Probability.Sampling

/-!
# Sampling any law on few values, in depth 3

Unbiased coins can only approximate most laws. To approximate `μ`, we read `m` coins as a binary number `num ξ`, and give each
value an interval of numbers whose length is its probability, rounded. Comparisons with constants take two layers, so any property
of the sampled value is an OR of intervals and takes three.

This one sampler stands in for all those in the proof of Lemma 8.2, the rejection sampling of digits among them.
-/

noncomputable section

namespace ConstantDepthEncryption

open Complexity Cryptography Finset

variable {X : Type} {m : ℕ}

/-! ## Comparison -/

/-- Two numbers are ordered by the most significant digit in which they differ. -/
private theorem num_lt_num_iff (ξ η : Str m) : num ξ < num η ↔ ∃ i, ξ i = 0 ∧ η i = 1 ∧ ∀ j, i < j → ξ j = η j := by
  induction m with
  | zero => simp [Subsingleton.elim ξ η]
  | succ m ih =>
    have top : num ξ < num η ↔
        num (Fin.init ξ) < num (Fin.init η) ∧ ξ (.last m) = η (.last m) ∨ ξ (.last m) = 0 ∧ η (.last m) = 1 := by
      have := num_lt (Fin.init ξ)
      have := num_lt (Fin.init η)
      rw [num_succ, num_succ]
      rcases F2.eq_zero_or_one (ξ (.last m)) with a | a <;> rcases F2.eq_zero_or_one (η (.last m)) with b | b <;>
        simp [a, b, show (1 : F2).val = 1 by decide] <;> omega
    have highest (j : Fin (m + 1)) : ¬Fin.last m < j := not_lt.2 j.le_last
    rw [top, ih, Fin.exists_fin_succ', ← exists_and_right]
    exact or_congr (by simp [Fin.forall_fin_succ', Fin.init, and_assoc]) (by simp [highest])

/-- One AND gate checks a condition on each bit. -/
private theorem shallow_subcube (Q : Fin m → F2 → Prop) : Shallow (2 * m) 1 fun ξ : Str m => ∀ j, Q j (ξ j) := by
  refine .all (by simp; omega) fun j => ?_
  have wire : Shallow (2 * m) 0 fun ξ : Str m => ξ j = 1 := shallowMap_F2.1 .wiring
  have split (ξ : Str m) : Q j (ξ j) ↔ if ξ j = 1 then Q j 1 else Q j 0 := by
    rcases F2.eq_zero_or_one (ξ j) with eq | eq <;> simp [eq]
  refine Shallow.congr ?_ split
  by_cases one : Q j 1 <;> by_cases zero : Q j 0 <;> simp [one, zero, wire, wire.not, Shallow.const]

/-- **Comparison** (Lemma 5.1 (c)), at both ends of an interval. One clause rules out each way of leaving the interval. -/
theorem shallow_interval (a b : Str m) : Shallow (2 * m) 2 fun ξ : Str m => num a ≤ num ξ ∧ num ξ ≤ num b := by
  let leaves : Fin m ⊕ Fin m → Fin m → F2 → Prop := Sum.elim
    (fun i j digit => (j = i → digit = 0 ∧ a j = 1) ∧ (i < j → digit = a j))
    (fun i j digit => (j = i → b j = 0 ∧ digit = 1) ∧ (i < j → b j = digit))
  refine (Shallow.all (by simp; omega) fun way => (shallow_subcube (leaves way)).not).congr fun ξ => ?_
  rw [← not_lt, ← not_lt, num_lt_num_iff, num_lt_num_iff]
  simp only [leaves, Sum.forall, Sum.elim_inl, Sum.elim_inr, not_exists, forall_and, forall_eq, and_assoc]

/-! ## The sampler -/

/-- Any approximate sampler can be sorted, so that each value is drawn on an interval of numbers. -/
theorem exists_draw_by_intervals (m : ℕ) (μ : Law X) : ∃ draw : Str m → X,
    (∀ ξ, draw ξ ∈ μ.support) ∧ Close (#μ.support / 2 ^ m) (law draw) μ ∧
    ∀ x ∈ Set.range draw, ∃ a b : Str m, ∀ ξ, draw ξ = x ↔ num a ≤ num ξ ∧ num ξ ≤ num b := by
  classical
  obtain ⟨draw, mem, close⟩ := μ.exists_law_close (Str m)
  let rank (ξ : Str m) : ℕ := μ.support.equivFin ⟨draw ξ, mem ξ⟩
  obtain ⟨place, sorted⟩ := Circuit.exists_listing rank
  let sort : Str m ≃ Str m := ((binEquiv m).symm.trans (finCongr (by simp))).trans place.symm
  have placed (ξ : Str m) : (place (sort ξ)).val = num ξ := congrArg Fin.val (place.apply_symm_apply _)
  have mono {ξ η : Str m} (le : num ξ ≤ num η) : rank (sort ξ) ≤ rank (sort η) :=
    not_lt.1 fun lt => (Fin.lt_def.1 (sorted _ _ lt)).not_ge (by rwa [placed, placed])
  refine ⟨fun ξ => draw (sort ξ), fun _ => mem _, by simpa [law_equiv sort] using close, ?_⟩
  rintro x ⟨ξ₀, drawn⟩
  have nonempty : (univ.filter fun ξ => draw (sort ξ) = x).Nonempty := ⟨ξ₀, by simpa using drawn⟩
  obtain ⟨a, ha, least⟩ := exists_min_image _ num nonempty
  obtain ⟨b, hb, greatest⟩ := exists_max_image _ num nonempty
  simp only [mem_filter, mem_univ, true_and] at ha hb least greatest
  refine ⟨a, b, fun ξ => ⟨fun eq => ⟨least ξ eq, greatest ξ eq⟩, fun ⟨above, below⟩ => ?_⟩⟩
  have ends : rank (sort b) = rank (sort a) := by simp only [rank, ha, hb]
  have : rank (sort ξ) = rank (sort a) := le_antisymm (ends ▸ mono below) (mono above)
  exact (congrArg Subtype.val (μ.support.equivFin.injective (Fin.ext this))).trans ha

/-- The law `μ`, as well as `m` unbiased coins can sample it. -/
def rounded (m : ℕ) (μ : Law X) : Law X := law (exists_draw_by_intervals m μ).choose

/-- Rounding makes nothing possible that was impossible. -/
theorem support_rounded_subset (m : ℕ) (μ : Law X) : (rounded m μ).support ⊆ μ.support := fun _ mem => by
  obtain ⟨ξ, rfl⟩ := mem_support_law.1 mem
  exact (exists_draw_by_intervals m μ).choose_spec.1 ξ

theorem rounded_close {μ : Law X} (few : μ.support.card ≤ m) : Close (m / 2 ^ m) (rounded m μ) μ :=
  (exists_draw_by_intervals m μ).choose_spec.2.1.mono (by gcongr)

/-- Any function of a rounded draw is sampled in depth 3. -/
theorem rounded_shallow {Y : Type} [Bits Y] {μ : Law X} (two : 2 ≤ m) (few : μ.support.card ≤ m) (f : X → Y) :
    ShallowLaw (m ^ 3) 3 ((rounded m μ).map f) := by
  classical
  have wide : 2 * m ≤ m ^ 3 := Nat.mul_le_mul_right m (two.trans (Nat.le_self_pow two_ne_zero m))
  obtain ⟨mem, -, intervals⟩ := (exists_draw_by_intervals m μ).choose_spec
  rw [rounded]
  generalize (exists_draw_by_intervals m μ).choose = draw at mem intervals
  have value (x : X) (p : Prop) : Shallow (m ^ 3) 2 fun ξ => draw ξ = x ∧ p := by
    by_cases possible : x ∈ Set.range draw ∧ p
    · obtain ⟨a, b, iff⟩ := intervals x possible.1
      exact ((shallow_interval a b).mono wide le_rfl).congr fun ξ => (and_iff_left possible.2).trans (iff ξ)
    · exact (Shallow.const False).congr fun ξ => iff_false_intro fun h => possible ⟨⟨ξ, h.1⟩, h.2⟩
  have bits : ShallowMap (m ^ 3) 3 fun ξ => f (draw ξ) := fun j =>
    (Shallow.any (ι := μ.support) (by simp; omega) fun x => value x (bit j (f x) = 1)).congr fun ξ =>
      ⟨fun h => ⟨⟨_, mem ξ⟩, rfl, h⟩, fun ⟨_, eq, h⟩ => by simpa only [eq] using h⟩
  exact ⟨_, bits.comp_wiring Prod.snd, fun _ => rfl⟩

/-- A rounded draw may decide what is drawn next. We draw all the alternatives side by side, and select one in two more layers. -/
theorem rounded_bind_shallow {ι : Type} [Finite ι] {μ : Law X} {f : X → Law (ι → Bool)} {d : ℕ} (two : 2 ≤ m)
    (few : μ.support.card ≤ m) (deep : 3 ≤ d) (h : ∀ x ∈ μ.support, ShallowLaw (m ^ 3) d (f x)) :
    ShallowLaw (m ^ 3) (d + 2) ((rounded m μ).bind f) := by
  classical
  have choice := (rounded_shallow two few fun x (y : μ.support) => decide (y.1 = x)).deeper deep
  have alternatives := ShallowRandom.pi fun y : μ.support => h y.1 y.2
  have select : ShallowMap (m ^ 3) 2 fun (z : (μ.support → Bool) × (μ.support → ι → Bool)) i => decide (∃ y, z.1 y ∧ z.2 y i) :=
    .pi fun i => Shallow.decide <|
      .any (by simpa using few.trans (Nat.le_self_pow (by omega) m)) fun y => .and (.wire _) (.wire _)
  refine (ShallowLaw.image (choice.prod alternatives) select).congr fun _ => ?_
  refine Law.bind_congr_support (rounded m μ) (g := fun x => (Law.pi fun y : μ.support => f y).map fun c i =>
    decide (∃ y : μ.support, decide (y.1 = x) ∧ c y i)) fun x drawn => ?_
  have mem := support_rounded_subset m μ drawn
  refine (Law.pi_map_apply (fun y : μ.support => f y) ⟨x, mem⟩).symm.trans (Law.map_congr _ fun c => funext fun i => ?_)
  simp [mem]

end ConstantDepthEncryption
