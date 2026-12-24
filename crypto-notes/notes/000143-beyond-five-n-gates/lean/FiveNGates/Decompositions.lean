import FiveNGates.Definitions
import FiveNGates.Background.Partitions
import Shared.Complexity.Math.F2

/-!
# Sumset decompositions (Section 5)

A function with a sumset decomposition cannot predict a sumset extractor.

All our decompositions come from one construction. Two parties, `true` and `false`, hold shares `a` and `b` of the input
`t = a + b`. Party `ς` gives away `view ς t`, and is free to change its share in any way that keeps this view. If such
changes by the two parties can be combined, then the pairs of shares fall into products `A × B`, and we take the product
that contains a uniform pair. The paper's rectangles, subcubes and affine subspaces are special cases.
-/

noncomputable section

namespace FiveNGates

open Finset Classical

variable {n : ℕ} {f g : BitString n → F2} {ε δ : ℝ} {β : Type}

theorem Sumset.ex_source (S : Sumset n) (φ : BitString n → ℝ) :
    S.source.ex φ = (unifOn S.A S.A_nonempty).ex fun a => (unifOn S.B S.B_nonempty).ex fun b => φ (a + b) := rfl

/-- An extractor is also one for more entropy and a larger error. -/
theorem IsSumsetExtractor.mono {k k' δ' : ℝ} (h : IsSumsetExtractor g k δ) (entropy : k ≤ k') (error : δ ≤ δ') :
    IsSumsetExtractor g k' δ' := fun S large =>
  have le := Real.rpow_le_rpow_of_exponent_le one_le_two entropy
  (h S ⟨le.trans large.1, le.trans large.2⟩).trans error

/-- On a large sumset, an extractor takes neither value much more often than half the time. -/
theorem IsSumsetExtractor.pr_eq_le {k : ℝ} (h : IsSumsetExtractor g k δ) {S : Sumset n} (large : S.HasEntropy k)
    (c : F2) : (S.source.pr fun x => g x = c) ≤ 1 / 2 + δ := by
  have bias := abs_le.1 (h S large)
  obtain rfl | rfl := Complexity.F2.eq_zero_or_one c
  · rw [S.source.pr_congr fun x => Complexity.F2.ne_one_iff.symm, Law.pr_not]
    linarith [bias.1]
  · linarith [bias.2]

/-- Theorem 1.1 from Theorem 5.2: on each large sumset `f` is constant and `g` is nearly balanced. -/
theorem HasSumsetDecomposition.agreement_le (hf : HasSumsetDecomposition f ε) (hg : IsSumsetExtractor g (ε * n) δ)
    (hn : 0 < n) : agreement f g ≤ 1 / 2 + δ + 2 ^ (-√n) := by
  obtain ⟨μ, const, even, large⟩ := hf
  have hδ : 0 ≤ δ := by
    have : (2 : ℝ) ^ (-√n) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)))
    obtain ⟨S, -, hS⟩ := μ.exists_not_of_pr_lt_one (large.trans_lt this)
    exact (abs_nonneg _).trans (hg S (not_not.1 hS))
  have one (S : Sumset n) (hS : S ∈ μ.support) :
      (S.source.pr fun x => f x = g x) ≤ 1 / 2 + δ + ind (¬S.HasEntropy (ε * n)) := by
    by_cases big : S.HasEntropy (ε * n)
    · obtain ⟨c, hc⟩ := const S hS
      refine le_add_of_le_of_nonneg (le_of_eq_of_le ?_ (hg.pr_eq_le big c)) (ind_nonneg _)
      rw [← ex_ind, ← ex_ind, S.ex_source, S.ex_source]
      refine Law.ex_congr_support _ fun a ha => Law.ex_congr_support _ fun b hb => ind_congr ?_
      rw [support_unifOn] at ha hb
      rw [hc a ha b hb, eq_comm]
    · rw [ind_of big]
      linarith [S.source.pr_le_one fun x => f x = g x]
  rw [agreement, ← even, Law.pr_bind]
  refine (μ.ex_mono_support one).trans ?_
  rw [Law.ex_add, Law.ex_const, ex_ind]
  linarith

/-! ## Decompositions from two views -/

/-- A change that keeps one party's view still keeps it after a change that keeps the other's. In characteristic two,
`t + t₁ + t₂` is the result of making both of the changes from `t` to `t₁` and from `t` to `t₂`. -/
def Combinable (view : Bool → BitString n → β) : Prop :=
  ∀ ς t t₁ t₂, view ς t₁ = view ς t → view (!ς) t₂ = view (!ς) t → view ς (t + t₁ + t₂) = view ς t₂

/-- The view leaves at least `2 ^ k` possibilities for almost every input. -/
def Hides (view : BitString n → β) (k : ℝ) : Prop :=
  ((unif (BitString n)).pr fun t => #(part view t) < (2 : ℝ) ^ k) ≤ 2 ^ (-√n) / 2

/-- If `m` bits determine the view on a set `T`, then few points of `T` lie in parts much smaller than `2 ^ (n - m)`. -/
theorem pr_small_part_le {γ : Type} {view : BitString n → β} {T : BitString n → Prop} (label : BitString n → γ)
    {L : Finset γ} {m : ℝ} (few : #L ≤ (2 : ℝ) ^ m) (mem : ∀ t, T t → label t ∈ L)
    (determines : ∀ t t', T t → T t' → label t' = label t → view t' = view t) (k : ℝ) :
    ((unif (BitString n)).pr fun t => T t ∧ #(part view t) < (2 : ℝ) ^ k) ≤ 2 ^ (m + k - n) := by
  rw [pr_unif, Real.rpow_sub two_pos, Real.rpow_add two_pos, Real.rpow_natCast]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by simp)
  refine (card_le_of_small_parts view label (K := 2 ^ k) (by positivity) (fun t ht => mem t (mem_filter.1 ht).2.1)
    (fun t ht t' ht' => determines t t' (mem_filter.1 ht).2.1 (mem_filter.1 ht').2.1)
    fun t ht => (mem_filter.1 ht).2.2.le).trans (by gcongr)

/-- The shares that either party could have held in place of its own. -/
def alternatives (view : Bool → BitString n → β) (p : BitString n × BitString n) : Sumset n where
  A := {a | view true (a + p.2) = view true (p.1 + p.2)}
  B := {b | view false (p.1 + b) = view false (p.1 + p.2)}
  A_nonempty := ⟨p.1, by simp⟩
  B_nonempty := ⟨p.2, by simp⟩

variable {view : Bool → BitString n → β} {a a' b b' : BitString n}

theorem Combinable.both (h : Combinable view) (ha : view true (a' + b) = view true (a + b))
    (hb : view false (a + b') = view false (a + b)) :
    view true (a' + b') = view true (a + b') ∧ view false (a' + b') = view false (a' + b) := by
  have sum : a + b + (a' + b) + (a + b') = a' + b' := funext fun i =>
    (by decide : ∀ a b a' b' : F2, a + b + (a' + b) + (a + b') = a' + b') (a i) (b i) (a' i) (b' i)
  exact ⟨sum ▸ h true _ _ _ ha hb, sum ▸ add_right_comm (a + b) _ _ ▸ h false _ _ _ hb ha⟩

/-- The products `A × B` partition the pairs of shares. -/
theorem Combinable.alternatives_eq_iff (h : Combinable view) (p p' : BitString n × BitString n) :
    alternatives view p' = alternatives view p ↔ p'.1 ∈ (alternatives view p).A ∧ p'.2 ∈ (alternatives view p).B := by
  refine ⟨fun eq => eq ▸ by simp [alternatives], ?_⟩
  rw [Sumset.ext_iff]
  simp only [alternatives, mem_filter, mem_univ, true_and, Finset.ext_iff]
  rintro ⟨ha, hb⟩
  obtain ⟨ha', hb'⟩ := h.both ha hb
  exact ⟨fun a => ⟨fun e => (h.both e hb'.symm).1.trans ha, fun e => (h.both e hb).1.trans ha'.symm⟩,
    fun b => ⟨fun e => (h.both ha'.symm e).2.trans hb, fun e => (h.both ha e).2.trans hb'.symm⟩⟩

theorem law_sum_of_shares : (law fun p : BitString n × BitString n => p.1 + p.2) = unif (BitString n) :=
  law_prod_const fun a => law_add_left a

/-- The part of a uniform pair covers all inputs evenly. -/
theorem Combinable.bind_source (h : Combinable view) :
    (law (alternatives view)).bind Sumset.source = unif (BitString n) := by
  have uniform (s : Finset (BitString n)) (hs : s.Nonempty) : (unif (BitString n)).cond (· ∈ s) = unifOn s hs := by
    rw [unif_cond _ (by simpa using hs)]
    simp
  conv_rhs => rw [← law_sum_of_shares, law, ← Law.map_bind_cond (unif _) (alternatives view), Law.bind_map]
  refine Law.bind_congr_support _ fun S hS => ?_
  obtain ⟨p, rfl⟩ := mem_support_law.1 hS
  simp only [h.alternatives_eq_iff]
  rw [← unif_prod_unif, Law.prod_cond (pr_unif_pos (Sumset.A_nonempty _)) (pr_unif_pos (Sumset.B_nonempty _)),
    uniform _ (Sumset.A_nonempty _), uniform _ (Sumset.B_nonempty _)]
  rfl

theorem card_alternatives (view : Bool → BitString n → β) (p : BitString n × BitString n) :
    #(alternatives view p).A = #(part (view true) (p.1 + p.2)) ∧
      #(alternatives view p).B = #(part (view false) (p.1 + p.2)) :=
  ⟨card_equiv (Equiv.addRight p.2) (by simp [alternatives]), card_equiv (Equiv.addLeft p.1) (by simp [alternatives])⟩

/-- Two combinable views give a sumset decomposition, if each determines `f` and yet hides `ε n` bits. -/
theorem Combinable.isSumsetDecomposition (h : Combinable view) (value : ∀ ς, f.FactorsThrough (view ς))
    (hides : ∀ ς, Hides (view ς) (ε * n)) : IsSumsetDecomposition f ε (law (alternatives view)) := by
  refine ⟨fun S hS => ?_, h.bind_source, ?_⟩
  · obtain ⟨p, rfl⟩ := mem_support_law.1 hS
    refine ⟨f (p.1 + p.2), fun a ha b hb => ?_⟩
    exact (value _ (h.both (mem_filter.1 ha).2 (mem_filter.1 hb).2).1).trans (value _ (mem_filter.1 hb).2)
  · have small ς := (pr_unif_comp law_sum_of_shares _).trans_le (hides ς)
    rw [pr_law]
    refine (Law.pr_le_add _ fun p hp => ?_).trans ((add_le_add (small true) (small false)).trans (add_halves _).le)
    rwa [Sumset.HasEntropy, (card_alternatives view p).1, (card_alternatives view p).2, not_and_or, not_le,
      not_le] at hp

/-! ## Rectangles -/

theorem HasRectangleDecomposition.hasSumsetDecomposition (h : HasRectangleDecomposition f ε) :
    HasSumsetDecomposition f ε :=
  let ⟨_, μ, decomposition, _⟩ := h
  ⟨μ, decomposition⟩

/-- The same sumset, with the string `c` added to both summands. -/
def Sumset.shift (S : Sumset n) (c : BitString n) : Sumset n :=
  ⟨S.A.image (· + c), S.B.image (· + c), S.A_nonempty.image _, S.B_nonempty.image _⟩

theorem shift_add_shift (a b c : BitString n) : a + c + (b + c) = a + b := by
  rw [add_add_add_comm, ZModModule.add_self, add_zero]

theorem Sumset.source_shift (S : Sumset n) (c : BitString n) : (S.shift c).source = S.source := by
  have uniform (s : Finset (BitString n)) (h h') (φ : BitString n → ℝ) :
      (unifOn (s.image (· + c)) h').ex φ = (unifOn s h).ex fun a => φ (a + c) := by
    rw [ex_unifOn, ex_unifOn, sum_image (add_left_injective c).injOn, card_image_of_injective _ (add_left_injective c)]
  refine Law.ext' fun φ => ?_
  rw [ex_source, ex_source]
  exact (uniform _ S.A_nonempty _ _).trans (Law.ex_congr _ fun a =>
    (uniform _ S.B_nonempty _ _).trans (by simp only [shift_add_shift]))

theorem IsSumsetDecomposition.shift {μ : Law (Sumset n)} (h : IsSumsetDecomposition f ε μ)
    (c : Sumset n → BitString n) : IsSumsetDecomposition f ε (μ.map fun S => S.shift (c S)) where
  const _ mem := by
    obtain ⟨S, hS, rfl⟩ := Law.mem_support_map.1 mem
    simpa only [Sumset.shift, forall_mem_image, shift_add_shift] using h.const S hS
  even := by simpa only [Law.map_bind, Sumset.source_shift] using h.even
  large := by
    simpa only [Law.pr_map, Sumset.HasEntropy, Sumset.shift, card_image_of_injective _ (add_left_injective _)]
      using h.large

/-- If each party's view includes the other's input bits, then the sumsets are rectangles. -/
theorem IsSumsetDecomposition.hasRectangleDecomposition (h : IsSumsetDecomposition f ε (law (alternatives view)))
    (red : Set (Fin n)) (blue_bits : ∀ t t', view true t' = view true t → ∀ i ∉ red, t' i = t i)
    (red_bits : ∀ t t', view false t' = view false t → ∀ i ∈ red, t' i = t i) : HasRectangleDecomposition f ε := by
  -- The strings in `A` agree on the blue positions and those in `B` on the red ones. We shift these bits to zero.
  have shift : ∀ S ∈ (law (alternatives view)).support, ∃ c, (S.shift c).IsRectangle red := fun S hS => by
    obtain ⟨p, rfl⟩ := mem_support_law.1 hS
    refine ⟨fun i => if i ∈ red then p.2 i else p.1 i, forall_mem_image.2 fun a ha i hi => ?_,
      forall_mem_image.2 fun b hb i hi => ?_⟩
    · have : a i = p.1 i := add_right_cancel (blue_bits _ _ (mem_filter.1 ha).2 i hi)
      rw [Pi.add_apply, ite_eq_right hi, this, ZModModule.add_self]
    · have : b i = p.2 i := add_left_cancel (red_bits _ _ (mem_filter.1 hb).2 i hi)
      rw [Pi.add_apply, ite_eq_left hi, this, ZModModule.add_self]
  choose! c rectangle using shift
  refine ⟨red, _, h.shift c, fun _ mem => ?_⟩
  obtain ⟨S, hS, rfl⟩ := Law.mem_support_map.1 mem
  exact rectangle S hS

end FiveNGates
