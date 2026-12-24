import CollisionNP.Levels
import CollisionNP.Draws

/-!
# One query (Proposition 10.3)

A draw is made in two steps, each with its own lottery. The first gives `x` and a level that determines the number `P(x)` of
choices almost exactly. In the second every choice gets a weight just below `1 / P(x)`.
-/

noncomputable section

namespace CollisionNP

open Complexity Finset

variable {α : Type} {e : α → Tree}

/-! ## The second step -/

/-- Equal weights that add up to nearly one make a sampler for the uniform law. All its tokens are good. -/
def Sampler.uniform {Y : Type} {S : Finset Y} (nonempty : S.Nonempty) {p ε : ℝ} (nonneg : 0 ≤ p) (le : #S * p ≤ 1)
    (ge : 1 - ε ≤ #S * p) : Sampler (fun y y' (v : ℚ) => y' = y ∧ y ∈ S ∧ v ≤ p) (unifOn S nonempty) ε where
  good := S.diag
  bad := ∅
  weight _ := p
  weight_nonneg _ := nonneg
  complete _ hx _ hv := ⟨(mem_diag.1 hx).2.symm, (mem_diag.1 hx).1, hv⟩
  sound _ _ _ h := ⟨h.2.2, .inl (mem_diag.2 ⟨h.2.1, h.1.symm⟩)⟩
  unique _ hx _ hy h := Prod.ext h ((mem_diag.1 hx).2.symm.trans (h.trans (mem_diag.1 hy).2))
  dominated φ hφ := by
    have pos : (0 : ℝ) < #S := Nat.cast_pos.2 (card_pos.2 nonempty)
    rw [sum_diag, ← mul_sum, ex_unifOn, le_div_iff₀' pos, ← mul_assoc]
    exact mul_le_of_le_one_left (sum_nonneg fun y _ => hφ y) le
  good_weight := by simpa using ge
  bad_weight := by rw [sum_empty]; linarith

/-- Arthur can compare a ticket with the weight `2 ^ (-j / B)`. -/
theorem le_two_rpow_iff {B : ℕ} (pos : 0 < B) (j : ℕ) (v : ℚ) :
    (v : ℝ) ≤ 2 ^ (-(j / B) : ℝ) ↔ v ≤ 0 ∨ v ^ B * 2 ^ j ≤ 1 := by
  by_cases sign : v ≤ 0
  · exact iff_of_true (le_trans (by exact_mod_cast sign) (Real.rpow_nonneg zero_le_two _)) (.inl sign)
  have hv : (0 : ℝ) < v := by exact_mod_cast not_le.1 sign
  have hB : (0 : ℝ) < B := Nat.cast_pos.2 pos
  have cast : v ^ B * 2 ^ j ≤ 1 ↔ (v ^ B * 2 ^ j : ℝ) ≤ 1 := by rw [← Rat.cast_le (K := ℝ)]; push_cast; rfl
  rw [or_iff_right sign, cast, ← Real.logb_le_iff_le_rpow one_lt_two hv, ← Real.logb_nonpos_iff one_lt_two (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_two_two_pow, Real.logb_pow, ← neg_div, le_div_iff₀' hB]
  constructor <;> intro <;> linarith

/-- If the level `k` is right, the weight `2 ^ (-(k + 2) / B)` gives a sampler for a uniform member of `S`. -/
theorem hasSampler_unifOn {Y : α → Type} [∀ a, Coded (Y a)] {S : ∀ a, Finset (Y a)} (nonempty : ∀ a, (S a).Nonempty)
    {k E : α → ℕ} (short : Bounded e Y) (hY : Recognized e Y) (check : PDec (ext e Y) fun y => y.2 ∈ S y.1) (hk : PTime e k)
    (hE : PTime e E) (pos : ∀ a, 0 < E a) :
    HasSampler e (fun a => unifOn (S a) (nonempty a)) (fun a => 1 / E a) fun a =>
      k a - 1 ≤ (3 * E a : ℕ) * Real.logb 2 #(S a) ∧ (3 * E a : ℕ) * Real.logb 2 #(S a) ≤ k a + 2 := by
  let exponent (a : α) : ℝ := (k a + 2 : ℕ) / (3 * E a : ℕ)
  refine .of_tokens (fun a y y' v => y' = y ∧ y ∈ S a ∧ (v : ℝ) ≤ 2 ^ (-exponent a)) short hY ?_ fun a near => ?_
  · simp only [exponent, le_two_rpow_iff (Nat.mul_pos three_pos (pos _))]
    exact .of_pdec (by polytime)
  have hE : (0 : ℝ) < E a := Nat.cast_pos.2 (pos a)
  have total : #(S a) * (2 : ℝ) ^ (-exponent a) = 2 ^ (Real.logb 2 #(S a) - exponent a) := by
    rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.two_rpow_logb (Nat.cast_pos.2 (card_pos.2 (nonempty a)))]
  have scaled : 3 * E a * exponent a = k a + 2 := by simp only [exponent]; push_cast; field_simp
  have inverse : (E a * (1 / E a) : ℝ) = 1 := by field_simp
  push_cast at near
  have le : Real.logb 2 #(S a) - exponent a ≤ 0 := le_of_mul_le_mul_left (by linarith [near.2]) hE
  have ge : -(1 / E a) ≤ Real.logb 2 #(S a) - exponent a := le_of_mul_le_mul_left (by linarith [near.1]) hE
  refine .uniform (nonempty a) (Real.rpow_nonneg zero_le_two _) ?_ ?_ <;> rw [total, Real.rpow_def_of_pos two_pos]
  · exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg one_le_two) le)
  · have := mul_le_mul_of_nonpos_right (Real.log_le_sub_one_of_pos two_pos) le
    linarith [Real.add_one_le_exp (Real.log 2 * (Real.logb 2 #(S a) - exponent a))]

/-! ## Both steps -/

variable {σ : α → Type} [∀ a, Coded (σ a)] {E : α → ℕ}

/-- The first step, with `B = 3 E` levels for each doubling of the number of choices. -/
theorem Draw.Tame.exists_first_step {Δ : (Σ a, σ a) → Draw} (tame : Tame (ext e σ) Δ) (short : Bounded e σ) (hE : PTime e E)
    (pos : ∀ a, 0 < E a) : ∃ (L : (Σ a, σ a) → ℕ) (W : Setup e)
      (D : ∀ s : Σ w, σ (W.input w), Law ((Δ (W.forget s)).X × Fin (L (W.forget s) + 1))), PTime (ext e σ) L ∧
      HasSampler (ext W.code fun w => σ (W.input w)) D (fun s => 1 / E (W.input s.1)) ∧
      ∀ s, Levelled (fun x => (3 * E (W.input s.1) : ℕ) * (Δ (W.forget s)).logChoices x) (D s) := by
  have hB : PTime (ext e σ) fun s => 3 * E s.1 := by ptime
  have below := (provableBelow_logb_card (S := fun x : Σ s, (Δ s).X => (Δ x.1).choices x.2) (.of_pdec tame.check)
    (tame.short.pull _ ptree_ext) (tame.read.pull _ ptree_ext) fun x => (Δ x.1).nonempty x.2).nat_mul hB.weaken
  obtain ⟨b, hb, le⟩ := below.small
  obtain ⟨L, hL, le'⟩ := exists_uniform_bound hb.pbound tame.domain.short
  obtain ⟨W, D, sampler⟩ := exists_levelled_sampler (f := fun s x => (3 * E s.1 : ℕ) * (Δ s).logChoices x) short
    tame.domain below
    ((tame.entropy.nat_mul hB).congr fun s => by simp only [Law.ex_const_mul, mul_neg, Draw.entropy]) hL hE.weaken
    (fun s x => ⟨mul_nonneg (Nat.cast_nonneg _) (Real.logb_natCast_nonneg one_le_two _),
      (le_abs_self _).trans ((le ⟨s, x⟩).trans (Nat.cast_le.2 (le' _)))⟩) fun s => pos s.1
  exact ⟨L, W, D, hL, sampler⟩

/-- Each step of the chain `step` is made of two steps that have certified samplers with error `1 / E`. Nothing is asked
of the second sampler after a result that the true first step cannot give, such as a wrong level. -/
structure TwoSamplers (e : α → Tree) (step : ∀ a, σ a → Law (σ a)) (E : α → ℕ) : Type 1 where
  Halfway : α → Type
  [coded : ∀ a, Coded (Halfway a)]
  short : Bounded e Halfway
  read : Recognized e Halfway
  first : ∀ a, σ a → Law (Halfway a)
  second : ∀ a, Halfway a → Law (σ a)
  together : ∀ a s, (first a s).bind (second a) = step a s
  sampler₁ : HasSampler (ext e σ) (fun s => first s.1 s.2) fun s => 1 / E s.1
  sampler₂ : HasSampler (ext e Halfway) (fun h => second h.1 h.2) (fun h => 1 / E h.1)
    fun h => ∃ s, h.2 ∈ (first h.1 s).support

/-- Halfway through a draw, Arthur holds the old state, `x` and its level. -/
def Draw.Tame.twoSamplers {Δ : (Σ a, σ a) → Draw} {out : ∀ s, (Δ s).X × (Δ s).Y → σ s.1} {L : (Σ a, σ a) → ℕ}
    {D : ∀ s, Law ((Δ s).X × Fin (L s + 1))} (tame : Tame (ext e σ) Δ) (short : Bounded e σ) (hσ : Recognized e σ)
    (hout : PTime (ext (ext e σ) fun s => (Δ s).X × (Δ s).Y) fun z => out z.1 z.2) (hE : PTime e E) (pos : ∀ a, 0 < E a)
    (hL : PTime (ext e σ) L) (sampler : HasSampler (ext e σ) D fun s => 1 / E s.1)
    (levelled : ∀ s, Levelled (fun x => (3 * E s.1 : ℕ) * (Δ s).logChoices x) (D s)) :
    TwoSamplers e (fun a s => (Δ ⟨a, s⟩).law.map (out ⟨a, s⟩)) E :=
  have results := tame.domain.prod_fin (hL.addNat (.const 1))
  { Halfway a := Σ s, (Δ ⟨a, s⟩).X × Fin (L ⟨a, s⟩ + 1)
    short := bounded_sigma short results.short
    read := hσ.sigma results.read
    first a s := (D ⟨a, s⟩).map fun z => ⟨s, z⟩
    second a h := (unifOn _ ((Δ ⟨a, h.1⟩).nonempty h.2.1)).map fun y => out ⟨a, h.1⟩ (h.2.1, y)
    together a s := by rw [Draw.law, ← (levelled ⟨a, s⟩).uniform]; rfl
    sampler₁ := sampler.map (γ := fun s => Σ s', (Δ ⟨s.1, s'⟩).X × Fin (L ⟨s.1, s'⟩ + 1)) (f := fun s z => ⟨s.2, z⟩)
      results.short results.read (by ptime)
    sampler₂ := by
      have result := ptree_ext_sigma (e := e) (β := σ) (δ := fun a s => (Δ ⟨a, s⟩).X × Fin (L ⟨a, s⟩ + 1))
      have state : PTree (ext e fun a => Σ s, (Δ ⟨a, s⟩).X × Fin (L ⟨a, s⟩ + 1)) fun h => ext e σ ⟨h.1, h.2.1⟩ := result.fst
      have shortY := tame.short.pull _ state
      have readY := tame.read.pull _ state
      have check := tame.check
      refine ((hasSampler_unifOn (fun h => (Δ ⟨h.1, h.2.1⟩).nonempty h.2.2.1) (k := fun h => h.2.2.2) shortY readY
        (by polytime) (by ptime) hE.weaken fun h => pos h.1).map (f := fun h y => out ⟨h.1, h.2.1⟩ (h.2.2.1, y)) shortY readY
        (by polytime)).mono ?_
      rintro ⟨a, _⟩
      dsimp only
      rintro ⟨s, h⟩
      obtain ⟨z, hz, rfl⟩ := Law.mem_support_map.1 h
      exact (levelled ⟨a, s⟩).near z hz }

/-- **Proposition 10.3.** After a setup, a draw is made of two steps with certified samplers, in every short state. -/
theorem Drawable.exists_twoSamplers {step : ∀ a, σ a → Law (σ a)} (h : Drawable (ext e σ) fun s => step s.1 s.2)
    (short : Bounded e σ) (hσ : Recognized e σ) (hE : PTime e E) (pos : ∀ a, 0 < E a) :
    ∃ W : Setup e, Nonempty (TwoSamplers W.code (fun w => step (W.input w)) fun w => E (W.input w)) := by
  obtain ⟨Δ, out, tame, hout, eq⟩ := h
  obtain rfl : step = fun a s => (Δ ⟨a, s⟩).law.map (out ⟨a, s⟩) := funext fun a => funext fun s => eq ⟨a, s⟩
  obtain ⟨L, W, D, hL, sampler, levelled⟩ := tame.exists_first_step short hE pos
  have reads := W.reads_forget σ
  exact ⟨W, ⟨(tame.pull _ reads).twoSamplers (out := fun s => out (W.forget s)) (short.pull _ W.reads) (hσ.pull _ W.reads)
    (hout.pull _ (reads.ext_map fun s => (Δ s).X × (Δ s).Y)) (hE.pull _ W.reads) (fun _ => pos _) (hL.pull _ reads) sampler
    levelled⟩⟩

end CollisionNP
