import Standards.Fips204.Lemmas.Limits
import Theorems.Fips204.Numbers
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.FinEnum

/-! Appendix C: the formulas behind Table 3 are the probabilities that the bounded loops exceed their limits, if
the bytes that they read are independent and uniform. -/
namespace Standards.Fips204

/-- The fraction of the strings of length `n` over `Ω` that have the property `p`. -/
noncomputable def chance {Ω : Type} (p : List Ω → Prop) (n : ℕ) : ℚ :=
  Nat.card {s : Fin n → Ω // p (.ofFn s)} / Nat.card Ω ^ n

section
variable {Ω : Type} [Fintype Ω] (p : List Ω → Prop)

omit [Fintype Ω] in
private theorem chance_zero : (p [] → chance p 0 = 1) ∧ (¬p [] → chance p 0 = 0) := by
  constructor <;> simp +contextual [chance]

private theorem chance_succ (n : ℕ) : chance p (n + 1) = (∑ ω, chance (fun l => p (ω :: l)) n) / Nat.card Ω := by
  have : {s : Fin (n + 1) → Ω // p (.ofFn s)} ≃ Σ ω, {s : Fin n → Ω // p (ω :: .ofFn s)} :=
    ((Fin.consEquiv fun _ => Ω).symm.subtypeEquiv fun s => by simp [List.ofFn_succ, Fin.consEquiv, Fin.tail_def]).trans
      (Equiv.subtypeProdEquivSigmaSubtype fun ω (s : Fin n → Ω) => p (ω :: .ofFn s))
  simp only [chance, Nat.card_congr this, Nat.card_sigma, ← Finset.sum_div, div_div, pow_succ, Nat.cast_sum]

/-- The mean of a quantity that takes one value on `good` and another elsewhere. -/
private theorem mean (good : Ω → Prop) [DecidablePred good] {g : ℕ} (h : (Finset.univ.filter good).card = g) (x y : ℚ)
    [Nonempty Ω] : (∑ ω, if good ω then x else y) / Nat.card Ω = g / Nat.card Ω * x + (1 - g / Nat.card Ω) * y := by
  have := Finset.card_filter_add_card_filter_not (s := Finset.univ) good
  have pos : (Fintype.card Ω : ℚ) ≠ 0 := by simp
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, h, Nat.card_eq_fintype_card,
    show (Finset.univ.filter (¬good ·)).card = Fintype.card Ω - g by rw [← Finset.card_univ]; omega,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub (by rw [← Finset.card_univ]; omega)]
  field_simp
end

private def below (θ : ℚ) (m n : ℕ) : ℚ := ∑ i ∈ Finset.range m, n.choose i * θ ^ i * (1 - θ) ^ (n - i)

private theorem below_zero (θ m) : below θ m 0 = if 0 < m then 1 else 0 := by
  cases m <;> simp [below, Finset.sum_range_succ']

private theorem below_succ (θ m n) : below θ m (n + 1) = θ * below θ (m - 1) n + (1 - θ) * below θ m n := by
  obtain _ | m := m
  · simp [below]
  simp only [below, Finset.sum_range_succ', Nat.add_sub_cancel, mul_add, Finset.mul_sum, ← add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
    by_cases h : i < n
    · rw [show n - i = n - (i + 1) + 1 by omega]; push_cast; ring
    · rw [Nat.choose_eq_zero_of_lt (show n < i + 1 by omega)]; push_cast; ring
  · simp [pow_succ']

private theorem card_byte : Nat.card Byte = 256 := by simp [FinEnum.card_eq_fintypeCard.symm]

/-- If one draw acts as `r` trials, then `n` draws act as `r * n` trials. -/
private theorem trials {Ω α : Type} [Fintype Ω] (c : Ω → List (Option α)) (θ : ℚ) (r : ℕ)
    (step : ∀ m n, (∑ ω, below θ (m - ((c ω).filterMap id).length) n) / Nat.card Ω = below θ m (n + r)) (n m : ℕ) :
    chance (fun l => ((l.flatMap c).filterMap id).length < m) n = below θ m (r * n) := by
  induction n generalizing m with
  | zero => rw [mul_zero, below_zero]; split <;> simp [chance_zero, *]
  | succ n ih =>
    simp only [chance_succ, List.flatMap_cons, List.filterMap_append, List.length_append, ← Nat.lt_sub_iff_add_lt', ih,
      step, Nat.mul_succ]

private theorem exceeds {α : Type} {c : ℕ → List (Option α)} {W : IfEnds (Vector α 256)}
    (h : ∀ a, W = some a ↔ ∃ t, a.toList <+: accepted c t) (t : ℕ) :
    (if (accepted c t).length < 256 then none else W) = none ↔ (accepted c t).length < 256 := by
  split
  · simpa
  · simpa [(h (first 256 (accepted c t))).2 ⟨t, List.take_prefix ..⟩] using by omega

set_option linter.constructorNameAsVariable false in
private theorem count_triples : (Finset.univ.filter fun C : Byte × Byte × Byte =>
    (CoeffFromThreeBytes C.1 C.2.1 C.2.2).isSome).card = q * 2 := by
  rw [show q * 2 = (Finset.range q ×ˢ Finset.range 2).card by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]]
  refine Finset.card_nbij' (fun C => (natOfBytesLE [C.1, C.2.1, C.2.2] % 2 ^ 23, C.2.2.toNat / 128))
    (fun x => (.ofNat 8 x.1, .ofNat 8 (x.1 / 2 ^ 8), .ofNat 8 (x.1 / 2 ^ 16 + 128 * x.2))) ?_ ?_ ?_ ?_
  all_goals
    intro x h
    simp only [Option.isSome_iff_exists, CoeffFromThreeBytes_eq_some, Fin.exists_iff, natOfBytesLE, List.foldr,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, Prod.ext_iff,
      ← BitVec.toNat_inj, BitVec.toNat_ofNat, true_and, exists_prop, exists_eq_right', q] at *
    omega

/-- The limit of Algorithm 30 is exceeded on a set of strings of triples of bytes, whose share is `fewer`. -/
theorem RejNTTPoly.exceeds (limit : ℕ) : ∃ p : List (Byte × Byte × Byte) → Prop,
    chance p limit = fewer (q / 2 ^ 23) limit ∧ ∀ [Fips202.Functions] (ρ : 𝔹 34), bounded limit ρ = none ↔
      p ((List.range limit).map fun t => (stream G ρ (3 * t), stream G ρ (3 * t + 1), stream G ρ (3 * t + 2))) := by
  refine ⟨_, (trials (fun C => [CoeffFromThreeBytes C.1 C.2.1 C.2.2]) _ 1 (fun m n => ?_) limit 256).trans
    (by rw [one_mul]; rfl), fun ρ => ?_⟩
  · have (o : Option (Z q)) : below (q / 2 ^ 23) (m - ([o].filterMap id).length) n =
        if o.isSome then below (q / 2 ^ 23) (m - 1) n else below (q / 2 ^ 23) m n := by cases o <;> rfl
    simp only [this]
    rw [mean _ count_triples, below_succ, Nat.card_prod, Nat.card_prod, card_byte]; push_cast; ring
  · rw [bounded_eq, Fips204.exceeds (RejNTTPoly_eq_some ρ), List.flatMap_map]; rfl

variable [P : ParameterSet]

/-- The limit of Algorithm 31 is exceeded on a set of strings of bytes, whose share is `fewer` for twice as many
trials. -/
theorem RejBoundedPoly.exceeds (limit : ℕ) : ∃ p : Bytes → Prop,
    chance p limit = fewer (if η = 2 then 15 / 16 else 9 / 16) (2 * limit) ∧
      ∀ [Fips202.Functions] (ρ : 𝔹 66), bounded limit ρ = none ↔ p (H ρ limit) := by
  refine ⟨_, trials (fun z => [CoeffFromHalfByte (z.toNat mod 16), CoeffFromHalfByte ⟨z.toNat / 16, by omega⟩]) _ 2
    (fun m n => ?_) limit 256, fun ρ => ?_⟩
  · obtain ⟨g, hg, half⟩ : ∃ g : ℕ, (if η = 2 then 15 / 16 else 9 / 16 : ℚ) = g / 16 ∧ (g = 15 ∨ g = 9) ∧
        ∀ b, (CoeffFromHalfByte b).isSome = decide (b.val < g) := by
      rcases P.range.2.2.2.2.1 with h | h
      · exact ⟨15, by simp [h], by simp, fun b => by simp [CoeffFromHalfByte, h, Fin.lt_def]; split <;> simp [*]⟩
      · exact ⟨9, by simp [h], by simp, fun b => by simp [CoeffFromHalfByte, h, Fin.lt_def]; split <;> simp [*]⟩
    have len (a b : Option (Range (-η) η)) : ([a, b].filterMap id).length = a.isSome.toNat + b.isSome.toNat := by
      cases a <;> cases b <;> rfl
    have split (f : ℕ → ℕ → ℚ) : ∑ z : Byte, f (z.toNat % 16) (z.toNat / 16) =
        ∑ a ∈ Finset.range 16, ∑ b ∈ Finset.range 16, f a b := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij' (fun z => (z.toNat % 16, z.toNat / 16)) (fun x => .ofNat 8 (x.1 + 16 * x.2)) ?_ ?_ ?_ ?_ ?_
      all_goals
        intro x h
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, Prod.ext_iff, ← BitVec.toNat_inj,
          BitVec.toNat_ofNat] at *
      all_goals omega
    have low (z : Byte) : (z.toNat mod 16).val = z.toNat % 16 := by simp only [val_mod]; omega
    simp only [len, half.2, low, hg, card_byte, below_succ, Nat.sub_sub,
      split fun a b => below (g / 16) (m - ((decide (a < g)).toNat + (decide (b < g)).toNat)) n]
    rcases half.1 with rfl | rfl <;> simp [Finset.sum_range_succ] <;> ring
  · rw [bounded_eq, Fips204.exceeds (RejBoundedPoly_eq_some ρ), show (H ρ limit).toList =
      (List.range limit).map (stream H ρ) from List.ext_getElem (by simp) (by simp [Extendable.getElem]),
      List.flatMap_map]; rfl

omit P in
private theorem count_le (i : ℕ) (h : i < 256) : (Finset.univ.filter fun j : Byte => j.toNat ≤ i).card = i + 1 := by
  rw [← Finset.card_range (i + 1)]
  refine Finset.card_nbij' (·.toNat) (.ofNat 8) ?_ ?_ ?_ ?_ <;> intro x h <;> simp at * <;> omega

omit P in
/-- The share of the strings whose bytes all exceed `i`, so that the loop at step 8 of Algorithm 29 goes on. -/
theorem SampleInBall.while_exceeds (i : ℕ) (h : i < 256) (n : ℕ) :
    chance (fun l : Bytes => ∀ j ∈ l, i < j.toNat) n = ((255 - i) / 256) ^ n := by
  induction n with
  | zero => simp [chance_zero]
  | succ n ih =>
    have (j : Byte) : chance (fun l : Bytes => ∀ j' ∈ j :: l, i < j'.toNat) n =
        if j.toNat ≤ i then 0 else ((255 - i) / 256 : ℚ) ^ n := by
      split
      · simp [chance, show ¬i < j.toNat by omega]
      · simp [← ih, show i < j.toNat by omega]
    simp only [chance_succ, this]
    rw [mean _ (count_le i h), card_byte]; push_cast; ring

/-- The limit on the bytes of Algorithm 29 is exceeded on a set of strings, whose share is `P(n, τ)`. -/
theorem SampleInBall.exceeds (pos : 0 < τ) (n : ℕ) : ∃ p : Bytes → Prop, chance p (n - 8) = more n τ ∧
    ∀ [Fips202.Functions] (ρ : 𝔹 (lam / 4)), bounded n ρ = none ↔ p ((H ρ n).toList.drop 8) := by
  let next (i : ℕ) (j : Byte) := if i < 256 ∧ j.toNat ≤ i then i + 1 else i
  have done (l : Bytes) : l.foldl next 256 = 256 := by induction l <;> simp_all [next]
  have share (m r) (hr : 0 < r ∧ r ≤ 64) : chance (·.foldl next (256 - r) < 256) m = more (m + 8) r := by
    induction m generalizing r with
    | zero => exact (chance_zero _).1 (by simp; omega)
    | succ m ih =>
      have (j : Byte) : chance (fun l => (j :: l).foldl next (256 - r) < 256) m =
          if j.toNat ≤ 256 - r then (if r ≤ 1 then 0 else more (m + 8) (r - 1)) else more (m + 8) r := by
        rw [← ih r hr]
        simp only [List.foldl_cons, next, show 256 - r < 256 by omega, true_and]
        split_ifs
        · simp [show 256 - r + 1 = 256 by omega, chance, done, next]
        · rw [← ih _ (by omega), show 256 - r + 1 = 256 - (r - 1) by omega]
        · rfl
      rw [show m + 1 + 8 = m + 8 + 1 from rfl, more, if_no (by omega)]
      simp only [chance_succ, this]
      rw [mean _ (count_le (256 - r) (by omega)), card_byte]
      split
      · obtain rfl : r = 1 := by omega
        simp
      · rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
  refine ⟨(·.foldl next (256 - τ) < 256), ?_, fun ρ => ?_⟩
  · rw [share _ _ ⟨pos, P.range.1⟩]
    by_cases h : n ≤ 8
    · rw [Nat.sub_eq_zero_of_le h]; cases n <;> simp [more, h]
    · rw [Nat.sub_add_cancel (by omega)]
  · beta_reduce
    rw [List.foldl_hom (·.2) (g₁ := place (BytesToBits (H ρ 8))) (init := (0, 256 - τ)) fun s j => by
      unfold place next; split <;> rfl]
    simp [bounded]

end Standards.Fips204
