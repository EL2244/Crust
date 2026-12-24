import ConstantNoise.Decoding.FirstPhase
import ConstantNoise.Decoding.Lightest

/-!
# The second phase

The solver scores all patterns and takes the best one. Each cell is cut into 24 chunks of 172 rows. The solver then goes
through all choices of the cells of three cancelling pairs, and of a chunk for 24 of the hidden rows. The group and
these chunks form the set T of an iteration, and the guesses and the other three cells are its four lists. One of the
choices is right, so the iterations need no randomness. The output is the lightest solution that is found.
-/

noncomputable section
namespace ConstantNoise.Decoding
open Complexity Finset
variable {g J m N M d s z cap : ℕ}

/-! ## The best pattern -/

/-- Any function can be written into the text as a table. -/
theorem readsOnly_table {α β : Type} [Bits α] [Faithful α] [Nonempty α] [Bits β] (f : α → β) {a b : ℕ} (ha : len α ≤ a)
    (hb : len β ≤ b) : ReadsOnly (fun (_ : Unit) x => .pure (f x)) ⟨a + b + 3, 2 ^ a * (b + 2) + 1, b, 1⟩ :=
  (Routine.decisionTree f).mono ⟨by dsimp only; omega,
    Nat.succ_le_succ (Nat.mul_le_mul (Nat.pow_le_pow_right Nat.two_pos ha) (Nat.add_le_add_right hb 2)), hb, le_rfl⟩

/-- Scoring all the patterns takes 4% of the solver's time. -/
theorem readsOnly_bestPattern {count : ℕ} [Nonempty (Fin count)] (pattern : Fin count → Str d) (few : count ≤ 3 * 2 ^ 130)
    (hd : d = 332) (hcap : cap = 126 * 10 ^ 9) :
    ReadsOnly (fun (_ : Unit) (heads : Fin cap → Equation d) =>
      .pure (argmaxIn univ univ_nonempty fun i => agreement heads (pattern i))) ⟨381 * 10 ^ 51, 2 ^ 142, 2 ^ 48, 2 ^ 48⟩ := by
  have short : len (Fin count) ≤ 132 := len_fin_le (by omega)
  have score := ((readsOnly_table pattern short (b := 332) (by rw [len_bits, Fintype.card_fin, hd])).comp_proj
    fun p : (Fin cap → Equation d) × Fin count => p.2).map
      ((hasCirc_agreement d cap 37).comp_proj (f := fun p => (p.1.1, p.2)) (by is_proj))
  refine (ReadsOnly.argmaxIn (w := 132) (score := fun _ p => agreement p.1 (pattern p.2)) score
    (fun _ _ => (card_le_univ _).trans_lt (by rw [Fintype.card_fin]; omega)) univ_nonempty (by rw [card_fin]; omega)
    (by decide)).mono ?_
  count_costs
  rw [card_fin, hd, hcap]
  exact ⟨(Nat.mul_le_mul (show _ ≤ 3 * 2 ^ 130 + 2 by omega) (show _ ≤ 932 * 10 ^ 11 by omega)).trans (by norm_num), by omega⟩

/-- The patterns are numbered, and the solver finds the number of the one that agrees with the most heads. -/
theorem exists_bestPattern (hd : d = 332) (hcap : cap = 126 * 10 ^ 9) :
    ∃ count ≤ 3 * 2 ^ 130, ∃ (pattern : Fin count → Str d) (best : (Fin cap → Equation d) → Fin count),
      ReadsOnly (fun (_ : Unit) heads => .pure (best heads)) ⟨381 * 10 ^ 51, 2 ^ 142, 2 ^ 48, 2 ^ 48⟩ ∧
      ∀ heads, ∀ v ∈ patterns d 27, (∀ u ∈ patterns d 27, u ≠ v → agreement heads u < agreement heads v) →
        pattern (best heads) = v := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨count, few, ⟨number⟩⟩ : ∃ count ≤ 3 * 2 ^ 130, Nonempty (Fin count ≃ patterns d 27) :=
    ⟨_, hd ▸ few_patterns, ⟨(patterns d 27).equivFin.symm⟩⟩
  have : Nonempty (Fin count) := ⟨number.symm ⟨_, marks_mem_patterns 0⟩⟩
  refine ⟨count, few, fun i => number i, _, readsOnly_bestPattern (fun i => number i) few hd hcap, fun heads v mem highest => ?_⟩
  by_contra other
  have := le_argmaxIn univ_nonempty (fun i => agreement heads (number i)) (mem_univ (number.symm ⟨v, mem⟩))
  rw [number.apply_symm_apply] at this
  exact absurd (highest _ (number _).2 other) (not_lt.2 this)

/-! ## The lists of the iterations -/

/-- The lists of an iteration. Here `row` gives the inner row with a given cell, chunk and position. -/
def listsFor (row : Fin d × Fin s × Fin z → Fin m) (ρ : Role g J m → Fin N) (cells : Fin (24 + 3) → Fin d)
    (chunks : Fin 24 → Fin s) : Lists ((Fin g ⊕ Unit) ⊕ Fin 24 × Fin z) (Fin J) (Fin s × Fin z) N :=
  (Sum.elim (fun i => ρ (i.map id .inl)) fun p => ρ (.inr (inner (row (cells (p.1.castAdd 3), chunks p.1, p.2)))),
    fun j => ρ (.inr (guess j)), fun t q => ρ (.inr (inner (row (cells (t.natAdd 24), q)))))

/-- With the right cells and chunks, the iteration covers the hidden rows. -/
theorem listsFor_covers {place : Fin m → Fin d × Fin s × Fin z} {row : _ → Fin m} (inverse : ∀ i, row (place i) = i)
    {x : Str N} {ρ : Role g J m → Fin N} (hρ : ρ.Bijective) {j : Fin J} {hidden : Fin (24 + 3) → Fin m}
    (guessed : (fun j => x (ρ (.inr (guess j)))) = Pi.single j 1) (inside : (fun i => x (ρ (.inr (inner i)))) = marks hidden) :
    ∃ p, (listsFor row ρ (fun i => (place (hidden i)).1) fun i => (place (hidden (i.castAdd 3))).2.1).vector p = x := by
  let special (t : Fin 3) := (place (hidden (t.natAdd 24))).2
  refine ⟨(((j, special 0), special 1, special 2),
    Sum.elim (fun i => x (ρ (i.map id .inl))) fun p => if p.2 = (place (hidden (p.1.castAdd 3))).2.2 then 1 else 0), ?_⟩
  have expand : x = ∑ i, x (ρ (.inl i)) • (Pi.single (ρ (.inl i)) 1 : Str N) +
      combine (fun p => x (ρ (.inr p))) fun p => Pi.single (ρ (.inr p)) 1 := by
    rw [combine_eq_sum, ← Fintype.sum_sum_type fun r => x (ρ r) • (Pi.single (ρ r) 1 : Str N),
      hρ.sum_comp fun i => x i • (Pi.single i 1 : Str N)]
    funext i
    simp [Pi.single_apply]
  refine Eq.trans ?_ expand.symm
  rw [combine_place, guessed, inside, single_combine, marks_combine, Fin.sum_univ_add, Fin.sum_univ_three]
  simp only [Lists.vector, Lists.four, solutionWith, Four.vector, listsFor, combine_eq_sum, special, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, ite_smul, one_smul, zero_smul, sum_ite_eq',
    mem_univ, ite_true, Prod.mk.eta, inverse, univ_unique, sum_singleton, id]
  abel

theorem computes_listsFor [NeZero N] (row : Fin d × Fin s × Fin z → Fin m) (hN : N ≤ 2 ^ 21) (hd : d = 332) (hs : s = 24)
    (hz : z = 172) :
    Computes (fun p : (Role g J m → Fin N) × (Fin (24 + 3) → Fin d) × (Fin 24 → Fin s) => listsFor row p.1 p.2.1 p.2.2)
      (10 ^ 9) := by
  let X := (Role g J m → Fin N) × (Fin (24 + 3) → Fin d) × (Fin 24 → Fin s)
  have chunks := Computes.lookups.comp_proj (g := fun p : X => (fun q => p.1 (.inr (inner (row q))),
    fun i : Fin 24 × Fin z => (p.2.1 (i.1.castAdd 3), p.2.2 i.1, i.2))) (by is_proj)
  have cells := Computes.lookups.comp_proj (g := fun p : X => (fun q => p.1 (.inr (inner (row q))),
    fun i : Fin 3 × Fin s × Fin z => (p.2.1 (i.1.natAdd 24), i.2))) (by is_proj)
  refine ((chunks.prodMk cells).map_proj (g := fun p => (Sum.elim (fun i : Fin g ⊕ Unit => p.1.1 (i.map id .inl)) p.2.1,
    fun j => p.1.1 (.inr (guess j)), fun t q => p.2.2 (t, q))) (by is_proj)).mono ?_
  have := len_fin_le hN
  have := len_fin_le (m := d) (b := 9) (by omega)
  have := len_fin_le (m := s) (b := 5) (by omega)
  have := len_fin_le (m := z) (b := 8) (by omega)
  simp only [len_prod, Fintype.card_prod, Fintype.card_fin]
  generalize len (Fin d) = a, len (Fin s) = b, len (Fin z) = c at *
  rw [hd, hs, hz]
  omega

/-! ## The whole phase -/

/-- Two computations, one after the other. -/
theorem readsOnly_share {α β γ : Type} [Bits α] [Bits β] [Bits γ] {f : α → β} {g : α × β → γ} {c c' : Cost}
    (hf : ReadsOnly (fun (_ : Unit) a => .pure (f a)) c) (hg : ReadsOnly (fun (_ : Unit) p => .pure (g p)) c') :
    ReadsOnly (fun (_ : Unit) a => .pure (g (a, f a))) (c + c') := hf.bind hg

/-- The instance has 71 more columns than the set T has rows. This is enough to exclude false solutions. -/
theorem few_vectors {a b r : ℕ} (ha : a ≤ 2 ^ 51 * 2 ^ r) (hb : b ≤ 2 ^ r) (hM : M = r + 71) :
    (a / 2 ^ M + b / 2 ^ M : ℝ) ≤ 0.00001 := by
  rw [← add_div, hM, pow_add, div_le_iff₀ (by positivity)]
  have : (a + b : ℝ) ≤ 2 ^ 51 * 2 ^ r + 2 ^ r := mod_cast Nat.add_le_add ha hb
  linarith [show (0 : ℝ) < 2 ^ r by positivity]

/-- There are few vectors of weight at most 29. -/
theorem few_light (small : N ≤ 2 ^ 21) {r : ℕ} (large : 614 ≤ r) : #(patterns N 29) ≤ 2 ^ r := by
  rw [card_patterns]
  calc _ ≤ (2 ^ 21 + 1) ^ 29 := (Code.ballVolume_le_pow 2 N 29).trans (Nat.pow_le_pow_left (by omega) _)
    _ ≤ 2 ^ 614 := by norm_num
    _ ≤ 2 ^ r := Nat.pow_le_pow_right two_pos large

/-- **The second phase** finds the hidden rows if the first has located them, for all but a few matrices. -/
theorem exists_secondPhase [NeZero m] (place : Fin m ↪ Fin d × Fin s × Fin z) (hN : N = 1368000) (hM : M = 4520)
    (hg : g = 320) (hJ : J ≤ 20736) (hd : d = 332) (hs : s = 24) (hz : z = 172) (hcap : cap = 126 * 10 ^ 9) :
    ∃ finish : ((Fin N → Str M) × Str M) × (Role g J m → Fin N) × (Fin cap → Equation d) → Str N,
      Procedure (fun p => .pure (finish p)) ⟨75 * 10 ^ 52, 2 ^ 170, 2 ^ 50, 2 ^ 50⟩ ∧
      ∀ x ρ heads, hammingNorm x = 29 → Located (fun i => (place i).1) x ρ heads →
        ((unif (Fin N → Str M)).pr fun H => finish ((H, combine x H), ρ, heads) ≠ x) ≤ 0.00001 := by
  have : NeZero N := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  have : NeZero s := ⟨by omega⟩
  obtain ⟨row, inverse⟩ := place.injective.hasLeftInverse
  obtain ⟨count, few, pattern, best, scoring, reads⟩ := exists_bestPattern hd hcap
  obtain ⟨unfold, unfolds⟩ := exists_unfolding (Fin d) 27 3
  have sizeT : Fintype.card ((Fin g ⊕ Unit) ⊕ Fin 24 × Fin z) = 4449 := by simp [hg, hz]
  obtain ⟨find, finds, solving⟩ := computes_iteration (τ := Fin J) (κ := Fin s × Fin z) hN hM sizeT (by simpa using hJ)
    (by simp [hs, hz])
  -- The result of one iteration, for the number of a pattern and a choice of pairs and chunks.
  let X := ((Fin N → Str M) × Str M) × (Role g J m → Fin N) × (Fin cap → Equation d)
  let Y := (X × Fin count) × (Fin 3 → Fin d) × (Fin 24 → Fin s)
  let result (p : Y) := iteration find p.1.1.1.1 p.1.1.1.2 (listsFor row p.1.1.2.1 (unfold (pattern p.1.2, p.2.1)) p.2.2)
  refine ⟨fun p => lightest p.1.1 p.1.2 fun c => result ((p, best p.2.2), c), ?cost, ?success⟩
  case cost =>
    have : Nonempty (Fin count) := ⟨best 0⟩
    have := len_fin_le (m := d) (b := 9) (by omega)
    have := len_fin_le (m := s) (b := 5) (by omega)
    have := len_fin_le (m := count) (b := 132) (by omega)
    have cells := (readsOnly_table (fun p : Fin count × (Fin 3 → Fin d) => unfold (pattern p.1, p.2)) (a := 159) (b := 243)
      (by rw [len_prod, len_fun, Fintype.card_fin]; omega) (by rw [len_fun, Fintype.card_fin]; omega)).comp_proj
        fun p : Y => (p.1.2, p.2.1)
    have lists := (computes_listsFor (g := g) (J := J) (N := N) row (by omega) hd hs hz).comp_proj
      (g := fun p : Y × (Fin 27 → Fin d) => (p.1.1.1.2.1, p.2, p.1.2.2)) (by is_proj)
    have iterating := solving.comp ((wires fun p : Y × (Fin 27 → Fin d) => p.1.1.1.1).computes.prodMk lists)
    have one := readsOnly_share cells iterating.samples.procedure.readsOnly
    have all := readsOnly_lightest (result := result) (fun p : X × Fin count => p.1.1) (by is_proj)
      (one.mono (by count_costs; norm_num)) hN hM
      (by rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]; simp only [Fintype.card_fin, hd, hs])
      (by rw [len_prod, len_fun, len_fun]; simp only [Fintype.card_fin]; omega)
    have both := readsOnly_share (scoring.comp_proj fun p : X => p.2.2) all
    refine ReadsOnly.procedure (both.mono ?_)
    count_costs
    norm_num
  case success =>
    rintro x ρ heads weight ⟨hρ, ⟨j, guessed⟩, hidden, inside, pairs, highest⟩
    have read := reads heads _ (marks_mem_patterns _) highest
    obtain ⟨cancelled, σ, cells⟩ := unfolds _ pairs
    have covers := listsFor_covers (hidden := fun i => hidden (σ i)) inverse hρ guessed
      (inside.trans (Equiv.sum_comp σ fun i => (Pi.single (hidden i) 1 : Str m)).symm)
    have bound := pr_lightest_ne_le finds covers (by omega) (fun H c => result ((((H, combine x H), ρ, heads), best heads), c))
      (cancelled, fun i => (place (hidden (σ (i.castAdd 3)))).2.1) fun H => by simp only [result, read, cells]
    rw [weight] at bound
    refine bound.trans (few_vectors (Nat.mul_le_mul_right _ ?_) (few_light (by omega) (by omega)) (by omega))
    simp only [Fintype.card_prod, Fintype.card_fin, hs, hz]
    omega

end ConstantNoise.Decoding
