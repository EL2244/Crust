import ConcreteGap.Protocol.Compaction
import ConcreteGap.Extraction.Stage

/-!
# A stage of the protocol extracts

Fix the messages. The mask of a bucket then decides what was said about it, and some mask addresses any given row at any
given position. So a uniform sampler seed samples every symbol, apart from the excluded rows and the few positions that
are already known.
-/

noncomputable section
namespace ConcreteGap
open Complexity Finset Layout

/-- Every row and position is addressed by some visit. -/
theorem Layout.exists_visit (L : Layout) (j ρ : ℕ) (x z : Point L.a) : ∃ v : Fin (L.talkLength j) → F2,
    L.position (pad v) = z ∧ L.tile (pad v) = x ∧ L.Reaches j (pad v) (L.depth j) ∧
      L.column j (ρ / 2 ^ L.depth j) (pad v) = ρ := by
  let start := 2 * L.a + (L.label j).length
  let v : Talk := fun i => if i < L.a then pad z i else if i < 2 * L.a then pad x (i - L.a)
    else if i < start then (L.label j).getD (i - 2 * L.a) 0 else (ρ / 2 ^ (L.depth j - ((i - start) / 2 + 1)) : ℕ)
  have turn (X n) : L.turn j v X n = (ρ / 2 ^ (L.depth j - (n + 1)) : ℕ) := by
    have := X.toNat_le
    simp only [Layout.turn, v]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 5; omega
  have descend (n) (hn : n ≤ L.depth j) : L.descend j (ρ / 2 ^ L.depth j) v n = ρ / 2 ^ (L.depth j - n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Layout.descend, ih (by omega), turn, ZMod.val_natCast, show L.depth j - n = L.depth j - (n + 1) + 1 by omega,
        pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
  have same : L.SameUntil j (L.depth j) (pad fun i : Fin (L.talkLength j) => v i) v := fun i hi => pad_of_lt _ hi
  refine ⟨fun i => v i, same.position.trans (funext fun i => by simp [position, v]),
    same.tile.trans (funext fun i => by simp [tile, v, show L.a + i < 2 * L.a by omega]),
    (same.reaches le_rfl).2 ⟨fun l hl => ?_, fun i _ => by rw [turn, turn]⟩,
    (same.descend le_rfl).trans (by simp [descend])⟩
  simp only [reported, v]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem excess_map_of_bijective {α β : Type} [Fintype α] [Fintype β] (μ : Law α) {f : α → β} (hf : f.Bijective) (s : ℝ) :
    excess (μ.map f) s = excess μ s := by
  rw [excess, excess, ← hf.sum_comp]
  simp only [Law.mass_map_of_injective _ hf.1]

theorem stageError_nonneg (H : Hash) (θ : ℕ) (ν χ : ℚ) (T : ℕ) : 0 ≤ stageError H θ ν χ T :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num) (tailBound_nonneg ..)) (mul_nonneg (by norm_num) (tailBound_nonneg ..)))
    (by unfold Hash.error Hash.smallLoss Hash.crowding; positivity)

theorem unifOn_image {α β : Type} [DecidableEq β] {A : Finset α} (hA : A.Nonempty) {f : α → β} (hf : f.Injective) :
    unifOn (A.image f) (hA.image f) = (unifOn A hA).map f := Law.ext' fun φ => by
  rw [Law.ex_map, ex_unifOn, ex_unifOn, sum_image fun _ _ _ _ h => hf h, card_image_of_injective _ hf]

namespace Parameters
variable {p : Parameters} {j : ℕ}

theorem card_seed (j : ℕ) : Fintype.card (p.Seed j) = 2 ^ p.seedLength j := by simp [seedLength, pow_add]

theorem toSeed_bijective (j : ℕ) : Function.Bijective fun x : Fin (p.seedLength j) → F2 => p.toSeed j (pad x) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y same => funext fun i => ?_, by rw [card_seed]; simp⟩
  simp only [toSeed, Prod.mk.injEq, funext_iff] at same
  rw [← pad_val x, ← pad_val y]
  induction i using Fin.addCases with
  | left i => exact same.1 i
  | right i => induction i using Fin.addCases with
    | left i => exact same.2.1 i
    | right i => exact same.2.2 i

theorem toSeed_pad (j : ℕ) (x : ℕ → F2) : p.toSeed j (pad fun i : Fin (p.seedLength j) => x i) = p.toSeed j x := by
  simp only [toSeed, Prod.mk.injEq, funext_iff]
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> exact pad_of_lt _ (by rw [seedLength]; omega)

variable (p) in
/-- The hash function of stage `j` suits its array and the next seed. -/
structure HashFits (j : ℕ) : Prop where
  fieldF : (p.stage j).hash.F.IsField
  fieldV : (p.stage j).hash.V.IsField
  fits : (p.stage j).hash.Fits (p.arrayLength j) (p.seedLength (j + 1))

open Classical in
/-- Without overflow, the part of the array that is hashed determines the symbol of every successful bucket. -/
theorem symbolAt_eq_of_array_eq {m : p.Messages} {π} {c : Conversation} {t t' : p.Bit → F2} {β i : ℕ} (hash : p.HashFits j)
    (fine : ¬p.Overflows m j π) (hβ : β < p.buckets j) (success : p.Successful c j β (p.heard m j π β)) (hi : i < p.lam)
    (same : ∀ i < p.arrayLength j * (p.stage j).hash.F.degree,
      p.array c j (p.heard m j π) t i = p.array c j (p.heard m j π) t' i) :
    let v := p.heard m j π β
    p.symbolAt t (p.column j β v) (p.tile v) (p.position v) i = p.symbolAt t' (p.column j β v) (p.tile v) (p.position v) i := by
  let e := entry (p.stage j).μ (p.stage j).κ (fun β => p.Successful c j β (p.heard m j π β)) β
  have inside : e < p.windows j * 2 ^ (p.stage j).κ :=
    (Nat.add_lt_add_left (Nat.mod_lt _ (Nat.two_pow_pos _)) _).trans_le
      (Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ (window_lt hβ))
  have equal := same (i + e * p.lam) (by
    have := Nat.lt_mul_div_succ (p.windows j * 2 ^ (p.stage j).κ * p.lam) hash.fieldF.degree_pos
    rw [arrayLength]; nlinarith)
  have read (symbol) := compact_entry (μ := (p.stage j).μ) (κ := (p.stage j).κ)
    (successful := fun β => p.Successful c j β (p.heard m j π β)) symbol hβ success hi
    (not_lt.1 fun many => fine ⟨_, window_lt hβ, many.trans_le (card_le_card fun γ hγ => by
      simp only [mem_filter] at hγ ⊢; exact ⟨hγ.1, hγ.2.1, hγ.2.2.2.1⟩)⟩)
  rwa [array, array, read, read] at equal

open Classical in
/-- **A stage extracts** from any source with enough entropy outside the excluded rows. -/
theorem extracts (valid : p.Valid) (hj : j < p.K) (masks : p.MasksFit j) (hash : p.HashFits j) {ν χ : ℚ} {loss : ℝ}
    (χ0 : 0 < χ) (shows : ShowsEntropy (p.code.symbol (lam := p.lam) (a := p.a)) (p.hullSize (p.word j) j) χ loss)
    (a : ℕ) (m : p.Messages) :
    (p.chain m).Extracts j (1 / 2 ^ a) (ν * χ * 2 ^ p.talkLength j + loss * (p.columns * 2 ^ p.a) + 120)
      (stageError (p.stage j).hash (p.stage j).θ ν χ ((p.stage j).hash.threshold (p.seedLength (j + 1)) a) + 1 / 2 ^ 60 +
        p.overflowError j + 1 / 2 ^ 60) := by
  let V := p.code.symbol (lam := p.lam) (a := p.a)
  let rows := Equiv.curry (Fin p.columns × Point p.a) (Fin p.lam × Fin p.code.blockLength) F2
  generalize hε : (stageError _ _ ν χ _ + 1 / 2 ^ 60 + p.overflowError j : ℝ) = ε
  have overflow := masks.pr_overflows_le hj m
  have nonneg : 0 ≤ ε := hε ▸ add_nonneg (add_nonneg (by exact_mod_cast stageError_nonneg ..) (by positivity))
    ((Law.pr_nonneg _ _).trans overflow)
  refine ⟨fun t => ε + if Exceptional V (rows t) then 1 else 0, fun t => by dsimp only; split_ifs <;> linarith, ?_,
    fun σ t A hA large fixed => ?_⟩
  · rw [Law.ex_add, Law.ex_const, ← Law.pr_eq, pr_unif_equiv rows]
    exact add_le_add le_rfl (pr_exceptional_le (V := V))
  generalize (p.chain m).state j σ t = c at fixed
  let take (β : Fin (p.buckets j)) (mask) : Option ((Fin p.columns × Point p.a) × Point p.a) :=
    let v := pad (sent m hj β + mask)
    if p.Successful c j β v
    then some ((⟨p.column j β v, by simpa [column] using valid.descend_lt hj β.2 le_rfl v⟩, p.tile v), p.position v) else none
  have takes (β mask ρ z) : take β mask = some (ρ, z) ↔ let v := pad (sent m hj β + mask)
      p.Successful c j β v ∧ (p.column j β v = ρ.1 ∧ p.tile v = ρ.2) ∧ p.position v = z := by
    simp [take, Prod.ext_iff, Fin.ext_iff]
  have sampler : IsSampler (p.stage j).θ (p.hullSize (p.word j) j) (p.maskTable j) take (A.image rows) := by
    refine ⟨masks.independent hj, fun β x β' x' ρ z z' h h' => Fin.ext ?_, fun ρ => ?_⟩
    · have same := ((takes ..).1 h).2.1.1.trans ((takes ..).1 h').2.1.1.symm
      exact column_div.symm.trans ((congrArg (· / 2 ^ p.depth j) same).trans column_div)
    by_cases excluded : p.Excluded c j ρ.1 ρ.2
    · simp only [forall_mem_image]
      exact .inl fun t₁ h₁ t₂ h₂ => funext fun i =>
        (fixed t₁ h₁ (ρ, i) (by simpa using excluded)).trans (fixed t₂ h₂ (ρ, i) (by simpa using excluded)).symm
    let β : Fin (p.buckets j) := ⟨_, valid.div_lt_buckets hj ρ.1.2⟩
    refine .inr ⟨((p.known c (p.word j) β j).map Prod.fst).toFinset,
      (List.toFinset_card_le _).trans (by simpa using p.length_known_le c _ β j), fun z new => ?_⟩
    obtain ⟨v, position, tile, reaches, column⟩ := p.exists_visit j ρ.1 ρ.2 z
    refine ⟨β, v - sent m hj β, (takes ..).2 ?_⟩
    rw [add_sub_cancel]
    exact ⟨successful_of_not_excluded reaches (by rwa [column, tile]) fun w hw same =>
      new (List.mem_toFinset.2 (List.mem_map.2 ⟨w, hw, same.trans position⟩)), ⟨column, tile⟩, position⟩
  have extracts := stage_extracts (ν := ν) sampler χ0 shows (hA.image rows)
    (by simpa [card_image_of_injective _ rows.injective] using large) hash.fieldF hash.fieldV hash.fits a
    (fun π t => p.array c j (p.heard m j π) (rows.symm t)) (p.Overflows m j) fun π fine t₁ t₂ same β ρ z taken => by
      obtain ⟨success, ⟨column, tile⟩, position⟩ := (takes ..).1 taken
      rw [← heard_eq] at success column tile position
      funext i
      simpa [column, tile, position, symbolAt, rows] using symbolAt_eq_of_array_eq hash fine β.2 success i.2 same
  rw [unifOn_image hA rows.injective] at extracts
  rw [Law.ex_add, Law.ex_const, ← Law.pr_eq, ← hε]
  refine le_of_eq_of_le (Law.ex_congr _ fun π => ?_) (extracts.trans (by rw [Law.pr_map]; linarith))
  have seeds (f : (ℕ → F2) → ℝ) : (unif (Fin (p.hashLength j) → F2)).ex (fun h => f (pad h)) =
      (unif (Fin (p.stage j).hash.seedLength → F2)).ex fun h => f (pad h) := by
    rw [show p.hashLength j = (p.stage j).hash.seedLength from ite_eq_left hj]
  simp only [← excess_map_of_bijective _ (toSeed_bijective (p := p) (j + 1)), Law.map_map, toSeed_pad, Equiv.symm_apply_apply]
  rw [card_seed]
  push_cast
  exact seeds fun h => excess ((unifOn A hA).map fun t =>
    p.toSeed (j + 1) ((p.stage j).hash.apply (p.arrayLength j) h (p.array c j (p.heard m j π) t))) _

end Parameters
end ConcreteGap
