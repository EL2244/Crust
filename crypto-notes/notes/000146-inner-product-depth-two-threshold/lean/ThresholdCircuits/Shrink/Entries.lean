import ThresholdCircuits.Shrink.Defs
import ThresholdCircuits.Formulas.Totals
import ThresholdCircuits.Regions.Tiles

/-!
# Shrinking the entries of tiles

The entry of a tile reads strings of varying lengths. If we store the lengths in cells as well, then it is one formula,
which can be shrunk. And if every entry is expanded, then so is the whole sum over all ways to lay the tiles.
-/

noncomputable section

namespace ThresholdCircuits

open Finset Counters Magnitude

section Strings

variable {Ω ι κ A : Type} [Inhabited A] {code : Code A} {cells : Ω → ι → ℕ} {s m ℓ : ℕ}

/-- The cells of an input, and the lengths and letters of some short strings. -/
def stringCells (code : Code A) (cells : Ω → ι → ℕ) (ℓ : ℕ) (p : Ω × (κ → Str A ℓ)) :
    ι ⊕ κ × Option (Fin ℓ × Fin code.length) → ℕ
  | .inl i => cells p.1 i
  | .inr (k, none) => (p.2 k).1.length
  | .inr (k, some (t, j)) => code.equiv ((p.2 k).1.getD t default) j

variable [Fintype κ]

/-- A function of short strings, extended by zero. -/
def onAllStrings (F : Ω × (κ → Str A ℓ) → ℤ) (ω : Ω) (z : κ → List A) : ℤ :=
  if h : ∀ k, (z k).length ≤ ℓ then F (ω, fun k => ⟨z k, h k⟩) else 0

/-- One formula serves for all short strings, since it can look up their lengths first. -/
theorem CheapOnStrings.cheap_stringCells {f : Ω → (κ → List A) → ℤ} (h : CheapOnStrings code cells s m f) (ℓ : ℕ) :
    Cheap (stringCells code cells ℓ) ((ℓ + 1) ^ Fintype.card κ * (Fintype.card κ * (ℓ + 1) + 1 + s) + 1)
      (Fintype.card κ + 1 + m) fun p => f p.1 fun k => (p.2 k).1 := by
  let letters (n : κ → ℕ) (k : κ) (p : Ω × (κ → Str A ℓ)) := List.ofFn fun t : Fin (n k) => (p.2 k).1.getD t default
  have known (n : κ → Fin (ℓ + 1)) : Cheap (stringCells code cells ℓ) s m fun p => f p.1 (letters (n ·) · p) :=
    h _ _ _ Prod.fst (letters (n ·)) (fun i => .inl ⟨.inl i, fun _ => rfl⟩) fun k =>
      ⟨n k, .ofFn fun t j => .inl ⟨.inr (k, some (⟨t, by omega⟩, j)), fun _ => rfl⟩⟩
  refine (Cheap.branch (cells := stringCells code cells ℓ) (fun k => .inr (k, none))
    (fun p k => Nat.lt_succ_of_le (p.2 k).2) (f := fun n p => f p.1 (letters n · p)) known).congr fun p => ?_
  exact congrArg _ (funext fun k => List.ext_getElem (by simp [letters, stringCells]) fun i hi _ => by
    simp [letters, hi])

/-- Conversely, a formula in these cells can read strings wherever they are stored. -/
theorem Cheap.onAllStrings {F : Ω × (κ → Str A ℓ) → ℤ} (h : Cheap (stringCells code cells ℓ) s m F) :
    CheapOnStrings code cells s m (onAllStrings F) := by
  intro Ω' ι' cells' φ z hφ hz
  choose n hz using hz
  by_cases hn : ∀ k, n k ≤ ℓ
  · have short (ω : Ω') (k : κ) : (z k ω).length ≤ ℓ := ((hz k).length ω).trans_le (hn k)
    refine (h.comp (fun ω => (φ ω, fun k => ⟨z k ω, short ω k⟩)) ?_).congr fun ω => dite_eq_left (short ω)
    rintro (i | ⟨k, _ | ⟨t, j⟩⟩)
    exacts [hφ i, .inr ⟨_, (hz k).length⟩, (hz k).getD _ _ _]
  · exact (Cheap.const 0 (by simp) h.one_le.1 h.one_le.2).congr fun ω =>
      dite_eq_right (by simpa only [(hz _).length] using hn)

/-- A formula that reads strings of at most `ℓ` letters shrinks like one that reads `x` cells. -/
theorem Rounds.Shrink.onStrings [Fintype ι] {R : Rounds} {p : Rates} {δ x : ℕ} (h : R.Shrink p δ)
    {f : Ω → (κ → List A) → ℤ} (cheap : CheapOnStrings code cells s m f)
    (short : ∀ ω z, f ω z ≠ 0 → ∀ k, (z k).length ≤ ℓ) (small : ∀ ω i, cells ω i < mag (2 * δ))
    (hℓ : ℓ < mag (2 * δ)) (base : code.base ≤ mag (2 * δ)) (pos : 0 < code.length)
    (size : (ℓ + 1) ^ Fintype.card κ * (Fintype.card κ * (ℓ + 1) + 1 + s) + 1 ≤ mag (2 * δ))
    (hx : Fintype.card ι + 2 * (Fintype.card κ + 1) * ((ℓ + 1) * code.length) ≤ x) (fits : m + x ≤ 2 ^ p.degree) :
    ExpandsInto R.count (fun q : Ω × _ => f q.1 q.2) 1 (mag (δ + p.rounds)) fun c F =>
      c.Bounded (mag (δ + p.rounds)) ∧ (∀ ω z, F (ω, z) ≠ 0 → ∀ k, (z k).length ≤ ℓ) ∧
      ∃ m', CheapOnStrings code cells (mag (2 * (δ + p.growth))) m' (fun ω z => F (ω, z)) ∧
        m' ≤ 2 ^ (p.blowup + p.degree) ∧ m' ≤ m / 2 ^ p.gain + 2 ^ p.overhead * x + R.excess c := by
  have card : Fintype.card κ + 1 + Fintype.card (ι ⊕ κ × Option (Fin ℓ × Fin code.length)) + 1 ≤ x := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    linarith only [hx, Nat.mul_le_mul_left (Fintype.card κ + 1) pos,
      Nat.zero_le ((Fintype.card κ + 2) * (ℓ * code.length))]
  have small' (q : Ω × (κ → Str A ℓ)) : ∀ i, stringCells code cells ℓ q i < mag (2 * δ) := by
    rintro (i | ⟨k, _ | ⟨t, j⟩⟩)
    exacts [small _ i, (q.2 k).2.trans_lt hℓ, (Fin.isLt _).trans_le base]
  obtain ⟨T, _, c, F, few, expands, terms⟩ :=
    h.simplifies small' ((cheap.cheap_stringCells ℓ).mono size le_rfl) (by omega)
  refine ⟨T, _, c, fun o q => onAllStrings (F o) q.1 q.2, few, fun q => ?_, fun o => ?_⟩
  · by_cases hq : ∀ k, (q.2 k).length ≤ ℓ
    · simpa only [onAllStrings, dite_eq_left hq] using expands (q.1, fun k => ⟨q.2 k, hq k⟩)
    · exact .zero zero_le_one (not_imp_comm.1 (short _ _) hq) fun _ => dite_eq_right hq
  obtain ⟨bounded, m', cheap, worst, target⟩ := terms o
  generalize Fintype.card (ι ⊕ κ × Option (Fin ℓ × Fin code.length)) = y at card worst target
  refine ⟨bounded, fun ω z ne => not_not.1 fun h => ne (dite_eq_right h), m', cheap.onAllStrings,
    worst.trans (mul_le_two_pow (y := p.degree) le_rfl (by omega)), ?_⟩
  -- Looking up the lengths has cost a little degree, which we count as overhead.
  have lengths : ((Fintype.card κ + 1) / 2 ^ p.gain : ℝ) ≤ 2 ^ p.overhead * (Fintype.card κ + 1) :=
    (div_le_self (by positivity) (one_le_pow₀ one_le_two)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two))
  have all := (Nat.cast_le (α := ℝ)).2 (Nat.mul_le_mul_left (2 ^ p.overhead) card)
  push_cast at target all
  rw [add_div] at target
  linarith only [target, lengths, all]

end Strings

section Tiles

variable {Branch V G A Label Label' O : Type} {n n' N B : ℕ} {a : ℤ}

private theorem Expands.guard [Fintype O] {κ : O → Counters} {val : O → ℤ} {μ : ℝ} (h : Expands n a κ val μ) {p : Prop}
    {_ : Decidable p} : Expands n (if p then a else 0) κ (fun o => if p then val o else 0) μ := by
  split_ifs
  exacts [h, .zero h.nonneg rfl fun _ => rfl]

/-- The terms of one expansion, among those of a whole family. -/
theorem Expands.fiber {P : Type} [Fintype P] [DecidableEq P] {O : P → Type} [∀ p, Fintype (O p)] {μ : ℝ} (p : P)
    (c : ∀ p, O p → Counters) (val : ∀ p, O p → ℤ) (h : Expands n a (c p) (val p) μ) :
    Expands n a (fun o : Σ p, O p => c o.1 o.2) (fun o => if o.1 = p then val o.1 o.2 else 0) μ :=
  h.regroup fun φ _ => by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single p fun q ne => by simp [ne]]
    simp

variable [Fintype G] [DecidableEq G] [Fintype A] [Fintype Label]

/-- More than enough bits to describe a tile, if its label and each of its tokens have `N` bits, and its strings have at
most `ℓ` tokens. -/
def tileBits (G : Type) [Fintype G] (N ℓ : ℕ) : ℕ := (Fintype.card (G × Bool) + 2) * N * (ℓ + 1)

/-- If we weight each tile by the length of its description, then the total mass is small. -/
theorem exists_tile_mass (ℓ : Label → ℕ) (tokens : Fintype.card A < 2 ^ N) (labels : Fintype.card Label ≤ 2 ^ N) :
    ∃ μ : Tile Label G A B → ℝ, (∀ t, 0 ≤ μ t) ∧ ∑ t, μ t ≤ (2 ^ N)⁻¹ ∧
      ∀ t, (∀ k, (t.2 k).1.length ≤ ℓ t.1) → 1 ≤ 2 ^ tileBits G N (ℓ t.1) * μ t := by
  let fits (d : Label) (s : G × Bool → List A) : ℤ := if ∀ k, (s k).length ≤ ℓ d then 1 else 0
  have mass := sum_tiles_le (B := B) (entry := fits) (work := (ℓ · + 1)) (H := 0) tokens labels (fun _ => le_add_self)
    (fun d s ne k => Nat.le_succ_of_le ((ite_ne_right_iff.1 ne).1 k))
    (fun d s => by simp only [fits]; split_ifs <;> simp) (zero_add _).le
  refine ⟨_, fun _ => by positivity, mass, fun t short => ?_⟩
  simp only [fits, ite_eq_left short, tileBits, Int.cast_one, abs_one, one_mul]
  rw [mul_inv_cancel₀ (by positivity)]

/-- **Expanding every entry expands the sum over all ways to lay the tiles.** A new label consists of an old label, its
`parent`, and a term of the entry's expansion. To keep the mass at 1, its weights are lowered by `tileBits`. -/
theorem Expands.tiles [Fintype Branch] [Fintype V] [DecidableEq V] [Nonempty V] [DecidableEq Label] [Fintype Label']
    {act : G → V → V} {T : Branch → V → Label → (G × Bool → List A) → ℤ}
    {T' : Branch → V → Label' → (G × Bool → List A) → ℤ} {old : Label → Counters} {new : Label' → Counters}
    {Valid : Branch → (V → Label) → Prop} [∀ b d, Decidable (Valid b d)] (parent : Label' → Label) (ℓ : Label → ℕ)
    (h : Expands n a (fun t : Branch × (V → Tile Label G A B) => ∑ v, old (t.2 v).1)
      (fun t => if Valid t.1 fun v => (t.2 v).1 then tileValue act (T t.1) t.2 else 0) 1)
    (each : ∀ b v d s, Expands n' (T b v d s) new (fun d' => if parent d' = d then T' b v d' s else 0) 1)
    (short : ∀ b v d s, T b v d s ≠ 0 → ∀ k, (s k).length ≤ ℓ d)
    (short' : ∀ b v d s, T' b v d s ≠ 0 → ∀ k, (s k).length ≤ ℓ (parent d))
    (tokens : Fintype.card A < 2 ^ N) (labels : Fintype.card Label ≤ 2 ^ N) (branches : Fintype.card Branch ≤ 2 ^ N) :
    Expands (n + n') a (fun t : Branch × (V → Tile Label' G A B) => ∑ v, append n (old (parent (t.2 v).1))
        (new (t.2 v).1 + only .weight (-tileBits G N (ℓ (parent (t.2 v).1)))))
      (fun t => if Valid t.1 fun v => parent (t.2 v).1 then tileValue act (T' t.1) t.2 else 0) 1 := by
  obtain ⟨μ, nonneg, total, large⟩ := exists_tile_mass (G := G) (B := B) ℓ tokens labels
  have tile (b : Branch) (v : V) (t : Tile Label G A B) : Expands n' (T b v t.1 fun k => (t.2 k).1) new
      (fun d' => if parent d' = t.1 then T' b v d' fun k => (t.2 k).1 else 0) (2 ^ tileBits G N (ℓ t.1) * μ t) := by
    by_cases fits : ∀ k, (t.2 k).1.length ≤ ℓ t.1
    · exact (each ..).mono (large t fits)
    · exact .zero (mul_nonneg (by positivity) (nonneg t)) (not_imp_comm.1 (short b v _ _) fits) fun d' =>
        ite_eq_right_iff.2 fun e => not_imp_comm.1 (short' b v d' _) (e ▸ fits)
  have term (t : Branch × (V → Tile Label G A B)) :
      Expands n' (if Valid t.1 fun v => (t.2 v).1 then tileValue act (T t.1) t.2 else 0) _ _ _ :=
    (Expands.prod fun v => (tile t.1 v (t.2 v)).shift _).guard.guard
  have mass : ∑ t : Branch × (V → Tile Label G A B), ∏ v, μ (t.2 v) ≤ 1 := by
    have power := (pow_le_of_le_one (sum_nonneg fun t _ => nonneg t)
      (total.trans (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))) (Fintype.card_ne_zero (α := V))).trans total
    rw [← card_univ, ← prod_const, Fintype.prod_sum] at power
    refine (Fintype.sum_prod_type _).trans_le ((sum_le_sum fun _ _ => power).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact_mod_cast branches
  -- A new label determines the old one, so the pairs of an old and a new term can be identified with the new terms.
  refine (h.comp term mass).regroup fun φ _ => Fintype.sum_of_injective
    (fun t => ⟨(t.1, fun v => (parent (t.2 v).1, (t.2 v).2)), fun v => (t.2 v).1⟩) ?_ _ _ (fun q hq => ?_) fun t => ?_
  · exact Function.LeftInverse.injective (g := fun q => (q.1.1, fun v => (q.2 v, (q.1.2 v).2))) fun _ => rfl
  · have : ¬∀ v, parent (q.2 v) = (q.1.2 v).1 := fun h => hq ⟨(q.1.1, fun v => (q.2 v, (q.1.2 v).2)), by simp only [h]⟩
    simp only [Fintype.prod_ite_zero, ite_eq_right this, ite_self, Int.cast_zero, mul_zero]
  · simp only [sum_append, ite_true, tileValue]

end Tiles

end ThresholdCircuits
