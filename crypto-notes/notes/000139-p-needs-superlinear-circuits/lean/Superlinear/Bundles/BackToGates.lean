import Superlinear.Halving.Steps
import Superlinear.Halving.Scales

/-! # Back to gates with look-ups (Lemma 14.2)

A table of a bundled sum may take exponentially many gates on its own. But the same table occurs at every site, so
`2 ^ m` sites together evaluate it by one call of look-ups. The rest of a bundled sum consists of gates already.

The paper evaluates the few nodes that read the input separately, by brute force. Here the bits that a table reads from
the data, the input included, are simply part of the address. -/

noncomputable section
namespace Superlinear
open Complexity Finset Translations
set_option synthInstance.maxSize 2048
variable {G K H J Δ : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [Fintype K] [DecidableEq K]
  [AddCommGroup H] [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J] [Bits Δ] {p m κ : ℕ}

theorem isDataMovement_lookups (p0 : 0 < p) (many : p ≤ m) (exact : IsSignedSum (lookups p m) (κ * 2 ^ m)) :
    IsDataMovement (lookups p m) (p * 2 ^ m) κ where
  idle := ⟨(fun _ => (1, 0), 0), by simp [lookups]⟩
  bounded x := by simpa [lookups] using (HasHeight.prod (S := univ) fun i _ => hasHeight_signedValue (x.1 (x.2 i))).2
  short := by
    lengths
    linarith [two_pow_le many, Nat.le_mul_of_pos_left (2 ^ m) p0, Nat.two_pow_pos m]
  exact := exact.mono (Nat.mul_le_mul_left κ (Nat.le_mul_of_pos_left _ p0))

/-- A function with values 0, 1 and -1 that reads few bits is a look-up. -/
theorem Reads.exists_lookup {f : Δ → ℝ} (h : Reads p f) (values : ∀ δ, HasHeight 0 (f δ)) :
    ∃ (address : Δ → Word p) (table : Word p → F2 × F2),
      HasCirc address 0 ∧ ∀ δ, f δ = signedValue (table (address δ)) := by
  obtain ⟨address, table, wiring, value⟩ := h.exists_table
  refine ⟨address, fun x => Function.invFun signedValue (table x), wiring, fun δ => ?_⟩
  simp only [← value, Function.invFun_eq ((values δ).exists_signedValue.imp fun _ => Eq.symm)]

/-- The sites `K` that remain in the end, among all positions `H` of the bundles at all sites `G`. -/
abbrev finalSites (H : Type) [AddCommGroup H] [Fintype H] [DecidableEq H] (φ : Word m × K ≃+ G) : K →+ H × G :=
  (remaining (AddEquiv.refl (H × G))).comp (remaining φ)

/-- The product of all tables at all sites is a product of calls of look-ups, one for each table at each remaining site.
Their arguments are constants, bits of the data and bits of the bundles. -/
theorem exists_lookup_calls (A : Translations G Δ) (φ : Word m × K ≃+ G) {table : J → Δ → (H → F2) → ℝ} {r : ℕ}
    (reads : ∀ j, Reads r (table j)) (values : ∀ j δ y, HasHeight 0 (table j δ y)) (room : r + Fintype.card H ≤ p) :
    ∃ calls : Δ × (H × G → J → F2) → K → J → (Word p → F2 × F2) × (Word m → Word p), HasCirc calls 0 ∧
      (∀ a x, calls (((A.restrict (remaining φ)).prod ((arrays _ _).restrict (finalSites H φ))).act a x) =
        (arrays K _).act a (calls x)) ∧
      ∀ δ Y, (∏ a, ∏ j, table j (A.act a δ) fun f => Y (f, a) j) = ∏ b, ∏ j, lookups p m (calls (δ, Y) b j) := by
  have short (j : J) : Reads p fun x : Δ × (H → F2) => table j x.1 x.2 :=
    have data := (reads j).comp (Circ.fst (Circ.id (α := Δ × (H → F2))))
    have bundle := (Reads.all fun y : H → F2 => y).comp (Circ.snd (Circ.id (α := Δ × (H → F2))))
    ((data.pair bundle).map fun x => x.1 x.2).mono (by lengths; omega)
  choose address entries wiring lookedUp using fun j => (short j).exists_lookup fun x => values j x.1 x.2
  refine ⟨fun x b j => (entries j, fun i => address j (A.act (φ (i, b)) x.1, fun f => x.2 (f, φ (i, b)) j)), by gates,
    fun a x => ?_, fun δ Y => ?_⟩
  · have : finalSites H φ a = (0, φ (0, a)) := rfl
    simp [this, ← map_add]
  · rw [← φ.toEquiv.prod_comp, Fintype.prod_prod_type, prod_comm]
    refine prod_congr rfl fun b _ => prod_comm.trans ?_
    exact prod_congr rfl fun j _ => prod_congr rfl fun i _ => lookedUp j (_, _)

/-- **Lemma 14.2.** Let look-ups of address length `p` have overhead `κ` in bulk. Take a bundled sum with many bundles,
`n` at each site, whose bundles and whose reads of the data have `l ≤ p / 4` bits. Over `2 ^ m` times fewer sites it is
very close to an array sum with `(κ + 2) * p` gates for each bundle. -/
theorem HasOverheadInBulk.back_to_gates (cheap : HasOverheadInBulk (lookups p m) (p * 2 ^ m) κ) :
    ∃ c, ∀ (k l n : ℕ) (Δ : Type) [Bits Δ] (A : Translations (Word (k + m)) Δ) (F : Δ → ℝ),
      IsBundledSum A l n l F → 4 * l ≤ p → 2 ^ (c + k) ≤ n →
      ∃ F', IsArraySum (A.restrict (remaining (joinSites k m))) F' ((κ + 2) * (p * 2 ^ m * n)) ∧
        ∀ δ, |F δ - F' δ| ≤ 1 / 2 ^ (l * n * 2 ^ (k + m)) := by
  obtain ⟨c, cheap⟩ := cheap
  refine ⟨c, ?_⟩
  rintro k l n Δ _ A F ⟨H, J, _, _, _, _, _, Φ, table, thickness, few, count, reads, values, value⟩ short many
  obtain ⟨calls, wiring, commutes, product⟩ := exists_lookup_calls (p := p) A (joinSites k m) reads values (by omega)
  obtain ⟨Ψ, isSum, close⟩ := cheap (Word k) J n few (by rwa [card_word, ← pow_add])
  have injective : Function.Injective (finalSites H (joinSites k m)) :=
    (remaining_injective (AddEquiv.refl (H × Word (k + m)))).comp (remaining_injective (joinSites k m))
  have index : Fintype.card (H × Word (k + m)) = l * 2 ^ m * Fintype.card (Word k) := by
    lengths
    rw [thickness]
    ring
  refine ⟨fun δ => ∑ Y, Φ Y * Ψ (calls (δ, Y)), ?size, fun δ => ?error⟩
  case size =>
    -- A new site runs the circuits of `l * 2 ^ m` positions, makes the calls, and sums over its share of the bundles.
    have tables := isSum.comp wiring commutes
    have terms := ((count.isArraySum.restrict injective index).comp (Circ.snd Circ.id) (by intros; rfl)).mul tables
    refine (terms.sum_larger injective index).mono ?_
    have n0 : 0 < n := (Nat.two_pow_pos _).trans_le many
    have positions : 0 < l * 2 ^ m := Nat.mul_pos (thickness ▸ Fintype.card_pos) (Nat.two_pow_pos m)
    lengths
    linarith [Nat.mul_le_mul_right (2 ^ m * n) short, Nat.mul_le_mul_left (l * 2 ^ m) few,
      Nat.le_mul_of_pos_right (l * 2 ^ m) n0]
  case error =>
    -- The calls are accurate to four times as many digits as the bundles have bits. The value of the circuit uses up
    -- one quarter of these, and the sum over the bundles another.
    rw [value]
    refine error_of_sum (a := 2 * (l * n * 2 ^ (k + m))) (fun Y => ?_) ?_
    · rw [product, abs_sub_comm]
      refine (count.height Y).error_of_mul (close _) ?_
      rw [index, card_word, pow_add]
      linarith [Nat.mul_le_mul_right (2 ^ m * n * 2 ^ k) short, Nat.zero_le (l * (2 ^ m * n * 2 ^ k))]
    · rw [len_fun, len_fun, len_F2, index, card_word, pow_add]
      linarith [Nat.mul_le_mul_left (l * 2 ^ m * 2 ^ k) few]

/-- The budget can take sums with `2 ^ (t.k + m)` sites and `2 ^ n` bundles of `2 ^ h` bits at each site, if a bundle
costs `2 ^ price` gates. -/
structure Budget.PaysFor (t : Budget) (m n h price : ℕ) : Prop where
  sites : t.Allows (Word (t.k + m))
  /-- There are enough gates for all bundles. -/
  size : 2 ^ (price + n + (t.k + m)) ≤ t.size
  /-- (Long scale) -/
  scale : t.size ≤ 2 ^ t.w
  /-- An error that is exponentially small in the number of bits is accurate enough. -/
  accuracy : t.accuracy ≤ 2 ^ (h + n + (t.k + m))

/-- **Where the stages end.** Let look-ups have overhead `2 ^ j` in bulk, and an address length between `2 ^ (h + 2)`
and `2 ^ P`. Then a bundle of `2 ^ h` bits costs `2 ^ (j + 2 + P)` gates. -/
theorem HasOverheadInBulk.bundlesAreEasy {j : ℕ} (cheap : HasOverheadInBulk (lookups p m) (p * 2 ^ m) (2 ^ j)) :
    ∃ c, ∀ (t : Budget) (n h P : ℕ), 2 ^ (h + 2) ≤ p → p ≤ 2 ^ P → c + t.k ≤ n → t.PaysFor m n h (j + 2 + P) →
      t.BundlesAreEasy (dim := t.k + m) (bundles := 2 ^ n) (thickness := 2 ^ h) (reads := 2 ^ h) (cost := 18) := by
  obtain ⟨c, toGates⟩ := cheap.back_to_gates
  refine ⟨c, fun t n h P low high many ⟨sites, size, scale, accuracy⟩ Δ _ A F bundled => ?_⟩
  obtain ⟨F', ⟨e, he, isCount⟩, close⟩ :=
    toGates t.k _ _ Δ A F bundled (by rw [pow_add] at low; omega) (two_pow_le many)
  have small : (2 ^ j + 2) * (p * 2 ^ m * 2 ^ n) * 2 ^ t.k ≤ t.size :=
    have : 2 ^ j + 2 ≤ 2 ^ (j + 2) := by have := Nat.two_pow_pos j; rw [pow_add]; omega
    calc _ ≤ 2 ^ (j + 2) * (2 ^ P * 2 ^ m * 2 ^ n) * 2 ^ t.k := by gcongr
      _ ≤ t.size := le_trans (by compare_exponents) size
  rw [card_word] at he
  -- `2 ^ e * F'` is a small array count. Divide it by `2 ^ e`, and allow for the error.
  have counted := Easy.of_count (t := t) (remaining_injective _) sites isCount small
  refine (counted.div_two_pow (g' := 1) (e := e) sites (by omega)).approx fun δ => ?_
  rw [mul_div_cancel_left₀ _ (by positivity)]
  exact (close δ).trans (smaller_error (accuracy.trans (by compare_exponents)))

end Superlinear
