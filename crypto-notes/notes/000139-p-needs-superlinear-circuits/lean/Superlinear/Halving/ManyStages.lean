import Superlinear.Halving.Stage
import Superlinear.Halving.Pieces
import Superlinear.Bundles.BackToGates
import Superlinear.Bundles.ExactLookups

/-! # Many stages (Lemma 15.3)

    invariant sum → bundled sum → J stages → look-ups → invariant sums

The stages divide the number of bits by `2 ^ J` and end with bundles of `2 ^ O(J)` bits. If look-ups with addresses of
this length have a small enough overhead, the gates that we get back are, in each piece, a quarter of the original size.
The bookkeeping takes at most another quarter, because it is charged for each bundle and not for each bit, and the
bundles are thick from the start.

The paper raises the load to exactly 1/129 of the address length (Lemma 15.2). Here the thickness at the start is chosen
so that the stages end within a constant factor of the address length, and the addresses are padded with zeros. For this
reason the address length need not be a multiple of 129. -/

noncomputable section
namespace Superlinear
open Filter
variable {a b c : ℕ}

/-- **`J` stages divide the number of bits by `2 ^ J`.** They lead from `2 ^ m` bundles of `2 ^ h` bits at each site to
`2 ^ m'` bundles of `2 ^ H` bits. Each hypothesis of a stage has to be checked only at the first or at the last one. -/
theorem Stage.iterate (stage : Stage a b c) {t : Budget} {k m m' h H r g : ℕ} (J : ℕ)
    (thickness : h + b * J = H) (bits : k + m' + H + J = k + a * J + m + h) (reads : H ≤ r) (cost : H ≤ g)
    (thick : c ≤ h) (many : k + 2 * (a * J) + H + c ≤ m') (affords : t.Affords (k + a * J) (2 ^ (m + c)))
    (counters : t.unit * 2 ^ (3 * H) ≤ 2 ^ t.w) (accuracy : t.accuracy ≤ 2 ^ (k + m' + H - c))
    (last : t.BundlesAreEasy (dim := k) (bundles := 2 ^ m') (thickness := 2 ^ H) (reads := c ^ J * r) (cost := g)) :
    t.BundlesAreEasy (dim := k + a * J) (bundles := 2 ^ m) (thickness := 2 ^ h) (reads := r) (cost := c ^ J * g) := by
  have slow := stage.thickening_lt
  have c0 : 0 < c := by omega
  induction J generalizing m h r with
  | zero =>
    obtain rfl : h = H := by omega
    obtain rfl : m = m' := by omega
    simpa using last
  | succ J ih =>
    rw [Nat.mul_succ] at thickness bits many affords ⊢
    have others := ih (m := m + a - (b + 1)) (h := h + b) (r := c * r) (by omega) (by omega)
      (reads.trans (Nat.le_mul_of_pos_left r c0)) (by omega) (by omega) affords.fewer
      (by rwa [← Nat.mul_assoc, ← Nat.pow_succ])
    have fits : t.Fits c (k + a * J + a) m h :=
      { thick
        many := by omega
        affords := affords.fewer
        counters := (Nat.mul_le_mul_left _ two_pow_le).trans counters
        accuracy := accuracy.trans two_pow_le }
    rw [← Nat.add_assoc, Nat.pow_succ', Nat.mul_assoc]
    have := Nat.le_mul_of_pos_left g (Nat.pow_pos (n := J) c0)
    exact stage.halves fits (by omega) (by omega) (by omega) others

/-- The bundles can start with `2 ^ h` bits and end with `2 ^ H`, where `H + 2 = (b + c + 4) * J`. The stages multiply
the bookkeeping for a bundle up to `c ^ J * H ≤ 2 ^ B`, and this is far less than the bits of the thinnest bundle. -/
theorem exists_thickness (b c : ℕ) {J : ℕ} (J0 : 0 < J) (slack : (b + c + 4) * J ≤ 2 ^ J) :
    ∃ h H B, h + b * J = H ∧ (b + c + 4) * J = H + 2 ∧ c ^ J * H ≤ 2 ^ B ∧ B + 3 * J = h + 2 := by
  obtain ⟨h, hh⟩ : ∃ h, h + 2 = c * J + 4 * J := ⟨c * J + 4 * J - 2, by omega⟩
  simp only [Nat.add_mul] at slack ⊢
  refine ⟨h, _, c * J + J, rfl, by omega, ?_, by omega⟩
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) (by omega)

/-- The first hypothesis of (Halving), in terms of exponents. -/
theorem exists_input_exponent {Z input w k σ : ℕ} (short : 2 ^ Z * (input + w * 4 ^ k) ≤ 2 ^ σ) (w0 : 0 < w) :
    ∃ y, σ = Z + (y + 2 * k) ∧ input ≤ 2 ^ (y + 2 * k) ∧ w ≤ 2 ^ y := by
  rw [show 4 ^ k = 2 ^ (2 * k) by rw [pow_mul]; rfl] at short
  have sites : 2 ^ (Z + 2 * k) ≤ 2 ^ σ := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ w0).trans (Nat.le_add_left _ _))).trans short
  have := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).1 sites
  obtain ⟨y, hy⟩ : ∃ y, σ = Z + (y + 2 * k) := ⟨σ - (Z + 2 * k), by omega⟩
  rw [hy, pow_add 2 Z] at short
  have both := Nat.le_of_mul_le_mul_left short (Nat.two_pow_pos Z)
  exact ⟨y, hy, by omega, Nat.le_of_mul_le_mul_right (by rw [← pow_add]; omega) (Nat.two_pow_pos (2 * k))⟩

/-- **A stage gives halving** if `J` stages lead to the address length `p`, and look-ups of this address length have an
overhead well below `2 ^ J`. -/
theorem Stage.halving (stage : Stage a b c) {p m J : ℕ} (steps : StepsTo p (b + c + 4) (3 * (b + c + 4)) J)
    (cheap : HasOverheadInBulk (lookups p m) (p * 2 ^ m) (2 ^ (J - 3 * (b + c + 4)))) : ∃ a c, Halving a c := by
  obtain ⟨low, high, many, slack⟩ := steps
  obtain ⟨c₁, lookups⟩ := cheap.bundlesAreEasy
  obtain ⟨h, H, B, thickness, top, bookkeeping, thin⟩ :=
    exists_thickness b c (by omega : 0 < J) ((Nat.mul_le_mul_right J (by omega)).trans slack)
  rw [Nat.mul_succ] at high
  rw [top] at low high
  clear top slack
  -- The look-ups, the stages and the bundling each take their share of the sites. The second constant of (Halving) is
  -- large enough for all inequalities below.
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 * (m + a * J) + 4 * H + c₁ + 20 := ⟨_, rfl⟩
  refine ⟨m + a * J + h, 2 ^ Z, fun K d w k σ F short long isSum => ?_⟩
  replace long : σ + Z < w := (Nat.add_lt_add_left Nat.lt_two_pow_self σ).trans_le long
  obtain ⟨y, hy, input, scale⟩ := exists_input_exponent short (by omega)
  clear short
  -- A site has `2 ^ n` gates at the start, and `2 ^ n'` bundles at the end.
  obtain ⟨n, hn⟩ : ∃ n, n + (k + m + a * J + h) = σ + 1 := ⟨σ + 1 - (k + m + a * J + h), by omega⟩
  obtain ⟨n', hn'⟩ : ∃ n', k + m + n' + H + J = σ + 2 := ⟨σ + 2 - (k + m + H + J), by omega⟩
  obtain ⟨half, hσ⟩ : ∃ half, σ = half + 1 := ⟨σ - 1, by omega⟩
  -- Half of the size `2 ^ σ` is for the gates. A unit of bookkeeping is `2 ^ c` gates for each of the first bundles.
  let t : Budget :=
    { k, w
      size := 2 ^ half
      unit := 2 ^ (n + 1 + c + (k + m + a * J))
      accuracy := 2 ^ (k + m + n' + H - c)
      unit_pos := Nat.two_pow_pos _
      w_pos := by omega }
  have sites : t.Allows (Word (k + m + a * J)) := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ scale)).trans ?_
    rw [card_word]
    compare_exponents
  have yields : t.Yields (c ^ J * H) (2 ^ σ) :=
    have total : (c ^ J * H + 6) * t.unit ≤ 2 ^ B * 2 ^ 3 * 2 ^ (n + 1 + c + (k + m + a * J)) :=
      Nat.mul_le_mul_right _ (by linarith only [bookkeeping, Nat.two_pow_pos B])
    { size := (Nat.add_le_add_left (total.trans (by compare_exponents)) _).trans (hσ ▸ (Nat.two_pow_succ half).ge)
      accurate := total.trans (by compare_exponents)
      error := Nat.lt_two_pow_self.trans_le (two_pow_le (a := k))
      long := show 2 ^ 1 * _ ≤ 2 ^ w by compare_exponents }
  -- By the look-ups, the sums at the end of the stages are easy. In `size`, the saving `2 ^ J` pays for the overhead.
  have last := lookups t n' H _ low high.le (show c₁ + k ≤ n' by omega)
    { sites := sites.fewer (k' := k + m)
      size := by dsimp only [t]; compare_exponents
      scale := two_pow_le (b := w)
      accuracy := by dsimp only [t]; compare_exponents }
  -- Hence so are the sums at their beginning,
  have first := stage.iterate (t := t) (k := k + m) (m := n + 1) (m' := n') (r := H) (g := H) J thickness
    (bits := by omega) (reads := le_rfl) (cost := le_rfl) (thick := by omega) (many := by omega)
    (affords := ⟨sites, (pow_add ..).ge⟩) (counters := by dsimp only [t]; compare_exponents) (accuracy := le_rfl)
    (last.mono le_rfl (bookkeeping.trans two_pow_le) (by omega))
  -- and the given sum splits.
  rw [← hn, ← Nat.add_assoc k, ← Nat.add_assoc k] at isSum
  have splits := isSum.splits_of_easy (t := t) (y := y + k) (first.mono le_rfl (by omega) le_rfl)
    (input.trans two_pow_le) (scale.trans two_pow_le) (by omega) sites yields
  exact splits.mono (fun _ piece => piece) (bookkeeping.trans two_pow_le) le_rfl

/-- **Lemma 15.3.** Given a stage, one large address length at which look-ups have a small enough overhead gives
halving. -/
theorem Stage.halving_of_lookups (stage : Stage a b c) :
    ∃ q > 0, ∀ᶠ p : ℕ in atTop, ∀ κ, LookupsHaveOverhead p κ → κ ^ q ≤ p → ∃ a c, Halving a c := by
  obtain ⟨degree, exactly⟩ := exact_lookups
  refine ⟨2 * (b + c + 4), by omega, ?_⟩
  filter_upwards [overhead_below_saving (C := b + c + 4) (by omega) (3 * (b + c + 4)) degree]
    with p ⟨J, steps, inBulk⟩ κ ⟨m, many, cheap⟩ small
  have p0 : 0 < p := (Nat.two_pow_pos _).trans_le steps.low
  exact stage.halving steps (inBulk (isDataMovement_lookups p0 many (exactly p m p0 many)) cheap small)

end Superlinear
