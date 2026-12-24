import ThresholdCircuits.Shrink.Contract
import ThresholdCircuits.Shrink.Thin
import ThresholdCircuits.Shrink.Tiling
import ThresholdCircuits.Regions.Tiles

/-!
# The base of the recursion

A formula of constant degree is a tiling with a constant number of vertices. We make that tiling thin by uncrossing, and
contract it between its inputs. This is the bounded case of the paper's section "Partitioning a region".
-/

noncomputable section

namespace ThresholdCircuits

open Finset Filter Shared Counters Magnitude Shrink

namespace Tower

variable (𝒯 : Tower) {t N : ℕ}

/-- Where the vertex `v` finds its input, its own token, and the tokens of its neighbours. -/
def source (o : Option (Option 𝒯.Gen)) (v : 𝒯.V t) : 𝒯.V t := o.join.elim v (𝒯.act · v)

/-- The wires of a tiling whose tokens have one bit. -/
def wiring (t : ℕ) : Load (𝒯.V t) := ∑ v, loadOf fun o => (𝒯.source o v, v)

theorem degree_wiring (v : 𝒯.V t) : degree (𝒯.wiring t) v ≤ 2 * (Fintype.card 𝒯.Gen + 2) := by
  have invol (o : Option (Option 𝒯.Gen)) : (𝒯.source (t := t) o).Involutive := fun v => by
    rcases o with _ | _ | g
    exacts [rfl, rfl, 𝒯.act_act g v]
  rw [show 𝒯.wiring t = loadOf fun p : _ × _ => (𝒯.source p.2 p.1, p.1) from (Fintype.sum_prod_type' _).symm]
  simp only [degree, Shrink.countP_loadOf, card_filter, Fintype.sum_prod_type_right, (invol _).eq_iff]
  simp; omega

/-- A tiling is a network with these wires. -/
theorem exists_net (N0 : 0 < N) (T : 𝒯.V t → Bits N → Bits N → (𝒯.Gen → Bits N) → ℤ)
    (bounded : ∀ v a z nb, |T v a z nb| ≤ 2 ^ N) :
    ∃ c, Net univ Prod.fst (N • 𝒯.wiring t) c (fun x : _ × Fin N → Bool => 𝒯.tiling fun v => T v fun i => x (v, i)) ∧
      c.height ≤ Fintype.card (𝒯.V t) * (7 * Fintype.card 𝒯.Gen + 17) * N := by
  choose s m table using fun v => Affordable.exists_formula fun x : Option (Option 𝒯.Gen) × Fin N → Bool =>
    bounded v (fun i => x (none, i)) (fun i => x (some none, i)) fun g i => x (some (some g), i)
  have node (v : 𝒯.V t) := Net.single (loc := fun _ => v) (mem_univ v)
    ((table v).mono (c' := ⟨N, univ.sup s, univ.sup m⟩) ⟨le_rfl, le_sup (mem_univ v), le_sup (mem_univ v)⟩)
    fun x x' h => by rw [funext fun i => h i rfl]
  have wired (v : 𝒯.V t) :=
    ((node v).move_legs (loc := fun p => 𝒯.source p.1 v) (fun _ => mem_univ _) fun _ => mem_univ _).rename
      (loc' := Sum.elim (Prod.fst : _ × Fin N → _) (Prod.fst : _ × Fin N → _))
      (fun p => p.1.elim (.inl (v, p.2)) fun _ => .inr (𝒯.source p.1 v, p.2)) (by rintro ⟨_ | _, _⟩ <;> rfl)
  have net := (Net.prod univ fun v _ => wired v).sum fun _ => mem_univ _
  refine ⟨_, (net.mono subset_rfl ?_ le_rfl).congr fun x => ((Equiv.curry ..).sum_comp _).symm, ?_⟩
  · rw [wiring, smul_sum]
    exact sum_le_sum fun v _ => by rw [add_zero, loadOf_fst fun o => (𝒯.source o v, v), Fintype.card_fin]
  · simp only [Cost.add_height, Cost.times, Cost.bits, card_univ, Fintype.card_prod, Fintype.card_option,
      Fintype.card_fin]
    linarith only [Nat.le_mul_of_pos_right (Fintype.card (𝒯.V t)) N0]

/-- The legs of that network hold the inputs in binary. -/
theorem WithInputs.exists_net {𝒯 : Tower} {ι : Type} (T : 𝒯.WithInputs t N ι) (N0 : 0 < N) :
    ∃ (number : ℕ → Bits N) (c : Cost) (G : (𝒯.V t × Fin N → Bool) → ℤ), Net univ Prod.fst (N • 𝒯.wiring t) c G ∧
      c.height ≤ Fintype.card (𝒯.V t) * (7 * Fintype.card 𝒯.Gen + 17) * N ∧
      ∀ x, (∀ i, x i < 2 ^ N) → (G fun p => number (T.read x p.1) p.2) = T.value x := by
  have word : Fin (2 ^ N) ≃ Bits N := Fintype.equivOfCardEq (by simp)
  obtain ⟨c, net, height⟩ := 𝒯.exists_net N0 (fun v a => T.entry v (word.symm a)) fun _ _ => T.abs_le _ _
  refine ⟨fun a => word ⟨a % 2 ^ N, Nat.mod_lt _ N.two_pow_pos⟩, c, _, net, height, fun x small => ?_⟩
  refine congrArg _ (funext fun v => congrArg (T.entry v) ?_)
  simp only [Nat.mod_eq_of_lt (T.read_lt small v)]
  exact congrArg Fin.val (word.symm_apply_apply ⟨_, T.read_lt small v⟩)

end Tower

namespace System.Uncrosses

variable {identity : CrossingIdentity} (uncross : (explicit identity).Uncrosses) (game : UncrossingMakesThin)
  (𝒯 : Tower)
include uncross game

/-- A tiling of constant size expands into networks whose nodes have few wires. Each of them is thin, or has a large
excess. -/
theorem tilings_thin : ∃ C, ∀ t M : ℕ, ∃ (R : Rounds) (s : ℕ → ℕ), QuasiPolyBounded s ∧ R.total ≤ 1 ∧ ∀ᶠ N in atTop,
    ∀ {Ω ι : Type} (T : 𝒯.WithInputs t N ι) {cells : Ω → ι → ℕ}, (∀ ω i, cells ω i < 2 ^ N) → ∃ number : ℕ → Bits N,
      ExpandsInto R.count (fun ω => T.value (cells ω)) 1 (s N) fun κ F => κ.Bounded (s N) ∧ -3 * N ≤ R.excess κ ∧
        ∃ y c G, (F = fun ω => G fun p : _ × Fin N => number (T.read (cells ω) p.1) p.2) ∧ Net univ Prod.fst y c G ∧
          c.height ≤ s N ∧ (∀ v, degree y v ≤ C * N) ∧
          (IsThin (C * (Nat.log 2 (Fintype.card (𝒯.V t)) + 1) * N) y ∨ M * N ≤ R.excess κ) := by
  obtain ⟨C, thin⟩ := uncross.achieves_thin game (2 * (Fintype.card 𝒯.Gen + 2))
  refine ⟨2 * (C + 1), fun t M => ?_⟩
  obtain ⟨r, r0, achieves⟩ := thin _ (𝒯.wiring t) 𝒯.degree_wiring
  obtain ⟨R, s, hs, price, rewires⟩ :=
    achieves.rewires r0 (M := M + 3) (by omega) (Fintype.card (𝒯.V t) * (7 * Fintype.card 𝒯.Gen + 17))
  refine ⟨R, s, hs, price, ?_⟩
  filter_upwards [rewires, eventually_gt_atTop 0] with N rewires N0 Ω ι T cells small
  obtain ⟨number, c, G, net, height, value⟩ := T.exists_net N0
  have expands := (rewires net height).pullback fun ω p => number (T.read (cells ω) p.1) p.2
  simp only [value _ (small _)] at expands
  refine ⟨number, expands.mono le_rfl le_rfl ?_⟩
  rintro κ _ ⟨G, ⟨bounded, o, ⟨low, thin⟩, n, c, hn, net, height, excess⟩, rfl⟩
  push_cast at excess
  generalize Nat.log 2 (Fintype.card (𝒯.V t)) + 1 = L at thin ⊢
  refine ⟨bounded, by linarith only [excess, (by positivity : (0 : ℝ) ≤ o.2 * (M + 3) * N)], _, c, G, rfl, net, height,
    fun v => ?_, ?_⟩
  · have := Nat.mul_le_mul_left n (low v)
    simp only [degree, Multiset.countP_nsmul] at this ⊢
    linarith only [this, Nat.mul_le_mul_left (C + 1) hn]
  obtain none | some := Nat.eq_zero_or_pos o.2
  · obtain ⟨order, inj, cuts⟩ := thin none
    refine .inl ⟨order, inj, fun gap => ?_⟩
    rw [Multiset.countP_nsmul]
    linarith only [Nat.mul_le_mul_left n (cuts gap), Nat.mul_le_mul_left (C * L) hn, Nat.zero_le (L * N)]
  · right
    linarith only [excess, le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ (M + 3) * N) (Nat.one_le_cast.2 some)]

/-- **A tiling of constant size simplifies** to formulas with constant degree for each input. -/
theorem tilingsSimplify : ∀ᶠ u in atTop, ∃ q, ∀ᶠ δ in atTop, ∃ R : Rounds, R.count ≤ q ∧ R.total * 2 ^ (2 * δ) ≤ 1 ∧
    𝒯.TilingsSimplify R (2 ^ u) δ δ (2 * (δ + 3 * u)) (mag (3 * u)) fun x => 2 ^ 4 * (x + 1) := by
  obtain ⟨C, thin⟩ := uncross.tilings_thin game 𝒯
  filter_upwards [eventually_digits, 𝒯.eventually_card_le, eventually_ge_atTop (C + 12)] with u contract vertices hu
  specialize vertices u _ le_rfl
  obtain ⟨R, s, hs, price, thin⟩ := thin (2 ^ u) (12 * Fintype.card (𝒯.V (2 ^ u)) ^ 2)
  generalize hk : Fintype.card (𝒯.V (2 ^ u)) = k at thin vertices
  obtain ⟨N₀, thin⟩ := eventually_atTop.1 thin
  have few : QuasiPolyBounded fun N => s N * (k * (C * N) + s N * k + 1) ^ (k + 1) +
    ((k * (C * N) + s N * k + 1) ^ (k + 1) + k * (k * (C * N)) + (k * (C * N) + k * s N) + s N) := by fun_prop
  refine ⟨R.count + 1, ?_⟩
  filter_upwards [eventually_le_mag few 2, eventually_ge_atTop (N₀ + k)] with δ few hδ
  specialize few _ le_rfl
  refine ⟨(R.scale (2 ^ (2 * δ))⁻¹ (by positivity)).append (.free 1), le_rfl, ?_, fun Ω ι _ cells T small => ?_⟩
  · simpa [inv_mul_eq_div] using price
  -- The wires at a node, or across a gap, fit into a cell.
  have log : Nat.log 2 k ≤ 2 ^ (u + u) := (Nat.log_mono_right vertices).trans (Nat.log_pow one_lt_two _).le
  have gap : C * (Nat.log 2 k + 1) * 2 ^ (2 * δ) ≤ 2 ^ (2 * δ + 3 * u) := mul_le_two_pow
    (mul_le_two_pow C.lt_two_pow_self.le (add_le_two_pow (y := 0) (z := u + u + 1) log le_rfl) le_rfl) le_rfl
  have node : 3 * (C * 2 ^ (2 * δ) + k) ≤ 2 ^ (2 * δ + 3 * u) := mul_le_two_pow (x := 2) (y := C + 2 * δ + 1) (by omega)
    (add_le_two_pow (y := δ) (mul_le_two_pow C.lt_two_pow_self.le le_rfl le_rfl) le_two_pow_of_le)
  obtain ⟨number, first⟩ := thin (2 ^ (2 * δ)) le_two_pow_of_le T small
  refine (first.bind Nat.lt_two_pow_self.le ?_).mono le_rfl (le_self_add.trans few) fun _ _ => id
  replace few := le_add_self.trans few
  rintro κ _ ⟨bounded, least, y, c, G, rfl, net, height, low, thin⟩
  obtain ⟨e, he, m, worst, best, digits⟩ :=
    contract (cells := cells) T.input number net hk low height (fun ω i => le_mag (small ω i)) node
  have values (x : _) : |G x| ≤ 2 ^ (k * (C * 2 ^ (2 * δ)) + k * s (2 ^ (2 * δ))) :=
    (net.abs_le x).trans (pow_le_pow_right₀ one_le_two
      (hk ▸ add_le_add (card_le_of_degree low) (by rw [card_univ]; gcongr)))
  refine (digits.expandsInto fun _ => values _).mono le_rfl le_rfl fun κ' F ⟨bounded', cheap⟩ =>
    ⟨(bounded.mono (le_add_self.trans few)).append ?_, m, cheap.mono (le_mag le_rfl) le_rfl, ?_, ?_⟩
  · exact (bounded'.add (bounded_only_neg _ _)).mono (le_trans (by gcongr) few)
  · exact worst.trans (mul_le_mag (x := u) le_mag_of_le (pow_le_mag (y := 1) vertices le_rfl le_rfl))
  -- A thin network meets the target, and the excess of any other pays for its degree.
  rw [← R.scale_count (c := (2 ^ (2 * δ))⁻¹) (by positivity), Rounds.append_excess, Rounds.free_excess,
    Rounds.scale_excess, inv_mul_eq_div]
  rw [← le_div_iff₀ (by positivity), Nat.cast_pow, Nat.cast_ofNat] at least thin
  obtain ⟨order, inj, cuts⟩ | failed := thin
  · have := best ⟨order, inj, fun t => (cuts t).trans gap⟩
    have : (m + 3 : ℝ) ≤ 2 ^ 4 * (Fintype.card ι + 1) := by have := T.card_inputs; norm_cast; omega
    linarith only [this, least]
  · linarith only [failed, (Nat.cast_le (α := ℝ)).2 worst, (Fintype.card ι).cast_nonneg (α := ℝ)]

include 𝒯 in
/-- **Formulas of constant degree shrink.** -/
theorem constantFormulasShrink : ConstantFormulasShrink := by
  filter_upwards [uncross.tilingsSimplify game 𝒯, 𝒯.eventually_simplifies] with u ⟨q, tilings⟩ embed gain
  obtain ⟨δ₀, tilings⟩ := eventually_atTop.1 tilings
  refine ⟨δ₀ + q + 6 * u + 1, fun δ hδ => ?_⟩
  dsimp only at hδ
  obtain ⟨R, count, price, tilings⟩ := tilings (δ + 5 * u) (by omega)
  refine ⟨(Rounds.free 1).append R, ?_, ?_, fun {Ω ι _ cells m f} small cheap fits => ?_⟩ <;> dsimp only
  · exact le_two_pow_of_le (a := 1 + R.count)
  · rw [Rounds.append_total, Rounds.free_total, zero_add]
    exact (R.total_mul_le (by omega)).trans (price.trans (by norm_num))
  refine (embed (count := δ + 6 * u) (fun _ _ _ _ T h => (tilings _ _ _ T h).mono (by omega) le_rfl le_rfl le_rfl)
    (target := fun x => 2 ^ 4 * (x + 1)) le_rfl le_rfl small cheap
    (le_two_pow fits (Nat.le_mul_of_pos_left _ 𝒯.growth_pos))).mono (by omega) (by omega) ?_ ?_
  · exact Nat.le_mul_of_pos_right _ (le_add_right cheap.one_le.2)
  · exact le_add_of_nonneg_left (by positivity)

end System.Uncrosses

end ThresholdCircuits
