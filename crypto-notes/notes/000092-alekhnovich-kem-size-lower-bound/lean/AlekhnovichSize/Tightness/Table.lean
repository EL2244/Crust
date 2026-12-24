import AlekhnovichSize.Tightness.Codes
import AlekhnovichSize.Size.Noise
import AlekhnovichSize.Size.FewVectors.Bias
import AlekhnovichSize.Size.FewVectors.IndependentBits

/-!
# A code for the table

The bits on one diagonal of the table come from different vectors on both sides, so their noise is exactly independent. We cut the
diagonals into pieces, and give each piece a codeword of its own. (The paper uses one long codeword, and Lemma A.10.)
-/

noncomputable section
namespace AlekhnovichSize.Tightness
open Complexity Cryptography FewVectors Finset Matrix Real
open Fintype (card)

variable {n t S : ℕ} {δ : ℝ}

/-! ## One shared bit -/

/-- The probability that a shared bit is wrong. -/
def flipChance (n t : ℕ) : ℝ := ((fixedWeight n t).prod (fixedWeight n t)).pr fun p => p.1 ⬝ᵥ p.2 = 1

theorem flipChance_eq (le : t ≤ n) : flipChance n t = (1 - parityBias n t t) / 2 := by
  rw [flipChance, Law.pr_prod, ← (fixedWeight n t).ex_const ((1 - parityBias n t t) / 2)]
  refine Law.ex_congr_support _ fun e he => ?_
  have := bias_fixedWeight le e
  rw [Law.bias_eq_pr, (mem_support_fixedWeight le).1 he] at this
  linarith

/-- Each further error multiplies the bias by about `1 - 2t / n`. -/
theorem parityBias_sub_le (pos : 0 < t) (sparse : 4 * t ≤ n) {s : ℕ} (lt : s < t) :
    parityBias n t s - parityBias n t (s + 1) ≤ 2 * (t / n) * parityBias n t s + 8 * (t / n) ^ 2 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast show 0 < n by omega
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = t / n := ⟨_, rfl⟩
  have η0 : 0 ≤ η := by rw [hη]; positivity
  have ht : (t : ℝ) = η * n := by rw [hη]; field_simp
  have quarter : (4 * t : ℝ) ≤ n := by exact_mod_cast sparse
  rw [← hη]
  refine And.right (a := parityBias n t s - parityBias n t (s + 1) ≤ 4 * η) ?_
  induction s with
  | zero =>
    have : parityBias n t 1 = 1 - 2 * η := by
      rw [parityBias, Code.krawtchouk_one (by omega), Nat.choose_one_right, div_eq_iff n0.ne']
      push_cast
      linarith
    rw [this, show parityBias n t 0 = 1 by simp [parityBias]]
    constructor <;> nlinarith
  | succ s ih =>
    have hs : (s + 1 : ℝ) ≤ t := by exact_mod_cast lt.le
    have recurrence := parityBias_add_two (n := n) (s := t) (t := s) (by omega) (by omega)
    have before := mul_le_mul_of_nonneg_left (ih (by omega)).1 (show (0 : ℝ) ≤ s + 1 by positivity)
    have one : parityBias n t (s + 1) ≤ 1 := (le_abs_self _).trans <| (abs_parityBias_le (by omega) _ lt.le).trans <|
      exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (mul_nonneg (by positivity) (by push_cast; linarith)) (by positivity)))
    have drop : parityBias n t (s + 1) - parityBias n t (s + 2) ≤ 4 * η :=
      le_of_mul_le_mul_left (a := n - (s + 1 : ℝ)) (by
        linarith [mul_le_mul_of_nonneg_left one t.cast_nonneg, mul_le_mul_of_nonneg_left hs η0,
          mul_le_mul_of_nonneg_left quarter η0]) (by linarith)
    refine ⟨drop, le_of_mul_le_mul_left ?_ n0⟩
    have := mul_le_mul_of_nonneg_left hs η0
    rw [ht] at recurrence this
    linarith [mul_le_mul_of_nonneg_left drop (show (0 : ℝ) ≤ s + 1 by positivity)]

/-- The estimate `p(θ)` of Section 2 is accurate. -/
theorem flipChance_le (pos : 0 < t) (sparse : 4 * t ≤ n) {θ : ℝ} (overlap : t * (t / n) ≤ θ) :
    flipChance n t ≤ flipRate θ + 5 * θ * (t / n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast show 0 < n by omega
  have η0 : (0 : ℝ) ≤ t / n := by positivity
  have η1 : (t / n : ℝ) ≤ 1 / 4 := (div_le_iff₀ n0).2 (by linarith [show (4 * t : ℝ) ≤ n by exact_mod_cast sparse])
  have step := @parityBias_sub_le n t pos sparse
  generalize (t / n : ℝ) = η at *
  have bias (s : ℕ) (le : s ≤ t) : (1 - 2 * η) ^ s - 8 * s * η ^ 2 ≤ parityBias n t s := by
    induction s with
    | zero => simp [parityBias]
    | succ s ih =>
      have := mul_le_mul_of_nonneg_left (ih (by omega)) (show 0 ≤ 1 - 2 * η by linarith)
      rw [pow_succ]
      push_cast
      linarith [step le, show 0 ≤ s * η ^ 3 by positivity]
  have poisson := (le_abs_self _).trans (abs_oddChance_sub_le (θ := t * η) η0 (by linarith) (by positivity) t)
  rw [sub_self, abs_zero, oddChance, flipRate] at poisson
  rw [flipChance_eq (by omega), flipRate]
  linarith [bias t le_rfl, mul_le_mul_of_nonneg_right overlap η0, exp_le_exp.2 (show -2 * θ ≤ -2 * (t * η) by linarith)]

/-! ## Many codewords side by side -/

variable {M Y Y' G : Type} [Bits M] [Bits Y] [Bits Y'] [Add Y] [Add Y'] [Fintype G]

/-- The pieces need not be independent of each other. -/
theorem HasCode.parallel {piece : Law Y} (h : HasCode M piece S δ) {noise : Law (G → Y)} (each : ∀ g, noise.map (· g) = piece) :
    HasCode (G → M) noise (card G * S) (card G * δ) := by
  obtain ⟨encode, decode, he, hd, right⟩ := h
  refine ⟨fun x g => encode (x g), fun y g => decode (y g), .pi_const fun g => he.comp_proj (.apply g),
    .pi_const fun g => hd.comp_proj (.apply g), fun x => ?_⟩
  refine (Law.pr_mono _ fun _ => Function.ne_iff.1).trans (Law.pr_exists_le_card_mul_const _ fun g => ?_)
  have := right (x g)
  rwa [← each g] at this

theorem HasCode.rewire {noise : Law Y'} {read : Y' → Y} {write : Y → Y'} (h : HasCode M (noise.map read) S δ)
    (hr : IsProj read) (hw : IsProj write) (back : ∀ y z, read (write y + z) = y + read z) : HasCode M noise S δ := by
  obtain ⟨encode, decode, he, hd, right⟩ := h
  exact ⟨_, _, hw.comp_circ he, hd.comp_proj hr, by simpa only [back, Law.pr_map] using right⟩

theorem HasCode.shorter {noise : Law Y} {κ lam : ℕ} (h : HasCode (G → Str κ) noise S δ) (fits : lam ≤ card G * κ) :
    HasCode (Str lam) noise S δ := by
  obtain ⟨encode, decode, he, hd, right⟩ := h
  obtain ⟨place⟩ : Nonempty (Fin lam ↪ G × Fin κ) := Function.Embedding.nonempty_of_card_le (by simpa using fits)
  let pad (x : Str lam) (g : G) (i : Fin κ) := Function.extend place x 0 (g, i)
  let cut (x : G → Str κ) (i : Fin lam) := x (place i).1 (place i).2
  have hp : IsProj pad := .pi fun g => .pi fun i => (IsProj.apply (g, i)).comp (IsProj.extend place .id (.const 0))
  have back (x) : cut (pad x) = x := funext (place.injective.extend_apply x 0)
  refine ⟨_, _, he.comp_proj hp, IsProj.comp_circ (g := cut) (by fun_prop) hd, fun x => ?_⟩
  exact (Law.pr_mono _ fun z wrong eq => wrong (by rw [← back x, ← eq]; simp only [back, eq])).trans (right (pad x))

/-- Inner products of distinct vectors with distinct vectors are independent. -/
theorem matching_independent {ι : Type} [Fintype ι] {ℓ : ℕ} {row col : ι → Fin ℓ} (hr : row.Injective) (hc : col.Injective) :
    ((((fixedWeight n t).iid (Fin ℓ)).prod ((fixedWeight n t).iid (Fin ℓ))).map fun p x => p.1 (row x) ⬝ᵥ p.2 (col x)) =
      bernoulliBits ι (flipChance n t) := by
  rw [bernoulliBits, flipChance, ← Law.map_eq_bernoulliBit]
  simp only [Law.iid]
  rw [Law.pi_map, Law.pi_prod, ← Law.pi_map_comp (fun _ => fixedWeight n t) hr]
  conv_rhs => enter [1, 1, 2]; rw [Law.pi_map_comp (fun _ => fixedWeight n t) hr, ← Law.pi_map_comp (fun _ => fixedWeight n t) hc]
  rfl

/-- The law of the whole noise. -/
def noiseLaw (P : Exchange) : Law P.Table := (P.recipientErrors.prod P.senderErrors).map fun p => P.noise p.1 p.2

/-- Cut each of the `ℓ` diagonals into `g` pieces of `m` blocks. -/
theorem HasCode.table {k ℓ g m b κ lam : ℕ} (h : HasCode (Str κ) ((bernoulliBits (Fin b) (flipChance (k + k) t)).iid (Fin m)) S δ)
    (pos : 0 < ℓ) (cut : ℓ = g * (m * b)) (fits : lam ≤ ℓ * g * κ) :
    HasCode (Str lam) (noiseLaw (.square k ℓ ℓ t)) (ℓ * g * S) ((ℓ * g : ℕ) * δ) := by
  have : NeZero ℓ := ⟨pos.ne'⟩
  obtain ⟨σ⟩ : Nonempty (Fin g × Fin m × Fin b ≃ Fin ℓ) := ⟨Fintype.equivOfCardEq (by simp [cut])⟩
  let read (V : Fin ℓ → Str ℓ) (p : Fin ℓ × Fin g) (x : Fin m) (y : Fin b) := V (σ (p.2, x, y) + p.1) (σ (p.2, x, y))
  let write (W : Fin ℓ × Fin g → Fin m → Str b) (j i : Fin ℓ) := W (j - i, (σ.symm i).1) (σ.symm i).2.1 (σ.symm i).2.2
  have independent (p) : ((noiseLaw (.square k ℓ ℓ t)).map read).map (· p) =
      (bernoulliBits (Fin b) (flipChance (k + k) t)).iid _ := by
    have row : (fun x => σ (p.2, x)).Injective := fun x y h => (Prod.mk.inj (σ.injective h)).2
    have := matching_independent (n := k + k) (t := t) row ((add_left_injective p.1).comp row)
    rw [bernoulliBits, Law.iid.eq_1 _ (Fin m × Fin b), Law.pi_uncurry] at this
    exact congrArg (Law.map · Function.curry) this
  have pieces : card (Fin ℓ × Fin g) = ℓ * g := by simp
  rw [← pieces] at fits ⊢
  refine ((h.parallel independent).rewire (write := write) (by fun_prop) (by fun_prop) fun W Z => ?_).shorter fits
  funext p x y
  simp [read, write]

end AlekhnovichSize.Tightness
