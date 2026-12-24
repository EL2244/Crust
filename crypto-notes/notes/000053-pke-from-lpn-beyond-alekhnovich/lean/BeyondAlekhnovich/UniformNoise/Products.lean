import BeyondAlekhnovich.UniformNoise.Pads

/-!
# Products with uniform factors (Lemmas 12.1 and 12.2)

These are the paper's steps in the paper's order: a pad for one matrix whose noise has two nearly uniform factors, and
absorbing with this pad. The main theorems do not depend on this file.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

/-- Binary matrices with `R` rows and `C` columns. -/
abbrev Rect (R C : ℕ) : Type := Matrix (Fin R) (Fin C) F2

/-- A product of two independent uniform matrices with inner dimension `w`. -/
def uniformProduct (R C w : ℕ) : Law (Rect R C) := law fun p : Rect R w × Rect w C => p.1 * p.2

/-- A uniform column times a uniform row. -/
def uniformRankOne (R C : ℕ) : Law (Rect R C) := law fun p : Str R × Str C => Matrix.of fun r c => p.1 r * p.2 c

section
variable {R R' C C' b c w n : ℕ}

theorem uniformProduct_eq_smul (R C w : ℕ) : uniformProduct R C w = w • uniformRankOne R C := by
  let terms : Rect R w × Rect w C ≃ (Fin w → Str R × Str C) :=
    ⟨fun p i => (fun r => p.1 r i, p.2 i), fun ω => (.of fun r i => (ω i).1 r, .of fun i => (ω i).2),
      fun _ => rfl, fun _ => rfl⟩
  rw [uniformRankOne, smul_law_eq, ← law_equiv terms]
  exact law_congr fun p => Matrix.ext fun r c => by rw [Matrix.sum_apply]; rfl

theorem card_pow_div_le {α β : Type} [Fintype α] [Fintype β] (gap : Fintype.card α + n ≤ Fintype.card β) :
    (Fintype.card F2 : ℝ) ^ Fintype.card α / (Fintype.card F2 : ℝ) ^ Fintype.card β ≤ 1 / 2 ^ n := by
  simp only [ZMod.card, Nat.cast_ofNat]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) gap

/-- Multiplying a matrix on both sides. -/
def twoSided (M : Rect R R' × Rect C' C) : (Fin R' → Fin C' → F2) →ₗ[F2] Rect R C :=
  F2.linearMap <| .mk' (fun Z => M.1 * Matrix.of Z * M.2) fun Z Z' =>
    show M.1 * (Matrix.of Z + Matrix.of Z') * M.2 = _ by rw [Matrix.mul_add, Matrix.add_mul]

/-- Uniform factors on both sides turn any matrix of rank `w` into a uniform product of inner dimension `w`. -/
theorem law_twoSided {Z : Fin R' → Fin C' → F2} (h : (Matrix.of Z).rank = w) :
    (law fun M : Rect R R' × Rect C' C => twoSided M Z) = uniformProduct R C w := by
  obtain ⟨D, X, eq, hD, hX⟩ := Matrix.exists_rank_factorization h
  obtain ⟨B, hB⟩ := Matrix.rank_eq_card_width_iff_exists_left_inverse.1 (hD.trans (Fintype.card_fin _).symm)
  obtain ⟨A, hA⟩ := Matrix.rank_eq_card_height_iff_exists_right_inverse.1 (hX.trans (Fintype.card_fin _).symm)
  have factors : (law fun M : Rect R R' × Rect C' C => (M.1 * D, X * M.2)) = unif (Rect R w × Rect w C) :=
    law_of_surjective (.mk' (fun M : Rect R R' × Rect C' C => ((M.1 * D, X * M.2) : Rect R w × Rect w C))
        fun _ _ => Prod.ext (Matrix.add_mul ..) (Matrix.mul_add ..))
      fun P => ⟨(P.1 * B, A * P.2), Prod.ext (show P.1 * B * D = _ by rw [Matrix.mul_assoc, hB, Matrix.mul_one])
        (show X * (A * P.2) = _ by rw [← Matrix.mul_assoc, hA, Matrix.one_mul])⟩
  rw [uniformProduct, ← law_comp factors]
  exact law_congr fun M => show M.1 * Matrix.of Z * M.2 = M.1 * D * (X * M.2) by simp only [eq, Matrix.mul_assoc]

/-- The two factors can be chosen of full rank, so that they keep a uniform matrix uniform. -/
theorem exists_twoSided (hn : 2 ≤ n) (rows : R + n ≤ R') (columns : C + n ≤ C') : ∃ σ : Law (Rect R R' × Rect C' C),
    (∀ M ∈ σ.support, Function.Surjective (twoSided M)) ∧
      ∀ Z, Close (1 / 2 ^ n + 1 / 2 ^ n) (σ.map fun M => twoSided M Z) (uniformProduct R C (Matrix.of Z).rank) := by
  have rare : ((unif (Rect R R' × Rect C' C)).pr fun M => ¬FullRank M.1 M.2) ≤ 1 / 2 ^ n + 1 / 2 ^ n := by
    refine (Law.pr_le_add _ (F := fun M : Rect R R' × Rect C' C => M.1.rank ≠ Fintype.card (Fin R))
      (G := fun M : Rect R R' × Rect C' C => M.2.rank ≠ Fintype.card (Fin C)) fun M h => not_and_or.1 fun full => h
        ⟨Matrix.rank_eq_card_height_iff_exists_right_inverse.1 full.1,
          Matrix.rank_eq_card_width_iff_exists_left_inverse.1 full.2⟩).trans (add_le_add ?_ ?_)
    · exact (pr_unif_fst fun A : Rect R R' => A.rank ≠ Fintype.card (Fin R)).trans_le
        (Matrix.pr_rank_ne_card_height_le.trans (card_pow_div_le (by simpa using rows)))
    · exact (pr_unif_snd fun A : Rect C' C => A.rank ≠ Fintype.card (Fin C)).trans_le
        (Matrix.pr_rank_ne_card_width_le.trans (card_pow_div_le (by simpa using columns)))
  have possible : 0 < (unif (Rect R R' × Rect C' C)).pr fun M => FullRank M.1 M.2 := by
    have : (1 : ℝ) / 2 ^ n ≤ 1 / 2 ^ 2 := one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) hn)
    have quarter : (1 : ℝ) / 2 ^ 2 = 1 / 4 := by norm_num
    rw [Law.pr_not] at rare
    linarith
  refine ⟨_, fun M hM Z => ?_, fun Z => (congrArg (Close _ _) (law_twoSided (Z := Z) rfl)).mp
    (((close_cond _ _).mono rare).symm.map _)⟩
  obtain ⟨⟨A, hA⟩, B, hB⟩ := ((Law.mem_support_cond possible).1 hM).2
  refine ⟨A * (Z * B), show M.1 * (A * (Z * B)) * M.2 = Z from ?_⟩
  rw [← Matrix.mul_assoc M.1, hA, Matrix.one_mul, Matrix.mul_assoc, hB, Matrix.mul_one]

/-- If the rows of `X'` and `X` are independent, then `(X' Ω + W, X Ω)` is uniform for a uniform `Ω`. -/
theorem law_mul_of_independent_rows {X' : Rect c C} {X : Rect w C}
    (h : (Matrix.fromRows X' X).rank = Fintype.card (Fin c ⊕ Fin w)) (W : Rect c b) :
    (law fun Ω : Rect C b => (X' * Ω + W, X * Ω)) = unif (Rect c b × Rect w b) := by
  obtain ⟨B, hB⟩ := Matrix.rank_eq_card_height_iff_exists_right_inverse.1 h
  have unshifted : (law fun Ω : Rect C b => (X' * Ω, X * Ω)) = unif (Rect c b × Rect w b) :=
    law_of_surjective (.mk' (fun Ω : Rect C b => ((X' * Ω, X * Ω) : Rect c b × Rect w b))
        fun _ _ => Prod.ext (Matrix.mul_add ..) (Matrix.mul_add ..))
      fun T => ⟨B * Matrix.fromRows T.1 T.2, Prod.ext_iff.2 (Matrix.fromRows_inj.eq_iff.1 (show Matrix.fromRows (X' * _) (X * _) = _ by
        rw [← Matrix.fromRows_mul, ← Matrix.mul_assoc, hB, Matrix.one_mul]))⟩
  refine Eq.trans (law_congr fun Ω => ?_) ((law_comp unshifted (· + (W, 0))).trans (law_add_right _))
  simp

/-- The new noise at one value of the security parameter. -/
theorem close_absorbed {V : Type} [AddCommGroup V] [Module F2 V] (e : Rect R b →ₗ[F2] V) (L : Rect R c) (W : Rect c b)
    (F : V) {ν : Law (Rect R C)} {ε : ℝ} (h : Close ε ν (uniformProduct R C w)) (gap : c + w + n ≤ C) :
    Close (ε + 1 / 2 ^ n)
      (Law.pure (e (L * W) + F) +
        ((law fun X' : Rect c C => L * X') + ν).bind fun Z => (unif (Rect C b)).map fun Ω => e (Z * Ω))
      (law fun p : Rect R w × Rect c b × Rect w b => e (L * p.2.1 + p.1 * p.2.2) + F) := by
  let G (Z : Rect R C) : Law V :=
    (unif (Rect c C)).bind fun X' => law fun Ω : Rect C b => e (L * W) + F + e ((L * X' + Z) * Ω)
  have first : Law.pure (e (L * W) + F) +
      (((law fun X' : Rect c C => L * X') + ν).bind fun Z => (unif (Rect C b)).map fun Ω => e (Z * Ω)) = ν.bind G :=
    Law.ext' fun φ => by
      simp only [G, ex_add_law, Law.ex_pure, Law.ex_bind, Law.ex_map, ex_law]
      exact Law.ex_comm ..
  have second : (uniformProduct R C w).bind G = (unif (Rect R w)).bind fun D => (unif (Rect c C × Rect w C)).bind fun X =>
      law fun Ω : Rect C b => e (L * (X.1 * Ω + W) + D * (X.2 * Ω)) + F :=
    Law.ext' fun φ => by
      simp only [G, uniformProduct, Law.ex_bind, ex_law, ex_unif_pair]
      refine Law.ex_congr _ fun D => (Law.ex_comm ..).trans (Law.ex_congr _ fun X' => Law.ex_congr _ fun X =>
        Law.ex_congr _ fun Ω => congrArg φ ?_)
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, map_add]
      abel
  have stacked : (law fun X : Rect c C × Rect w C => Matrix.fromRows X.1 X.2) = unif (Matrix (Fin c ⊕ Fin w) (Fin C) F2) :=
    law_bijective ⟨fun _ _ h => Prod.ext_iff.2 (Matrix.fromRows_inj.eq_iff.1 h),
      fun Y => ⟨(Y.toRows₁, Y.toRows₂), Matrix.fromRows_toRows Y⟩⟩
  rw [first, law_prod]
  refine (h.bind_left G).trans (second ▸ .bind _ fun D => ?_)
  rw [← Law.bind_const (unif (Rect c C × Rect w C)) (law _)]
  refine (Close.of_bad _ (bad := fun X : Rect c C × Rect w C => (Matrix.fromRows X.1 X.2).rank ≠ Fintype.card (Fin c ⊕ Fin w))
    fun X good => ?_).mono ((pr_unif_comp stacked fun Y => Y.rank ≠ Fintype.card (Fin c ⊕ Fin w)).trans_le
      (Matrix.pr_rank_ne_card_height_le.trans (card_pow_div_le (by simpa using gap))))
  exact law_comp (law_mul_of_independent_rows (not_not.1 good) W) fun q => e (L * q.1 + D * q.2) + F

end

/-- **Lemma 12.1.** For matrices with `n ^ m` rows and `3 w` columns, where `w = n ^ (m - θ)`, there is a pad whose noise is
statistically close to a product of uniform factors with inner dimension `w`. Its length depends only on `θ`. -/
theorem uniform_product_pad (hard : Assumption) (θ : ℕ) : ∃ a, ∀ u m, 4 ≤ u → m = u + θ →
    ∃ noise : ∀ n, Law (Rect (n ^ m) (3 * n ^ u)), HasPad (· ^ a) noise ∧
      ∀ᶠ n in atTop, Close (1 / 2 ^ n + 1 / 2 ^ n) (noise n) (uniformProduct (n ^ m) (3 * n ^ u) (n ^ u)) := by
  obtain ⟨a, pads⟩ := exists_lowRank_pad hard (θ + 1)
  obtain ⟨a', longer⟩ := polyBounded_iff_eventually.1 ((PolyBounded.id.pow a).add .id)
  refine ⟨a', fun u m hu hm => ?_⟩
  have : PolyCard fun n => Fin (3 * n ^ u) := .fin ((PolyBounded.const 3).mul (PolyBounded.id.pow u))
  obtain ⟨noise, pad, low⟩ := pads (.digits (m + 1)) u hu (by omega)
  have gap {n e : ℕ} (hn : 4 ≤ n) (he : e ≠ 0) : 3 * n ^ e + n ≤ n ^ (e + 1) := by
    have := Nat.le_self_pow he n
    have := Nat.mul_le_mul_left (n ^ e) hn
    rw [pow_succ]
    omega
  obtain ⟨σ, hσ⟩ := Filter.skolem.1 ((eventually_ge_atTop 4).mono fun n hn =>
    exists_twoSided (R := n ^ m) (R' := n ^ (m + 1)) (C := 3 * n ^ u) (C' := n ^ (u + 1)) (n := n) (by omega)
      (by have := gap hn (by omega : m ≠ 0); omega) (gap hn (by omega)))
  have randomized : HasPad (· ^ a) fun n => (noise n).bind fun Z => (σ n).map fun M => twoSided M Z :=
    funext (fun n => Law.bind_comm (σ n) (noise n) fun M Z => Law.pure (twoSided M Z)) ▸
      pad.map (PolyBounded.id.pow a) σ (fun _ => twoSided) (hσ.mono fun _ => And.left)
  refine ⟨_, (randomized.add_hidden ((hiddenNoise_copies fun n => uniformRankOne (n ^ m) (3 * n ^ u)).comp
    fun n Z => n ^ u - (Matrix.of Z).rank) (PolyBounded.id.pow a) .id).mono (PolyBounded.id.pow a') longer, ?_⟩
  filter_upwards [hσ, low, (by growth : ∀ᶠ n : ℕ in atTop, n ^ u < 2 ^ n)] with n hσ low small
  rw [← Law.bind_const (noise n) (uniformProduct (n ^ m) (3 * n ^ u) (n ^ u))]
  refine .bind_support _ fun Z hZ => (congrArg (Close _ _) ?_).mp (close_add_law (hσ.2 Z) _)
  have rank : (Matrix.of Z).rank ≤ n ^ u := Nat.cast_le.1 ((low Z hZ).trans_eq (Nat.cast_pow n u).symm)
  rw [Nat.mod_eq_of_lt (by omega), uniformProduct_eq_smul, uniformProduct_eq_smul, ← add_nsmul, Nat.add_sub_cancel' rank]

/-- **Lemma 12.2.** Let the noise of a pad be `L W + F`, where `(L, W, F)` has any joint law `ρ`, the matrix `L` has
`n ^ m` rows and at most `w = n ^ (m - θ)` columns, and the product is arranged in any way `e`. At the price of `n ^ a`
more secret bits, the noise becomes statistically close to `L W₁ + D W₂ + F`, where `D` has `w` columns and `D`, `W₁`,
`W₂` are uniform and independent of `(L, F)`. -/
theorem absorb_uniform (hard : Assumption) (θ : ℕ) : ∃ a, ∀ {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)]
    [∀ n, Bits (V n)] [∀ n, Finite (V n)] [PolySpace V] (u m : ℕ) {b c k : ℕ → ℕ}
    (e : ∀ n, Rect (n ^ m) (b n) →ₗ[F2] V n) (ρ : ∀ n, Law (Rect (n ^ m) (c n) × Rect (c n) (b n) × V n)),
    4 ≤ u → m = u + θ → (∀ᶠ n in atTop, c n ≤ n ^ u) → PolyBounded k →
    (HasPad k fun n => (ρ n).map fun x => e n (x.1 * x.2.1) + x.2.2) →
    ∃ noise, HasPad (fun n => k n + n ^ a) noise ∧ ∀ᶠ n in atTop, Close (1 / 2 ^ n + 1 / 2 ^ n + 1 / 2 ^ n) (noise n)
      ((ρ n).bind fun x => law fun p : Rect (n ^ m) (n ^ u) × Rect (c n) (b n) × Rect (n ^ u) (b n) =>
        e n (x.1 * p.2.1 + p.1 * p.2.2) + x.2.2) := by
  obtain ⟨a, pads⟩ := uniform_product_pad hard θ
  refine ⟨a, ?_⟩
  intro V _ _ _ _ _ u m b c k e ρ hu hm narrow hk given
  have : PolyCard fun n => Fin (3 * n ^ u) := .fin ((PolyBounded.const 3).mul (PolyBounded.id.pow u))
  obtain ⟨noise, pad, close⟩ := pads u m hu hm
  have hidden := (pad.hides (PolyBounded.id.pow a) fun n (x : Rect (n ^ m) (c n) × Rect (c n) (b n) × V n) =>
    law fun X' : Rect (c n) (3 * n ^ u) => x.1 * X').map (PolyBounded.id.pow a) (fun n => unif (Rect (3 * n ^ u) (b n)))
      fun n Ω => e n ∘ₗ (mulLinearMap F2).flip Ω
  refine ⟨_, HasPad.add_hidden (ρ := ρ) (ν := fun n x => Law.pure (e n (x.1 * x.2.1) + x.2.2)) given hidden hk
    (PolyBounded.id.pow a), ?_⟩
  filter_upwards [close, narrow] with n close narrow
  exact .bind _ fun x => close_absorbed (e n) x.1 x.2.1 x.2.2 close
    (by have := Nat.le_self_pow (by omega : u ≠ 0) n; omega)

end BeyondAlekhnovich
