import BeyondAlekhnovich.UniformFactor.HiddenNoise
import BeyondAlekhnovich.UniformFactor.Cover
import BeyondAlekhnovich.Conventions.Cosets
import BeyondAlekhnovich.Rewriting.Rule

/-!
# Absorbing a product into one with a uniform factor (Lemma 12.2)

Suppose that the noise of a pad contains a product `L W` of low rank. We add `(Γ(ψ) + D X + L X') Ω` to the pad, where
`Γ(ψ) + D X` comes from the rewriting rule, and `X'` and `Ω` are uniform. The matrix in parentheses is pseudorandom, so
it does not betray `L`. The new noise is `(L X' + D X) Ω`, and it absorbs `L W`, which only shifts the uniform `Ω`.
Here `D` and `X` need not be uniform. The form with uniform factors is in `UniformNoise/Products.lean`.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

/-- The rewriting rule with a secret factor of size `1 × 1`: a pad for matrices, with noise of low rank. -/
theorem exists_lowRank_pad (hard : Assumption) (θ : ℕ) : ∃ a, ∀ {p : ℕ} (R : Index p) (u : ℕ), 4 ≤ u → p ≤ u + θ →
    ∃ noise : ∀ n, Law (R n → Fin (n ^ (u + 1)) → F2), HasPad (· ^ a) noise ∧
      ∀ᶠ n in atTop, ∀ Z ∈ (noise n).support, RankLE Z ((n : ℝ) ^ u) := by
  obtain ⟨c, rule⟩ := rewriting hard
  refine ⟨c * (θ + 5 + 1), fun R u hu hp => ?_⟩
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le' hu
  refine CanLookUniform.exists_hasPad (P := fun n Z => RankLE Z ((n : ℝ) ^ (h + 4)))
    ((rule (θ + 5) h 0 R (.digits (h + 4 + 1)) (.digits 0) (.digits 0) (fun _ => Unit) (by omega) (by omega)).map 1
      (.of_forall fun n => ?_))
  let o : Fin (n ^ 0) := ⟨0, by simp⟩
  refine ⟨fun G => G, F2.linearMap (.mk' (fun T r w => T () (r, o) (w, o)) fun _ _ => rfl), degLE_of_affine .id,
    fun Z => ⟨fun _ r w => Z r.1 w.1, rfl⟩, fun G T form => ?_⟩
  obtain ⟨S, E, rank, eq⟩ := form ()
  refine ⟨fun ν => S ν o o, _, rank.submatrix (·, o) (·, o), funext₂ fun r w => (eq (r, o) (w, o)).trans ?_⟩
  simp only [combine, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (S _ o o)]

/-- For every secret matrix `M` of low rank, there is hidden noise `L` of which `M` is a multiple. -/
theorem exists_covering_noise (hard : Assumption) (θ : ℕ) : ∃ a, ∀ {p : ℕ} (R : Index p) (β : ℕ → Type)
    [∀ n, Fintype (β n)] (u : ℕ), 4 ≤ u → p ≤ u + θ →
    ∃ cover : ∀ n, (R n → β n → F2) → Law (R n → Fin (n ^ (u + 1)) → F2), HiddenNoise (· ^ a) cover ∧
      ∀ᶠ n : ℕ in atTop, ∀ M, RankLE M ((n : ℝ) ^ u) → ∀ L ∈ (cover n M).support, ∃ Q, leftMul L Q = M := by
  obtain ⟨a, pads⟩ := exists_lowRank_pad hard θ
  refine ⟨a, fun R β _ u hu hp => ?_⟩
  obtain ⟨noise, pad, low⟩ := pads R u hu hp
  have inner (n : ℕ) : ⌊(n : ℝ) ^ u⌋₊ ≤ Fintype.card (Fin (n ^ u)) := by
    rw [← Nat.cast_pow, Nat.floor_natCast, Fintype.card_fin]
  choose! L Q factors using fun (n : ℕ) (M : R n → β n → F2) (h : RankLE M ((n : ℝ) ^ u)) => h.exists_leftMul _ (inner n)
  let more (n : ℕ) (M : R n → β n → F2) := law fun X' : Fin (n ^ u) → Fin (n ^ (u + 1)) → F2 => leftMul (L n M) X'
  have rare : ∀ᶠ n in atTop, ∀ M,
      ((more n M + noise n).pr fun L' => ¬∃ Q', leftMul L' Q' = leftMul (L n M) (Q n M)) ≤ 1 / 2 ^ n := by
    filter_upwards [low, eventually_ge_atTop 3] with n low hn M
    have wide : n ^ u + n ^ u + n ≤ n ^ (u + 1) := by
      have := Nat.le_self_pow (by omega : u ≠ 0) n
      have := Nat.mul_le_mul_left (n ^ u) hn
      rw [Nat.pow_succ]
      omega
    refine (Law.ex_comm (more n M) (noise n) _).le.trans (Law.ex_le_const_support _ fun Z hZ => ?_)
    obtain ⟨D, X, rfl⟩ := (low Z hZ).exists_leftMul _ (inner n)
    refine le_trans (le_of_eq rfl) ((pr_not_covered (L n M) D X (Q n M)).trans ?_)
    rw [Fintype.card_fin, Fintype.card_fin, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ one_le_two wide
  refine ⟨_, (pad.hides (PolyBounded.id.pow a) more).cond Negligible.inv_two_pow rare, ?_⟩
  filter_upwards [rare, eventually_gt_atTop 0] with n rare hn M rank L' hL'
  have small : (1 : ℝ) / 2 ^ n < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two hn.ne')
  have rare := rare M
  rw [Law.pr_not] at rare
  obtain ⟨Q', h⟩ := ((Law.mem_support_cond (by linarith)).1 hL').2
  exact ⟨Q', h.trans (factors n M rank).symm⟩

section
variable {k k' : ℕ → ℕ} {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)] [∀ n, Finite (V n)]

/-- There is a pad of length `k` whose noise is uniform on a secret random coset `F + S` that satisfies `P`. -/
def HasCosetPad (k : ℕ → ℕ) (P : ∀ n, Submodule F2 (V n) → V n → Prop) : Prop :=
  ∃ noise, HasPad k noise ∧ ∀ᶠ n in atTop, RandomCoset (noise n) (P n)

/-- Any pad is of this kind, with `S = 0`. -/
theorem CanLookUniform.hasCosetPad {P : ∀ n, V n → Prop}
    (h : CanLookUniform fun n (G : Fin (k n) → V n) T => ∃ ψ E, P n E ∧ T = combine G ψ + E) :
    HasCosetPad k fun n S F => S = ⊥ ∧ P n F :=
  let ⟨noise, pad, form⟩ := h.exists_hasPad
  ⟨noise, pad, form.mono fun _ form => .of_support fun F hF => ⟨rfl, form F hF⟩⟩

end

/-- **Absorbing.** Let the noise of a pad contain a matrix `M` of rank at most `n ^ u`, arranged in any way `e`, and let
this rank be at least a fraction `1 / n ^ θ` of the number of rows. At the price of `n ^ a` more secret bits, `M` can be
replaced by a product `L Ω` of inner dimension `n ^ (u + 1)` in which `Ω` is fresh and uniform. -/
theorem absorb (hard : Assumption) (θ : ℕ) : ∃ a, ∀ {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)]
    [∀ n, Bits (V n)] [∀ n, Finite (V n)] [PolySpace V] {p : ℕ} (R : Index p) {β : ℕ → Type} [∀ n, Fintype (β n)]
    (e : ∀ n, (R n → β n → F2) →ₗ[F2] V n) (u : ℕ) {k : ℕ → ℕ} {P Q : ∀ n, Submodule F2 (V n) → V n → Prop},
    4 ≤ u → p ≤ u + θ → PolyBounded k → HasCosetPad k P →
    (∀ᶠ n : ℕ in atTop, ∀ S F, P n S F → ∃ M F', RankLE M ((n : ℝ) ^ u) ∧ F = e n M + F' ∧
      ∀ L : R n → Fin (n ^ (u + 1)) → F2, Q n (S ⊔ LinearMap.range (e n ∘ₗ leftMul L)) F') →
    HasCosetPad (fun n => k n + n ^ a) Q := by
  obtain ⟨a, covers⟩ := exists_covering_noise hard θ
  refine ⟨a, ?_⟩
  rintro V _ _ _ _ _ p R β _ e u k P Q hu hp hk ⟨noise, pad, cosets⟩ step
  obtain ⟨cover, hidden, covered⟩ := covers R β u hu hp
  choose ρ eq form using fun n => RandomCoset.exists_law (noise n) (P n)
  let M (n : ℕ) (x : Submodule F2 (V n) × V n) := Classical.epsilon fun M => ∃ F', RankLE M ((n : ℝ) ^ u) ∧
    x.2 = e n M + F' ∧ ∀ L : R n → Fin (n ^ (u + 1)) → F2, Q n (x.1 ⊔ LinearMap.range (e n ∘ₗ leftMul L)) F'
  rw [funext eq] at pad
  refine ⟨_, pad.add_hidden ((hidden.comp M).map (PolyBounded.id.pow a) (fun n => unif (Fin (n ^ (u + 1)) → β n → F2))
    fun n Ω => e n ∘ₗ leftMul.flip Ω) hk (PolyBounded.id.pow a), ?_⟩
  filter_upwards [cosets, covered, step] with n cosets covered step
  refine .bind _ fun x hx => ?_
  obtain ⟨F', rank, split, goal⟩ := Classical.epsilon_spec (step _ _ (form n cosets x hx))
  have mixture : uniformCoset x.1 x.2 + ((cover n (M n x)).bind fun L => (unif _).map fun Ω => (e n ∘ₗ leftMul.flip Ω) L) =
      (cover n (M n x)).bind fun L => uniformCoset x.1 x.2 + law fun Ω => (e n ∘ₗ leftMul L) Ω + 0 :=
    Law.ext' fun φ => by simp only [ex_add_law, Law.ex_bind, add_zero]; exact Law.ex_comm ..
  refine mixture ▸ RandomCoset.bind _ fun L hL => ?_
  obtain ⟨Ω, hΩ⟩ := covered _ rank L hL
  have absorbed : e n (M n x) ∈ x.1 ⊔ LinearMap.range (e n ∘ₗ leftMul L) := Submodule.mem_sup_right ⟨Ω, congrArg (e n) hΩ⟩
  rw [law_eq_uniformCoset, uniformCoset_add, add_zero, show x.2 = e n (M n x) + F' from split, uniformCoset_shift absorbed]
  exact .single (goal L)

end BeyondAlekhnovich
