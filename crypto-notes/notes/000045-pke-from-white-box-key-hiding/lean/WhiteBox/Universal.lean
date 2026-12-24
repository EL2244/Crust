import Shared.Cryptography.Asymptotics
import WhiteBox.Statements
import WhiteBox.Universal.Collisions
import WhiteBox.Universal.Layers

/-!
# Random linear layers make the addresses uniform (Section 4.3)

Under any one key the access pattern is a universal hash of the input, so the leftover hash lemma makes it nearly uniform.
There are far too many keys for a union bound. But the probability of given addresses depends only on the `L` entries at
these addresses. So it is enough to control the `2 ^ (bL)` keys whose tables are constant.
-/

noncomputable section
namespace WhiteBox
open Complexity Cryptography Finset

variable {p : Params} {μ : Law (Rounds p)}

/-- The distance of the access pattern from uniform, under the worst key. -/
def accessBias (P : Rounds p) : ℝ := ⨆ T : Tables p, statDist (law (accessPattern P T)) (unif _)

theorem statDist_le_accessBias (P : Rounds p) (T : Tables p) : statDist (law (accessPattern P T)) (unif _) ≤ accessBias P :=
  Finite.le_ciSup (fun T => statDist (law (accessPattern P T)) (unif _)) T

theorem accessBias_nonneg (P : Rounds p) : 0 ≤ accessBias P := (statDist_nonneg ..).trans (statDist_le_accessBias P 0)

/-- Whether the addresses are `c` depends only on the entries `T[c]`. -/
theorem accessPattern_eq_iff (P : Rounds p) (T : Tables p) (c : Addresses p) (v : Block p) :
    accessPattern P T v = c ↔ accessPattern P (constTables (entries T c)) v = c := by
  have agree {T T' : Tables p} (same : entries T' c = entries T c) (h : accessPattern P T v = c) :
      accessPattern P T' v = c :=
    (funext fun _ => congrArg addr (state_congr fun i _ => h ▸ congrFun same i)).trans h
  exact ⟨agree rfl, agree rfl⟩

/-- The constant tables control all keys, by the Cauchy–Schwarz inequality. -/
theorem accessBias_sq_le (P : Rounds p) :
    (2 * accessBias P) ^ 2 ≤
      Fintype.card (Addresses p) * ∑ s : Entries p, squaredBias (law (accessPattern P (constTables s))) := by
  obtain ⟨T, worst⟩ : ∃ T, statDist (law (accessPattern P T)) (unif _) = accessBias P := exists_eq_ciSup_of_finite
  let d (s : Entries p) (c : Addresses p) : ℝ :=
    (law (accessPattern P (constTables s))).mass c - 1 / Fintype.card (Addresses p)
  have distance : 2 * accessBias P = ∑ c, |d (entries T c) c| := by
    rw [← worst, statDist_eq_half_sum, mul_div_cancel₀ _ two_ne_zero]
    exact sum_congr rfl fun c _ => congrArg₂ (|· - ·|) (Law.pr_congr (unif _) (accessPattern_eq_iff P T c)) (mass_unif c)
  rw [distance]
  refine sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  calc ∑ c, |d (entries T c) c| ^ 2 ≤ ∑ c, ∑ s, d s c ^ 2 :=
        sum_le_sum fun c _ => (sq_abs _).trans_le (single_le_sum (f := (d · c ^ 2)) (fun _ _ => sq_nonneg _) (mem_univ _))
    _ = _ := sum_comm

/-- **Lemma 4.5.** -/
theorem universal_rounds_spread_addresses : UniversalRoundsSpreadAddresses := by
  intro p μ universal
  have squared : (μ.ex fun P => 2 * accessBias P) ^ 2 ≤ 2 ^ ((p.a + p.b) * p.L) / 2 ^ p.n :=
    calc _ ≤ Fintype.card (Addresses p) *
            ∑ s : Entries p, μ.ex fun P => squaredBias (law (accessPattern P (constTables s))) := by
          rw [← Law.ex_sum, ← Law.ex_const_mul]
          exact (μ.ex_sq_le _).trans (μ.ex_mono accessBias_sq_le)
      _ ≤ Fintype.card (Addresses p) * ∑ _s : Entries p, (1 / Fintype.card (Block p) : ℝ) := by
          gcongr
          exact ex_squaredBias_le (universal.isUniversalHash _)
      _ = _ := by simp [add_mul, pow_add, pow_mul, div_eq_mul_inv, mul_assoc]
  have bound := Real.le_sqrt_of_sq_le squared
  rw [Law.ex_const_mul] at bound
  change μ.ex accessBias ≤ _
  linarith

theorem IsUniversal.ex_accessBias_le (universal : IsUniversal μ) {t : ℕ} (long : (p.a + p.b) * p.L + 2 * t ≤ p.n) :
    μ.ex accessBias ≤ 1 / 2 ^ t := by
  refine (universal_rounds_spread_addresses p μ universal).trans
    ((half_le_self (Real.sqrt_nonneg _)).trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩))
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_pow, one_mul, ← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

section
variable {Ω : Type} [Finite Ω] [Nonempty Ω] (P : Ω → Rounds p) (T : Ω → Tables p)

/-- The coins that chose the permutations and the key may be revealed. -/
theorem statDist_le_ex_accessBias :
    statDist (law fun x : Ω × Block p => (x.1, accessPattern (P x.1) (T x.1) x.2)) (unif _) ≤ (law P).ex accessBias := by
  rw [law_prod, unif_prod]
  exact (statDist_bind_le_ex ..).trans <| (unif Ω).ex_mono fun ω =>
    (statDist_map_le (law (accessPattern (P ω) (T ω))) (unif _) (ω, ·)).trans (statDist_le_accessBias ..)

/-- So the access pattern is nearly uniform if the block is long and the permutations are nearly universal. -/
theorem IsUniversal.statDist_access_le (universal : IsUniversal μ) {t : ℕ} (long : (p.a + p.b) * p.L + 2 * t ≤ p.n) :
    statDist (law fun x : Ω × Block p => (x.1, accessPattern (P x.1) (T x.1) x.2)) (unif _) ≤
      statDist (law P) μ + 1 / 2 ^ t := by
  have near := (close_statDist (law P) μ).abs_ex_sub_le accessBias_nonneg fun _ => ciSup_le fun _ => statDist_le_one ..
  exact (statDist_le_ex_accessBias P T).trans (by linarith [(abs_le.1 near).2, universal.ex_accessBias_le long])

end

/-- **Lemma 4.5,** for a generator. -/
theorem universal_rounds_give_uniform_access : UniversalRoundsGiveUniformAccess := fun _ G _ universal near long =>
  (near.add .inv_two_pow).of_le <| .of_forall fun t => (abs_of_nonneg (statDist_nonneg ..)).trans_le <|
    (universal t).statDist_access_le (fun ρ => (G t).round ((G t).pub ρ)) (fun ρ => ((G t).key ρ).1) (long t)

theorem isUniversal_permutations : IsUniversal (law fun (P : Permutations p) ℓ x => P ℓ x) :=
  isUniversal_of_shears (Γ := Equiv.Perm (Block p)) (fun B => ⟨(shear_involutive B).toPerm, fun _ => rfl⟩) 1

/-- **The three examples** of Section 4.3. -/
theorem examples_of_universal_rounds : ExamplesOfUniversalRounds := fun _ Q =>
  ⟨isUniversal_permutations, isUniversal_of_shears exists_invertible_shear Q,
    isUniversal_of_layers shear (fun B => (shear_involutive B).bijective) isUniversalHash_shear Q⟩

end WhiteBox
