import BlockCiphers.SchemeSecurity.Background.Arithmetic.ComparingSecurityLevels
import BlockCiphers.SchemeSecurity.HintProblem.PolynomialSizeHintProblem
import BlockCiphers.SchemeSecurity.HintProblem.QuasipolynomialHintHardness
import ThreeXors.IndependentFactors.ShallowCircuit.LabelsOfSmallDepth

/-! A hard hint problem for any map of polynomial size gives one whose labels have small branching programs and
small depth (`exists_labels''`), by garbling the map under a shallow weak pseudorandom function. Hardness in the
worst case over all circuits provides such a map through a universal circuit (`hardAt_of_hintsHard`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace Pke.WeakPrfs
open Filter Notions Pke.Keys Pke.BiasedNoise Pke.IndependentFactors Pke.Split

theorem shallowHard : ∃ k, ∀ᶠ M in atTop, ∀ {A : Type} [Finite A] {n r₀ v lam π B s : ℕ} {ε : ℝ}
    {g : V r₀ × V v → Fin v → V n} (i₀ : Fin v) {f : V lam → V π → F2}, HasCirc g M → Helped A f s ε →
    HasProg (fun p : V lam × V π => f p.1 p.2) B →
    2 ≤ v → lam ≤ n → n ≤ M → r₀ ≤ M → v ≤ M → B ≤ M → π ≤ M → M ^ k ≤ Nat.card A →
    ∃ m ≤ M ^ k, ∃ r ≤ M ^ k, ∃ (φ : V r × V m → Fin m → V lam) (v₀ : Fin m), HasProgs φ (8 * B + 29) ∧
      (∀ D S, HasTower (fun p : V lam × V π => f p.1 p.2) D S → 1 ≤ S → HasTowers φ (D + 7) (14 * S + 38 ^ 2)) ∧
      ∀ Z ≤ s, ∀ (Z' : ℕ) (η η' : ℝ), Z + M ^ k ≤ Z' → η' + M ^ k * ε ≤ η → Solved φ v₀ Z η → Solved g i₀ Z' η' := by
  refine ⟨14, (eventually_ge_atTop 400).mono
    fun M large A _ n r₀ v lam π B s ε g i₀ f circ₀ prg progs two hlam hn hr hv hB hπ hA => ?_⟩
  have : Nontrivial (Fin v) := Fin.nontrivial_iff_two_le.2 two
  have circ : HasCirc (fun p i => resize n lam (g p i)) M :=
    IsProj.comp_circ (g := fun (y : Fin v → V n) i => resize n lam (y i)) (by fun_prop) circ₀
  have shallow := exists_shallow'' (A := A) i₀ circ progs rfl
  have key := hlam.trans hn
  generalize hm : (_ + _ + Fintype.card (Fin v) * (lam + 1)) * (lam + 1) = m at shallow
  have nodes : m ≤ M ^ 8 := by
    simp only [← hm, len_fun, len_F2, Fintype.card_fin]
    monomial_bound large
  obtain ⟨φ, v₀, small, tower, reduce⟩ := shallow (le_trans (by monomial_bound large) hA)
  refine ⟨m, by monomial_bound large, _, by monomial_bound large, φ, v₀, small, tower,
    fun Z hs Z' η η' hZ hη solved => ?_⟩
  have cut : law (resize n lam) = unif _ :=
    law_of_surjective (resize n lam).toAddMonoidHom (Function.LeftInverse.surjective (resize_resize hlam))
  refine (Solved.of_cut isProj_resize cut (reduce _ _ prg Z hs η solved)).mono
    ((Nat.add_le_add_left (by monomial_bound large) Z).trans hZ) ?_
  have loss : 2 * m * ε ≤ M ^ 14 * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by monomial_bound large : 2 * m ≤ M ^ 14)) prg.nonneg
  linarith

variable {δ α β γ y : ℝ} {w : ℕ → ℕ}

private theorem upExp_floor' (β : ℝ) : UpExp (fun n => ⌊(n : ℝ) ^ β⌋₊) (max β 0) :=
  (upExp_floor_rpow (le_max_right β 0)).of_le <| (eventually_ge_atTop 1).mono fun _ hn =>
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn) (le_max_left β 0))

private theorem add_le_one_div' {z g h t : ℕ} (hg : z + 1 ≤ g) (ht : h + (z + 1) ≤ t) :
    1 / ((2 ^ g : ℕ) : ℝ) + 2 ^ h * (1 / 2 ^ t) ≤ 1 / (2 ^ z : ℕ) := by
  have first : (1 : ℝ) / 2 ^ g ≤ 1 / 2 ^ (z + 1) := by gcongr; exact one_le_two
  have second : (2 : ℝ) ^ h * (1 / 2 ^ t) ≤ 1 / 2 ^ (z + 1) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ one_le_two ht
  rw [pow_succ, ← div_div] at first second
  push_cast
  linarith

/-- Labels, obtained by garbling the map under helped pads. -/
theorem exists_labels'' (hard : HardAt γ) (hγ : 1 < γ) (hy : 0 < y) (hβ : β < γ * y) (hδ : β < δ) (hyδ : y < δ)
    (hw : UpExp w α) (hα : α < y) : ∀ᶠ n : ℕ in atTop, ∀ {l π B m : ℕ} (f : V l → V π → F2), l ≤ 2 ^ w n →
      π ≤ 2 ^ w n → B ≤ 2 ^ w n → ⌊(n : ℝ) ^ y⌋₊ ≤ m → Helped (V m) f (level δ n) (1 / level δ n) →
      HasProg (fun p : V l × V π => f p.1 p.2) B →
      ∃ (r v : ℕ) (φ : V r × V v → Fin v → V l) (v₀ : Fin v), r + v ≤ 2 ^ ⌊(n : ℝ) ^ y⌋₊ ∧ HasProgs φ (8 * B + 29) ∧
        (∀ D S, HasTower (fun p : V l × V π => f p.1 p.2) D S → 1 ≤ S → HasTowers φ (D + 7) (14 * S + 38 ^ 2)) ∧
        ¬Solved φ v₀ (level β n) (1 / level β n) := by
  obtain ⟨k, shallow⟩ := shallowHard
  obtain ⟨c, hard⟩ := hard
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, b = fun n : ℕ => ⌊(n : ℝ) ^ y⌋₊ / ((c + 1) * k + 1) := ⟨_, rfl⟩
  have low : LowExp b y := hb ▸ (lowExp_floor_rpow hy.le).div_const hy (by omega)
  have up : UpExp b y := hb ▸ (upExp_floor_rpow hy.le).div_const _
  have level := upExp_floor' β
  have hint := (lowExp_floor_rpow (zero_le_one.trans hγ.le)).comp low (by linarith) hy
  have sec := lowExp_floor_rpow (hy.trans hyδ).le
  have less : y < γ * y := lt_mul_of_one_lt_left hy hγ
  have lhs : UpExp (fun n => (c + 1) * k * b n + (⌊(n : ℝ) ^ β⌋₊ + 1)) (max y (max β 0)) :=
    (up.const_mul _).add_max (level.add_const (le_max_right ..) 1)
  have grow : Tendsto (fun n => 2 ^ b n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (low.tendsto hy)
  filter_upwards [grow.eventually hard, ((tendsto_pow_atTop c.succ_ne_zero).comp grow).eventually shallow,
    lhs.eventually_le hint (max_lt less (max_lt hβ (hy.trans less))),
    lhs.eventually_le sec (max_lt hyδ (max_lt hδ (hy.trans hyδ))), hw.eventually_le low hα,
    (low.tendsto hy).eventually_ge_atTop 1] with n hard shallow room safe poly pos l π B m G hl hπ hB hm prf prog
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have size : ((2 ^ b n) ^ (c + 1)) ^ k = 2 ^ ((c + 1) * k * b n) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have cube : 2 ^ b n ≤ (2 ^ b n) ^ (c + 1) := Nat.le_self_pow c.succ_ne_zero _
  have more : (2 ^ b n) ^ c ≤ (2 ^ b n) ^ (c + 1) := Nat.pow_le_pow_right (Nat.two_pow_pos _) c.le_succ
  obtain ⟨r₀, v₀', g, i₀, two, hr₀, hv₀, circ, hard⟩ := hard
  have div : b n * ((c + 1) * k + 1) ≤ ⌊(n : ℝ) ^ y⌋₊ := by rw [hb]; exact Nat.div_mul_le_self ..
  obtain ⟨v, hv, r, hr, φ, v₀, progs, tower, reduce⟩ := shallow i₀ (circ.mono more) prf
    prog two (hl.trans (pow poly)) cube (hr₀.trans more) (hv₀.trans more)
    ((hB.trans (pow poly)).trans cube) ((hπ.trans (pow poly)).trans cube) (by simpa [size] using pow (by nlinarith))
  simp only [Function.comp_apply, ← Nat.cast_pow, size] at hv hr reduce
  refine ⟨r, v, φ, v₀, (add_le_pow_succ le_rfl hr hv le_rfl).trans (pow (by nlinarith)), progs, tower, fun solved => hard ?_⟩
  rw [Nat.log2_two_pow]
  unfold IndependentFactors.level
  refine reduce _ (pow (by omega)) _ _ _ ((pow_add_pow_le le_rfl ..).trans (pow (by omega))) ?_ solved
  simpa only [Nat.cast_pow, Nat.cast_two, IndependentFactors.level] using add_le_one_div' (by omega) safe

theorem hardAt_of_hintsHard {γ γ' : ℝ} (one : 1 < γ) (lt : γ' < γ) (h : Pke.IndependentFactors.HintsHard γ) : HardAt γ' := by
  refine ⟨8, ?_⟩
  filter_upwards [h, eventually_ge_atTop 400] with n hard large
  have log : 0 < n.log2 := (Nat.le_log2 (by omega)).2 (by omega : 2 ^ 1 ≤ n)
  refine ⟨4 * (n + n ^ 3 + n * n) ^ 2, n, fun p => Kdm.blocks (Description.run (s := n ^ 3) (m := n * n) p.1 p.2),
    ⟨0, by omega⟩, by omega, by monomial_bound large, by monomial_bound large, ?_, fun solved => hard ?_⟩
  · exact (IsProj.comp_circ (g := fun y => Kdm.blocks y) (by unfold Kdm.blocks; fun_prop)
      (Kdm.hasCirc_run (n := n) (s := n ^ 3))).mono (by monomial_bound large)
  · exact Solved.hintSolved (by omega) (solved.mono (level_mono log lt.le) (one_div_level_le log lt.le))

end Pke.WeakPrfs
