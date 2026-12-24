import ThreeXors.Background.Arithmetic.SubexponentialSize
import ThreeXors.Background.Circuits.AffineMapsOfGroups
import ThreeXors.Background.Circuits.SeedGuessingBound
import ThreeXors.GeneralTheorem.Parameters.StatementsAtScales
import ThreeXors.IndependentFactors.RunningTime.ListingSmallSubcubes
import ThreeXors.IndependentFactors.RunningTime.RootCodesAndSupports
import ThreeXors.PublicKeys.Encryption.EncryptionFromTables
import ThreeXors.PublicKeys.Encryption.PolynomialTimeOnStrings

/-! # Encryption from two scales

This is part (a) of Theorem 29.11, in the form that the main theorem uses. Theorem 14.2 gives a scheme for each public
string that passes the test. Key generation draws the string and publishes it (Lemma 29.2). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.Schemes
open Filter Notions Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Pke.LookupMatrices Unif

/-- Schemes that are defined only for the indices that pass a test extend to all indices: pad all lengths to one bound
(Lemma 29.2(a)), and let the maps be 0 where the test fails. This costs a polynomial factor Z in the size of the
attacker. -/
theorem exists_schemes_for_all_indices {α : Type} {e : α → Unif.Tree} {Q : α → Prop} (hQ : PDec e Q)
    {ω k r c : {a // Q a} → ℕ} {E : ∀ a, Cca.System (V (ω a)) (V (k a)) (V (r a)) F2 (V (c a))}
    (h : UCca (sub e Q) E) : ∃ Z, PBound e Z ∧ ExistsUCca e fun a _ _ _ _ E' => ∀ pass : Q a,
      (∀ δ, (E ⟨a, pass⟩).Correct δ → E'.Correct δ) ∧
        ∀ S S' ε, (E ⟨a, pass⟩).Secure S ε → (S' + 1) * Z a ≤ S → E'.Secure S' ε := by
  classical
  obtain ⟨i, hi⟩ := (((h.secret.addNat h.key_len).addNat h.coins).addNat h.text).pbound
  obtain ⟨B, hB, le⟩ := (((PBound.size (e := e)).add (.const 1)).pow i).exists_ptime
  obtain ⟨E', hE', same⟩ := h.exists_pad (hB.pull _ ptree_sub) fun a => (hi a).trans (le a.1)
  refine ⟨fun a => 4 * B a + 4, by ptime, B, B, B, B,
    fun a => ⟨fun x => if pass : Q a then (E' ⟨a, pass⟩).key x else 0,
      fun pk m x => if pass : Q a then (E' ⟨a, pass⟩).enc pk m x else 0,
      fun x y => if pass : Q a then (E' ⟨a, pass⟩).dec x y else 0⟩,
    ⟨hB, hB, hB, hB, .dite hQ.weaken ?_ (by ptime), .dite hQ.weaken ?_ (by ptime), .dite hQ.weaken ?_ (by ptime)⟩,
    fun a pass => by simpa only [pass, dite_true] using same ⟨a, pass⟩⟩
  · exact hE'.key.pull (fun p : {p : Σ a, V (B a) // Q p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self
  · exact hE'.enc.pull (fun p : {p : Σ a, V (B a) × F2 × V (B a) // Q p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self
  · exact hE'.dec.pull (fun p : {p : Σ a, V (B a) × V (B a) // Q p.1} => ⟨⟨p.1.1, p.2⟩, p.1.2⟩) .self

/-- The saving 2^ℓ exceeds the power of the short code that Theorem 14.2 needs. The reductions lose a factor 2^O(n),
which the level L absorbs. Few keys are incorrect because a pseudorandom generator must have a long seed. -/
theorem engineCca (H : AtTwoScales) : ThreeObjectsGive CcaAt := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  obtain ⟨E, Epos, γ, e, n, p, ℓ, J, L, w, ok, Q, n₁, n₂, d, σ, N, c, Ω, K, K', A, R, X, G, small, k,
    ⟨hw, hn, hQ, tables, le, rows, cols, hn', hp, hJ, progs⟩, rare, good, sc⟩ := H
  -- E₁ is the scheme of Theorem 14.2, for the strings that pass the test.
  have down : PTree (sub (ext e fun a => V (w a)) Q) fun a => e a.1.1 := ptree_ext.pull _ ptree_sub
  obtain ⟨Z₀, ⟨k₀, hk₀⟩, cca⟩ := exists_uCca_of_tables (D := fun a => 2 ^ p a.1.1) (z := fun a => J a.1.1)
    le tables rows cols progs hp hJ
  obtain ⟨Y, Z₁, ⟨i, hi⟩, ⟨k₁, hk₁⟩, ω₁, κ₁, ρ₁, c₁, E₁, hE₁, system⟩ := cca (m := fun a => (k * k₀ + 1) * n a.1.1)
    ((PTime.const _).mulNat hn') ((hn.two_pow_mul _).pull _ down).pbound
  -- E₂ extends it to all strings, and E₃ draws the string and publishes it.
  obtain ⟨Z₂, ⟨k₂, hk₂⟩, ω₂, κ₂, ρ₂, c₂, E₂, hE₂, extended⟩ := exists_schemes_for_all_indices hQ hE₁
  obtain ⟨Z₃, ⟨k₃, hk₃⟩, ω₃, κ₃, ρ₃, c₃, E₃, hE₃, drawn⟩ := hE₂.exists_draw (.cube hw)
  obtain ⟨k₅, hk₅⟩ := (progs.seed.pull id le).pbound
  -- Choose the constants for the exponents of these three steps.
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = k * (k₁ + k₂ + k₃ + k₅) + 1 := ⟨_, rfl⟩
  refine ⟨E, Epos, fun x => ?_⟩
  obtain ⟨j₀, sc⟩ := sc (i + 9 * κ + 2) x
  refine ⟨j₀, fun j hj g g2 gg => ?_⟩
  obtain ⟨C, Y', f, m₀, φ, hC, hY, hφ, sc⟩ := sc j hj g g2 gg
  refine ⟨C, Y', ⟨_, _, _, _, fun m => E₃ (φ m), hE₃.pull φ hφ⟩, f, m₀ + 1, hC, hY, fun m hm β hβ hyp => ?_⟩
  -- Fix a scale m and a level β at which the three objects exist.
  obtain ⟨hJm, mn, big, saving, level⟩ := sc m (by omega)
  obtain ⟨fine, level⟩ := level β hβ hyp
  show (E₃ (φ m)).Correct (lv β) ∧ (E₃ (φ m)).Secure (2 ^ β) (lv β)
  generalize φ m = a at *
  have pos : 0 < n a := by omega
  have mpos := Nat.two_pow_pos (m + 3)
  -- Each step loses a factor of at most W = 2^O(n), and the level L leaves room for that.
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ (κ * n a) := ⟨_, rfl⟩
  have power (y : V (w a)) (u : ℕ) : ((ext e (fun a => V (w a)) ⟨a, y⟩).size + 1) ^ u ≤ 2 ^ (k * u * n a) :=
    (pow_le_pow_mul (le_trans (Nat.add_le_add_left mpos _) (big y)) u).trans (pow (le_of_eq (by ring)))
  have below (y : V (w a)) {u : ℕ} (le : u ≤ k₁ + k₂ + k₃ + k₅ := by omega) :
      ((ext e (fun a => V (w a)) ⟨a, y⟩).size + 1) ^ u ≤ W :=
    (power y u).trans (hW ▸ pow (Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_left k le; omega)))
  have two : 2 ≤ W := hW ▸ pow (i := 1) (Nat.mul_pos (by omega) pos)
  have room : W ^ 9 * (2 ^ β + 1) ^ 2 ≤ 2 ^ L a := by
    have b : 2 ^ β + 1 ≤ 2 ^ (β + 1) := by have := Nat.two_pow_pos β; rw [pow_succ]; omega
    refine (Nat.mul_le_mul_left _ (pow_le_pow_mul b 2)).trans ?_
    rw [hW, ← pow_mul, ← pow_add]
    refine pow (le_trans ?_ level)
    have : (i + 9 * κ + 2) * (β + n a) = κ * n a * 9 + 2 * β + 2 * n a + (i * (β + n a) + 9 * κ * β) := by ring
    omega
  -- A pseudorandom generator has a long seed, since the seed can be guessed.
  have seed (y pass) (step : Pseudorandom (2 ^ L a) (lv (L a)) (G ⟨⟨a, y⟩, pass⟩)) :
      (1 : ℝ) / 2 ^ N ⟨⟨a, y⟩, pass⟩ ≤ 2 * lv (L a) := by
    have short : N ⟨⟨a, y⟩, pass⟩ ≤ W := (hk₅ ⟨⟨a, y⟩, pass⟩).trans (below y)
    have circ := (progs.progs.hasProgs ⟨⟨a, y⟩, pass⟩).hasCirc
    generalize (⟨⟨a, y⟩, pass⟩ : {x // Q x}) = b at step short circ ⊢
    have large : 4 * (N b + 1) ≤ W ^ 9 * (2 ^ β + 1) ^ 2 := by generalize 2 ^ β = S'; monomial_bound two
    have := BiasedNoise.step_le_two_pow ⟨circ, step⟩ (large.trans room)
    unfold lv
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ']
    exact_mod_cast this
  -- Bad public strings use up half of the allowed error,
  have few : 3 * ((1 : ℝ) / 2 ^ J a) ≤ 1 / ((2 * 2 ^ β : ℕ) : ℝ) := by
    have := mul_one_div_le_one_div (a := 3) (s := 2 * 2 ^ β) (s' := 2 ^ J a) (by positivity) (by
      have := pow (show β + 3 ≤ J a by omega)
      rw [pow_add] at this
      exact_mod_cast (show 3 * (2 * 2 ^ β) ≤ 2 ^ J a by omega))
    simpa only [Nat.cast_pow, Nat.cast_two] using this
  have hZ₃ : Z₃ a ≤ W :=
    (hk₃ a).trans (le_trans (Nat.pow_le_pow_left (by simp only [ext, Tree.size]; omega) _) (below 0))
  have good' (y pass) := good ⟨⟨a, y⟩, pass⟩
  have rare' : ((unif (V (w a))).pr fun y => ¬Q ⟨a, y⟩) ≤ 1 / 2 ^ J a := rare a
  have twice : (2 : ℝ) / 2 ^ J a = 2 * (1 / 2 ^ J a) := div_eq_mul_one_div ..
  -- and the three reductions use up the other half.
  have high := Nat.two_pow_pos (L a)
  have low := Nat.two_pow_pos β
  have ηpos : (0 : ℝ) ≤ 1 / 2 ^ J a := by positivity
  dsimp only [lv] at good' seed ⊢
  generalize 2 ^ L a = S at *
  generalize 2 ^ β = S' at *
  have size : (((S' + 1) * W + 1) * W + 1) * W * 3 + 6 ≤ W ^ 8 * (S' + 1) := by monomial_bound two
  have room₂ : W ^ 8 * (S' + 1) * (2 * (S' + 1)) ≤ S :=
    le_trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ two)).trans_eq (by ring)) room
  have room' : W ^ 8 * (S' + 1) ≤ S := le_trans (Nat.le_mul_of_pos_right _ (by omega)) room₂
  have small' {x : ℕ} (le : x ≤ W ^ 8 * (S' + 1)) : x * (1 / S : ℝ) ≤ 1 / ((2 * S' : ℕ) : ℝ) :=
    mul_one_div_le_one_div (by omega) (by exact_mod_cast le_trans (Nat.mul_le_mul le (by omega)) room₂)
  have half : (1 : ℝ) / ((2 * S' : ℕ) : ℝ) + 1 / ((2 * S' : ℕ) : ℝ) = 1 / S' := by
    have : (S' : ℝ) ≠ 0 := by exact_mod_cast low.ne'
    push_cast
    field_simp
    ring
  have : (0 : ℝ) ≤ 1 / S := by positivity
  have s₁ := small' (x := 2) (by omega)
  have s₂ := small' (x := (((S' + 1) * W + 1) * W + 1) * W * 3) (by omega)
  -- So it suffices to bound the error and the advantage for each string y that passes the test.
  refine (drawn a ((S' + 1) * W) S' (((2 : ℕ) : ℝ) * (1 / S) + 2 * (1 / 2 ^ J a))
    (((((S' + 1) * W + 1) * W + 1) * W * 3 : ℕ) * (1 / S) + 2 * (1 / 2 ^ J a)) _ (by positivity) (by positivity)
    (le_trans (Law.pr_mono _ fun y bad pass => ?_) rare') (Nat.mul_le_mul_left _ hZ₃)).imp
    (fun right => right.trans (by linarith)) fun safe τ _ A₁ A₂ q₁ q₂ => (safe τ A₁ A₂ q₁ q₂).trans (by linarith)
  obtain ⟨correct, point, cells, secure⟩ := good' y pass
  obtain ⟨secure, step⟩ := secure fine
  have seed := seed y pass step
  -- The encoding saves enough for Theorem 14.2.
  have factor : Y ⟨⟨a, y⟩, pass⟩ ≤ 2 ^ ℓ a :=
    (hi _).trans (le_trans ((Nat.pow_le_pow_left (Nat.add_le_add_left mpos _) i).trans
      (Nat.pow_le_pow_right (by omega) (by omega))) (saving y pass))
  have le := (hk₁ ⟨⟨a, y⟩, pass⟩).trans (below y)
  obtain ⟨right, safe⟩ := system ⟨⟨a, y⟩, pass⟩ (by positivity) (by simpa using correct) point
    (((hk₀ _).trans (power y k₀)).trans_lt (Nat.pow_lt_pow_right one_lt_two (by simp [add_mul, pos])))
    (le_trans (by rw [mul_comm]; gcongr) cells) S (((S' + 1) * W + 1) * W) _ secure step
    (le_trans (Nat.mul_le_mul_left _ le) (le_trans (by omega) room'))
  dsimp only at right safe le
  -- Pass from E₁ to E₂.
  obtain ⟨right', safe'⟩ := extended ⟨a, y⟩ pass
  refine bad ⟨right' _ (right.trans (by push_cast; linarith)),
    safe' _ _ _ (fun τ _ A₁ A₂ q₁ q₂ => (safe τ A₁ A₂ q₁ q₂).trans ?_)
      (Nat.mul_le_mul_left _ ((hk₂ ⟨a, y⟩).trans (below y)))⟩
  rw [twice]
  calc _ ≤ (((((S' + 1) * W + 1) * W : ℕ) + 1) * W * (1 / S + 2 * (1 / S)) + 2 * (1 / 2 ^ J a) : ℝ) := by gcongr
    _ = _ := by push_cast; ring

end Pke.Schemes
