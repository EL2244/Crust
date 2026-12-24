import ThreeXors.GeneralTheorem.Parameters.EncryptionFromTwoScales

/-! # Encryption from an encoding and a generator

Theorem 14.2 gives a scheme for each public string that passes the test. Key generation draws the string and publishes
it (Lemma 29.2(b)). As in Theorem 29.11(a), the scheme is correct whether or not the encoding and the generator are
secure. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Filter Notions Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Unif Pke.Schemes

/-- Any two distributions are indistinguishable with advantage 1. With this, a theorem that proves correctness and
security together gives correctness without any assumption. -/
theorem indist_one {α : Type} [Bits α] (s : ℕ) (μ ν : Law α) : μ ≈[s, 1] ν := fun D _ => by
  have a := μ.pr_le_one fun x => D x = 1
  have b := ν.pr_le_one fun x => D x = 1
  have c := μ.pr_nonneg fun x => D x = 1
  have d := ν.pr_nonneg fun x => D x = 1
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- There are polynomial-time schemes and an exponent i with the following property. If the encoding X saves the i-th
power of the size of the short code, and the seed of G has at least J bits, then all keys but a fraction 4 · 2^-J are
correct. If X and G are also secure at level i (β + n), then attackers of size 2^β have advantage at most 2^-β + 3 ·
2^-J. -/
theorem ccaFamily {γ : Type} {e : γ → Unif.Tree} {n p J w : γ → ℕ} {Q : (Σ a, V (w a)) → Prop}
    {n₁ n₂ d σ N c : {x // Q x} → ℕ} {Ω K K' A R : Spaces {x // Q x}}
    {X : ∀ x, SeededTables (V (n₁ x)) (V (n₂ x)) (Ω.1 x) (K.1 x) (K'.1 x) (A.1 x) (R.1 x) (d x)}
    {G : ∀ x, V (N x) → V (N x) × F2} {small : {x // Q x} → Unif.Tree} (k : ℕ) (hw : PTime e w)
    (hn : PTime e fun a => 2 ^ n a) (hQ : PDec (ext e fun a => V (w a)) Q)
    (tables : UTables (sub (ext e fun a => V (w a)) Q) X σ) (le : PTree (sub (ext e fun a => V (w a)) Q) small)
    (rows : PTime small n₁) (cols : PTime small n₂) (scale : PTime small fun x => n x.1.1)
    (hp : PTime small fun x => 2 ^ p x.1.1) (hJ : PTime small fun x => J x.1.1) (step : UStep small G c) :
    ∃ i, ExistsUCca e fun a _ _ _ _ E => ∀ ℓ, 0 < n a → (Rare (J a) fun y : V (w a) => ¬Q ⟨a, y⟩) →
      (∀ y : V (w a), (ext e (fun a => V (w a)) ⟨a, y⟩).size + 1 ≤ 2 ^ (k * n a)) →
      (∀ y (h : Q ⟨a, y⟩), let x : {x // Q x} := ⟨⟨a, y⟩, h⟩
        ((small x).size + 1) ^ i ≤ 2 ^ ℓ ∧ J a ≤ N x ∧ (X x).Correct (2 ^ p a) (1 / 2 ^ p a) ∧ 0 < σ x ∧
        σ x * (len (Cellwise (V (n₁ x)) (V (n₂ x)) (Ω.1 x)) + len (R.1 x) + d x) * 2 ^ ℓ ≤ 2 ^ (n₁ x + n₂ x)) →
      E.Correct (4 * (1 / 2 ^ J a)) ∧
      ∀ L β, i * (β + n a) ≤ L →
        (∀ y (h : Q ⟨a, y⟩), (X ⟨⟨a, y⟩, h⟩).Secure (2 ^ L) (lv L) ∧ Pseudorandom (2 ^ L) (lv L) (G ⟨⟨a, y⟩, h⟩)) →
        E.Secure (2 ^ β) (lv β + 3 * (1 / 2 ^ J a)) := by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  -- E₁ is the scheme of Theorem 14.2, for the strings that pass the test.
  have down : PTree (sub (ext e fun a => V (w a)) Q) fun a => e a.1.1 := ptree_ext.pull _ ptree_sub
  obtain ⟨Z₀, ⟨k₀, hk₀⟩, cca⟩ := exists_uCca_of_tables (D := fun a => 2 ^ p a.1.1) (z := fun a => J a.1.1)
    le tables rows cols step hp hJ
  obtain ⟨Y, Z₁, ⟨i, hi⟩, ⟨k₁, hk₁⟩, ω₁, κ₁, ρ₁, c₁, E₁, hE₁, system⟩ := cca (m := fun a => (k * k₀ + 1) * n a.1.1)
    ((PTime.const _).mulNat scale) ((hn.two_pow_mul _).pull _ down).pbound
  -- E₂ extends it to all strings, and E₃ draws the string and publishes it.
  obtain ⟨Z₂, ⟨k₂, hk₂⟩, ω₂, κ₂, ρ₂, c₂, E₂, hE₂, extended⟩ := exists_schemes_for_all_indices hQ hE₁
  obtain ⟨Z₃, ⟨k₃, hk₃⟩, ω₃, κ₃, ρ₃, c₃, E₃, hE₃, drawn⟩ := hE₂.exists_draw (.cube hw)
  obtain ⟨k₅, hk₅⟩ := (step.seed.pull id le).pbound
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = k * (k₁ + k₂ + k₃ + k₅) + 1 := ⟨_, rfl⟩
  refine ⟨i + 9 * κ + 2, _, _, _, _, E₃, hE₃, fun a ℓ pos rare big good => ?_⟩
  -- Each step loses a factor of at most W = 2^O(n).
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ (κ * n a) := ⟨_, rfl⟩
  have power (y : V (w a)) (u : ℕ) : ((ext e (fun a => V (w a)) ⟨a, y⟩).size + 1) ^ u ≤ 2 ^ (k * u * n a) :=
    (pow_le_pow_mul (big y) u).trans (pow (le_of_eq (by ring)))
  have below (y : V (w a)) {u : ℕ} (le : u ≤ k₁ + k₂ + k₃ + k₅ := by omega) :
      ((ext e (fun a => V (w a)) ⟨a, y⟩).size + 1) ^ u ≤ W :=
    (power y u).trans (hW ▸ pow (Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_left k le; omega)))
  have two : 2 ≤ W := hW ▸ pow (i := 1) (Nat.mul_pos (by omega) pos)
  have hZ₃ : Z₃ a ≤ W :=
    (hk₃ a).trans (le_trans (Nat.pow_le_pow_left (by simp only [ext, Tree.size]; omega) _) (below 0))
  have rare' : ((unif (V (w a))).pr fun y => ¬Q ⟨a, y⟩) ≤ 1 / 2 ^ J a := rare
  have twice : (2 : ℝ) / 2 ^ J a = 2 * (1 / 2 ^ J a) := div_eq_mul_one_div ..
  have ηpos : (0 : ℝ) ≤ 1 / 2 ^ J a := by positivity
  -- The error and the advantage of E₃, if X and G are (S, ε)-secure and a seed is guessed with probability ν.
  have key (S S' : ℕ) (ε ν : ℝ) (ε0 : 0 ≤ ε) (ν0 : 0 ≤ ν) (room : (((S' + 1) * W + 1) * W + 1) * W ≤ S)
      (sec : ∀ y (h : Q ⟨a, y⟩), (X ⟨⟨a, y⟩, h⟩).Secure S ε ∧ Pseudorandom S ε (G ⟨⟨a, y⟩, h⟩) ∧
        1 / 2 ^ N ⟨⟨a, y⟩, h⟩ ≤ ν) :
      (E₃ a).Correct (ν + 2 * (1 / 2 ^ J a) + 1 / 2 ^ J a) ∧
      (E₃ a).Secure S' (((((S' + 1) * W + 1) * W + 1) * W : ℕ) * (ε + ν) + 2 * (1 / 2 ^ J a) + 1 / 2 ^ J a) := by
    refine drawn a ((S' + 1) * W) S' _ _ _ (by positivity) (by positivity)
      (le_trans (Law.pr_mono _ fun y bad pass => ?_) rare') (Nat.mul_le_mul_left _ hZ₃)
    obtain ⟨saving, -, correct, point, cells⟩ := good y pass
    obtain ⟨secure, safe, seed⟩ := sec y pass
    have factor : Y ⟨⟨a, y⟩, pass⟩ ≤ 2 ^ ℓ :=
      (hi _).trans (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) saving)
    have le := (hk₁ ⟨⟨a, y⟩, pass⟩).trans (below y)
    obtain ⟨right, safe⟩ := system ⟨⟨a, y⟩, pass⟩ (by positivity) (by simpa using correct) point
      (((hk₀ _).trans (power y k₀)).trans_lt (Nat.pow_lt_pow_right one_lt_two (by simp [add_mul, pos])))
      (le_trans (by rw [mul_comm]; gcongr) cells) S (((S' + 1) * W + 1) * W) _ secure safe
      (le_trans (Nat.mul_le_mul_left _ le) room)
    dsimp only at right safe le
    obtain ⟨right', safe'⟩ := extended ⟨a, y⟩ pass
    refine bad ⟨right' _ (right.trans (by linarith)), safe' _ _ _ (fun τ _ A₁ A₂ q₁ q₂ => (safe τ A₁ A₂ q₁ q₂).trans ?_)
      (Nat.mul_le_mul_left _ ((hk₂ ⟨a, y⟩).trans (below y)))⟩
    rw [twice]
    calc _ ≤ (((((S' + 1) * W + 1) * W : ℕ) + 1) * W * (ε + ν) + 2 * (1 / 2 ^ J a) : ℝ) := by gcongr
      _ = _ := by push_cast; ring
  -- For correctness, take the advantage ε = 1, which assumes nothing.
  refine ⟨(key _ 0 1 (1 / 2 ^ J a) zero_le_one ηpos le_rfl fun y h =>
      ⟨⟨indist_one _ _ _, fun _ _ _ _ => indist_one _ _ _⟩, indist_one _ _ _,
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (good y h).2.1)⟩).1.trans
      (by linarith),
    fun L β level sec => ?_⟩
  -- For security, the level L leaves room for the losses,
  have room : W ^ 9 * (2 ^ β + 1) ^ 2 ≤ 2 ^ L := by
    have b : 2 ^ β + 1 ≤ 2 ^ (β + 1) := by have := Nat.two_pow_pos β; rw [pow_succ]; omega
    refine (Nat.mul_le_mul_left _ (pow_le_pow_mul b 2)).trans ?_
    rw [hW, ← pow_mul, ← pow_add]
    refine pow (le_trans ?_ level)
    have : (i + 9 * κ + 2) * (β + n a) = κ * n a * 9 + 2 * β + 2 * n a + (i * (β + n a) + 9 * κ * β) := by ring
    omega
  -- and a pseudorandom generator has a long seed, since the seed can be guessed.
  have seed (y pass) : (1 : ℝ) / 2 ^ N ⟨⟨a, y⟩, pass⟩ ≤ 2 * lv L := by
    have safe := (sec y pass).2
    have short : N ⟨⟨a, y⟩, pass⟩ ≤ W := (hk₅ ⟨⟨a, y⟩, pass⟩).trans (below y)
    have circ := (step.progs.hasProgs ⟨⟨a, y⟩, pass⟩).hasCirc
    generalize (⟨⟨a, y⟩, pass⟩ : {x // Q x}) = b at safe short circ ⊢
    have large : 4 * (N b + 1) ≤ W ^ 9 * (2 ^ β + 1) ^ 2 := by generalize 2 ^ β = S'; monomial_bound two
    have := BiasedNoise.step_le_two_pow ⟨circ, safe⟩ (large.trans room)
    unfold lv
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ']
    exact_mod_cast this
  have high := Nat.two_pow_pos L
  have low := Nat.two_pow_pos β
  dsimp only [lv] at sec seed ⊢
  generalize 2 ^ L = S at *
  generalize 2 ^ β = S' at *
  have size : (((S' + 1) * W + 1) * W + 1) * W * 3 + 6 ≤ W ^ 8 * (S' + 1) := by monomial_bound two
  have room₂ : W ^ 8 * (S' + 1) * (2 * (S' + 1)) ≤ S :=
    le_trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ two)).trans_eq (by ring)) room
  have room' : W ^ 8 * (S' + 1) ≤ S := le_trans (Nat.le_mul_of_pos_right _ (by omega)) room₂
  have s₂ : ((((S' + 1) * W + 1) * W + 1) * W * 3 : ℕ) * (1 / S : ℝ) ≤ 1 / (S' : ℝ) :=
    mul_one_div_le_one_div low (by exact_mod_cast le_trans (Nat.mul_le_mul (by omega) (by omega)) room₂)
  intro τ _ A₁ A₂ q₁ q₂
  refine ((key S S' (1 / S) (2 * (1 / S)) (by positivity) (by positivity) (by omega)
    fun y h => ⟨(sec y h).1, (sec y h).2, seed y h⟩).2 τ A₁ A₂ q₁ q₂).trans ?_
  generalize (((S' + 1) * W + 1) * W + 1) * W = T at *
  have : (T : ℝ) * (1 / S + 2 * (1 / S)) = ((T * 3 : ℕ) : ℝ) * (1 / S) := by push_cast; ring
  linarith

end Pke.GeneralProof
