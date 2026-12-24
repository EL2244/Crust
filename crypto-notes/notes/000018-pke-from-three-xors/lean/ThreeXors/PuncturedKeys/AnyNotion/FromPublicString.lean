import ThreeXors.PuncturedKeys.AnyNotion.FromTables
import ThreeXors.GeneralTheorem.Parameters.EncryptionFromTwoScales

/-! # From the three objects

The noisy encoding and the generator depend on a public random string, which rarely fails an efficient test. The scheme
is built for the strings that pass, and the string is then drawn with the key (`of_public_string`). Both ingredients are
secure if there are pads, a weak pseudorandom function and a hard hint problem (`of_three_objects`). -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096

namespace Pke.Cca.Notion
open Filter Pke.Keys Pke.IndependentFactors Pke.WeakPrfs.Lin Unif Pke.Schemes

variable {P : Notion}

/-- The string has w bits and fails the test Q with probability at most 2^-J. All lengths are 2^O(n), and the encoding X
compresses by a factor 2^ℓ. If X and the generator G are secure at the level i (β + n), then the scheme is secure at
level β, apart from three chances 2^-J of a bad string. If the seeds of G are long, then it is correct in any case. -/
theorem FromChain.of_public_string (chain : P.FromChain) {γ : Type} {e : γ → Unif.Tree} {n p J w : γ → ℕ}
    {Q : (Σ a, V (w a)) → Prop} {n₁ n₂ d σ N c : {x // Q x} → ℕ} {Ω K K' A R : Spaces {x // Q x}}
    {X : ∀ x, SeededTables (V (n₁ x)) (V (n₂ x)) (Ω.1 x) (K.1 x) (K'.1 x) (A.1 x) (R.1 x) (d x)}
    {G : ∀ x, V (N x) → V (N x) × F2} {small : {x // Q x} → Unif.Tree} (k : ℕ) (hw : PTime e w)
    (hn : PTime e fun a => 2 ^ n a) (hQ : PDec (ext e fun a => V (w a)) Q)
    (tables : UTables (sub (ext e fun a => V (w a)) Q) X σ) (le : PTree (sub (ext e fun a => V (w a)) Q) small)
    (rows : PTime small n₁) (cols : PTime small n₂) (scale : PTime small fun x => n x.1.1)
    (hp : PTime small fun x => 2 ^ p x.1.1) (hJ : PTime small fun x => J x.1.1) (step : UStep small G c) :
    ∃ i, ExistsUCca e fun a _ _ _ _ E => ∀ ℓ, 0 < n a → (Rare (J a) fun y : V (w a) => ¬Q ⟨a, y⟩) →
      (∀ y : V (w a), (ext e (fun a => V (w a)) ⟨a, y⟩).size + 1 ≤ 2 ^ (k * n a)) →
      (∀ y (h : Q ⟨a, y⟩), let x : {x // Q x} := ⟨⟨a, y⟩, h⟩
        ((small x).size + 1) ^ i ≤ 2 ^ ℓ ∧ (X x).Correct (2 ^ p a) (1 / 2 ^ p a) ∧ 0 < σ x ∧
        σ x * (len (Cellwise (V (n₁ x)) (V (n₂ x)) (Ω.1 x)) + len (R.1 x) + d x) * 2 ^ ℓ ≤ 2 ^ (n₁ x + n₂ x)) →
      ((∀ y (h : Q ⟨a, y⟩), J a ≤ N ⟨⟨a, y⟩, h⟩) → E.Correct (4 * (1 / 2 ^ J a))) ∧ ∀ L β, i * (β + n a) ≤ L →
        (∀ y (h : Q ⟨a, y⟩), (X ⟨⟨a, y⟩, h⟩).Secure (2 ^ L) (lv L) ∧ Pseudorandom (2 ^ L) (lv L) (G ⟨⟨a, y⟩, h⟩)) →
        E.Correct (lv (β + 1) + 3 * (1 / 2 ^ J a)) ∧ P.Holds E (2 ^ β) (lv (β + 1) + 3 * (1 / 2 ^ J a)) := by
  -- The scheme E₁ for the strings that pass, its extension E₂ to all strings, and E₃ with the string drawn.
  have down : PTree (sub (ext e fun a => V (w a)) Q) fun a => e a.1.1 := ptree_ext.pull _ ptree_sub
  obtain ⟨Z₀, ⟨k₀, hk₀⟩, cca⟩ :=
    chain.of_tables (D := fun a => 2 ^ p a.1.1) (z := fun a => J a.1.1) le tables rows cols step hp hJ
  obtain ⟨Y, Z₁, ⟨i, hi⟩, ⟨k₁, hk₁⟩, ω₁, κ₁, ρ₁, c₁, E₁, hE₁, system⟩ := cca (m := fun a => (k * k₀ + 1) * n a.1.1)
    ((PTime.const _).mulNat scale) ((hn.two_pow_mul _).pull _ down).pbound
  obtain ⟨Z₂, ⟨k₂, hk₂⟩, ω₂, κ₂, ρ₂, c₂, E₂, hE₂, extended⟩ := P.exists_extend hQ hE₁
  obtain ⟨Z₃, ⟨k₃, hk₃⟩, ω₃, κ₃, ρ₃, c₃, E₃, hE₃, drawn⟩ := P.exists_draw (.cube hw) hE₂
  obtain ⟨k₄, hk₄⟩ := (step.seed.pull id le).pbound
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = k * (k₁ + k₂ + k₃ + k₄) + 1 := ⟨_, rfl⟩
  refine ⟨i + 9 * κ + 2, _, _, _, _, E₃, hE₃, fun a ℓ pos rare big good => ?_⟩
  -- W bounds the three losses and the length of a seed.
  obtain ⟨W, hW⟩ : ∃ W, W = 2 ^ (κ * n a) := ⟨_, rfl⟩
  have power (y : V (w a)) (u : ℕ) : ((ext e (fun a => V (w a)) ⟨a, y⟩).size + 1) ^ u ≤ 2 ^ (k * u * n a) :=
    (pow_le_pow_mul (big y) u).trans (Nat.pow_le_pow_right two_pos (le_of_eq (by ring)))
  have below (y : V (w a)) {u : ℕ} (le : u ≤ k₁ + k₂ + k₃ + k₄ := by omega) :
      ((ext e (fun a => V (w a)) ⟨a, y⟩).size + 1) ^ u ≤ W :=
    (power y u).trans
      (hW ▸ Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (by have := Nat.mul_le_mul_left k le; omega)))
  have two : 2 ≤ W := hW ▸ Nat.pow_le_pow_right two_pos (i := 1) (Nat.mul_pos (by omega) pos)
  have hZ₃ : Z₃ a ≤ W :=
    (hk₃ a).trans (le_trans (Nat.pow_le_pow_left (by simp only [ext, Tree.size]; omega) _) (below 0))
  have rare' : ((unif (V (w a))).pr fun y => ¬Q ⟨a, y⟩) ≤ 1 / 2 ^ J a := rare
  have twice : (2 : ℝ) / 2 ^ J a = 2 * (1 / 2 ^ J a) := div_eq_mul_one_div ..
  -- The bounds for any sizes and advantages. Here ν bounds the chance of guessing a seed.
  have bounds (S S' : ℕ) (ε ν : ℝ) (hε : 0 ≤ ε) (hν : 0 ≤ ν) (room : (((S' + 1) * W + 1) * W + 1) * W ≤ S)
      (secure : ∀ y (h : Q ⟨a, y⟩), (X ⟨⟨a, y⟩, h⟩).Secure S ε ∧ Pseudorandom S ε (G ⟨⟨a, y⟩, h⟩) ∧
        1 / 2 ^ N ⟨⟨a, y⟩, h⟩ ≤ ν) :
      (E₃ a).Correct (ν + 2 * (1 / 2 ^ J a) + 1 / 2 ^ J a) ∧
      P.Holds (E₃ a) S' (((((S' + 1) * W + 1) * W + 1) * W : ℕ) * (ε + ν) + 2 * (1 / 2 ^ J a) + 1 / 2 ^ J a) := by
    refine drawn a ((S' + 1) * W) S' _ _ _ (by positivity) (by positivity)
      (le_trans (Law.pr_mono _ fun y bad pass => ?_) rare') (Nat.mul_le_mul_left _ hZ₃)
    obtain ⟨saving, correct, point, cells⟩ := good y pass
    obtain ⟨hides, pseudorandom, seed⟩ := secure y pass
    have factor : Y ⟨⟨a, y⟩, pass⟩ ≤ 2 ^ ℓ :=
      (hi _).trans (le_trans (Nat.pow_le_pow_right (by omega) (by omega)) saving)
    have le := (hk₁ ⟨⟨a, y⟩, pass⟩).trans (below y)
    obtain ⟨right, safe⟩ := system ⟨⟨a, y⟩, pass⟩ (by positivity) (by simpa using correct) point
      (((hk₀ _).trans (power y k₀)).trans_lt (Nat.pow_lt_pow_right one_lt_two (by simp [add_mul, pos])))
      (le_trans (by rw [mul_comm]; gcongr) cells) S (((S' + 1) * W + 1) * W) _ hides pseudorandom
      (le_trans (Nat.mul_le_mul_left _ le) room)
    dsimp only at right safe le
    obtain ⟨right', safe'⟩ := extended ⟨a, y⟩ pass
    refine bad ⟨right' _ (right.trans (by linarith)), safe' _ _ _ (P.mono safe ?_)
      (Nat.mul_le_mul_left _ ((hk₂ ⟨a, y⟩).trans (below y)))⟩
    rw [twice]
    calc _ ≤ (((((S' + 1) * W + 1) * W : ℕ) + 1) * W * (ε + ν) + 2 * (1 / 2 ^ J a) : ℝ) := by gcongr
      _ = _ := by push_cast; ring
  -- Correctness is the case of advantage 1.
  refine ⟨fun long => (bounds _ 0 1 (1 / 2 ^ J a) zero_le_one (by positivity) le_rfl fun y h =>
    ⟨⟨(close_one _ _).indist, fun _ _ _ _ => (close_one _ _).indist⟩, (close_one _ _).indist,
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (long y h))⟩).1.trans (by linarith),
    fun L β level secure => ?_⟩
  -- For security, the level L leaves room for all the losses.
  have room : W ^ 9 * (2 ^ β + 1) ^ 2 ≤ 2 ^ L := by
    have double : 2 ^ β + 1 ≤ 2 ^ (β + 1) := by have := Nat.two_pow_pos β; rw [pow_succ]; omega
    refine (Nat.mul_le_mul_left _ (pow_le_pow_mul double 2)).trans ?_
    rw [hW, ← pow_mul, ← pow_add]
    refine Nat.pow_le_pow_right two_pos (le_trans ?_ level)
    have : (i + 9 * κ + 2) * (β + n a) = κ * n a * 9 + 2 * β + 2 * n a + (i * (β + n a) + 9 * κ * β) := by ring
    omega
  -- A secure generator has long seeds.
  have seed (y pass) : (1 : ℝ) / 2 ^ N ⟨⟨a, y⟩, pass⟩ ≤ 2 * lv L := by
    have safe := (secure y pass).2
    have short : N ⟨⟨a, y⟩, pass⟩ ≤ W := (hk₄ ⟨⟨a, y⟩, pass⟩).trans (below y)
    have circuit := (step.progs.hasProgs ⟨⟨a, y⟩, pass⟩).hasCirc
    generalize (⟨⟨a, y⟩, pass⟩ : {x // Q x}) = b at safe short circuit ⊢
    have large : 4 * (N b + 1) ≤ W ^ 9 * (2 ^ β + 1) ^ 2 := by generalize 2 ^ β = S'; monomial_bound two
    have := BiasedNoise.step_le_two_pow ⟨circuit, safe⟩ (large.trans room)
    unfold lv
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ']
    exact_mod_cast this
  -- Apply the bounds with S = 2^L and S' = 2^β. The error and the advantage then come to at most 2^-(β + 1), apart from
  -- the bad strings.
  have high := Nat.two_pow_pos L
  have low := Nat.two_pow_pos β
  dsimp only [lv] at secure seed ⊢
  rw [pow_succ' 2 β]
  generalize 2 ^ L = S at *
  generalize 2 ^ β = S' at *
  have size : (((S' + 1) * W + 1) * W + 1) * W * 3 + 6 ≤ W ^ 8 * (S' + 1) := by monomial_bound two
  have room₂ : W ^ 8 * (S' + 1) * (2 * (S' + 1)) ≤ S :=
    le_trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ two)).trans_eq (by ring)) room
  have room₁ : W ^ 8 * (S' + 1) ≤ S := le_trans (Nat.le_mul_of_pos_right _ (by omega)) room₂
  have negligible {x : ℕ} (le : x ≤ W ^ 8 * (S' + 1)) : x * (1 / S : ℝ) ≤ 1 / ((2 * S' : ℕ) : ℝ) :=
    mul_one_div_le_one_div (by omega) (by exact_mod_cast le_trans (Nat.mul_le_mul le (by omega)) room₂)
  obtain ⟨right, safe⟩ := bounds S S' (1 / S) (2 * (1 / S)) (by positivity) (by positivity) (by omega)
    fun y h => ⟨(secure y h).1, (secure y h).2, seed y h⟩
  generalize (((S' + 1) * W + 1) * W + 1) * W = T at size safe
  have error := negligible (x := 2) (by omega)
  have advantage := negligible (x := T * 3) (by omega)
  rw [Nat.cast_two] at error
  have total : (T : ℝ) * (1 / S + 2 * (1 / S)) = ((T * 3 : ℕ) : ℝ) * (1 / S) := by push_cast; ring
  exact ⟨right.trans (by linarith), P.mono safe (by linarith)⟩

/-- The scheme of the family F at scale m is correct and secure at level β. -/
def HoldsAtScale (P : Notion) (F : CcaFamily) (m β : ℕ) : Prop :=
  (F.E m).Correct (lv β) ∧ P.Holds (F.E m) (2 ^ β) (lv β)

/-- The advantage and the three chances of a bad public string add up to at most 2^-β. -/
private theorem error_le {β J : ℕ} (h : β + 3 ≤ J) : lv (β + 1) + 3 * (1 / 2 ^ J) ≤ lv β := by
  have rare : (1 : ℝ) / 2 ^ J ≤ 1 / 2 ^ (β + 3) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h)
  have pos : (0 : ℝ) < 1 / 2 ^ β := by positivity
  have eighth : (1 : ℝ) / 2 ^ (β + 3) = 1 / 2 ^ β / 8 := by rw [pow_add, div_div]; norm_num
  have half : (1 : ℝ) / 2 ^ (β + 1) = 1 / 2 ^ β / 2 := by rw [pow_succ, div_div]
  simp only [lv, Nat.cast_pow, Nat.cast_two]
  linarith

/-- Pads, a weak pseudorandom function and a hard hint problem give a family of schemes that meets the notion. -/
theorem FromChain.of_three_objects (chain : P.FromChain) (compression : AtTwoScales) :
    ThreeObjectsGive P.HoldsAtScale := by
  obtain ⟨E, hE, γ, e, n, p, ℓ, J, L, w, ok, Q, n₁, n₂, d, σ, N, c, Ω, K, K', A, R, X, G, small, k,
    ⟨hw, hn, hQ, tables, le, rows, cols, scale, hp, hJ, step⟩, rare, good, constants⟩ := compression
  obtain ⟨i, ω, κ, r, t, F, time, family⟩ := chain.of_public_string k hw hn hQ tables le rows cols scale hp hJ step
  refine ⟨E, hE, fun x => ?_⟩
  -- The constants are chosen so that the compression saves the power i that the scheme asks for.
  obtain ⟨j₀, constants⟩ := constants i x
  refine ⟨j₀, fun j hj g two overhead => ?_⟩
  obtain ⟨C, Y, f, m₀, φ, hC, hY, hφ, constants⟩ := constants j hj g two overhead
  refine ⟨C, Y, ⟨_, _, _, _, fun m => F (φ m), time.pull φ hφ⟩, f, m₀ + 1, hC, hY, fun m hm β hβ objects => ?_⟩
  obtain ⟨rarely, long, big, saving, level⟩ := constants m (by omega)
  -- The three objects make the encoding and the generator secure, and so the scheme.
  obtain ⟨secure, level⟩ := level β hβ objects
  have one := Nat.two_pow_pos (m + 3)
  obtain ⟨right, safe⟩ := (family (φ m) (ℓ (φ m)) (by omega) (rare _)
    (fun y => (Nat.add_le_add_left one _).trans (big y))
    fun y h => ⟨(Nat.pow_le_pow_left (Nat.add_le_add_left one _) i).trans (saving y h), (good ⟨⟨φ m, y⟩, h⟩).1,
      (good ⟨⟨φ m, y⟩, h⟩).2.1, (good ⟨⟨φ m, y⟩, h⟩).2.2.1⟩).2 _ β level fun y h => (good ⟨⟨φ m, y⟩, h⟩).2.2.2 secure
  have error := error_le (β := β) (J := J (φ m)) (by omega)
  exact ⟨right.trans error, P.mono safe error⟩

end Pke.Cca.Notion
