import CipherToDecoding.Attacks.Elimination
import Shared.Probability.Birthday

/-!
# Chosen ciphertexts, at one block length

Proposition 16.4. Choose `e + 1` *free* positions, each with a gap of `2 ℓ` positions above it. A *cube* consists of the
ciphertexts that are zero in the gaps, take all values at the free positions, and carry the name of the cube on `t`
further positions. If the final key blocks every gap, no chain passes from one free position to the next, so undoing the
last step is affine on each cube. A middle bit of degree `e` in `u` then sums to zero over every cube.
-/

noncomputable section
namespace CipherToDecoding.Attacks
open Complexity Cryptography Function Matrix

variable {n e t ℓ : ℕ}

/-! ## The cubes -/

/-- The free positions, and the positions of the name. -/
def place (ℓ : ℕ) : Fin (e + 1) ⊕ Fin t → ℕ
  | .inl a => a * (2 * ℓ + 1)
  | .inr j => (e + 1) * (2 * ℓ + 1) + j

/-- The point `x` of the cube with the given name. -/
def cube (n ℓ : ℕ) (name : Str t) (x : Str (e + 1)) : Block n := fun p => extend (place ℓ) (Sum.elim x name) 0 p.val

theorem spaced (g a b : ℕ) : a < b → a * g + g ≤ b * g :=
  fun h => (Nat.succ_mul a g).ge.trans (Nat.mul_le_mul_right g h)

theorem place_injective : Injective (place (e := e) (t := t) ℓ) := by
  rintro (a | i) (b | j) h <;> simp only [place] at h
  · exact congrArg _ (Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) h))
  · have := spaced (2 * ℓ + 1) _ _ a.2; omega
  · have := spaced (2 * ℓ + 1) _ _ b.2; omega
  · exact congrArg _ (Fin.ext (by omega))

/-- Two points of a cube can differ only at free positions. -/
theorem cube_congr (name : Str t) {x x' : Str (e + 1)} {p : ZMod n}
    (h : ∀ a : Fin (e + 1), a * (2 * ℓ + 1) = p.val → x a = x' a) : cube n ℓ name x p = cube n ℓ name x' p := by
  by_cases used : ∃ s, place (e := e) (t := t) ℓ s = p.val
  · obtain ⟨s, hs⟩ := used
    rw [cube, cube, ← hs, place_injective.extend_apply, place_injective.extend_apply]
    rcases s with a | j
    exacts [h a hs, rfl]
  · rw [cube, cube, extend_apply' _ _ _ used, extend_apply' _ _ _ used]

section
variable (fits : (e + 1) * (2 * ℓ + 1) + t ≤ n)
include fits

/-- The ciphertexts of all the cubes are distinct. -/
theorem cube_injective : Injective fun p : Str t × Str (e + 1) => cube n ℓ p.1 p.2 := by
  have read (name : Str t) (x : Str (e + 1)) (s) : cube n ℓ name x (place ℓ s : ℕ) = Sum.elim x name s := by
    rw [cube, ZMod.val_natCast_of_lt, place_injective.extend_apply]
    rcases s with a | j <;> simp only [place]
    · have := spaced (2 * ℓ + 1) _ _ a.2; omega
    · omega
  intro p p' same
  have all (s) := (read p.1 p.2 s).symm.trans ((congrFun same _).trans (read p'.1 p'.2 s))
  exact Prod.ext (funext fun j => all (.inr j)) (funext fun a => all (.inl a))

/-- The ciphertexts of a cube are zero in the gaps. -/
theorem cube_gap (name : Str t) (x : Str (e + 1)) (a : Fin (e + 1)) {j : ℕ} (hj : j < 2 * ℓ) :
    cube n ℓ name x (a * (2 * ℓ + 1) + 1 + j : ℕ) = 0 := by
  have := spaced (2 * ℓ + 1) _ _ a.2
  rw [cube, ZMod.val_natCast_of_lt (by omega)]
  refine extend_apply' _ _ _ ?_
  rintro ⟨b | i, h⟩ <;> simp only [place] at h
  · rcases Nat.lt_or_ge a b with lt | le
    · have := spaced (2 * ℓ + 1) _ _ lt; omega
    · have := Nat.mul_le_mul_right (2 * ℓ + 1) le; omega
  · omega

/-- Between any position and the end of the next gap there is only one free position. -/
theorem exists_next_gap {v : ℕ} (lt : v < n) : ∃ (a : Fin (e + 1)) (dist : ℕ), 0 < dist ∧
    ((v + dist : ℕ) : ZMod n) = (a * (2 * ℓ + 1) + 1 : ℕ) ∧
    ∀ j < dist + 2 * ℓ, ∀ b : Fin (e + 1), b * (2 * ℓ + 1) = (v + j) % n → b = a := by
  have top := add_one_mul e (2 * ℓ + 1)
  by_cases inside : v ≤ e * (2 * ℓ + 1)
  · obtain ⟨a, above, near⟩ : ∃ a, v ≤ a * (2 * ℓ + 1) ∧ a * (2 * ℓ + 1) ≤ v + 2 * ℓ := by
      have := Nat.div_add_mod' (v + 2 * ℓ) (2 * ℓ + 1)
      have := Nat.mod_lt (v + 2 * ℓ) (by omega : 0 < 2 * ℓ + 1)
      exact ⟨(v + 2 * ℓ) / (2 * ℓ + 1), by omega, by omega⟩
    have ha : a < e + 1 := by have := spaced (2 * ℓ + 1) e a; omega
    have := spaced (2 * ℓ + 1) _ _ ha
    refine ⟨⟨a, ha⟩, a * (2 * ℓ + 1) + 1 - v, by omega, congrArg _ (by dsimp only; omega), fun j hj b hb => Fin.ext ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)] at hb
    have := spaced (2 * ℓ + 1) a b
    have := spaced (2 * ℓ + 1) b a
    dsimp only
    omega
  · refine ⟨0, n + 1 - v, by omega, by rw [Nat.add_sub_cancel' (by omega)]; simp, fun j hj b hb => Fin.ext ?_⟩
    have := spaced (2 * ℓ + 1) _ _ b.2
    have := spaced (2 * ℓ + 1) 0 b
    rcases Nat.lt_or_ge (v + j) n with before | after
    · rw [Nat.mod_eq_of_lt before] at hb; omega
    · rw [Nat.mod_eq_sub_mod after, Nat.mod_eq_of_lt (by omega)] at hb
      rw [Fin.val_zero]
      omega

end

/-! ## The cipher on a cube -/

/-- The block `k` blocks all the gaps. -/
def BlocksGaps (e ℓ : ℕ) (k : Block n) : Prop := ∀ a : Fin (e + 1), Blocks k (a * (2 * ℓ + 1) + 1 : ℕ) ℓ

variable {E : Cipher}

/-- If the final key blocks the gaps, each bit of `u` depends on a single free bit. -/
theorem degLE_chiInv_cube (fits : (e + 1) * (2 * ℓ + 1) + t ≤ E.n) {k : Block E.n} (good : BlocksGaps e ℓ k)
    (name : Str t) (i : ZMod E.n) : DegLE (fun x : Str (e + 1) => chiInv (cube E.n ℓ name x + k) i) 1 := by
  obtain ⟨a, dist, pos, start, only⟩ := exists_next_gap fits (ZMod.val_lt i)
  rw [Nat.cast_add, ZMod.natCast_zmod_val] at start
  have undo := chi_chiInv E.odd
  refine (degLE_one_iff.2 ((IsAffine.of_F2 fun b => chiInv (cube E.n ℓ name (fun _ : Fin (e + 1) => b) + k) i).comp
    (IsAffine.apply (δ := fun _ => F2) a))).congr fun x =>
      eq_of_blocks (ℓ := ℓ) pos (fun parity hp => ?_) fun j hj => ?_
  · obtain ⟨j, hj, one⟩ := good a parity hp
    refine ⟨j, hj, ?_⟩
    rw [undo, start, Pi.add_apply, one, ← Nat.cast_add, cube_gap fits _ _ _ (by omega), zero_add]
  · rw [undo, undo]
    refine congrArg (· + _) (cube_congr name fun b hb => congrArg x (only j hj b (hb.trans ?_)))
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val]

/-- Then the sums of `mon P` over the cubes lie in one hyperplane. -/
theorem hasRelation_cubes {R₁ R₂ : ℕ} (split : R₁ + R₂ = E.rounds) (degree : 2 ^ R₂ ≤ e)
    (fits : (e + 1) * (2 * ℓ + 1) + t ≤ E.n) {ω : E.Instance} (good : BlocksGaps e ℓ (E.finalKey ω.1)) :
    HasRelation (mon (2 ^ R₁) (Pi.single 0 1)) fun name : Str t =>
      ∑ x : Str (e + 1), mon (2 ^ R₁) (E.decrypt ω (cube E.n ℓ name x)) := by
  obtain ⟨ψ, f, one, deg, middle, -⟩ := E.exists_middle_bit ω split
  refine ⟨ψ, one, fun name => ?_⟩
  simp only [sum_dotProduct, middle, E.state_decrypt]
  exact (deg.comp (f := fun x : Str (e + 1) => chiInv (cube E.n ℓ name x + E.finalKey ω.1))
    fun j => degLE_chiInv_cube fits good name j.1).sum_eq_zero (by rw [len_fun, len_F2, Fintype.card_fin]; omega)

/-- Three quarters of the keys block the gaps. -/
theorem le_pr_blocksGaps (fits : 2 * ℓ ≤ E.n) (long : 8 * (e + 1) ≤ 2 ^ ℓ) :
    3 / 4 ≤ (unif E.Instance).pr fun ω => BlocksGaps e ℓ (E.finalKey ω.1) := by
  have rare := (unif (Block E.n)).pr_exists_le_card_mul_const fun a : Fin (e + 1) =>
    pr_not_blocks ((a * (2 * ℓ + 1) + 1 : ℕ) : ZMod E.n) fits
  have quarter : (e + 1 : ℕ) * (2 / 2 ^ ℓ : ℝ) ≤ 1 / 4 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by omega : (e + 1) * 2 * 4 ≤ 1 * 2 ^ ℓ)
  rw [Law.pr_congr _ (F := (¬BlocksGaps e ℓ ·)) fun _ => not_forall.symm, Law.pr_not, Fintype.card_fin] at rare
  rw [pr_unif_fst fun K => BlocksGaps e ℓ (E.finalKey K), pr_unif_equiv E.finalKey (BlocksGaps e ℓ)]
  linarith

/-! ## A random permutation on the cubes -/

/-- Sums of `mon P` over many groups of independent plaintexts rarely lie in a hyperplane. -/
theorem pr_hasRelation_sums_le [NeZero n] {d k : ℕ} (unit : Monomial n d → F2)
    (enough : 2 ^ d * (Fintype.card (Monomial n d) + k) ≤ 2 ^ t) :
    ((unif (Str t → Str (e + 1) → Block n)).pr fun P => HasRelation unit fun name => ∑ x, mon d (P name x)) ≤
      1 / 2 ^ k := by
  refine pr_hasRelation_le (fun P : Str (e + 1) → Block n => ∑ x, mon d (P x)) (Nat.two_pow_pos d) (fun ψ one => ?_)
    (enough.trans_eq (by simp))
  -- fix all the plaintexts of a group but one
  rw [unif_fun, Law.pr_pi_update _ 0, Nat.cast_pow, Nat.cast_ofNat]
  refine Law.ex_le_const _ fun P => le_trans (Law.pr_mono _ fun Q zero => ?_)
    (pr_mon_dotProduct_le (ne_zero_of_dotProduct_eq_one one) (∑ x ∈ Finset.univ.erase 0, mon _ (P x) ⬝ᵥ ψ))
  rw [sum_dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), update_self, LinearBits.add_eq_zero] at zero
  exact zero.trans (Finset.sum_congr rfl fun x hx => by rw [update_of_ne (Finset.ne_of_mem_erase hx)])

/-- Well below the birthday bound, the values of a random permutation are nearly independent. -/
theorem close_perm_of_few [NeZero n] {q m : ℕ} {C : Fin q → Block n} (distinct : Injective C) (count : q = 2 ^ m)
    (few : m * 2 + 4 ≤ n) : Close (1 / 2 ^ 4) (law fun π : Equiv.Perm (Block n) => π ∘ C) (unif _) := by
  refine (close_perm_comp distinct).mono ?_
  rw [Fintype.card_fin, count, div_le_div_iff₀ (Nat.cast_pos.2 Fintype.card_pos) (by norm_num), one_mul]
  have : (2 ^ m).choose 2 * 2 ^ 4 ≤ Fintype.card (Block n) := by
    refine (Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)).trans ?_
    rw [Fintype.card_fun, ZMod.card, ZMod.card, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right two_pos few
  exact_mod_cast this

/-! ## The attack -/

/-- **Proposition 16.4,** if there are at most `2 ^ r` monomials and the degree in `u` is at most `r`. -/
theorem exists_cube_distinguisher {R₁ R₂ r : ℕ} (split : R₁ + R₂ = E.rounds) (monomials : (E.n + 1) ^ 2 ^ R₁ ≤ 2 ^ r)
    (degree : 2 ^ R₂ ≤ r) (long : 8 * (r + 1) ≤ 2 ^ ℓ) (fits : (r + 1) * (2 * ℓ + 1) + 6 * r + 8 ≤ E.n) :
    ∃ (q : ℕ) (C : Fin q → Block E.n) (D : (Fin q → Block E.n) → F2) (size : ℕ),
      HasCirc D size ∧ q + size ≤ 2 ^ (10 * r + 15) ∧
      1 / 2 < ((unif E.Instance).pr fun ω => D (E.decrypt ω ∘ C) = 1) -
        (unif (Equiv.Perm (Block E.n))).pr fun π => D (π ∘ C) = 1 := by
  let index := Fintype.equivFin (Str (2 * r + 1) × Str (r + 1))
  have room : (r + 1) * (2 * ℓ + 1) + (2 * r + 1) ≤ E.n := by omega
  have three := E.three_le
  have length : E.n + 1 ≤ 2 ^ r := (Nat.le_self_pow (Nat.two_pow_pos _).ne' _).trans monomials
  have columns := (card_monomial_le (n := E.n)).trans monomials
  have card_str (k : ℕ) : Fintype.card (Str k) = 2 ^ k := by simp
  obtain ⟨D, circuit, accepts⟩ := exists_circuit_hasRelation (N := 2 ^ (2 * r + 2)) (mon (2 ^ R₁) (Pi.single 0 1))
    (rows := fun (P : Fin _ → Block E.n) name => ∑ x, mon (2 ^ R₁) (P (index (name, x)))) (fun name S => by
      simp only [Finset.sum_apply]
      refine (HasCirc.sum _ fun x _ => (hasCirc_mon S).comp_proj (.apply (index (name, x)))).mono ?_
      rw [Finset.card_univ, card_str, len_F2]
      exact (Nat.mul_le_mul_left _ length).trans ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right two_pos (by omega))))
    (by rw [card_str]; exact Nat.pow_lt_pow_right one_lt_two (by omega))
    (columns.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have count : Fintype.card (Str (2 * r + 1) × Str (r + 1)) = 2 ^ (3 * r + 2) := by
    rw [Fintype.card_prod, card_str, card_str]; ring
  refine ⟨_, fun i => cube E.n ℓ (index.symm i).1 (index.symm i).2, D, _, circuit, ?_, ?_⟩
  · rw [count, ← pow_mul, show 10 * r + 15 = (2 * r + 2) * 5 + 5 by omega, pow_add 2 _ 5]
    have := Nat.pow_le_pow_right two_pos (by omega : 3 * r + 2 ≤ (2 * r + 2) * 5)
    omega
  refine lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 3 / 4 - (1 / 2 ^ 4 + 1 / 2 ^ 4)) (sub_le_sub ?_ ?_)
  · -- the cipher is accepted if its final key blocks the gaps
    refine (le_pr_blocksGaps (by rw [add_one_mul] at fits; omega) long).trans
      (Law.pr_mono _ fun ω good => (accepts _).2 ?_)
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hasRelation_cubes split degree room good
  · -- a random permutation is accepted hardly more often than independent plaintexts are
    refine ((close_perm_of_few ((cube_injective room).comp index.symm.injective) count (by omega)).pr_le
      (D · = 1)).trans (add_le_add ?_ le_rfl)
    rw [Law.pr_congr _ accepts]
    refine (pr_unif_equiv ((index.symm.arrowCongr (.refl _)).trans (.curry _ _ (Block E.n))) _).trans_le
      (pr_hasRelation_sums_le (mon (2 ^ R₁) (Pi.single 0 1)) ?_)
    exact (Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans monomials) (by omega : _ ≤ 2 * 2 ^ r)).trans_eq
      (by ring)

end CipherToDecoding.Attacks
