import CipherToDecoding.Cipher.Degree

/-!
# Exact relations on separated ciphertexts

Mark an interval of `2 ℓ` positions at every multiple of `g`. A ciphertext is *separated* if it blocks all the marked
intervals, which can be seen from the marked bits of the final key. Then each bit of `u` depends only on a window of
`g + 2 ℓ` bits of the ciphertext, and the middle state is exactly linear in products of indicators of windows (Lemma
8.3). The last marked interval may overlap the first, which does no harm.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Finset Matrix

variable {n g ℓ d w : ℕ}

/-- A marked position is given by its interval, the parity of its offset, and half of its offset. -/
abbrev Marked (n g ℓ : ℕ) : Type := Fin (n / g + 1) × Fin 2 × Fin ℓ

/-- The bits of a block at the marked positions. -/
def markedBits (g ℓ : ℕ) (k : Block n) : Marked n g ℓ → F2 := fun m => k ((m.1 * g : ℕ) + (2 * m.2.2 + m.2.1 : ℕ))

/-- The bit that says whether the ciphertext `C` is separated, if the final key has the marked bits `x`. -/
def separated (x : Marked n g ℓ → F2) (C : Block n) : F2 :=
  ∏ a, ∏ parity, (∏ j, (markedBits g ℓ C (a, parity, j) + x (a, parity, j) + 1) + 1)

theorem separated_eq_one_iff (k C : Block n) :
    separated (markedBits g ℓ k) C = 1 ↔ ∀ a : Fin (n / g + 1), Blocks (C + k) (a * g : ℕ) ℓ := by
  simp only [separated, prod_eq_one_iff, mem_univ, forall_const, F2.add_one_eq_one_iff, not_forall, not_not]
  exact forall_congr' fun a => ⟨fun h parity hp => let ⟨j, hj⟩ := h ⟨parity, hp⟩; ⟨j, j.2, hj⟩,
    fun h parity => let ⟨j, lt, hj⟩ := h parity parity.2; ⟨⟨j, lt⟩, hj⟩⟩

/-- The `w` bits of a block from the position `i` on. -/
def window (w : ℕ) (C : Block n) (i : ZMod n) : Fin w → F2 := fun j => C (i + (j : ℕ))

/-- A choice of `d` windows, each with a value. -/
abbrev Windows (n w d : ℕ) : Type := Fin d → ZMod n × (Fin w → F2)

/-- The products of `d` indicators of values of windows. -/
def win (w d : ℕ) (C : Block n) : Windows n w d → F2 := fun t => ∏ q, if window w C (t q).1 = (t q).2 then 1 else 0

variable [NeZero n]

theorem card_windows : Fintype.card (Windows n w d) = (n * 2 ^ w) ^ d := by simp

theorem hasCirc_win (t : Windows n w d) : HasCirc (fun C : Block n => win w d C t) (d * (w + 1)) :=
  (HasCirc.prod univ fun q _ => (hasCirc_eq_const (t q).2).comp_proj (f := fun C : Block n => window w C (t q).1)
    (.pi fun _ => .apply _)).mono (by simp)

theorem hasCirc_separated (x : Marked n g ℓ → F2) : HasCirc (separated x) ((n / g + 1) * (2 * ℓ + 3)) :=
  (HasCirc.prod univ fun a _ => HasCirc.prod_unary univ (fun _ b => b + 1) fun parity _ =>
    HasCirc.prod_unary univ (fun j b => b + x (a, parity, j) + 1) (f := fun j C => markedBits g ℓ C (a, parity, j))
      fun _ _ => (IsProj.apply _).hasCirc (s := 0)).mono (le_of_eq (by simp only [card_univ, Fintype.card_fin]; ring))

/-- Most ciphertexts are separated. -/
theorem pr_not_separated (k : Block n) (fits : 2 * ℓ ≤ n) :
    ((unif (Block n)).pr fun C => separated (markedBits g ℓ k) C ≠ 1) ≤ (n / g + 1 : ℕ) * (2 / 2 ^ ℓ) := by
  simp only [Ne, separated_eq_one_iff, not_forall]
  refine (Law.pr_exists_le_card_mul_const _ (p := 2 / 2 ^ ℓ) fun a => ?_).trans (by rw [Fintype.card_fin])
  exact (pr_unif_comp (law_add_right k) fun z => ¬Blocks z _ ℓ).trans_le (pr_not_blocks _ fits)

/-- On separated ciphertexts, a bit of `u` is a function of one window. -/
theorem eq_of_window_eq (pos : 0 < g) {k u u' : Block n} {i : ZMod n}
    (sep : separated (markedBits g ℓ k) (chi u + k) = 1)
    (same : window (g + 2 * ℓ) (chi u + k) i = window (g + 2 * ℓ) (chi u' + k) i) : u i = u' i := by
  obtain ⟨a, dist, dist_pos, near, start⟩ :
      ∃ (a : Fin (n / g + 1)) (dist : ℕ), 0 < dist ∧ dist ≤ g ∧ ((i.val + dist : ℕ) : ZMod n) = (a * g : ℕ) := by
    have lt := ZMod.val_lt i
    have split := Nat.div_add_mod' i.val g
    have rest := Nat.mod_lt i.val pos
    by_cases inside : (i.val / g + 1) * g ≤ n
    · exact ⟨⟨i.val / g + 1, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le pos).2 inside)⟩, g - i.val % g,
        by omega, by omega, congrArg _ (by rw [add_one_mul]; omega)⟩
    · rw [add_one_mul] at inside
      exact ⟨0, n - i.val, by omega, by omega, by rw [Nat.add_sub_cancel' lt.le]; simp⟩
  have blocks := (separated_eq_one_iff _ _).1 sep a
  rw [LinearBits.add_add_cancel_right, ← start, Nat.cast_add, ZMod.natCast_zmod_val] at blocks
  exact eq_of_blocks dist_pos blocks fun j hj => add_right_cancel (congrFun same ⟨j, by omega⟩)

/-- **Lemma 8.3.** On separated ciphertexts, a polynomial of degree `d` in `u` is a linear function of `win`. -/
theorem exists_eq_win_dotProduct (pos : 0 < g) {f : Block n → F2} (h : DegLE f d) (ℓ : ℕ) (k : Block n) :
    ∃ c, ∀ u, separated (markedBits g ℓ k) (chi u + k) = 1 → f u = win (g + 2 * ℓ) d (chi u + k) ⬝ᵥ c := by
  refine LowDegree.exists_eq_sum_words h
    (fun (t : ZMod n × (Fin (g + 2 * ℓ) → F2)) u => if window _ (chi u + k) t.1 = t.2 then 1 else 0) _ fun o => ?_
  obtain ⟨i, φ, hφ⟩ : ∃ (i : ZMod n) (φ : _ → F2), ∀ u, separated (markedBits g ℓ k) (chi u + k) = 1 →
      o.elim 1 u = φ (window (g + 2 * ℓ) (chi u + k) i) := by
    rcases o with _ | i
    · exact ⟨0, fun _ => 1, fun _ _ => rfl⟩
    let fits (v) (u : Block n) := separated (markedBits g ℓ k) (chi u + k) = 1 ∧ window (g + 2 * ℓ) (chi u + k) i = v
    refine ⟨i, fun v => Classical.epsilon (fits v) i, fun u sep => ?_⟩
    have some := Classical.epsilon_spec (p := fits _) ⟨u, sep, rfl⟩
    exact (eq_of_window_eq pos some.1 some.2).symm
  refine ⟨fun t => if t.1 = i then φ t.2 else 0, fun u sep => ?_⟩
  rw [hφ u sep, Fintype.sum_prod_type, Fintype.sum_eq_single i fun j ne => by simp [ne]]
  simp

/-- Each bit of the middle state can be computed from either end. This gives linear forms in `mon P` and `win C` which,
if `C` is separated, all vanish exactly when `C` is the encryption of `P`. -/
theorem Cipher.exists_pair_test (E : Cipher) (ω : E.Instance) {R₁ R₂ : ℕ} (h : R₁ + R₂ = E.rounds) (pos : 0 < g)
    (ℓ : ℕ) :
    ∃ (ψ : ZMod E.n → Monomial E.n (2 ^ R₁) → F2) (c : ZMod E.n → Windows E.n (g + 2 * ℓ) (2 ^ R₂) → F2),
      ∀ P C, separated (markedBits g ℓ (E.finalKey ω.1)) C = 1 →
        (E.encrypt ω P = C ↔ ∀ i, mon _ P ⬝ᵥ ψ i = win _ _ C ⬝ᵥ c i) := by
  obtain ⟨back, deg, hback⟩ := E.exists_degLE_backwards ω h
  choose ψ hψ using fun i => exists_eq_mon_dotProduct (E.degLE_state ω (R₁ := R₁) (by omega) i)
  choose c hc using fun i => exists_eq_win_dotProduct pos ((deg i).add (.const (E.state ω 0 R₁ i))) ℓ (E.finalKey ω.1)
  refine ⟨ψ, c, fun P C sep => ?_⟩
  obtain ⟨Q, rfl⟩ := (E.encrypt_bijective ω).2 C
  rw [(E.encrypt_bijective ω).1.eq_iff, ← (E.state_bijective ω R₁).1.eq_iff, funext_iff]
  exact forall_congr' fun i => by rw [hψ, Cipher.encrypt, ← hc i _ sep, ← hback, add_left_inj]

end CipherToDecoding
