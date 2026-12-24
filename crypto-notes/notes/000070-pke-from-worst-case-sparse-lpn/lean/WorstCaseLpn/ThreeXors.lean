import WorstCaseLpn.ThreeXors.Construction
import WorstCaseLpn.ThreeXors.Translation
import ThreeXors.Paper.Translation.GateLists

/-! # What we take from Three XORs (Section 10)

A planted distribution and a generator make the hint problem hard, and then hard matrices give public keys. Of the results of
Three XORs, the rest of the project uses only those that are stated here. -/

noncomputable section
namespace WorstCaseLpn
open Complexity Cryptography Filter
open ThreeXors.Paper (AlmostPerfectObfuscationExists circuits)

/-- **Lemmas 16.4 and 16.5 of Three XORs, with our Lemma 10.1(b).** A hard planted distribution gives one very hard bit. With a
generator that lengthens its labels, this makes the hint problem hard. -/
theorem hint_of_planted : ∃ c, ∀ n l t y L : ℕ, 0 < l → n ≤ 2 ^ t → l ≤ 2 ^ t → c * (L + y) ≤ 2 ^ t → c * (t + 1) ≤ y →
    HardPlanted n (2 * l) (2 ^ t) (2 ^ (c * (L + y))) → HasGenerator l (2 ^ t) (2 ^ (c * (L + y))) (1 / 2 ^ (c * (L + y))) →
    HintIsHard y L := by
  obtain ⟨c, one_hard_bit⟩ := ThreeObjects.one_hard_bit
  refine ⟨c + 22, fun n l t y L pos key label level room planted generator => ?_⟩
  have large : 22 * (L + y) ≤ (c + 22) * (L + y) := Nat.mul_le_mul_right _ (by omega)
  generalize (c + 22) * (L + y) = K at *
  rw [add_mul, mul_add] at room
  have hard_bit := one_hard_bit n l _ t (L + 3 * y + 2) K key label (by omega) le_rfl (by omega)
    (planted.lock (finSumFinEquiv.trans (finCongr (two_mul l).symm)))
  exact hintIsHard_same.2 <| NoisyParity.hn_end (g := t) pos (by omega) (hard := hard_bit)
    (generator.mono le_rfl (Nat.pow_le_pow_right two_pos (by omega)) (one_div_pow_le_one_div_pow_of_le one_le_two (by omega))).gen

/-- For all large `N = 2 ^ u`, there is a hard matrix with about `N ^ (1 + 1 / d)` rows for the size `2 ^ level u`. -/
def HardMatrices (k d : ℕ) (β : ℝ) (level : ℕ → ℕ) : Prop :=
  ∀ᶠ u : ℕ in atTop, HardMatrix k (2 ^ u) (Fin (2 ^ (u + u / d))) β (2 ^ level u) (1 / (u : ℝ) ^ 2)

variable {k d : ℕ} {β : ℝ}

/-- Proposition 10.2 asks only for the advantage `1 / (e u)`. -/
theorem HardMatrices.src {e : ℕ} {level : ℕ → ℕ} (matrices : HardMatrices k d β level) (β0 : 0 < β) (pos : 0 < e) :
    NoisyParity.SrcL (fun z : Str k => ∑ i, z i) ⌈1 / β⌉₊ (2 * ⌈1 / β⌉₊) d 0 e fun u j => j ≤ level u := by
  have noisier := (div_le_iff₀ β0).1 (Nat.le_ceil (1 / β))
  refine eventually_atTop.1 ?_
  filter_upwards [matrices, eventually_ge_atTop e] with u hard large j allowed
  refine (hard.mono (Nat.pow_le_pow_right two_pos allowed) (one_div_le_one_div_of_le ?_ ?_)).src (by linarith)
  · exact Nat.cast_pos.2 (Nat.mul_pos pos (by omega))
  · exact_mod_cast (Nat.mul_le_mul_right u large).trans (sq u).ge

/-- **Proposition 10.2, with Proposition 29.12(a) of Three XORs.** Hard matrices and a hard hint problem, against every polynomial
size, give encryption that is secure against chosen ciphertexts, and obfuscators for short inputs. -/
theorem encryption_of_hint (hd : 0 < d) (β0 : 0 < β) (matrices : ∀ q, HardMatrices k d β (q * ·))
    (hint : ∀ q, ∀ᶠ y in atTop, HintIsHard y (q * y)) : circuits.PolynomialConclusions := by
  obtain ⟨e, pos, construction⟩ := noisy_generator_gives_public_keys k d (2 * ⌈1 / β⌉₊) hd
  simp only [hintIsHard_same, eventually_atTop] at hint
  exact (construction _ _ _ le_rfl).1 (fun q => (matrices q).src β0 pos) hint

/-- **Proposition 10.2, with Proposition 29.12(b) of Three XORs.** Against subexponential sizes they give stronger encryption, and
obfuscators for all circuits. -/
theorem obfuscation_of_hint {r s : ℕ} (hd : 0 < d) (β0 : 0 < β) (hs : 0 < s) (hr : 0 < r)
    (matrices : HardMatrices k d β fun u => 2 ^ (u / s)) (hint : ∀ᶠ y in atTop, HintIsHard y (2 ^ (y / r))) :
    circuits.SubexponentialConclusions := by
  obtain ⟨e, pos, construction⟩ := noisy_generator_gives_public_keys k d (2 * ⌈1 / β⌉₊) hd
  simp only [hintIsHard_same, eventually_atTop] at hint
  exact (construction _ _ _ le_rfl).2 s r hs hr (matrices.src β0 pos) hint

/-- One of these obfuscators needs no setup and is almost perfectly correct. -/
theorem almostPerfect_of_conclusions : circuits.SubexponentialConclusions → AlmostPerfectObfuscationExists (AtSize (2 ^ ·))
  | ⟨_, _, _, plain⟩ => plain.for_gate_lists

/-- So it is an obfuscator in the usual sense. -/
theorem obfuscation_of_almostPerfect (h : AlmostPerfectObfuscationExists (AtSize (2 ^ ·))) : ObfuscationExists (AtSize (2 ^ ·)) :=
  ThreeXors.Paper.Attackers.GateListObfuscatorExists.obfuscationExists (V := circuits) h

end WorstCaseLpn
