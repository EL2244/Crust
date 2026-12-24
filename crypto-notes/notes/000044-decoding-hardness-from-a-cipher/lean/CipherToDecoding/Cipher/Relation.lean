import CipherToDecoding.Cipher.Degree

/-!
# The cipher is a noisy code

Lemma 8.2. Unless a chain is longer than `T`, each bit of `u` is a combination of *letters*: a letter is the test that
ciphertext and key agree on an initial segment of a chain, perhaps times one bit of the ciphertext. A polynomial of
degree `d` in `u` is then a combination of *words* of `d` letters. The tests of a word merge into one, which we drop if
it reads more than `T` positions. Otherwise it is one of `2 ^ T` public features of the ciphertext, and the key selects
which.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Cryptography Finset Matrix

variable {n d T : ℕ}

namespace Relation

/-- A letter is given by the start of its chain, the length of the segment, and whether it has a ciphertext bit. -/
abbrev Letter (n T : ℕ) : Type := ZMod n × Fin (T + 1) × Bool

/-- The position of the ciphertext bit of a letter, if it has one. -/
def Letter.factor (a : Letter n T) : Finset (ZMod n) := if a.2.2 then {a.1 + (2 * a.2.1 : ℕ)} else ∅

/-- The value of a letter, under the final key `k`, where `z = χ u`. -/
def Letter.value (k : Block n) (a : Letter n T) (z : Block n) : F2 :=
  monom a.factor (z + k) * vanishes (chain a.1 a.2.1) z

/-- The positions whose ciphertext bits a word multiplies. -/
def factors (t : Fin d → Letter n T) : Finset (ZMod n) := univ.biUnion fun q => (t q).factor

/-- The positions at which a word compares the ciphertext with the key. -/
def tested (t : Fin d → Letter n T) : Finset (ZMod n) := univ.biUnion fun q => chain (t q).1 (t q).2.1

/-- The words that test at most `T` positions. -/
abbrev Kept (n T d : ℕ) : Type := {t : Fin d → Letter n T // #(tested t) ≤ T}

/-- A feature is a kept word together with a pattern of bits on the positions that it tests. -/
abbrev Feature (n T d : ℕ) : Type := Σ t : Kept n T d, tested t.val → F2

/-- The features of a ciphertext. -/
def feat (C : Block n) (j : Feature n T d) : F2 :=
  monom (factors j.1.val) C * if (fun p : tested j.1.val => C p) = j.2 then 1 else 0

/-- The tests of a word merge into one. -/
theorem prod_value (k z : Block n) (t : Fin d → Letter n T) :
    ∏ q, (t q).value k z = monom (factors t) (z + k) * vanishes (tested t) z := by
  simp only [Letter.value, vanishes, factors, tested, monom_biUnion, prod_mul_distrib]

/-- A kept word is the feature whose pattern is that of the key. -/
theorem feat_key (k z : Block n) (t : Kept n T d) : feat (z + k) ⟨t, fun p => k p⟩ = ∏ q, (t.val q).value k z := by
  have agree : ((fun p : tested t.val => (z + k) p) = fun p : tested t.val => k p) ↔ ∀ p ∈ tested t.val, z p = 0 := by
    simp [funext_iff]
  simp only [prod_value, vanishes_eq_ite, feat, agree]

variable [NeZero n]

/-- If no chain is long, the letters span the constant 1 and the bits of `u`. -/
theorem letters_span (k : Block n) (o : Option (ZMod n)) : ∃ a : Letter n T → F2, ∀ u : Block n,
    (∀ i, vanishes (chain i (T + 1)) (chi u) = 0) → o.elim 1 u = ∑ t : Letter n T, t.value k (chi u) * a t := by
  rcases o with _ | i
  · refine ⟨Pi.single (0, 0, false) 1, fun u _ => ?_⟩
    rw [Fintype.sum_eq_single (0, 0, false) fun t ne => by simp [ne]]
    simp [Letter.value, Letter.factor, chain, vanishes, monom]
  · refine ⟨fun t => if t.1 = i then if t.2.2 then 1 else k (i + (2 * t.2.1 : ℕ)) else 0, fun u short => ?_⟩
    rw [Option.elim, chi_unroll u i (T + 1), short, zero_mul, add_zero, Fintype.sum_prod_type,
      Fintype.sum_eq_single i fun j ne => by simp [ne], Fintype.sum_prod_type, sum_range]
    refine sum_congr rfl fun l _ => ?_
    simp only [Fintype.sum_bool, Letter.value, Letter.factor, monom, ite_true, Bool.false_eq_true, ite_false,
      prod_singleton, prod_empty, Pi.add_apply]
    generalize vanishes (chain i l) (chi u) = v, chi u (i + (2 * l : ℕ)) = z, k (i + (2 * l : ℕ)) = b
    revert v z b
    decide

/-- There are at most `W = n ^ (3 d)` words. -/
theorem card_words_le (fits : 2 * T + 2 ≤ n) : Fintype.card (Fin d → Letter n T) ≤ n ^ (3 * d) := by
  simp only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin, Fintype.card_bool, pow_mul]
  refine Nat.pow_le_pow_left ((Nat.mul_le_mul_left n (by omega : (T + 1) * 2 ≤ n)).trans ?_) d
  exact (sq n).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))

/-- There are at most `W 2 ^ T` features. -/
theorem card_features_le (fits : 2 * T + 2 ≤ n) : Fintype.card (Feature n T d) ≤ n ^ (3 * d) * 2 ^ T := by
  rw [Fintype.card_sigma]
  refine (sum_le_card_nsmul _ _ (2 ^ T) fun t _ => ?_).trans
    (Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (card_words_le fits)))
  simpa using Nat.pow_le_pow_right two_pos t.2

theorem hasCirc_feat (j : Feature n T d) : HasCirc (fun C : Block n => feat C j) (3 * n) := by
  refine ((hasCirc_monom (factors j.1.val) fun _ b => b).mul ((hasCirc_eq_const j.2).comp_proj
    (f := fun (C : Block n) (p : tested j.1.val) => C p) (.pi fun _ => .apply _))).mono ?_
  have := card_positions_le (tested j.1.val)
  have := NeZero.pos n
  rw [len_fun, len_F2, Fintype.card_coe]
  omega

/-- The event that causes an error: a chain is long, or a dropped word passes its test. -/
def LongChains (T d : ℕ) (z : Block n) : Prop :=
  (∃ i, vanishes (chain i (T + 1)) z ≠ 0) ∨ ∃ t : Fin d → Letter n T, T < #(tested t) ∧ vanishes (tested t) z ≠ 0

/-- The error rate is at most `W / 2 ^ T`. -/
theorem pr_longChains (fits : 2 * T + 2 ≤ n) (pos : 0 < d) :
    (unif (Block n)).pr (LongChains T d) ≤ (n ^ (3 * d) : ℕ) / 2 ^ T := by
  have chains := (unif (Block n)).pr_exists_le_card_mul_const fun i : ZMod n =>
    pr_vanishes_le (T := T) (card_chain i (l := T + 1) fits).ge
  have words := (unif (Block n)).pr_exists_le_card_mul_const (p := 1 / 2 ^ (T + 1))
    (E := fun (t : Fin d → Letter n T) z => T < #(tested t) ∧ vanishes (tested t) z ≠ 0) fun t => by
      by_cases large : T < #(tested t)
      · exact (Law.pr_mono _ fun _ => And.right).trans (pr_vanishes_le large)
      · rw [Law.pr_eq_zero _ fun _ h => large h.1]; positivity
  have few : Fintype.card (ZMod n) ≤ n ^ (3 * d) := by rw [ZMod.card]; exact Nat.le_self_pow (by omega) n
  calc _ ≤ _ := (Law.pr_or_le _ _ _).trans (add_le_add chains words)
    _ ≤ (n ^ (3 * d) : ℕ) * (1 / 2 ^ (T + 1) : ℝ) + (n ^ (3 * d) : ℕ) * (1 / 2 ^ (T + 1) : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 few) (by positivity))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_words_le fits)) (by positivity))
    _ = _ := by rw [pow_succ (2 : ℝ)]; field_simp; ring

/-- Without long chains, a polynomial in `u` is a combination of the features that the key selects. -/
theorem exists_eq_sum_feat {f : Block n → F2} (h : DegLE f d) (k : Block n) : ∃ c : Kept n T d → F2,
    ∀ u, ¬LongChains T d (chi u) → f u = ∑ t, feat (chi u + k) ⟨t, fun p => k p⟩ * c t := by
  obtain ⟨c, hc⟩ := LowDegree.exists_eq_sum_words h (fun (a : Letter n T) u => a.value k (chi u)) _ (letters_span k)
  refine ⟨fun t => c t, fun u short => ?_⟩
  simp only [LongChains, not_or, not_exists, not_and, Ne, not_not] at short
  simp only [feat_key]
  rw [hc u short.1, ← sum_subtype {t | #(tested t) ≤ T} (by simp) fun t => (∏ q, (t q).value k (chi u)) * c t,
    sum_filter]
  refine sum_congr rfl fun t _ => ?_
  split_ifs with kept
  · rfl
  · rw [prod_value, short.2 t (not_le.1 kept), mul_zero, zero_mul]

end Relation

open Relation in
/-- **Lemma 8.2,** with a bound on the weight of `σ` in place of the segments. Split the rounds as `R₁ + R₂` and put
`W = n ^ (3 * 2 ^ R₂)`. The coefficients `ψ` of the plaintext side do not depend on `T`. Any set `F` with at least
`W 2 ^ T` elements can index the features. -/
theorem Cipher.exists_noisy_relation (E : Cipher) {R₁ R₂ : ℕ} (split : R₁ + R₂ = E.rounds) :
    ∃ ψ : E.Instance → Monomial E.n (2 ^ R₁) → F2, (∀ ω, mon _ (Pi.single 0 1) ⬝ᵥ ψ ω = 1) ∧
      (∀ ω, ((unif (Block E.n)).pr fun P => mon _ P ⬝ᵥ ψ ω = 1) = 1 / 2) ∧
      ∀ (T : ℕ) (F : Type) [Fintype F], 2 * T + 2 ≤ E.n → E.n ^ (3 * 2 ^ R₂) * 2 ^ T ≤ Fintype.card F →
        ∃ feat : Block E.n → F → F2, (∀ j, HasCirc (feat · j) (3 * E.n)) ∧
          ∀ ω, ∃ σ, hammingNorm σ ≤ E.n ^ (3 * 2 ^ R₂) ∧
            ((unif (Block E.n)).pr fun P => mon _ P ⬝ᵥ ψ ω ≠ feat (E.encrypt ω P) ⬝ᵥ σ) ≤
              (E.n ^ (3 * 2 ^ R₂) : ℕ) / 2 ^ T := by
  choose ψ g unit deg middle balanced using fun ω => E.exists_middle_bit ω split
  refine ⟨ψ, unit, balanced, fun T F _ fits room => ?_⟩
  have := Classical.decEq F
  -- the features are given places in `F`, and the other places are left zero
  obtain ⟨place⟩ := Function.Embedding.nonempty_of_card_le ((card_features_le (d := 2 ^ R₂) fits).trans room)
  refine ⟨fun C => Function.extend place (feat C) 0, fun j => ?_, fun ω => ?_⟩
  · by_cases used : ∃ i, place i = j
    · obtain ⟨i, rfl⟩ := used
      simpa only [place.injective.extend_apply] using hasCirc_feat i
    · simpa only [Function.extend_apply' _ _ _ used] using (IsProj.const _).hasCirc
  -- `σ` uses one feature of each kept word
  obtain ⟨c, hc⟩ := exists_eq_sum_feat (T := T) (deg ω) (E.finalKey ω.1)
  let selected (t : Kept E.n T (2 ^ R₂)) : F := place ⟨t, fun p => E.finalKey ω.1 p⟩
  refine ⟨∑ t, Pi.single (selected t) (c t), ?_, ?_⟩
  · refine (hammingNorm_le_card (s := univ.image selected) fun j hj => ?_).trans
      (card_image_le.trans ((Fintype.card_subtype_le _).trans (card_words_le fits)))
    rw [Finset.sum_apply]
    exact sum_eq_zero fun t _ => Pi.single_eq_of_ne (fun e => hj (mem_image.2 ⟨t, mem_univ _, e.symm⟩)) _
  · refine le_trans ?_ (pr_longChains fits (Nat.two_pow_pos R₂))
    rw [← pr_unif_comp (law_bijective (E.chi_bijective.comp (E.state_bijective ω E.rounds))) (LongChains T _)]
    refine Law.pr_mono _ fun P wrong => not_not.1 fun short => wrong ?_
    rw [middle, hc _ short, dotProduct_sum]
    exact sum_congr rfl fun t _ => by
      simp only [dotProduct_single, selected, place.injective.extend_apply, Cipher.encrypt]

end CipherToDecoding
