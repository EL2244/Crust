import CipherToDecoding.Cipher.Groups
import CipherToDecoding.Reduction.Setting
import CipherToDecoding.Seeds.SpanTest

/-!
# Encrypting under the marked bits

The construction of Lemma 15.2. The seed consists of the bits of the final key that the best attack would guess. To hide
a bit under it, publish many known pairs and then one more pair, which is true for a 1 and false for a 0. The seed tells
which, but without it all the pairs look uniform. The paper's false pair is uniform; here it is a true pair with its
ciphertext complemented, so that it is never true by chance.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Cryptography Filter Fintype Shared SpanTest

namespace MarkedSeed
variable {I Q : Type} {n g ℓ R₁ R₂ : ℕ}

/-- What is added to the ciphertexts in order to hide the bits `b`. -/
def falsify (b : I → F2) : I × Option Q → Block n := fun j => j.2.elim (fun _ => b j.1 + 1) 0

/-- The public text, for the given plaintexts and ciphertexts. -/
def text (P C : I × Option Q → Block n) : I → Option Q → Block n × Block n := fun i j => (P (i, j), C (i, j))

/-- A bit is read correctly if its last pair would be accepted when left true. -/
theorem accepts_text (E : Cipher) (ω : E.Instance) (split : R₁ + R₂ = E.rounds) (pos : 0 < g) (b : I → F2)
    (P : I × Option Q → Block E.n) (i : I)
    (accepted : accepts (2 ^ R₁) (2 ^ R₂) (markedBits g ℓ (E.finalKey ω.1))
      (fun j => (P (i, j), E.encrypt ω (P (i, j)))) = 1) :
    accepts (2 ^ R₁) (2 ^ R₂) (markedBits g ℓ (E.finalKey ω.1))
      (text P ((fun j => E.encrypt ω (P j)) + falsify b) i) = b i := by
  rcases F2.eq_zero_or_one (b i) with bit | bit
  · rw [bit, ← F2.ne_one_iff]
    intro accepted
    have := congrFun (encrypt_eq_of_accepts E ω split pos (fun _ => by simp [text, falsify]) accepted) 0
    simp [text, falsify, bit] at this
  · have same : text P ((fun j => E.encrypt ω (P j)) + falsify b) i = fun j => (P (i, j), E.encrypt ω (P (i, j))) := by
      refine funext fun j => Prod.ext rfl (funext fun p => ?_)
      cases j <;> simp [text, falsify, bit, CharTwo.add_self_eq_zero]
    rw [same, accepted, bit]

/-- The bits that a seed reads from a text. -/
def read (g ℓ R₁ R₂ : ℕ) (z : Str (card (Marked n g ℓ)) × (I → Option Q → Block n × Block n)) (i : I) : F2 :=
  accepts (2 ^ R₁) (2 ^ R₂) (fun m : Marked n g ℓ => z.1 (equivFin _ m)) (z.2 i)

variable [Fintype I] [Fintype Q]

/-- The seed, the text and the bits that it hides. -/
def joint (E : Cipher) (μ : Law E.Instance) (g ℓ : ℕ) (I Q : Type) [Fintype I] [Fintype Q] :
    Law (Str (card (Marked E.n g ℓ)) × (I → Option Q → Block E.n × Block E.n) × (I → F2)) :=
  (unif (I → F2)).bind fun b => μ.bind fun ω => law fun P : I × Option Q → Block E.n =>
    (fun j => markedBits g ℓ (E.finalKey ω.1) ((equivFin _).symm j),
      text P ((fun j => E.encrypt ω (P j)) + falsify b), b)

/-- The seed usually reads all the bits, if the marked intervals are long enough and there are enough known pairs. -/
theorem le_pr_read (E : Cipher) (μ : Law E.Instance) (split : R₁ + R₂ = E.rounds) (pos : 0 < g) (fits : 2 * ℓ ≤ E.n)
    (blocked : 8 * card I * (E.n / g + 1) ≤ 2 ^ ℓ)
    (enough : 4 * card I * card (Coord E.n g ℓ (2 ^ R₁) (2 ^ R₂)) ≤ card Q) :
    1 / 2 ≤ (joint E μ g ℓ I Q).pr fun p => read g ℓ R₁ R₂ (p.1, p.2.1) = p.2.2 := by
  have unseparated : card I * ((E.n / g + 1 : ℕ) * (2 / 2 ^ ℓ)) ≤ (1 / 4 : ℝ) := by
    have : 8 * card I * ((E.n / g + 1 : ℕ) : ℝ) ≤ 2 ^ ℓ := by exact_mod_cast blocked
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have unspanned : card I * (card (Coord E.n g ℓ (2 ^ R₁) (2 ^ R₂)) / (card Q + 1)) ≤ (1 / 4 : ℝ) := by
    have : (4 * card I * card (Coord E.n g ℓ (2 ^ R₁) (2 ^ R₂)) : ℝ) ≤ card Q := by exact_mod_cast enough
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  simp only [joint, Law.pr_bind, pr_law]
  refine Law.const_le_ex _ fun b => Law.const_le_ex _ fun ω => ?_
  have rejected (i : I) :=
    (pr_unif_comp (law_restrict (Ω := Block E.n) (e := fun j : Option Q => (i, j)) fun _ _ e => congrArg Prod.snd e)
      fun P : Option Q → Block E.n =>
        accepts (2 ^ R₁) (2 ^ R₂) (markedBits g ℓ (E.finalKey ω.1)) (fun j => (P j, E.encrypt ω (P j))) ≠ 1).trans_le
      (pr_rejects_le (2 ^ R₁) (2 ^ R₂) E ω fits)
  have half := (Law.pr_exists_le_card_mul_const _ rejected).trans
    ((mul_add _ _ _).trans_le (add_le_add unseparated unspanned))
  refine le_trans (by norm_num) ((sub_le_sub_left half 1).trans ?_)
  rw [← Law.pr_not]
  refine Law.pr_mono _ fun P all => funext fun i => ?_
  simp only [read, Equiv.symm_apply_apply]
  exact accepts_text E ω split pos b P i (not_not.1 fun rejected => all ⟨i, rejected⟩)

/-- Once the pairs are replaced by uniform ones, the text does not depend on the bits. -/
theorem hidden_joint (E : Secure) (g ℓ : ℕ → ℕ) (I Q : ℕ → Type) [∀ s, Fintype (I s)] [∀ s, Fintype (Q s)] [Few I]
    [Few Q] : Hidden fun s => (joint (E.cipher s) (E.instances s) (g s) (ℓ s) (I s) (Q s)).map Prod.snd := by
  simp only [joint, Law.bind_map, law_map]
  refine .of_alike_prod (π := fun s => (unif (I s × Option (Q s) → Block (E.cipher s).n)).bind fun P => law (text P)) <|
    .trans (Alike.bind _ (g := fun s b => (unif (I s × Option (Q s) → Block (E.cipher s).n)).bind fun P =>
      law fun C : I s × Option (Q s) → Block (E.cipher s).n => (text P (C + falsify b), b)) fun b _ => ?_)
      (.of_eq fun s => Law.ext' fun φ => ?_)
  · have easy : Easy fun s (p : (I s × Option (Q s) → Block (E.cipher s).n) × _) => (text p.1 p.2, b s) :=
      .proj fun s => by unfold text; fun_prop
    refine ((E.hidden fun s => I s × Option (Q s)).alike.map (easy.comp (Easy.id.fst.snd.prodMk
      (Easy.id.snd.add (.const fun s => falsify (b s)))))).congr (fun s => ?_) fun s => Law.ext' fun φ => ?_
    · simp only [Law.bind_map, law_map]
    · simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law, Law.ex_const]
  · rw [Law.ex_prod']
    simp only [Law.ex_bind, ex_law]
    exact Law.ex_congr _ fun b => Law.ex_congr _ fun P =>
      ex_unif_comp (law_add_right (falsify b)) fun C => φ (text P C, b)

end MarkedSeed

open MarkedSeed in
/-- (Seed) holds if the attack has small dimensions and guesses at most `s ^ ξ` bits. -/
theorem Secure.seed_of_marked_bits (E : Secure) (I : ℕ → Type) [∀ s, Fintype (I s)] [∀ s, Nonempty (I s)] {ξ : ℝ}
    {R₁ R₂ g ℓ : ℕ → ℕ} (small_I : Small fun s => card (I s)) (split : ∀ᶠ s in atTop, R₁ s + R₂ s = (E.cipher s).rounds)
    (pos : ∀ s, 0 < g s) (monomials : Small fun s => ((E.cipher s).n + 1) ^ 2 ^ R₁ s)
    (windows : Small fun s => ((E.cipher s).n * 2 ^ (g s + 2 * ℓ s)) ^ 2 ^ R₂ s)
    (fits : ∀ᶠ s in atTop, 2 * ℓ s ≤ (E.cipher s).n)
    (blocked : ∀ᶠ s in atTop, 8 * card (I s) * ((E.cipher s).n / g s + 1) ≤ 2 ^ ℓ s)
    (short : ∀ᶠ s : ℕ in atTop, card (Marked (E.cipher s).n (g s) (ℓ s)) ≤ (s : ℝ) ^ ξ) : Nonempty (Seed ξ I) := by
  let N (s) := card (Coord (E.cipher s).n (g s) (ℓ s) (2 ^ R₁ s) (2 ^ R₂ s))
  have small_N : Small N := (monomials.add windows).mono fun s =>
    card_sum.trans_le (Nat.add_le_add card_monomial_le card_windows.le)
  -- each bit is hidden beside `q` known pairs
  obtain ⟨q, small_q, q_pos, enough⟩ : ∃ q, Small q ∧ (∀ s, 0 < q s) ∧ ∀ s, 4 * card (I s) * N s ≤ q s :=
    ⟨fun s => 4 * card (I s) * N s + 1, by small, fun _ => Nat.succ_pos _, fun _ => Nat.le_succ _⟩
  have : Few I := .of_card small_I.feasible
  have : Few fun s => Fin (q s) := .fin small_q.feasible q_pos
  have exponent : Small fun s => (g s + 2 * ℓ s) * 2 ^ R₂ s := windows.mono fun s => Nat.lt_two_pow_self.le.trans
    ((pow_mul _ _ _).trans_le (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (NeZero.pos _)) _))
  have width := exponent.mono fun s => Nat.le_mul_of_pos_right (g s + 2 * ℓ s) (Nat.two_pow_pos (R₂ s))
  obtain ⟨size, program, small_size⟩ := small_programSize_accepts (Q := fun s => Fin (q s)) (g := g) (ℓ := ℓ)
    (d₁ := fun s => 2 ^ R₁ s) (d₂ := fun s => 2 ^ R₂ s) (.of_poly E.poly) (width.mono fun s => by omega)
    (width.mono fun s => by omega) (exponent.mono fun s => Nat.le_mul_of_pos_left _ (Nat.add_pos_left (pos s) _))
    (small_q.mono fun s => (card_fin _).le) small_N
  have reads (s) : ProgramSize
      (MarkedSeed.read (n := (E.cipher s).n) (I := I s) (Q := Fin (q s)) (g s) (ℓ s) (R₁ s) (R₂ s))
      (1 + (card (I s) + 1) * size s) :=
    .pi le_rfl fun i => (program s).comp_affine
      (f := fun z : Str _ × (I s → _) => (fun m => z.1 (equivFin _ m), z.2 i)) (by fun_prop)
  exact ⟨{
    length := fun s => card (Marked (E.cipher s).n (g s) (ℓ s))
    Text := fun s => I s → Option (Fin (q s)) → Block (E.cipher s).n × Block (E.cipher s).n
    joint := fun s => joint (E.cipher s) (E.instances s) (g s) (ℓ s) (I s) (Fin (q s))
    read := fun s => MarkedSeed.read (g s) (ℓ s) (R₁ s) (R₂ s)
    length_le := short
    program := .intro (.of_forall fun s => (reads s).hasProgram)
    hidden := hidden_joint E g ℓ I fun s => Fin (q s)
    correct := by
      filter_upwards [split, fits, blocked] with s split fits blocked
      exact le_pr_read _ _ split (pos s) fits blocked ((enough s).trans (card_fin _).ge) }⟩

end CipherToDecoding
