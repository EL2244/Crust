import ThreeXors.PublicKeys.CompressingObfuscator.ObfuscatorsAndGenerators
import ThreeXors.PublicKeys.CompressingObfuscator.OneRandomTranslate
import Foundations.Circuit.Select
import Foundations.Prob.FirstGood

/-! # The compressing obfuscator

A form of Construction 14.5 and Proposition 14.6, for fixed parameters. The obfuscation (`SeededTexts.obf`) consists of
3D² independent samples, and the evaluator reads the first one that is usable at its input. It errs with probability at
most 1/4 (`errs_obf`) and hides the description (`hides_obf`).

An input has `m` bits for the slice, `n₁` for the row and `n₂` for the column. The number `N` bounds all the small
parameters, and the obfuscator has size N^12 (Z₀ + 2^m Z₁ + 1) (`maker_le`). This is below the size of the truth table
if one compressed encoding, of cost `Z₁`, is much smaller than a slice, and there are enough slices to share the work
`Z₀` on the seeds. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

/-- Splits an input into its slice, row and column. -/
def cut {m n₁ n₂ : ℕ} (x : V (m + (n₁ + n₂))) : V m × V n₁ × V n₂ := (left x, left (right x), right (right x))

/-- The value of a description at the input with a given slice, row and column. -/
def runCut {m n₁ n₂ s : ℕ} (p : V (4 * (m + (n₁ + n₂) + s + s) ^ 2) × V m × V n₁ × V n₂) : V s :=
  Notions.Description.run (s := s) p.1 (Fin.append p.2.1 (Fin.append p.2.2.1 p.2.2.2))

/-- Splitting an input and joining it again changes nothing. -/
theorem runCut_cut {m n₁ n₂ s : ℕ} (c) (x : V (m + (n₁ + n₂))) :
    runCut (s := s) (c, cut x) = Notions.Description.run (s := s) c x :=
  have join {m n : ℕ} (x : V (m + n)) : Fin.append (left x) (right x) = x := Fin.append_castAdd_natAdd
  by simp only [runCut, cut, join]

variable {Ω K K' A R T : Type} [Bits Ω] [AddCommGroup Ω] [LinearBits Ω] [Finite Ω] [Bits K] [AddCommGroup K]
  [LinearBits K] [Finite K] [Bits K'] [AddCommGroup K'] [LinearBits K'] [Finite K'] [Bits A] [Bits R] [AddCommGroup R]
  [LinearBits R] [Finite R] [Bits T] [AddCommGroup T] [LinearBits T] {m n₁ n₂ s r e D Z₀ Z₁ Z₂ S S' N : ℕ} {ε ν : ℝ}

/-- The coins of the 3D² samples. -/
abbrev AllCoins (Ω K K' R : Type) (m n₁ n₂ r e D : ℕ) : Type :=
  Fin (3 * D ^ 2) → CopyCoins (V n₁) (V n₂) Ω K K' R (V m) r e

/-- An obfuscation, before it is written as a string: 3D² samples. -/
abbrev AllTexts (K K' T : Type) (m n₁ n₂ e D : ℕ) : Type := Fin (3 * D ^ 2) → SampleString (V n₁) (V n₂) K K' T (V m) e

namespace SeededTexts
variable (X : SeededTexts (V n₁) (V n₂) Ω K K' A R T) {ρ b : ℕ}
  {w : Wires ((V (4 * (m + (n₁ + n₂) + s + s) ^ 2) × (V n₁ × V n₂) × V m × V n₁) × V n₂) r e} {dec : V e → V s}
  {φ : AllCoins Ω K K' R m n₁ n₂ r e D ≃ V ρ} {ψ : AllTexts K K' T m n₁ n₂ e D ≃ V b}
  {first : AllTexts K K' T m n₁ n₂ e D × V m × V n₁ × V n₂ → V s}

variable (w φ ψ first) in
/-- The obfuscator of Construction 14.5. The bijections `φ` and `ψ` write its coins and its samples as strings, and
`first` is the evaluator. -/
def obf : Obf (m + (n₁ + n₂)) s ρ b :=
  ⟨fun p => ψ fun j => X.copy w p.1 (φ.symm p.2 j), fun p => first (ψ.symm p.1, cut p.2)⟩

variable (dec first) in
/-- The evaluator `first` returns the value of the first sample that is usable at the input, if there is one. -/
def ReadsFirst : Prop :=
  ∀ p j, X.usable (p.1 j, p.2) = 1 → (∀ l < j, X.usable (p.1 l, p.2) ≠ 1) → first p = X.value dec (p.1 j, p.2)

variable {X}

omit [Bits Ω] [LinearBits Ω] [Bits K] [LinearBits K] [Bits K'] [LinearBits K'] [Bits A] [Bits R] [LinearBits R] [Bits T]
  [AddCommGroup T] [LinearBits T] in
/-- A form of Proposition 14.6(b). With probability at most 1/8 no sample is usable, and with probability at most 1/8
some usable sample is wrong. -/
theorem Correct.errs_obf (correct : X.Correct D ν) (pos : 0 < D) (reads : X.ReadsFirst dec first)
    (right : ∀ x ρ, dec (w.enc x ρ) = shifted runCut x) (small : D + 2 ≤ N) (he : e ≤ N)
    (rare : (N ^ 12 : ℕ) * ν ≤ 1) : (X.obf w φ ψ first).Errs (1 / 4) := by
  intro c x j
  obtain ⟨two, hD⟩ : 2 ≤ N ∧ D ≤ N := by omega
  -- The result is wrong only if no sample is usable or some usable sample is wrong.
  have wrong := pr_first_ne_le (ψ := fun q => first (fun j => X.copy w c (q j), cut x))
    (fun q => reads (fun j => X.copy w c (q j), cut x)) (correct.usable c (cut x)) (correct.value pos right c (cut x))
  rw [← law_bijective φ.symm.bijective, pr_law, runCut_cut] at wrong
  have few : ((3 * D ^ 2 : ℕ) : ℝ) * (e * ν) ≤ 1 / 8 := by
    have : ((8 * (3 * D ^ 2 * e) : ℕ) : ℝ) * ν ≤ 1 := le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (by monomial_bound two)) (correct.nonneg pos)) rare
    push_cast at this ⊢
    linarith
  refine le_trans (Law.pr_mono _ ?_) (wrong.trans ?_)
  · exact fun ρ ne same => ne (by simpa [obf] using congrFun same j)
  · exact (add_le_add (one_sub_one_div_pow_le (pow_pos pos 2)) few).trans (by norm_num)

omit [AddCommGroup Ω] [LinearBits Ω] [Finite Ω] [AddCommGroup K] [LinearBits K] [Finite K] [AddCommGroup K']
  [LinearBits K'] [Finite K'] [AddCommGroup R] [LinearBits R] [Finite R] [AddCommGroup T] [LinearBits T] in
/-- Each large length or size in the obfuscator is at most `σ = Z₀ + 2^m Z₁`. -/
private theorem Sized.large (sized : X.Sized Z₀ Z₁ Z₂) {σ : ℕ} (hσ : Z₀ + 2 ^ m * Z₁ = σ) :
    2 ^ m * Z₁ ≤ σ ∧ 2 ^ m * (2 ^ n₁ * len Ω) ≤ σ ∧ 2 ^ m * len R ≤ σ ∧ 2 ^ m * len T ≤ σ ∧ Z₁ ≤ σ ∧ 2 ^ m ≤ σ ∧
      Z₀ ≤ σ ∧ len K + len K' ≤ σ ∧ 2 ^ n₂ ≤ σ := by
  have seeds := sized.seeds
  have lens := sized.lens
  simp only [len_prod, len_fun, len_F2, Fintype.card_fun, Fintype.card_fin, ZMod.card] at lens
  have scale {a : ℕ} (h : a ≤ Z₁ := by omega) : 2 ^ m * a ≤ σ := le_add_left (Nat.mul_le_mul_left _ h) |>.trans hσ.le
  have one (k : ℕ) : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have one_text : Z₁ ≤ σ := (Nat.le_mul_of_pos_left _ (one m)).trans scale
  exact ⟨scale, scale, scale, scale, one_text, (mul_one _).ge.trans (scale (by have := one n₂; omega)), by omega,
    by omega, by omega⟩

omit [LinearBits Ω] [LinearBits K] [LinearBits K'] [LinearBits R] [AddCommGroup T] [LinearBits T] in
/-- A form of Proposition 14.6(c). The samples are changed one at a time, and the loss is a small factor times the size
of the truth table. -/
theorem Secure.hides_obf (secure : X.Secure S ε) (sized : X.Sized Z₀ Z₁ Z₂) (zero : ∀ k', X.coin k' 0 = 0)
    (hψ : IsProj ψ) (hidden : ∀ x x', shifted runCut x = shifted runCut x' →
      law (w.enc x) ≈[S' + N ^ 3 * (Z₀ + 2 ^ m * Z₁ + 1), N * ε] law (w.enc x'))
    (small : D + 2 ≤ N) (wires : r + e ≤ N) (room : S' + N ^ 12 * (Z₀ + 2 ^ m * Z₁ + 1) ≤ S) :
    (X.obf w φ ψ first).Hides S' ((N ^ 12 : ℕ) * 2 ^ (m + (n₁ + n₂)) * ε) := by
  intro c c' same
  obtain ⟨σ, hσ⟩ : ∃ σ, Z₀ + 2 ^ m * Z₁ = σ := ⟨_, rfl⟩
  obtain ⟨hZ₁, -, -, -, one_text, -, hZ₀, -, columns⟩ := sized.large hσ
  obtain ⟨two, hD, hr, he⟩ : 2 ≤ N ∧ D ≤ N ∧ r ≤ N ∧ e ≤ N := by omega
  rw [hσ] at hidden room
  -- The reductions compute the other compressed encodings and the hardwired row, which `room` allows for.
  have texts : 2 ^ m * (e * Z₁) + e * Z₁ + Z₀ ≤ N ^ 3 * (σ + 1) := by
    rw [mul_left_comm]
    monomial_bound two
  have work : 2 ^ m * (e * Z₁) + e * Z₁ + Z₀ + e * (2 ^ n₂ * 5) + r * (2 ^ n₂ + Z₀) + Z₀ ≤ N ^ 12 * (σ + 1) := by
    rw [mul_left_comm]
    monomial_bound two
  -- One sample hides the description, and so do 3D² independent ones.
  have one_copy := secure.copy (S' := S') sized zero
    (fun x x' h => (hidden x x' h).mono (by simpa [add_assoc] using texts) le_rfl)
    (by simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]; omega) fun x => congrFun same _
  have := (Indist.pi fun _ : Fin (3 * D ^ 2) => one_copy).map_proj hψ
  rw [law_map, law_map, ← law_equiv φ.symm, ← law_equiv φ.symm fun _ => ψ fun _ => X.copy w c' _] at this
  refine this.mono le_rfl ?_
  -- Add up the advantages over all samples, slices and rows.
  have loss : 3 * D ^ 2 * (2 * (e + r) + 2 ^ n₂ * N) ≤ N ^ 12 * 2 ^ n₂ := by monomial_bound two
  calc _ = ((2 ^ m * 2 ^ n₁ * (3 * D ^ 2 * (2 * (e + r) + 2 ^ n₂ * N)) : ℕ) : ℝ) * ε := by simp; ring
    _ ≤ ((2 ^ m * 2 ^ n₁ * (N ^ 12 * 2 ^ n₂) : ℕ) : ℝ) * ε := by gcongr; exact secure.coin.nonneg
    _ = _ := by push_cast; ring

omit [AddCommGroup Ω] [LinearBits Ω] [Finite Ω] [AddCommGroup K] [LinearBits K] [Finite K] [AddCommGroup K']
  [LinearBits K'] [Finite K'] [AddCommGroup R] [LinearBits R] [Finite R] [AddCommGroup T] [LinearBits T] in
/-- The size bound of Proposition 14.6(a). It counts the description, the coins, the gates and the output of the
obfuscator. -/
theorem Sized.maker_le (sized : X.Sized Z₀ Z₁ Z₂) (small : m + (n₁ + n₂) + s + D + 2 ≤ N) (wires : r + e ≤ N) :
    4 * (m + (n₁ + n₂) + s + s) ^ 2 + len (AllCoins Ω K K' R m n₁ n₂ r e D) +
      Fintype.card (Fin (3 * D ^ 2)) * (Z₀ + Z₀ + Fintype.card (V m) * (e * Z₁)) + len (AllTexts K K' T m n₁ n₂ e D) ≤
      N ^ 12 * (Z₀ + 2 ^ m * Z₁ + 1) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, Z₀ + 2 ^ m * Z₁ = σ := ⟨_, rfl⟩
  obtain ⟨hZ₁, hΩ, hR, hT, -, -, hZ₀, hK, -⟩ := sized.large hσ
  obtain ⟨two, hm, hn₁, hn₂, hs, hD, hr, he⟩ : 2 ≤ N ∧ m ≤ N ∧ n₁ ≤ N ∧ n₂ ≤ N ∧ s ≤ N ∧ D ≤ N ∧ r ≤ N ∧ e ≤ N := by
    omega
  simp only [hσ, len_prod, len_fun, len_F2, Fintype.card_fun, Fintype.card_fin, ZMod.card, mul_add (2 ^ m),
    mul_left_comm (2 ^ m) e, mul_left_comm (2 ^ n₁) r, mul_left_comm (2 ^ m) r]
  monomial_bound two

end SeededTexts

/-- A form of Proposition 14.6. A compression scheme and a local encoding of the universal circuit give a secure
obfuscator with error 1/4. Its size does not involve the size `Z₂` of the decoder of the scheme. -/
theorem compressing_obfuscator_of_local_encoding (X : SeededTexts (V n₁) (V n₂) Ω K K' A R T) (correct : X.Correct D ν)
    (secure : X.Secure S ε) (sized : X.Sized Z₀ Z₁ Z₂) (pos : 0 < D) {w : Wires _ r e} {dec : V e → V s}
    (circ : HasCirc dec N) (right : ∀ x ρ, dec (w.enc x ρ) = shifted (runCut (m := m) (n₁ := n₁) (n₂ := n₂)) x)
    (hidden : ∀ x x', shifted runCut x = shifted runCut x' →
      law (w.enc x) ≈[S' + N ^ 3 * (Z₀ + 2 ^ m * Z₁ + 1), N * ε] law (w.enc x'))
    (small : m + (n₁ + n₂) + s + D + 2 ≤ N) (wires : r + e ≤ N) (rare : (N ^ 12 : ℕ) * ν ≤ 1)
    (room : S' + N ^ 12 * (Z₀ + 2 ^ m * Z₁ + 1) ≤ S) :
    ∃ (r b : ℕ) (O : Obf (m + (n₁ + n₂)) s r b), O.Errs (1 / 4) ∧ O.Hides S' ((N ^ 12 : ℕ) * 2 ^ (m + (n₁ + n₂)) * ε) ∧
      O.Sized (N ^ 12 * (Z₀ + 2 ^ m * Z₁ + 1)) (N ^ 12 * Z₂ + N ^ 12 * (Z₀ + 2 ^ m * Z₁ + 1)) := by
  -- Write the coins and the samples as strings, and take a circuit that reads the first usable sample.
  obtain ⟨φ, hφ⟩ := exists_isRenaming (AllCoins Ω K K' R m n₁ n₂ r e D)
  obtain ⟨ψ, hψ⟩ := exists_isRenaming (AllTexts K K' T m n₁ n₂ e D)
  have pick (j : Fin (3 * D ^ 2)) : IsProj fun p : AllTexts K K' T m n₁ n₂ e D × V m × V n₁ × V n₂ =>
      (p.1 j, p.2) := by fun_prop
  obtain ⟨first, reader, eq⟩ := exists_hasCirc_first (fun j => sized.usable.comp_proj (pick j))
    fun j => (sized.value circ).comp_proj (pick j)
  refine ⟨_, _, X.obf w φ ψ first, correct.errs_obf pos eq right (by omega) (by omega) rare,
    secure.hides_obf sized correct.zero hψ.proj hidden (by omega) wires room,
    ⟨_, hψ.proj.comp_circ (.pi_const fun j => sized.copy.comp_proj (f := fun p : _ × _ => (p.1, φ.symm p.2 j)) ?_),
      sized.maker_le small wires⟩, (reader.comp_proj ?_).mono ?_⟩
  · have := hφ.proj_symm
    fun_prop
  · have := hψ.proj_symm
    unfold cut
    fun_prop
  -- The size of the evaluator. Only reading the bits and testing the point cost `Z₂` gates each.
  · obtain ⟨σ, hσ⟩ : ∃ σ, Z₀ + 2 ^ m * Z₁ = σ := ⟨_, rfl⟩
    obtain ⟨-, -, -, hT, -, contexts, hZ₀, -, columns⟩ := sized.large hσ
    obtain ⟨two, hm, hn₁, hn₂, hs, hD, he⟩ : 2 ≤ N ∧ m ≤ N ∧ n₁ ≤ N ∧ n₂ ≤ N ∧ s ≤ N ∧ D ≤ N ∧ e ≤ N := by omega
    simp only [hσ, len_prod, len_fun, len_F2, Fintype.card_fun, Fintype.card_fin, ZMod.card, mul_add (2 ^ m),
      mul_left_comm (2 ^ m) 2, mul_left_comm (2 ^ m) e]
    have reads : 3 * D ^ 2 * (1 + e) ≤ N ^ 12 := by monomial_bound two
    have other : 3 * D ^ 2 * (Z₀ + 2 * (n₁ + n₂) + 2 ^ n₂ * (n₂ + 2) + 1 +
        (N + (2 ^ m * m + 2 * (e * (2 ^ m * len T))) + (n₁ + n₂)) + 3 * s) ≤ N ^ 12 * (σ + 1) := by monomial_bound two
    exact le_trans (le_of_eq (by ring)) (Nat.add_le_add (Nat.mul_le_mul_right Z₂ reads) other)

end Pke.Keys
