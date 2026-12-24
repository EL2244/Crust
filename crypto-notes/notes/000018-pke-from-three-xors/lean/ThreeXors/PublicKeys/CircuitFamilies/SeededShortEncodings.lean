import ThreeXors.Compression.Decoding.EncodingOfCellProgram
import ThreeXors.Compression.Decoding.SeededCompressionSchemes

/-! # A compression scheme from a noise system

The construction of Theorem 13.8, for a given list of points and a given reader (`exists_compression_scheme_of_reader`).
A compressed encoding consists of independent encodings of the cell program, each given only at the listed points of the
public set. An entry is decoded from each of them by linear algebra, and the majority is taken. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys.W

/-- Bounds the size of the decoder, which computes the public set, finds the coefficients for a point, and takes the
majority of 2^b - 1 linear combinations. -/
private theorem decoder_circuit_size_le (c N M d w i b : ℕ) :
    c + ((M + d + 1) ^ 5 + N * (4 * (M * d) + 2 * d) + N * (w + i + 2 * (M + 1))) +
      (2 ^ b * (b + 2) ^ 2 + (2 ^ b - 1) * (M * 2)) ≤ c + 2 ^ b * 16 * (N + M + d + w + i + b + 2) ^ 5 := by
  -- Each term is at most a small multiple of 2^b Q^5.
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = N + M + d + w + i + b + 2 := ⟨_, rfl⟩
  have p (k : ℕ) (hk : k ≤ 5) : Q ^ k ≤ Q ^ 5 := Nat.pow_le_pow_right (by omega) hk
  have a₁ : (M + d + 1) ^ 5 ≤ Q ^ 5 := Nat.pow_le_pow_left (by omega) _
  have a₂ : N * (M * d) ≤ Q ^ 3 :=
    (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))).trans_eq (by ring : Q * (Q * Q) = _)
  have a₃ : N * (2 * d + (w + i + 2 * (M + 1))) ≤ 2 * Q ^ 2 :=
    (Nat.mul_le_mul (by omega) (by omega)).trans_eq (by ring : Q * (2 * Q) = _)
  have a₄ : (b + 2) ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left (by omega) _
  have a₅ : M * 2 ≤ 2 * Q ^ 1 := by rw [pow_one]; omega
  have b₁ := Nat.le_mul_of_pos_left (Q ^ 5) (Nat.two_pow_pos b)
  have b₂ := Nat.mul_le_mul_left (2 ^ b) (a₄.trans (p 2 (by omega)))
  have b₃ := Nat.mul_le_mul (Nat.sub_le (2 ^ b) 1) (a₅.trans (Nat.mul_le_mul_left 2 (p 1 (by omega))))
  have := p 2 (by omega)
  have := p 3 (by omega)
  rw [← hQ, mul_right_comm]
  rw [mul_left_comm (2 ^ b)] at b₃
  simp only [mul_add, mul_left_comm N 4] at a₃ ⊢
  omega

/-- Bounds the gates for one entry of one encoding. Here `r` is the number of wires, `ω` the cost of one entry of a
sampled table or a coin map, and `σ` that of one entry of the noise. -/
private theorem gates_for_one_entry_le (r ω σ : ℕ) :
    r * (2 * r ^ 2 + r + 4 + (ω + 2) + 2 * ω) + 2 * (ω + σ) + 3 + 0 + 1 ≤
    3 * (r + 1) ^ 3 + 4 * (r + 1) * ω + 2 * σ + 5 := by
  nlinarith [Nat.zero_le (r ^ 3), Nat.zero_le (r ^ 2), Nat.zero_le (r * ω)]

/-- A secure noise system whose public set has density 2/D, pseudorandom coins and a reader for the points `J` give a
compression scheme that is correct, secure and of sizes (Z₀, Z₁, Z₂). Its error falls exponentially in the number 2^b -
1 of copies. -/
theorem exists_compression_scheme_of_reader {X W I Ω K K' A : Type} [Fintype X] [DecidableEq X] [Fintype W] [Fintype I]
    [Nonempty W] [Nonempty I] [Bits W] [Faithful W] [Bits I] [Faithful I] [Finite Ω] [Bits Ω] [Zero Ω] [Finite K]
    [Nonempty K] [Bits K] [Finite K'] [Nonempty K'] [Bits K'] [Bits A] {B : NoiseSystem X} {ind : K → Table X}
    {columns : K' → I → F2} {β ε : ℝ} {ω σ S S' D d M b r Z₀ Z₁ Z₂ c c' : ℕ} (Γ : SeededWords B.word W I K' A Ω ω)
    (sp : B.Spaces) (bias : B.Biased β) (hβ : 0 ≤ β) (sec : B.Secure ⟨unif K, ind⟩ S ε) (sam : B.Samplers ω σ)
    [∀ j, AddCommGroup (B.Coins j)] [∀ j, LinearBits (B.Coins j)]
    (dense : ∀ x, 2 / D ≤ (unif K).pr fun k => ind k x = 1)
    (named : ∀ i, 1 / D ≤ (unif K').pr fun k => columns k i = 1)
    (coin : (law fun p : K' × Ω => (p.1, columns p.1 * Γ.coin (Γ.expand p.1) p.2)) ≈[S, ε]
      law fun p : K' × (I → F2) => (p.1, columns p.1 * p.2))
    (hind : HasCirc ind c) (hcol : HasCirc columns c) (hexp : HasCirc Γ.expand c')
    (hcoin : ∀ o, HasCirc (fun k => Γ.coin (Γ.expand k) o) c')
    {J : Fin M → X → F2} {read : Table X → (X → F2) → (Fin M → F2) × F2}
    (sound : ∀ g x, (read g x).2 = 1 → ∀ T ∈ B.thin, T x = ∑ j, (read g x).1 j * (T (J j) * g (J j)))
    (often : ((unif K).ex fun k => (unif (X → F2)).pr fun x => ind k x = 1) - 1 / D ≤
      (unif K).ex fun k => (unif (X → F2)).pr fun x => (read (ind k) x).2 = 1)
    (small : HasCirc read ((M + d + 1) ^ 5 + 2 ^ Fintype.card X * (4 * (M * d) + 2 * d)))
    (hr : r = 10 * Fintype.card Γ.Pr + 12) (hS : S' + 2 ^ Fintype.card X ≤ S)
    (hZ₀ : c + c' + len K + len K' + len A + M ≤ Z₀)
    (hZ₁ : 2 ^ b * (M * (3 * (r + 1) ^ 3 + 4 * (r + 1) * ω + 2 * σ + 5) + 2 * r * sam.ng + 2 * sam.nm +
      len (B.Coins 0) + len (B.Coins 1)) + len (Cellwise W I Ω) ≤ Z₁)
    (hZ₂ : c + 2 ^ b * 16 * (2 ^ Fintype.card X + M + d + len W + len I + b + 2) ^ 5 ≤ Z₂) :
    ∃ (R : Type) (_ : Bits R) (_ : AddCommGroup R) (_ : LinearBits R) (_ : Finite R)
      (T : SeededTexts W I Ω K K' (A × (Fin M → F2)) R (Fin (2 ^ b - 1) → Fin M → F2)),
      (T.coin = fun k => Γ.coin (Γ.expand k)) ∧
        T.Correct D ((1 - (β ^ 2 / 2 ^ (r + 3)) ^ 2) ^ (2 ^ b - 1)) ∧
        T.Secure S' (2 ^ b * (7 * 2 ^ Fintype.card X) * ε) ∧ T.Sized Z₀ Z₁ Z₂ := by
  classical
  have wires : Fintype.card (Wire Γ.Pr) = r := hr ▸ Γ.card_wire
  have points : Fintype.card (W × I) = 2 ^ Fintype.card X := by simpa using (Fintype.card_congr Γ.e).symm
  -- An encoding is thin, is biased towards the table of its program, hides the rest of the program, and has a small
  -- circuit for each entry.
  have thin := Γ.text_mem sam sp
  have each := Γ.pr_text sam sp bias hβ
  have hide := Γ.text_indist sam sp sec hS
  have made := Γ.hasCirc_text sam wires
  rw [wires] at each
  generalize Γ.text sam = text at *
  -- The coefficients for a point are computed from the seed by a small circuit.
  have look : HasCirc (fun p : K × W × I => read (ind p.1) (Γ.e.symm p.2))
      (c + ((M + d + 1) ^ 5 + 2 ^ Fintype.card X * (4 * (M * d) + 2 * d) +
        2 ^ Fintype.card X * (len W + len I + 2 * (M + 1)))) := by
    refine (HasCirc.lookup (T := fun (p : K × W × I) y => read (ind p.1) (Γ.e.symm y)) (a := fun p => p.2)
      (IsProj.comp_circ (g := fun (T : (X → F2) → (Fin M → F2) × F2) y => T (Γ.e.symm y)) (by fun_prop)
        (small.comp (hind.comp_proj IsProj.id.fst))) (IsProj.id.snd.hasCirc (s := 0))).mono (le_of_eq ?_)
    simp only [points, len_prod, len_fun, Fintype.card_fin, len_F2]
    ring
  have copies : 2 ^ b - 1 ≤ 2 ^ b := Nat.sub_le ..
  have size := (decoder_circuit_size_le c (2 ^ Fintype.card X) M d (len W) (len I) b).trans hZ₂
  -- The scheme. A point is good if the reader succeeds there.
  refine ⟨Fin (2 ^ b - 1) → sam.Raw (Wire Γ.Pr), inferInstance, inferInstance, inferInstance, inferInstance,
    { coin := fun k => Γ.coin (Γ.expand k), columns := columns
      aux := fun k => (Γ.expand k.2, fun j => ind k.1 (J j))
      make := fun p ρ h j => text p.1.1 p.2 (ρ h) (J j) * p.1.2 j
      good := fun p => (read (ind p.1) (Γ.e.symm p.2)).2
      read := fun p => majority fun h => ∑ j, (read (ind p.1.1) (Γ.e.symm p.2)).1 j * p.1.2 h j },
    rfl, ⟨Γ.zero, fun k k' P x good => ?_, ?_, named⟩,
    ⟨coin.mono (by omega) ?_, fun k' P P' same => ?_⟩,
    ⟨?_, hcol.mono (by omega), fun o => (hcoin o).mono (by omega), by simp; omega, ?_, ?_,
      (IsProj.id.snd.comp_circ look).mono (by omega), ?_⟩⟩
  -- At a good point each copy is read exactly, so the majority is rarely wrong.
  · have := pr_majority_ne_le (ι := Fin (2 ^ b - 1)) (X := fun _ ρ => text (Γ.expand k') P ρ (Γ.e.symm x))
      (by positivity) fun _ => each _ P x
    simpa only [Fintype.card_fin, sound _ _ good _ (thin k' P _)] using this
  -- A fraction 2/D - 1/D of the points is good.
  · have mean : (2 : ℝ) / D ≤ (unif K).ex fun k => (unif (X → F2)).pr fun x => ind k x = 1 :=
      ((unif (X → F2)).const_le_ex dense).trans_eq (Law.ex_comm _ _ _)
    rw [pr_unif_prod]
    simp only [← law_bijective Γ.e.bijective, pr_law, Equiv.symm_apply_apply]
    linarith [show (2 : ℝ) / D = 1 / D + 1 / D by ring]
  · refine le_mul_of_one_le_left coin.nonneg (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) ?_)
    linarith [one_le_pow₀ (n := Fintype.card X) (one_le_two (α := ℝ))]
  -- Security: replace the copies one at a time, and restrict them to the listed points.
  · have one := hide k' P P' same
    have := (Atom.Indist.pi (ι := Fin (2 ^ b - 1)) fun _ => one).map_proj
      (f := fun p => (p.1, fun h j => p.2.2 h (J j))) (by fun_prop)
    rw [law_prod, law_prod]
    refine Indist.mono this le_rfl ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc (2 ^ b : ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast copies) one.nonneg
  -- The sizes of the work on the seeds, of the circuit for a compressed encoding, of its strings, and of the decoder.
  · exact ((hexp.comp_proj IsProj.id.snd).prodMk
      ((IsProj.comp_circ (g := fun (T : Table X) j => T (J j)) (by fun_prop) hind).comp_proj IsProj.id.fst)).mono
      (by omega)
  · refine (HasCirc.pi_const fun h => HasCirc.pi_const fun j => HasCirc.mul
      ((made (J j)).comp_proj
        (f := fun p : ((A × (Fin M → F2)) × Cellwise W I Ω) × (Fin (2 ^ b - 1) → sam.Raw (Wire Γ.Pr)) =>
          ((p.1.1.1, p.1.2), p.2 h))
        (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop))).mono (le_trans ?_ ((Nat.le_add_right ..).trans hZ₁))
    simp only [Fintype.card_fin]
    exact Nat.mul_le_mul copies ((Nat.mul_le_mul_left M (gates_for_one_entry_le ..)).trans (by omega))
  · refine le_trans ?_ hZ₁
    simp only [len_fun, len_prod (α := (Wire Γ.Pr → _) × _), len_prod (α := Wire Γ.Pr → _), len_prod (α := V _ × _),
      len_prod (α := V _), Fintype.card_fin, wires, len_F2, mul_one]
    rw [add_assoc, add_comm, ← mul_add]
    refine Nat.add_le_add_right (Nat.mul_le_mul copies ?_) _
    have := Nat.le_mul_of_pos_right M (show 0 < 3 * (r + 1) ^ 3 + 4 * (r + 1) * ω + 2 * σ + 5 by omega)
    rw [mul_assoc 2 r]
    omega
  · have vote : HasCirc (fun q : ((K × (Fin (2 ^ b - 1) → Fin M → F2)) × W × I) × (Fin M → F2) × F2 =>
        majority fun h => ∑ j, q.2.1 j * q.1.1.2 h j) _ :=
      (hasCirc_majority b).comp (HasCirc.pi_const fun h => HasCirc.sum Finset.univ fun j _ =>
        IsProj.op (· * ·) ((IsProj.apply j).comp IsProj.id.snd.fst)
          ((IsProj.apply j).comp ((IsProj.apply h).comp IsProj.id.fst.fst.snd)))
    exact ((look.comp_proj (f := fun p : (K × (Fin (2 ^ b - 1) → Fin M → F2)) × W × I => (p.1.1, p.2))
      (by fun_prop)).share vote).mono (by simpa using size)

end Pke.Keys.W
