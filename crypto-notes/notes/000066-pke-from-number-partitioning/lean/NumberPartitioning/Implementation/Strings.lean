import NumberPartitioning.Implementation
import Shared.Cryptography.Writing
import Shared.Quantum.Circuits.Indist

/-!
# The scheme on bit strings

The claim that encryption exists is about keys and ciphertexts that are plain strings. Putting the bits of ours in a row
changes neither the error nor the security.
-/

noncomputable section
namespace NumberPartitioning
open Complexity Cryptography Shared.Quantum Parameters

section
variable {PK SK C : ℕ → Type} [∀ n, Bits (PK n)] [∀ n, Coded (PK n)] [∀ n, Coded (SK n)] [∀ n, Bits (C n)] [∀ n, Coded (C n)]

/-- To a quantum circuit, the order of its input bits makes no difference. -/
theorem qIndist_write (K : Writing PK) (W : Writing C) {G : Set QGate} {advice : Advice} {n S : ℕ} {ε : ℝ}
    {μ ν : Law (PK n × C n)} (h : QIndist G advice S ε μ ν) :
    QIndist G advice S ε (μ.map fun v => (K.write n v.1, W.write n v.2))
      (ν.map fun v => (K.write n v.1, W.write n v.2)) := by
  have place {l : ℕ} : Function.Injective (Sigma.fst : (Σ _ : Fin l, Unit) → Fin l) := Sigma.fst_injective
  refine h.select _ (Sum.map (K.position n ∘ Sigma.fst) (W.position n ∘ Sigma.fst))
    (((K.position n).injective.comp place).sumMap ((W.position n).injective.comp place)) ?_
  rintro v (i | i)
  exacts [K.write_eq n v.1 i.1, W.write_eq n v.2 i.1]

variable [∀ n, Coded (Idx (PK n))] [∀ n, Coded (Idx (C n))] {E : ∀ n, Encryption (PK n) (SK n) F2 (C n)}

/-- Any efficient scheme can be written on strings. The new secret key is the string of coins of the key generator. This is
the construction of the library's `Encryption.IsEfficient.on_strings`, which speaks only of classical adversaries. -/
theorem exists_scheme_on_strings (h : Encryption.IsEfficient E) (hPK : PSpace enc PK) (hC : PSpace enc C)
    (short : Bounded enc PK) :
    ∃ (p s c : ℕ → ℕ) (E' : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))), Encryption.IsEfficient E' ∧ ∀ n,
      (∀ δ, (E n).Correct δ → (E' n).Correct δ) ∧ ∀ S ε, QuantumSecure (E n) S ε → QuantumSecure (E' n) S ε := by
  obtain ⟨K⟩ := exists_writing hPK
  obtain ⟨W⟩ := exists_writing hC
  have hK := K.ptime_write
  have hW := W.ptime_write
  obtain ⟨s, gen, hs, hgen, gen_eq⟩ := samplable_iff.1 h.gen
  obtain ⟨r, g, hr, hg, enc_eq⟩ := PSample.common (e := enc) (X := fun n => PK n × F2) (Z := fun n _ => C n)
    (f := fun n p => (E n).enc p.1 p.2) (ppt_iff.1 h.enc) (by ptime)
  -- Encryption and decryption extend to all strings.
  obtain ⟨G, hG, G_eq⟩ := Readable.extend
    ((K.readable.prod (Readable.id (X := fun _ => F2))).prod (Readable.id (X := fun n => Str (r n))))
    W.ptime_length (f := fun n (p : (PK n × F2) × Str (r n)) => W.write n (g n p.1 p.2)) (by efficient)
  obtain ⟨D, hD, D_eq⟩ := Readable.extend_bit ((Readable.id (X := fun n => Str (s n))).prod W.readable)
    (f := fun n (p : Str (s n) × C n) => ((E n).dec (gen n p.1).2 p.2).elim 0 fun β => β) (by efficient [h.dec.call₂])
  replace hG := efficient_iff.1 hG
  replace hD := efficient_iff.1 hD
  let E' (n : ℕ) : Encryption (Str (K.length n)) (Str (s n)) F2 (Str (W.length n)) :=
    ⟨law fun ρ => (K.write n (gen n ρ).1, ρ), fun pk β => law fun ρ => G n ((pk, β), ρ), fun ρ c => some (D n (ρ, c))⟩
  have encrypts (n pk β) : (E' n).enc (K.write n pk) β = ((E n).enc pk β).map (W.write n) :=
    (law_congr fun ρ => G_eq n ((pk, β), ρ)).trans (congrArg (·.map (W.write n)) (enc_eq n (pk, β)).symm)
  have error (n ρ β) : (E' n).error (K.write n (gen n ρ).1, ρ) β ≤ (E n).error (gen n ρ) β := by
    simp only [Encryption.error, encrypts, Law.pr_map]
    exact Law.pr_mono _ fun c ne eq => ne (congrArg some ((D_eq n (ρ, c)).trans (by simp [eq])))
  have view (n β) : (E' n).view (fun _ => β) = ((E n).view fun _ => β).map fun v => (K.write n v.1, W.write n v.2) := by
    simp only [Encryption.view, gen_eq n]
    exact Law.bind_congr (unif _) fun ρ => congrArg (·.map fun c => (K.write n (gen n ρ).1, c)) (encrypts n _ β)
  refine ⟨_, _, _, E', ⟨by simp only [E']; efficient, by simp only [E']; efficient, by simp only [E']; efficient⟩,
    fun n => ⟨fun δ correct β => le_trans ?_ (correct β), fun S ε secure => ?_⟩⟩
  · simp only [gen_eq n]
    exact (unif _).ex_mono fun ρ => error n ρ β
  · rw [QuantumSecure, view, view]
    exact qIndist_write K W secure

end

/-- For parameters that are computed in polynomial time, the machines need only the security parameter. -/
theorem efficient_rounding (P : ℕ → Parameters) (hP : PolyTime P) :
    ∃ F : ∀ n, (P n).Scheme, Encryption.IsEfficient F ∧ ∀ n, (P n).R ≤ 2 ^ (P n).m → (P n).IsRounding (F n) := by
  obtain ⟨F, _, gen, encrypt, decrypt, rounds⟩ := scheme_is_efficient
  replace hP := hP.ptime
  exact ⟨fun n => F (P n),
    ⟨samplable_iff.2 (gen.call hP), ppt_iff.2 (encrypt.call hP.weaken .var), efficient_iff.2 (decrypt.call hP.weaken .var)⟩,
    fun n few => (rounds _ few).1⟩

/-- This rounding of the scheme is an efficient scheme on strings. -/
theorem scheme_on_strings (P : ℕ → Parameters) (hP : PolyTime P) :
    ∃ (p s c : ℕ → ℕ) (E : ∀ n, Encryption (Str (p n)) (Str (s n)) F2 (Str (c n))), Encryption.IsEfficient E ∧
      ∀ n, (P n).R ≤ 2 ^ (P n).m → ∃ F, (P n).IsRounding F ∧ (∀ δ, F.Correct δ → (E n).Correct δ) ∧
        ∀ S ε, QuantumSecure F S ε → QuantumSecure (E n) S ε := by
  obtain ⟨F, efficient, rounds⟩ := efficient_rounding P hP
  replace hP := hP.ptime
  have hm := ptime_m hP
  have hR := ptime_R hP
  have hp := ptime_p (ptime_k hP)
  have hw : PTime enc fun n => (P n).w := ptime_summands hm
  obtain ⟨p, s, c, E, fast, same⟩ := exists_scheme_on_strings efficient (by ptime) (by ptime) (by ptime)
  exact ⟨p, s, c, E, fast, fun n few => ⟨F n, rounds n few, same n⟩⟩

end NumberPartitioning
