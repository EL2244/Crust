import DecodingToLWE.Attackers.Basic
import DecodingToLWE.Attackers.QuantumChosenPlaintexts

/-! # A pseudorandom ciphertext hides chosen messages

Let a message be encrypted by adding its bits to certain bits of an encryption of zero. A chosen-plaintext attacker then gives two
distinguishers for the public key and an encryption of zero, one for each of its two messages. On uniform input they behave
alike, because a shifted uniform ciphertext is uniform. So the attacker's advantage is at most the sum of theirs. -/

noncomputable section
namespace DecodingToLWE.Attackers
open Complexity Cryptography
variable {𝒜 : Attackers} {PK SK C : Type} [Bits PK] [Bits C] [Faithful C] [Finite PK] [Nonempty PK] [Finite C] [Nonempty C]

/-- Let encrypting `μ` add bit `source j` of `μ` to each bit `j` of an encryption of zero. If the public key and an
encryption of zero are jointly pseudorandom, then the scheme is secure against chosen plaintexts. -/
theorem cpa_of_pseudorandom {l S T : ℕ} {δ : ℝ} {E : Encryption PK SK (Str l) C} {shift : Str l → C → C}
    {source : Idx C → Option (Fin l)} (adds : ∀ μ c j, bit j (shift μ c) = bit j c + (source j).elim 0 μ)
    (encrypts : ∀ pk μ, E.enc pk μ = (E.enc pk 0).map (shift μ)) (h : 𝒜.Indist (E.view fun _ => 0) (unif _) T δ)
    (size : 2 * S + 4 * l + len PK + len C ≤ T) : 𝒜.CPA E S (δ + δ) := by
  have injective (μ : Str l) : Function.Injective (shift μ) := fun c c' e => Faithful.inj (funext fun j =>
    add_right_cancel ((adds μ c j).symm.trans ((congrArg (bit j) e).trans (adds μ c' j))))
  have uniform (μ : Str l) (φ : C → ℝ) : ((unif C).ex fun c => φ (shift μ c)) = (unif C).ex φ :=
    ex_unif_comp (law_bijective (Finite.injective_iff_bijective.1 (injective μ))) φ
  cases 𝒜 with
  | «classical» =>
    -- A circuit computes the message from the public key and adds it to the ciphertext.
    have adder : HasCirc (fun p : Str l × C => shift p.1 p.2) (len C * 1) := .of_bits fun j =>
      (IsProj.op (· + ·) (IsProj.id.snd.bit j) (.elim (source j) (.const 0) IsProj.id.fst)).congr fun p => adds p.1 p.2 j
    have hides (m : PK → Str l) (hm : HasCirc m S) : E.view m ≈[S, δ] unif _ := by
      have shifted := Cryptography.Indist.map (s' := S) h ((IsProj.id.fst.hasCirc (s := 0)).prodMk
        (adder.comp₂ (hm.comp_proj IsProj.id.fst) (IsProj.id.snd.hasCirc (s := 0)))) (by omega)
      have real : E.view m = (E.view fun _ => 0).map fun p => (p.1, shift (m p.1) p.2) :=
        E.gen.bind_congr fun k => congrArg (Law.map · (k.1, ·)) (encrypts k.1 (m k.1))
      have random : ((unif (PK × C)).map fun p => (p.1, shift (m p.1) p.2)) = unif _ := Law.ext' fun φ => by
        rw [Law.ex_map, ex_unif_pair, ex_unif_pair]
        exact Law.ex_congr _ fun pk => uniform (m pk) fun c => φ (pk, c)
      rwa [random, ← real] at shifted
    exact fun m m' hm hm' => (hides m hm).trans (hides m' hm').symm
  | quantum G gates advice =>
    intro A allowed small
    -- For either message, the attacker accepts about as often as it does on a uniform key and ciphertext.
    have hides (b : F2) : |A.accepts E b - (unif PK).ex fun pk => ∑ μ, (unif C).ex (A.branch pk μ)| ≤ δ := by
      obtain ⟨D, s, le, circuit, accepts⟩ := A.one_circuit gates allowed adds b
      have real : ((E.view fun _ => 0).bind D).pr (· = 1) = A.accepts E b := by
        simp only [Encryption.view, Law.pr_bind, Law.ex_bind, Law.ex_map, accepts]
        refine E.gen.ex_congr fun k => (Law.ex_sum _ _ _).trans (Finset.sum_congr rfl fun μ _ => ?_)
        rw [encrypts k.1 (μ b)]; rfl
      have random : ((unif (PK × C)).bind D).pr (· = 1) = (unif PK).ex fun pk => ∑ μ, (unif C).ex (A.branch pk μ) := by
        simp only [Law.pr_bind, ex_unif_pair, accepts]
        exact Law.ex_congr _ fun pk => (Law.ex_sum _ _ _).trans (Finset.sum_congr rfl fun μ _ => uniform (μ b) _)
      rw [← real, ← random]
      exact indist_iff.1 h D (Computes.mono (𝒜 := quantum G gates advice) circuit (by omega))
    exact (dist_triangle_right (α := ℝ) _ _ _).trans (add_le_add (hides 0) (hides 1))

end DecodingToLWE.Attackers
