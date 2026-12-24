import ThreeXors.Compression.RunningTime.PolynomialTimeFamilies
import ThreeXors.PublicKeys.PathHiding.EncodingWithPolynomialLoss

/-! # Path-hiding encodings from a compressing obfuscator

The result of this folder, a form of Theorem 14.10. A pseudorandom generator and a perfectly correct compressing
obfuscator, both computable in polynomial time, give every polynomial-time tree program a polynomial-time path-hiding
encoding (`exists_ptime_path_hiding_encoding`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.IndependentFactors

open Pke.Keys Pke.Path Unif

variable {α : Type} {small : α → Unif.Tree} {l n d : α → ℕ} {G : ∀ a, V (n a) → V (n a) × F2} {St Out : α → Type}
  [∀ a, Bits (St a)] [∀ a, Coded (St a)] [∀ a, Coded (Idx (St a))] [∀ a, AddCommGroup (St a)] [∀ a, LinearBits (St a)]
  [∀ a, Bits (Out a)] [∀ a, Coded (Out a)] [∀ a, Coded (Idx (Out a))] [∀ a, AddCommGroup (Out a)]
  [∀ a, LinearBits (Out a)] {P : ∀ a, Program (St a) (Out a)}

/-- **A form of Theorem 14.10.** There is a number `c`, polynomial in the small parameters, such that every perfectly
correct obfuscator for `c` gates that is `c` times smaller than its truth table gives an encoding of `P`. The encoding
has no error, and is path hiding with a polynomial loss `X`. -/
theorem exists_ptime_path_hiding_encoding (hl : PTime small l) (hn : PTime small n)
    (time : PTime (ext small fun a => V (n a)) fun p => G p.1 p.2) (hSt : PSpace small St) (hOut : PSpace small Out)
    (hd : PTime small d) (hP : Program.Computed small P) :
    ∃ c, PBound small c ∧ ∀ {α' : Type} {e : α' → Unif.Tree} (φ : α' → α) (_ : PTree e fun a => small (φ a))
      (_ : PBound e fun a => 2 ^ l (φ a)) {s r b M : α' → ℕ} {O : ∀ a, Obf (l (φ a)) (s a) (r a) (b a)}
      (_ : UObf e O M),
      ∃ (r' b' : α' → ℕ) (B : ∀ a, Encoding (St (φ a)) (Out (φ a)) (V (r' a)) (V (b' a)) (d (φ a))),
        PTime e r' ∧ PTime e b' ∧ Encoding.Computed e B ∧ ∃ X, PBound e X ∧ ∀ a, c (φ a) ≤ s a →
          c (φ a) * M a ≤ 2 ^ l (φ a) → (O a).Errs 0 → (B a).Correct (P (φ a)) 0 ∧
          ∀ S S' ε, Pseudorandom S ε (G (φ a)) → (O a).Hides S ε → (S' + 1) * X a ≤ S →
            (B a).Hiding (P (φ a)) S' (X a * ε) := by
  -- Write the states and outputs as strings.
  obtain ⟨σ, ren, hσ, hren⟩ := hSt.exists_rename
  obtain ⟨o, ren', ho, hren'⟩ := hOut.exists_rename
  obtain ⟨c, hc, encode⟩ := Pass.exists_encoding hn time hσ ho hd hl (hP.recode hren hren')
  refine ⟨fun a => c a + 4 * (d a + 1), by ptime, fun φ hφ few s r b M O ⟨hl', hs, hr, hb, ⟨g, maker, le⟩, eval⟩ => ?_⟩
  -- Encode the renamed program with the circuit of the obfuscator, and rename back.
  obtain ⟨g', C, hC, run⟩ := maker.exists_gates (by ptime)
  obtain ⟨r', b', B, hr', hb', hB, X, hX, good⟩ := encode φ hφ hs hr hb few hC
    (eval := fun a z => (O a).eval (left z, right z)) (by ptime)
  refine ⟨r', b', fun a => (B a).pullback (ren _) (ren' _), hr', hb', hB.pullback (hren.pull φ hφ) (hren'.pull φ hφ),
    X, hX, fun a large room errs => ?_⟩
  -- The obfuscator is large enough, compressing and correct, as `exists_encoding` requires.
  obtain ⟨gates, run⟩ := run a
  obtain ⟨exact, hidden⟩ := good a ((Nat.le_add_right ..).trans large)
    ((Nat.mul_le_mul (Nat.le_add_left ..) (le_trans (by gcongr) (le a))).trans room) fun x ρ z => funext fun j => by
      simp only [run, left_append, right_append]
      exact errs.eq x ρ z j
  exact ⟨Encoding.correct_pullback exact, fun S S' ε step hides size =>
    (hidden S S' ε step (by simpa only [run] using! hides) size).pullback⟩

end Pke.IndependentFactors
