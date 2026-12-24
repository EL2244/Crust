import PlantedXor.FreshNoise.Circuits
import PlantedXor.Lookup.Field
import Shared.Algebra.Polynomial.Roots

/-!
# The decoder for the master key (Lemma 15.2(b))

The hash functions are those of Kautz and Singleton. A position is read as a polynomial of constant degree over the
field with `q²` elements, and is evaluated at every point. So the circuit has `q⁴` inputs, however long the key is.
-/

noncomputable section
namespace PlantedXor.Garbling
open Complexity Cryptography Filter Finset

open Polynomial in
/-- Two polynomials with `h` coefficients agree at no more than `h` points. -/
theorem card_agree_le {K : Type} [Field K] [DecidableEq K] {N h : ℕ} {point : Fin N → K} (inj : Function.Injective point)
    {c c' : Fin h → K} (ne : c ≠ c') : #{v | ∑ i, c i * point v ^ i.val = ∑ i, c' i * point v ^ i.val} ≤ h := by
  have nonzero : ofFn h (c - c') ≠ 0 := (map_ne_zero_iff _ (injective_ofFn h)).2 (sub_ne_zero.2 ne)
  have roots := card_filter_eval_comp_eq_zero_le nonzero (s := univ) inj.injOn
  simpa [ofFn_eq_sum_monomial, eval_finsetSum, sub_eq_zero] using
    roots.trans (natDegree_le_of_degree_le (ofFn_degree_lt _).le)

@[ptime] theorem ptime_onWires {β : Type} {e : β → Tree} {I G V : β → Type} [∀ a, Coded (I a)] [∀ a, Finite (I a)]
    [∀ a, Coded (G a)] [∀ a, Finite (G a)] [∀ a, Coded (V a)] {c : ∀ a, V a} {f : ∀ a, I a → V a} {h : ∀ a, G a → V a}
    (hc : PTime e c) (hf : PTime e f) (hh : PTime e h) : PTime e fun a => onWires (c a) (f a) (h a) := by
  have hI := hf.listed
  have hG := hh.listed
  unfold onWires
  ptime

variable {D : ℕ} {α : Type} [Setting D α]

/-- The circuit can be written down and run in polynomial time. -/
structure Decoder.IsFast {Z I G : α → Type} [∀ a, Coded (Z a)] [∀ a, Fintype (Z a)] [∀ a, Coded (I a)]
    [∀ a, Fintype (I a)] [∀ a, Coded (G a)] [∀ a, Fintype (G a)] (C : ∀ a, Decoder (Z a) (I a) (G a)) : Prop where
  gates : PTime code fun a => (C a).gates
  rank : PTime code fun a => (C a).rank
  parity : PTime code fun a => (C a).parity
  output : PTime code fun a => (C a).output
  run : Fast fun a z => (C a).run z

theorem countingDecoder_isFast {M N : α → ℕ} {hash : ∀ a, Fin (M a) → Fin (N a) → Fin (N a)} (hM : PTime code M)
    (hN : PTime code N) (hhash : PTime code hash) : Decoder.IsFast fun a => countingDecoder (hash a) := by
  have parity : PTime code fun a => bucket (hash a) := by
    unfold bucket
    ptime
  have hvotes : Fast₂ fun a z π => votes (hash a) z π := by
    unfold votes
    fast
  have forms : Fast₃ fun a (π : Fin (M a)) (i k : ℕ) => atLeast (N a) (Fin (N a)) π i k := by
    unfold atLeast
    fast
  refine ⟨?_, ?_, parity, ?_, ?_⟩
  all_goals
    dsimp only [countingDecoder, countingRun]
    fast

/-- **Lemma 15.2(b).** A circuit with `q⁴` inputs, and `q⁴` gates for each string, recovers the secret of planted XOR. -/
theorem exists_decoder (α : Type) [Setting D α] (w : ℕ) :
    ∃ C : ∀ a : α, Decoder (Fin (strings w a)) (Fin (q a ^ 2) × Fin (q a ^ 2))
      (Fin (strings w a) × Fin (q a ^ 2) × Fin (q a ^ 2)), Decoder.IsFast C ∧ ∀ᶠ a in large α, (C a).Decodes (q a) := by
  obtain ⟨F⟩ := nonempty_fastField α
  have add := F.pfield.add
  have mul := F.pfield.mul
  have size := F.card
  obtain ⟨point, hpoint⟩ := (Sized.digits 2).listed.exists_equiv F.listed fun a => by rw [Nat.card_fin, size]
  have hpoint : PTime code point := .equiv hpoint
  obtain ⟨coefficients, hcoefficients, inj⟩ := Listed.exists_injective_of_le (ι := fun a : α => Fin (strings w a))
    (by ptime) (F.listed.piConst (Fin (D * w))) (k := fun _ _ => 0) (by ptime)
  refine ⟨fun a => countingDecoder fun π v => (point a).symm (∑ i, coefficients a π i * point a v ^ i.val),
    countingDecoder_isFast (by ptime) (by ptime) (by fast), (eventually_le_q (2 * (D * w) + 1)).mono fun a big => ?_⟩
  have inj := inj a (by
    rw [Nat.card_fun, Nat.card_fin, Nat.card_fin, size, ← pow_mul]
    exact (strings_le w a).trans (q_pow_le a (by omega)))
  refine countingDecoder_decodes (h := D * w) (fun π π' ne => ?_) (by nlinarith)
  classical
  simpa using card_agree_le (point a).injective (inj.ne ne)

end PlantedXor.Garbling
