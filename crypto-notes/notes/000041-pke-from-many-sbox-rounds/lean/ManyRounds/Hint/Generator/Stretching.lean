import BlockCiphers.LargeSBoxes.PseudorandomTable.XorLemma
import Foundations.Prob.Stream
import ManyRounds.Hint.Loop.Strings

/-! # From a function that is somewhat hard to predict to generators

By the XOR lemma, a sum of many copies of the function with independent keys is pseudorandom. We evaluate it at one more
point than the keys have bits, and iterate this generator as Blum and Micali do. -/

noncomputable section
namespace ManyRounds.Generator
open Pke Finset Function Classical
open BlockCiphers.LargeSBoxes (HardToPredict xorLemmaStep)

/-- A generator with one bit of stretch, which may read a public string, gives generators of every length. -/
theorem generators_of_one_bit {W K : Type} [Bits W] [AddCommGroup W] [LinearBits W] [Finite W] [Bits K] [AddCommGroup K]
    [LinearBits K] [Finite K] {G : W × K → Option (Idx K) → F2} {n T E s : ℕ} (size : HasCirc G T)
    (secure : Pseudorandom s (1 / 2 ^ (2 * E)) fun p : W × K => (p.1, G p)) (short : len (W × K) ≤ n) (cheap : T ≤ n ^ 2)
    (level : 2 ^ E + 2 ^ E * T ≤ s) : HasGenerators n E := by
  intro P hP
  let next (p : W × (Option (Idx K) → F2)) : (W × K) × F2 := ((p.1, ofBits K some p.2), p.2 none)
  have proj : IsProj next := .prodMk (.prodMk IsProj.id.fst ((isProj_ofBits some).comp IsProj.id.snd)) (by fun_prop)
  have bijective : Bijective next := by
    refine bijective_iff_has_inverse.2 ⟨fun q => (q.1.1, fun i => i.elim q.2 (bits q.1.2)), fun p => ?_, fun q => ?_⟩
    · exact Prod.ext rfl (funext fun | none => rfl | some i => bit_ofBits some p.2 i)
    · exact Prod.ext (Prod.ext rfl (Loop.ofBits_bits q.1.2)) rfl
  have step_size : HasCirc (fun p : W × K => next (p.1, G p)) T :=
    (proj.comp_circ ((IsProj.id.fst.hasCirc (s := 0)).prodMk size)).mono (Nat.zero_add T).le
  obtain ⟨e⟩ : Nonempty (Idx (W × K) ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by rwa [card_idx, Fintype.card_fin])
  have long := (secure.map_proj proj (law_bijective bijective)).stream (j := P) (s' := 2 ^ E) step_size
    ((Nat.add_le_add_left (Nat.mul_le_mul_right T hP) _).trans level)
  refine ⟨_, ((hasCirc_stream step_size).comp_proj (isProj_ofBits e)).mono (Nat.mul_le_mul_left P cheap),
    (long.comp_key (law_ofBits e.injective)).mono le_rfl ?_⟩
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, two_mul, pow_add]
  exact_mod_cast Nat.mul_le_mul_right (2 ^ E) hP

/-- The keys and inputs of f have at most 2^σ bits, and f has size 2^t. -/
theorem generators_of_hard_to_predict : ∃ c, ∀ {K A : Type} [Bits K] [AddCommGroup K] [LinearBits K] [Finite K] [Bits A]
    [AddCommGroup A] [LinearBits A] [Finite A] {f : K → A → F2} {σ t n E : ℕ}, 0 < σ → len K ≤ 2 ^ σ → len A ≤ 2 ^ σ →
    E ≤ 2 ^ σ → HasCirc (fun p : K × A => f p.1 p.2) (2 ^ t) → (2 ^ σ) ^ 24 * 2 ^ t ≤ n →
    HardToPredict f ((2 ^ σ) ^ 12) 16 (2 ^ (c * (E + σ + t))) → HasGenerators n E := by
  obtain ⟨c, xorLemma⟩ := xorLemmaStep
  refine ⟨13 * c + 25, fun {K A _ _ _ _ _ _ _ _ f σ t n E} pos hK hA hE size hn hard => ?_⟩
  have two : 2 ≤ 2 ^ σ := Nat.le_self_pow (Nat.ne_of_gt pos) 2
  have hσ : σ ≤ 2 ^ σ := Nat.lt_two_pow_self.le
  obtain ⟨ν, many, few⟩ : ∃ ν, 16 * (2 * E + σ * 12 + 3) ≤ ν ∧ ν ≤ (2 ^ σ) ^ 10 := ⟨_, le_rfl, by monomial_bound two⟩
  let I := Option (Idx (Fin ν → K))
  have points : Fintype.card I ≤ (2 ^ σ) ^ 12 := by
    rw [Fintype.card_option, card_idx, len_fun, Fintype.card_fin]
    monomial_bound two
  have secure := xorLemma K A I f _ 16 ν (σ * 12) (2 * E) _ (E + (σ * 24 + t) + 1) points (by rwa [pow_mul])
    (by rw [pow_mul]; monomial_bound two) (by decide) many
    (by nlinarith [Nat.le_mul_of_pos_right c pos, Nat.zero_le (c * E), Nat.zero_le (c * t)]) hard
  have sum_size : HasCirc (fun (p : (Fin ν → I → A) × (Fin ν → K)) (i : I) => ∑ a, f (p.2 a) (p.1 a i))
      ((2 ^ σ) ^ 24 * 2 ^ t) := by
    refine (HasCirc.pi_const fun i => HasCirc.sum univ fun a _ =>
      size.comp_proj (f := fun p : (Fin ν → I → A) × (Fin ν → K) => (p.2 a, p.1 a i)) (by fun_prop)).mono ?_
    rw [card_univ, Fintype.card_fin, len_F2]
    monomial_bound two
  refine generators_of_one_bit sum_size secure (le_trans ?_ hn) (hn.trans (Nat.le_self_pow (by decide) n)) ?_
  · simp only [len_prod, len_fun, Fintype.card_fin]
    monomial_bound two
  · have := Nat.le_mul_of_pos_right (2 ^ E) (Nat.two_pow_pos (σ * 24 + t))
    rw [← pow_mul, ← pow_add 2 (σ * 24), pow_succ, pow_add 2 E]
    omega

end ManyRounds.Generator
