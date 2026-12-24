import PlainMinRank.Generator.Program.Relation
import PlainMinRank.Generator.Program.Parameters
import PlainMinRank.Relations.Definitions

/-!
# Planted relations from a pseudorandom generator (Proposition 23.2)

* `Masks`: one step hides its result behind an operator that depends on one symbol of the seed.
* `Operators`: the operators of a round merge into one, so the noise stays small.
* `ReadOnce`: that operator is computed by a read-once program, which the next round can run.
* `Rounds` and `Relation`: the rounds compute the codeword of a pad whose secret is the output of the generator.

This file puts in the parameters, and counts the terms of the relation and its noise.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography Matrix Program

variable {𝒟 : Tests} {ε ε' : ℝ} {ρ lam N dmin L d k q Q H : ℕ}

/-- There is a branching-program generator (Definition 23.1). -/
def Tests.ProgramGenerator (𝒟 : Tests) (ε : ℝ) (dmin L d : ℕ) : Prop :=
  ∃ (fits : 2 ^ dmin ≤ 2 ^ d) (m Q : ℕ) (read : Fin Q → Fin m)
    (P : Law ((Fin Q → Str d → Mat (2 ^ d) (2 ^ d)) × (Fin m → Str d))), m < 2 ^ (L - 1) ∧ 1 ≤ Q ∧ Q ≤ 2 ^ d ∧
    𝒟.Pseudorandom ε P (fun p => p.1) fun p n => (List.ofFn fun i => p.1 i (p.2 (read i))).reverse.prod 0 (Fin.castLE fits n)

namespace Tests.ProgramGenerator

theorem output_le (h : 𝒟.ProgramGenerator ε dmin L d) : dmin ≤ d := (Nat.pow_le_pow_iff_right one_lt_two).1 h.1

theorem mono (h : 𝒟.ProgramGenerator ε dmin L d) (le : ε ≤ ε') : 𝒟.ProgramGenerator ε' dmin L d :=
  let ⟨fits, m, Q, read, P, hm, one, hQ, h⟩ := h
  ⟨fits, m, Q, read, P, hm, one, hQ, h.mono le⟩

/-- A round of order `L - 1` has a step for each symbol of the seed. -/
theorem hasGenerator (h : 𝒟.ProgramGenerator ε dmin (k + 1) d) :
    ∃ Q < 2 ^ d, HasGenerator 𝒟 ε (Str d) (Fin (2 ^ d)) (steps k) (Q + 1) (2 ^ dmin) := by
  obtain ⟨fits, m, _ | Q, read, P, hm, one, hQ, h⟩ := h
  · omega
  have : NeZero m := ⟨(read 0).pos.ne'⟩
  refine ⟨Q, hQ, _, P, fun p i => p.1 (Fin.ofNat _ i), fun p s => p.2 (Fin.ofNat _ s), fun i => read (Fin.ofNat _ i),
    Pi.single 0 1, .of fun n c => if n = Fin.castLE fits c then 1 else 0,
    fun i => (read _).2.trans_le (Nat.le_of_lt_succ (hm.trans_eq (steps_add_one k).symm)),
    (h.given (σ' := fun p i => p.1 (Fin.ofNat _ i))).congr (fun _ _ => rfl) fun p _ => funext fun c => ?_⟩
  simp only [product, Fin.ofNat_val_eq_self, single_one_vecMul]
  simp [vecMul, dotProduct, -List.ofFn_succ]

end Tests.ProgramGenerator

namespace Program

/-- Collecting the terms, and adding fresh uniform families, gives the form of Definition 22.1. -/
theorem plantedRelation_of_explained {ι : Type} [Fintype ι] {I r : ℕ} {𝒜 : Subalgebra F2 (Mat (2 ^ H) (2 ^ H))}
    (card : Fintype.card ι * Module.finrank F2 𝒜 ≤ I) (small : r ≤ 2 ^ H / 8)
    (h : 𝒟.PseudorandomIn ε {U : Option ι → Fin (2 ^ d) → _ | Explained 𝒜 (fun i => U (some i)) r (U none)}) :
    𝒟.PlantedRelation ε H d I := by
  have b := Module.finBasis F2 𝒜
  obtain ⟨f⟩ : Nonempty (ι ↪ Fin I) := Function.Embedding.nonempty_of_card_le <| by
    simpa using (Nat.le_mul_of_pos_right _ Module.finrank_pos).trans card
  obtain ⟨spare, eq⟩ := Nat.exists_eq_add_of_le card
  have e : Fin I ≃ ι × Fin (Module.finrank F2 𝒜) ⊕ Fin spare := Fintype.equivOfCardEq (by simpa using eq)
  refine (Tests.Mimics.lift h
    (.mk' (fun (U : Option (Fin I) → Fin (2 ^ d) → Mat (2 ^ H) (2 ^ H)) (i : Option ι) => U (i.map f)) fun _ _ => rfl)
    (Option.map_injective f.injective).surjective_comp_right).weaken fun U ⟨E, noise, h⟩ => ?_
  obtain ⟨B, (sum : U none + E = fun j => ∑ k, (b k.2).1 * U (some (f k.1)) j * B k)⟩ := exists_of_mem_multiples b h
  refine ⟨fun k => (e k).elim (f ·.1) fun _ => k, fun k => (e k).elim (fun c => (b c.2).1) 0, fun k => (e k).elim B 0,
    Set.mem_of_eq_of_mem ?_ (compression_mono small small noise)⟩
  rw [← add_add_cancel_left (U none) E, sum]
  simp [← e.symm.sum_comp, Fintype.sum_sum_type, Pi.add_def]

theorem card_step_lt (hQ : Q < 2 ^ d) : Fintype.card (Step Q k) < 2 ^ (d + k) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, pow_add, ← steps_add_one k]
  exact Nat.mul_lt_mul_of_le_of_lt hQ (Nat.lt_succ_self _) (by omega)

/-- The number of published families is dominated by the number `2 ^ s` of states of the read-once program. -/
theorem card_published_le {R S : Type} [Fintype R] [Fintype S] {s n : ℕ} (hQ : Q < 2 ^ d) (hR : Fintype.card R ≤ 2 ^ n)
    (hS : Fintype.card S ≤ 2 ^ s) (hn : s + 3 * d + k + 4 * q + 1 ≤ n) :
    Fintype.card (R ⊕ Step Q k × Str d × (S × Fin (2 ^ d)) × Bool × Fin (2 ^ (4 * q))) ≤ 2 ^ (n + 1) := by
  rw [Fintype.card_sum, Fintype.card_prod, Nat.two_pow_succ]
  refine Nat.add_le_add hR (le_trans (b := 2 ^ (d + k) * (2 ^ d * (2 ^ s * 2 ^ d * (2 ^ 1 * 2 ^ (4 * q)))))
    (Nat.mul_le_mul (card_step_lt hQ).le (by simpa using hS)) ?_)
  simp only [← pow_add]
  exact two_pow_le

/-- The noise of a mask is small enough to be multiplied by all that the merging and the rounds cost. -/
theorem rounds_noise_le (hQ : Q < 2 ^ d) (hd : d ≤ q * L) (hL : L ≤ q * L) (pos : 0 < L) (hH : 12 * (q * L) ≤ H) :
    (Q + 1) * ((3 * Fintype.card (Bool × Fin (2 ^ (4 * q)))) ^ L * 2 ^ (H - 12 * (q * L))) + 2 ^ (H - 4) ≤ 2 ^ H / 8 := by
  have factor : 3 * Fintype.card (Bool × Fin (2 ^ (4 * q))) ≤ 2 ^ (4 * q + 3) := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, pow_add]
    omega
  have rounds := (Nat.mul_le_mul (show Q + 1 ≤ 2 ^ d from hQ)
    (Nat.mul_le_mul_right (2 ^ (H - 12 * (q * L))) (Nat.pow_le_pow_left factor L))).trans (c := 2 ^ (H - 4)) <| by
      rw [← pow_mul, ← pow_add, ← pow_add, Nat.add_mul, mul_assoc]
      exact two_pow_le
  have : 2 ^ (H - 4) * 2 ^ 4 ≤ 2 ^ H := pow_add 2 _ 4 ▸ two_pow_le
  omega

/-- Masks whose operators act on `ν` index bits, a pad and a generator give a planted relation with `2 ^ O(kν)` terms. -/
theorem plantedRelation_of_masks {ν d₀ b : ℕ} {𝒜 : Subalgebra F2 (Mat (2 ^ H) (2 ^ H))}
    {tower : ℕ → Subalgebra F2 (Mat (2 ^ H) (2 ^ H))} (dimension : Module.finrank F2 𝒜 ≤ 2 ^ ν * 2 ^ ν) (mono : Monotone tower)
    (below : ∀ i, tower i ≤ 𝒜) (masks : ∀ i < k, HasMasks 𝒟 ε (q * (k + 1)) q d₀ H (tower i) (tower (i + 1)))
    (pad : 𝒟.FamilyPad ε (2 ^ H) (2 ^ (2 * d₀)) (2 ^ H) (2 ^ dmin) (2 ^ (H - 4)) (2 ^ (H - 4)))
    (generator : 𝒟.ProgramGenerator ε dmin (k + 1) d) (pos : 0 < q) (symbols : d ≤ q * (k + 1))
    (sizes : 0 < k ∧ 12 * (q * (k + 1)) ≤ ν ∧ 16 * ((k + 1) * ν) ≤ b ∧ b ≤ d₀ ∧ d₀ ≤ H) :
    𝒟.PlantedRelation (2 ^ b * ε) H d₀ (2 ^ b) := by
  have ordered : q ≤ q * (k + 1) ∧ k + 1 ≤ q * (k + 1) ∧ ν ≤ (k + 1) * ν :=
    ⟨Nat.le_mul_of_pos_right _ k.succ_pos, Nat.le_mul_of_pos_left _ pos, Nat.le_mul_of_pos_left _ k.succ_pos⟩
  obtain ⟨Q, hQ, generator⟩ := generator.hasGenerator
  obtain ⟨R, S, _, _, hR, hS, ⟨G⟩⟩ := exists_small_mergeProgram (q := q) dimension (by omega) k
  have arrays : Fintype.card (S × Fin (2 ^ d)) ≤ 2 ^ d₀ := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ hS).trans (by rw [← pow_add]; exact two_pow_le)
  obtain ⟨f⟩ : Nonempty (Option R × Fin (2 ^ d₀) ↪ Fin (2 ^ (2 * d₀))) := Function.Embedding.nonempty_of_card_le <| by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (hR.trans_le two_pow_le)
  have relation := G.relation mono below
    (fun i hi => masks i (by omega) (Str d) _ (by simpa using two_pow_le symbols) arrays)
    (pad.image (noise' := compression (2 ^ (H - 4)) (2 ^ (H - 4))) (Noise.restrict f (.refl _) (.refl _))
      (Noise.restrict_onto _ _ _) fun E hE => submatrix_mem_compression hE f id id) generator
  refine plantedRelation_of_explained (𝒜 := 𝒜) ?_ (rounds_noise_le hQ symbols ordered.2.1 k.succ_pos (by omega))
    (Tests.Mimics.mono relation ?_)
  · refine (Nat.mul_le_mul
      (card_published_le (n := 7 * ((k + 1) * ν)) hQ (hR.le.trans two_pow_le) hS (by omega)) dimension).trans ?_
    rw [← pow_add, ← pow_add]
    exact two_pow_le
  · have : (Fintype.card (Step Q k) + 2 : ℝ) ≤ 2 ^ b := by
      exact_mod_cast (Nat.succ_le_of_lt (card_step_lt hQ)).trans_lt (Nat.pow_lt_pow_right one_lt_two (show d + k < b by omega))
    linarith only [mul_le_mul_of_nonneg_right this pad.nonneg]

/-- **Proposition 23.2.** -/
theorem Supplies.plantedRelation (supplies : Supplies 𝒟 ε ρ lam N dmin) {b d₀ : ℕ} (generator : 𝒟.ProgramGenerator ε dmin L d)
    (hL : 3 ≤ L) (pos : 0 < d) (hb : 2 ^ 38 * ρ ^ 7 * (L ^ 4 * d) ≤ b) (members : b ≤ d₀) (side : 13 * (lam * d₀) ≤ H)
    (hN : H ≤ N) : 𝒟.PlantedRelation (2 ^ N * (3 * 2 ^ N * ε)) H d₀ (2 ^ b) := by
  have hd := generator.output_le
  have outer : d₀ ≤ lam * d₀ ∧ 6 * lam * (2 * d₀) = 12 * (lam * d₀) := ⟨Nat.le_mul_of_pos_left _ supplies.valid.2.1, by ring⟩
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  obtain ⟨q, r, h, p, symbols, enough⟩ := supplies.parameters hL hd pos hb (by omega)
  clear hb
  have ordered : 88 * (q * (k + 1)) ≤ h ∧ h ≤ (k + 1) * h ∧ (k + 1) * h ≤ (k + 1) * ((k + 1) * h) :=
    ⟨by have := p.ordered; omega, Nat.le_mul_of_pos_left _ k.succ_pos, Nat.le_mul_of_pos_left _ k.succ_pos⟩
  obtain ⟨𝒜, tower, mono, below, dimension, masks⟩ := supplies.tower p k (by omega) (by omega) side hN
  have pad := supplies.pad (2 * d₀) H (by omega) (by omega) hN
  have loss : ε ≤ 3 * 2 ^ N * ε := by nlinarith only [pad.nonneg, one_le_pow₀ (M₀ := ℝ) (n := N) one_le_two]
  exact Tests.Mimics.mono (plantedRelation_of_masks dimension mono below masks (Tests.Pad.mono pad loss le_rfl subset_rfl)
    (generator.mono loss) p.ordered.1 symbols (by omega))
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (pad.nonneg.trans loss))

end Program
end PlainMinRank
