import ThreeXors.PublicKeys.KeyEncapsulation.WordsBlocksAndTags
import Foundations.Prob.Beside
import Foundations.Prob.Hash

/-! # The hidden branch of Start

Once the capsule and the last tag have been made uniform, the simulation of Start (`head`) outputs a first tag that was
adjusted to lead to them. We show that it still looks like a real encoding of Start (`headSim_indist`).

The proof stores the keys, the blocks and the last tag in the hidden string, masked under the seed for the sender's
first name. Then Start really has the adjusted output there. The sender's secret is used nowhere else, so by the
leftover hash lemma this seed is close to uniform, and the hidden string looks uniform again. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Path.Parts

variable {n ρ s : ℕ} {Ks R₀ E₀ R₁ E₁ : Type} [AddCommGroup Ks] {S : Parts n ρ s Ks R₀ E₀ R₁ E₁}

variable (S) in
/-- The seed with which Start tries to open its hidden branch at the input `z`. Here `ζ` holds the key for seeds and the
matrix. -/
private noncomputable def seedAt (ζ : V n × Hash n ρ s) (z : V ((ρ + 1) * s)) : V n :=
  S.seeds.value ζ.1 z + linearHash ζ.2 z

variable (S) in
/-- Coins for Start in which the seed `u` opens the hidden branch, and reveals the payload `w`. -/
private def plant (w : Payload n ρ s Ks) (ζ : V n × Hash n ρ s) (u : V n) : V n × Hash n ρ s × Hidden n ρ s Ks :=
  (ζ.1, ζ.2, (0, w) + S.long u)

omit [AddCommGroup Ks] in
/-- Given the key for seeds and the matrix, the seed for a uniform secret is close to uniform. This is the leftover hash
lemma. -/
private theorem close_seedAt (pos : 0 < s) {η : ℝ} (hη : 0 ≤ η) (long : (2 : ℝ) ^ n ≤ 4 * η ^ 2 * 2 ^ (ρ + 1)) :
    Close η (law fun p : (V n × Hash n ρ s) × V (ρ + 1) => (p.1, S.seedAt p.1 (flat (start s p.2)))) (unif _) := by
  refine leftover_hash_of_universal (fun ζ x => S.seedAt ζ (flat (start s x))) (fun x x' ne => ?_) hη
    (by simpa using long)
  -- Distinct secrets give distinct names, so the matrix makes the sum of their seeds uniform.
  have ne' : flat (start s x) ≠ flat (start s x') := fun e =>
    ne (funext fun i => block_injective pos (congrFun (flat_injective e) i))
  have sum : (law fun ζ => S.seedAt ζ (flat (start s x)) + S.seedAt ζ (flat (start s x'))) = unif (V n) :=
    law_prod_const fun q => by
      simp only [seedAt, add_add_add_comm (S.seeds.value q _) (linearHash _ _)]
      exact (law_comp (law_linearHash_add ne') (_ + ·)).trans (law_add_left _)
  simpa [LinearBits.add_eq_zero] using (pr_eq_of_unif sum 0).le

variable [Finite Ks] [Bits Ks] [LinearBits Ks] [Finite R₀] [Nonempty R₀] [Finite R₁] [Nonempty R₁] [Bits E₀] [Bits E₁]
  {σ σ' c : ℕ} {ε η : ℝ}

/-- Given only the co-path of the key for seeds, a string that is masked under the seed for `z` looks uniform. -/
private theorem leaving_indist (secure : S.Secure σ ε) (small : S.Small c) (hσ : σ' + c ≤ σ) (z : V ((ρ + 1) * s))
    (v : Hidden n ρ s Ks) (a : V n) :
    (law fun p : V n × Hidden n ρ s Ks => (S.seeds.leaving p.1 z, p.2)) ≈[σ', 3 * ε]
      law fun q => (S.seeds.leaving q z, v + S.long (S.seeds.value q z + a)) := by
  -- The co-path alone is pseudorandom, so the left side is.
  have nodes := (secure.seeds z).map_proj (f := fun y => y.1) (by fun_prop) (law_fst fun L => L)
  have left := nodes.pair_unif (β := Hidden n ρ s Ks)
  -- On the right side, first make the co-path and the seed uniform, and then the mask.
  have ideal := ((secure.long.const_add v).comp_key (law_add_right a)).unif_pair (β := Fin ((ρ + 1) * s) → V n)
  have circ : HasCirc (fun p : (Fin ((ρ + 1) * s) → V n) × V n => (p.1, v + S.long (p.2 + a))) (0 + c) :=
    IsProj.id.fst.hasCirc.prodMk (small.long.comp_proj (f := fun p : _ × V n => (v, p.2, a)) (by fun_prop))
  have real := (secure.seeds z).coins_circ circ (s' := σ') (by omega)
  have le := Nat.le_of_add_right_le hσ
  exact (Indist.trans (left.mono le le_rfl) (real.trans (ideal.mono le le_rfl)).symm).mono le_rfl (by linarith)

omit [Finite Ks] [Finite R₀] [Nonempty R₀] [Finite R₁] [Nonempty R₁] [Bits E₀] [Bits E₁] in
/-- If the payload is planted for the name `m`, then Start takes its hidden branch at `m`. -/
private theorem head_value_plant (k : V n) (w : Payload n ρ s Ks) (ζ : V n × Hash n ρ s) (m : Blocks (ρ + 1) s) :
    S.head.value (0, k, S.plant w ζ (S.seedAt ζ (flat m))) (flat m) = S.pay w m := by
  simp [S.head_value, plant, seedAt, add_assoc, LinearBits.add_self]

/-- For a fixed name, the simulation with the adjusted output looks like a real encoding of Start with the payload
planted. We first plant the payload in the simulation, which holds only the co-path. -/
private theorem headSim_indist_plant (secure : S.Secure σ ε) (small : S.Small c) (hσ : σ' + 2 * c ≤ σ) (k : V n)
    (w : Payload n ρ s Ks) (m : Blocks (ρ + 1) s) :
    (law fun p : (V n × Hash n ρ s × Hidden n ρ s Ks) × R₀ =>
      S.headSim (flat m) (S.tree.leaving k (flat m)) (S.pay w m) p.1 p.2) ≈[σ', 3 * ε + ε]
    law fun p : (V n × Hash n ρ s) × R₀ => S.headBox.enc (0, k, S.plant w p.1 (S.seedAt p.1 (flat m))) p.2 := by
  refine Indist.trans (ν := law fun p : (V n × Hash n ρ s) × R₀ =>
    S.headSim (flat m) (S.tree.leaving k (flat m)) (S.pay w m) (S.plant w p.1 (S.seedAt p.1 (flat m))) p.2)
    (Indist.law_prod' fun r => ?_) (Indist.law_prod fun ζ => ?_)
  · -- Plant the payload in the simulation.
    rw [law_left_comm, ← law_equiv (Equiv.prodComm ..) fun p : V n × Hash n ρ s => _]
    refine Indist.law_prod fun h => ?_
    have circ := (small.headSim (flat m) (S.pay w m) r).comp_proj
      (f := fun (y : (Fin _ → V n) × Hidden n ρ s Ks) l =>
        ((leave (flat m) l).foldl shiftIn 0, S.tree.leaving k (flat m) l, y.1 l, h, y.2)) (by fun_prop)
    have simulated := (leaving_indist (σ' := σ' + c) secure small (by omega) (flat m) (0, w)
      (linearHash h (flat m))).map circ le_rfl
    rw [law_map, law_map] at simulated
    exact simulated
  · -- Now the simulation has the true output of Start, so it looks like the encoding.
    have faithful := secure.head (0, k, S.plant w ζ (S.seedAt ζ (flat m))) (flat m)
    rw [S.head_leaving, head_value_plant] at faithful
    exact faithful.symm.mono (by omega) le_rfl

/-- If the payload is planted for a uniform secret, then the coins of Start look uniform. -/
private theorem pseudorandom_plant (secure : S.Secure σ ε) (pos : 0 < s) (hη : 0 ≤ η)
    (long : (2 : ℝ) ^ n ≤ 4 * η ^ 2 * 2 ^ (ρ + 1)) (w : Payload n ρ s Ks) :
    Pseudorandom σ (η + ε) fun p : V (ρ + 1) × V n × Hash n ρ s =>
      S.plant w p.2 (S.seedAt p.2 (flat (start s p.1))) := by
  have ideal := ((secure.long.const_add (0, w)).unif_pair (β := V n × Hash n ρ s)).map_proj
    (f := fun y => (y.1.1, y.1.2, y.2)) (by fun_prop) (law_bijective (Equiv.prodAssoc ..).bijective)
  have hash := (close_seedAt (S := S) pos hη long).map fun y => (y.1.1, y.1.2, (0, w) + S.long y.2)
  rw [law_map, unif_map] at hash
  have real := hash.indist.trans ideal
  rw [← law_equiv (Equiv.prodComm ..)] at real
  exact real

/-- For a uniform secret, the simulation of Start that outputs the first tag for the payload `w` is indistinguishable
from a real encoding with uniform coins. -/
theorem headSim_indist (secure : S.Secure σ ε) (small : S.Small c) (pos : 0 < s) (hσ : σ' + 2 * c ≤ σ) (hη : 0 ≤ η)
    (long : (2 : ℝ) ^ n ≤ 4 * η ^ 2 * 2 ^ (ρ + 1)) (k : V n) (w : Payload n ρ s Ks) :
    (law fun p : V (ρ + 1) × (V n × Hash n ρ s × Hidden n ρ s Ks) × R₀ =>
      S.headSim (flat (start s p.1)) (S.tree.leaving k (flat (start s p.1))) (S.pay w (start s p.1)) p.2.1 p.2.2)
      ≈[σ', 5 * ε + η]
    law fun p : (V n × Hash n ρ s × Hidden n ρ s Ks) × R₀ => S.headBox.enc (0, k, p.1) p.2 := by
  -- After the payload has been planted, the secret enters only through the coins of Start, which look uniform.
  have forget : (law fun p : V (ρ + 1) × (V n × Hash n ρ s) × R₀ =>
      S.headBox.enc (0, k, S.plant w p.2.1 (S.seedAt p.2.1 (flat (start s p.1)))) p.2.2) ≈[σ', η + ε]
      law fun p : (V n × Hash n ρ s × Hidden n ρ s Ks) × R₀ => S.headBox.enc (0, k, p.1) p.2 := by
    rw [← law_equiv (Equiv.prodAssoc ..)]
    refine Indist.law_prod' fun r => ?_
    exact ((pseudorandom_plant secure pos hη long w).coins_circ (s' := σ')
      ((small.headEnc r).comp_proj (f := fun ω => (0, k, ω)) (by fun_prop)) (by omega) :)
  refine (Indist.trans (ε := 3 * ε + ε) (Indist.law_prod fun x => ?_) forget).mono le_rfl (by linarith)
  exact headSim_indist_plant secure small hσ k w (start s x)

end Pke.Path.Parts
