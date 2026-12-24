import PermutablePRP.Trapdoor.Strings
import Shared.Cryptography.OneWay.Generator

/-!
# The obfuscated cipher is a trapdoor permutation

This is Proposition 9.3. The public key of `obfuscatedCipher` is an obfuscation of the cipher with its key built in. The argument that it is
hard to invert, by a false preimage that trades places with the true one, is in `Trapdoor/Hybrids.lean`. Here we choose the
padding and check that the loss is polynomial.
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Equiv Shared Trapdoor

namespace Trapdoor

section
variable {n c S T t w : ℕ} {PK SK : Type} {ε : ℝ} {C : Tests} {O : ProgramObfuscator (Str n) (Str n) PK}
  {π : Str n → Perm (Str n)} {circuit : Str n → Netlist (Idx (Str n)) (Idx (Str n))} {G : Str n → Str n × Str n}

/-- `AdaptivelyOneWay`, against the inverters that belong to a class of tests. -/
def OneWayAgainst [Bits PK] (C : Tests) (F : TrapdoorPermutation n PK SK) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ A : Inverter n PK, Runs C A S →
    (F.gen.ex fun k => (unif (Str n)).ex fun y => (A (F.oracle k.2 y) (k.1, y)).pr (· = F.invert k.2 y)) ≤ ε

theorem OneWayAgainst.mono [Bits PK] {F : TrapdoorPermutation n PK SK} {δ : ℝ} (h : OneWayAgainst C F S ε) (hS : T ≤ S)
    (hε : ε ≤ δ) : OneWayAgainst C F T δ := fun A runs => (h A (Runs.mono runs hS)).trans hε

theorem obfuscatedCipher_correct (correct : O.Correct c 0) (computes : ∀ k, (circuit k).1 ≤ c ∧ Implements (circuit k) (π k)) :
    (obfuscatedCipher O π circuit).Correct := by
  intro keys generated x y
  obtain ⟨k, -, generated⟩ := Law.mem_support_bind.1 generated
  obtain ⟨program, obfuscated, rfl⟩ := Law.mem_support_map.1 generated
  simp only [obfuscatedCipher, correct.eval_eq (computes k).1 (computes k).2 obfuscated]
  exact eq_comm.trans (π k).symm_apply_eq.symm

/-- Proposition 9.3 at one length. The generator and the cipher's algorithms have circuits of size `c`, and the program is padded
to `12 c` gates. -/
theorem obfuscatedCipher_oneWay [Bits PK] (obfuscator : HidesCircuit C O (12 * c) T ε) (generator : C.FooledBy G T ε)
    (cipher : ∀ y y', Conceals C π (swap y y') c T ε) (hn : n < c) (hG : HasCirc G c)
    (computes : ∀ k, (circuit k).1 ≤ c ∧ Implements (circuit k) (π k)) (inverse : ∀ k, HasCirc (π k).symm c)
    (cost : O.HasCost (12 * c) t) (room : S + 12 * c + len PK + 2 * n < w) (enough : 32 * w ^ 2 + 9 * t + 4 * w ≤ T) :
    OneWayAgainst C (obfuscatedCipher O π circuit) S (10 * ε + 2 * (1 / 2 ^ n)) := by
  intro A runs
  rw [Law.ex_comm]
  refine Law.ex_le_const _ fun y => le_of_eq_of_le ?_
    (true_preimage_hidden ⟨obfuscator, S, t, w, runs, cost, room, enough⟩ hn hG generator computes inverse (cipher y))
  exact (unif (Str n)).ex_congr fun k => (O.obf (circuit k)).ex_congr fun _ => Law.pr_congr _ fun _ => (π k).eq_symm_apply

end

/-- Given the key, one algorithm writes a circuit for the cipher. -/
theorem exists_circuit {P : ∀ lam N, Cipher lam N} (hP : Cipher.IsEfficient P) :
    ∃ circuit : ∀ n, Str n → Netlist (Idx (Str n)) (Idx (Str n)),
      Efficient circuit ∧ ∀ n k, Implements (circuit n k) ((P n (2 ^ n)).onStrings k) :=
  have ⟨_, circuit, _, written, computes⟩ := (efficient_onStrings hP).exists_netlist
  ⟨circuit, written, fun n k => (computes n k).2⟩

variable (C : Tests) {L : Level} [L.IsStandard] {G : ∀ n, Str n → Str n × Str n} (hG : Efficient G)
  (generator : L fun n => C.FooledBy (G n)) {P : ∀ lam N, Cipher lam N} (hP : Cipher.IsEfficient P)
  (correct : ∀ lam N, (P lam N).Correct) (swaps : L (SwapsHidden C P))
include hG generator hP correct swaps

/-- **Proposition 9.3,** for classical or quantum attackers and for polynomial or subexponential security. -/
theorem obfuscatedCipher_secure {circuit : ∀ n, Str n → Netlist (Idx (Str n)) (Idx (Str n))} (written : Efficient circuit)
    (implements : ∀ n k, Implements (circuit n k) ((P n (2 ^ n)).onStrings k)) : ∃ e : ℕ,
    ∀ (p : ℕ → ℕ) (O : ∀ n, ProgramObfuscator (Str n) (Str n) (Str (p n))), ProgramObfuscator.IsEfficient O →
      (∀ n, (O n).Correct ((n + 2) ^ e) 0) → (L fun n => HidesCircuit C (O n) ((n + 2) ^ e)) →
      let F n := obfuscatedCipher (O n) (P n (2 ^ n)).onStrings (circuit n)
      TrapdoorPermutation.IsEfficient F ∧ (∀ n, (F n).Correct) ∧ L fun n => OneWayAgainst C (F n) := by
  -- One polynomial `c` bounds all the circuits.
  obtain ⟨c₁, poly₁, small⟩ := (PTime.pbound (n := fun p : Σ n, Str n => (circuit p.1 p.2).1)
    (PTree.fst (efficient_iff.1 written))).exists_forall_le (by ptime)
  replace poly₁ := polyBounded_of_pbound poly₁
  have computes (n k) : (circuit n k).1 ≤ c₁ n ∧ Implements (circuit n k) ((P n (2 ^ n)).onStrings k) :=
    ⟨small ⟨n, k⟩, implements n k⟩
  obtain ⟨c₂, poly₂, inverse⟩ := (efficient_onStrings_symm hP).polySize
  obtain ⟨c₃, poly₃, stretch⟩ := hG.polySize
  obtain ⟨c₄, poly₄, conceals⟩ := exists_conceals hP correct C
  obtain ⟨c, poly, large⟩ : ∃ c, PolyBounded c ∧ ∀ n, c₁ n + c₂ n + c₃ n + c₄ n + n < c n :=
    ⟨fun n => c₁ n + c₂ n + c₃ n + c₄ n + n + 1, by fun_prop, fun _ => Nat.lt_succ_self _⟩
  have padding : PolyBounded fun n => 12 * c n := by fun_prop
  obtain ⟨e, padded⟩ := ((pbound_of_polyBounded padding).pull_of_size (e' := fun n : ℕ => enc (n + 2)) id
    (PBound.size.of_le fun n => by simp [size_enc_nat])).exists_le_pow fun _ => Nat.le_add_left ..
  refine ⟨e, fun p O hO perfect hides => ?_⟩
  have hp : PTime enc p := (hO.obf.call PTime.self (written.call (x := fun _ _ => 0) PTime.self (by ptime))).length
  have length := polyBounded_of_pbound hp.pbound
  obtain ⟨t, ht, cost⟩ := hO.hasCost padding
  refine ⟨⟨?_, hO.eval, efficient_onStrings_symm hP⟩,
    fun n => obfuscatedCipher_correct ((perfect n).of_le (s' := 12 * c n) (padded n))
      fun k => (computes n k).imp_left fun _ => by have := large n; omega, ?_⟩
  · dsimp only [obfuscatedCipher]
    efficient [hO.obf.call, written.call]
  -- The three assumptions are needed at a size that is quadratic in that of the inverter.
  have tiny : L fun n _ ε => 1 / 2 ^ n ≤ ε := Level.of_le_inv_two_pow (.of_forall fun _ => le_rfl)
  refine Level.of_reduces (Level.and (Level.and hides generator (by monotonic) (by monotonic))
    (Level.and swaps tiny (by monotonic) (by monotonic)) (by monotonic) (by monotonic)) <|
    .of_size_and_loss (by monotonic)
      (fun n S => 32 * (S + 12 * c n + p n + 2 * n + 1) ^ 2 + 9 * t n + 4 * (S + 12 * c n + p n + 2 * n + 1))
      (fun _ S => 12 * S) (.of_forall fun n S pos ε _ loss ⟨⟨hides, generator⟩, swaps, tiny⟩ A runs => ?_)
  have := large n
  refine (obfuscatedCipher_oneWay (c := c n) (hides.of_le (padded n)) generator (conceals (by omega) swaps) (by omega)
    ((stretch n).mono (by omega)) (fun k => (computes n k).imp_left fun _ => by omega)
    (fun k => ((inverse n).comp_proj ((IsProj.const k).prodMk .id)).mono (by omega)) (cost n) (S := S) (by simp) le_rfl
    A runs).trans ?_
  have : 12 * ε ≤ 1 / S := by
    rw [le_div_iff₀ (Nat.cast_pos.2 pos)]
    push_cast at loss
    linarith
  linarith

/-- An obfuscator with enough padding exists if any obfuscator does. -/
theorem exists_oneWayAgainst (obfuscation : ObfuscationAgainst C L) :
    ∃ (p : ℕ → ℕ) (F : ∀ n, TrapdoorPermutation n (Str (p n)) (Str n)),
      TrapdoorPermutation.IsEfficient F ∧ (∀ n, (F n).Correct) ∧ L fun n => OneWayAgainst C (F n) := by
  obtain ⟨circuit, written, implements⟩ := exists_circuit hP
  obtain ⟨e, secure⟩ := obfuscatedCipher_secure C hG generator hP correct swaps written implements
  obtain ⟨p, O, efficient, perfect, hides⟩ := obfuscation.programs (s := fun n => (n + 2) ^ e) (by fun_prop)
  exact ⟨p, _, secure p O efficient perfect hides⟩

end Trapdoor

theorem Trapdoor.adaptivelyOneWay {L : Level} [L.IsStandard] {p : ℕ → ℕ} {F : ∀ n, TrapdoorPermutation n (Str (p n)) (Str n)}
    (h : L fun n => OneWayAgainst .classical (F n)) : L fun n => (F n).AdaptivelyOneWay :=
  Level.imp h (by monotonic) (.of_forall fun _ _ _ h _ hA => h _ (runs_classical hA))

/-- Obfuscation, a generator and a permutable PRP give an adaptively one-way full-domain trapdoor permutation. -/
theorem PermutablePRPExists.trapdoorPermutationExists {L : Level} [L.IsStandard] (cipher : PermutablePRPExists L)
    (obfuscation : PerfectObfuscationExists L) (generator : GeneratorExists L) : TrapdoorPermutationExists L := by
  obtain ⟨G, hG, generator⟩ := generator
  obtain ⟨P, hP, correct, hides⟩ := cipher
  simp only [Cipher.Hides, ← Tests.classical_indist] at hides
  obtain ⟨p, F, efficient, correct, oneWay⟩ := exists_oneWayAgainst .classical (L := L)
    hG (by unfold Tests.FooledBy; simp only [Tests.classical_indist]; exact generator) hP correct
    (swapsHidden_of_permutable hides) (by simp only [ObfuscationAgainst, Tests.classical_indist]; exact obfuscation)
  exact ⟨p, id, F, efficient, correct, adaptivelyOneWay oneWay⟩

end PermutablePRP
