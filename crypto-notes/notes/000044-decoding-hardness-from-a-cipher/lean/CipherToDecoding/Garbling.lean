import CipherToDecoding.Garbling.Problem
import CipherToDecoding.Lock
import CipherToDecoding.Programs.Circuits
import CipherToDecoding.Programs.Sequences
import CipherToDecoding.Reduction.Tables

/-!
# Hiding the key in the solution

Proposition 13.1 and Corollary 13.3. We lock the solutions of the pads under the bits of the key, and garble the program
that opens the lock. The matrix and the syndrome can be computed from the text, and the solution contains the key, so
the solution is hard to find. The matrix is pseudorandom given the solution, so this remains true for a uniform matrix.

The paper first gets a constant failure probability and then amplifies it. Here we condition on the good event instead,
and restore pseudorandomness by compressing the matrix.
-/

noncomputable section
namespace CipherToDecoding
open Complexity Filter Matrix

/-- Let a matrix be pseudorandom given a vector `e`, and let `e` be hard to find from the matrix and its syndrome under
a dense law. Then `e` is hard to find from somewhat fewer uniform parity checks. -/
theorem Hard.syndrome_of_hidden {Ω R R' C : ℕ → Type} [∀ s, Fintype (R s)] [∀ s, Fintype (R' s)]
    [∀ s, Fintype (C s)] [Few R] [Few R'] [Few C] {μ ν : ∀ s, Law (Ω s)} {e : ∀ s, Ω s → C s → F2}
    {H : ∀ s, Ω s → Matrix (R' s) (C s) F2}
    (hard : Hard fun s => (ν s).map fun ω => ((H s ω, H s ω *ᵥ e s ω), e s ω))
    (hidden : Hidden fun s => (μ s).map fun ω => (e s ω, H s ω)) (dense : DenseIn ν μ)
    (rows : ∀ c : ℕ, ∀ᶠ s in atTop, 2 * Fintype.card (R s) + c * s ≤ Fintype.card (R' s)) :
    Hard fun s => syndrome (R s) ((ν s).map (e s)) := by
  have compressed := hard.reduce (fun s => unif (Matrix (R s) (R' s) F2)) (fun _ A x => (A * x.1, A *ᵥ x.2))
    (fun s _ => e s) (fun _ _ => Prod.snd)
    (fun A => ((Easy.const A).matMul Easy.id.fst).prodMk ((Easy.const A).mulVec Easy.id.snd)) (fun _ => Easy.id.snd)
    (.of_forall fun _ _ _ _ _ => rfl)
  refine compressed.of_alike ((Alike.map (hidden.compress (R := R) rows dense (fun _ _ => ()) fun _ u => u)
    ((Easy.id.snd.prodMk (Easy.id.snd.mulVec Easy.id.fst.fst)).prodMk Easy.id.fst.fst)).congr
    (fun s => Law.ext' fun φ => ?_) fun s => Law.ext' fun φ => ?_)
  · simp only [Law.ex_bind, Law.ex_map, ex_law, mulVec_mulVec]
    exact Law.ex_comm _ _ _
  · simp only [syndrome, Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law, Law.ex_const]

open Shared in
/-- A gate multiplies `t` key bits, where `2 ^ t` is at least a given small number of shares. The monomials of degree at
most `t` are still few, because `n ^ t = (2 ^ t) ^ log n`. -/
theorem exists_gate_degree {n shares : ℕ → ℕ} [∀ s, NeZero (n s)] (poly : PolyBounded n) (small : Small shares) :
    ∃ t : ℕ → ℕ, (∀ s, 0 < t s) ∧ (∀ s, shares s ≤ 2 ^ t s) ∧
      Small fun s => Fintype.card {U : Finset (ZMod (n s)) // U.card ≤ t s} := by
  refine ⟨fun s => Nat.log 2 (shares s + 1) + 1, fun _ => Nat.succ_pos _,
    fun s => (Nat.le_succ _).trans (Nat.lt_pow_succ_log_self one_lt_two _).le,
    ((small.succ.mul (.const 2)).pow_polylog ((PolylogBounded.log poly.quasiPolyBounded 2).add (.const 1))).mono
      fun s => ?_⟩
  have count (t : ℕ) : Fintype.card {U : Finset (ZMod (n s)) // U.card ≤ t} ≤ (n s + 1) ^ t := by
    simpa only [Finset.card_univ, ZMod.card] using card_le_pow_of_injOn (S := Finset.univ) (A := Finset.univ)
      (Subtype.val (p := fun U : Finset (ZMod (n s)) => U.card ≤ t)) Subtype.val_injective.injOn
      (fun _ _ => Finset.subset_univ _) fun U _ => U.2
  refine (count _).trans ((Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two _) _).trans ?_)
  rw [pow_right_comm, pow_succ 2]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))) _

open Garbling Shared in
/-- **Proposition 13.1 and Corollary 13.3.** Decoding with few parity checks is hard. -/
theorem Setting.fewChecks (S : Setting) (planted : Planted fun s => Fin (2 ^ (2 * s))) : Nonempty FewChecks := by
  -- the cipher under attack
  obtain ⟨E, long⟩ := S.longer (fun s => Lock.needed (S.masking.cipher s).n s)
    (.mul (.const 2) (.add (.mul (.const 14) (S.masking.poly.mul (.add .id (.const 1)))) (.mul .id .id)))
  -- a gate multiplies `t` key bits, where `2 ^ t` bounds the number of shares
  obtain ⟨t, pos, enough, small_gates⟩ := exists_gate_degree E.poly planted.small_weight
  have small_inputs : Small fun s => Fintype.card (Monomial (E.cipher s).n (t s)) :=
    small_gates.mono fun s => Fintype.card_subtype_mono _ _ fun _ h => h.2
  have := Few.of_card (ne := fun s => ⟨⟨{0}, le_rfl, pos s⟩⟩) small_inputs.feasible
  have := Few.of_card (ne := fun s => ⟨⟨∅, Nat.zero_le _⟩⟩) small_gates.feasible
  -- lock the pads, and garble the program that opens the lock
  obtain ⟨inner⟩ := S.masking.tableEncryption (fun s => Monomial (E.cipher s).n (t s)) planted.Col planted.small_weight
  obtain ⟨lock⟩ := E.lock inner (fun _ => keyBit) small_inputs long
  obtain ⟨cost, width, P, out, _, _, _, opens⟩ := lock.program.exists_programs
  have G (s) := (nonempty_forms (P s) (t s) (pos s)).some
  have O (s) := (nonempty_outputs (out s)).some
  refine ⟨{
    Col := fun s => Wire (P s) (t s) ⊕ Gate (P s) (t s) × planted.Col s
    weight := _
    small_weight := small_inputs.add (.mul (.const 2) (.mul ‹Small cost› small_gates))
    error := fun s => (experiment lock P s (lock.good s)).map fun ω => answer lock G s ω.1 ω.2
    sparse := .of_forall fun s e he => ?_
    hard := (hard_answer lock G O pos opens).syndrome_of_hidden
      (hidden_matrix lock G O enough (.of_circ (fun s => (P s).hasCirc_value) (by feasible))) (dense_experiment lock)
      fun c => ?_ }⟩
  · obtain ⟨ω, -, rfl⟩ := Law.mem_support_map.1 he
    exact hammingNorm_answer lock G s _ _
  · filter_upwards [((Small.const c).mul .id).le_two_pow, (Small.const 3).le_two_pow] with s linear three
    rw [Fintype.card_fin, Fintype.card_fin, two_mul s, pow_add]
    nlinarith

end CipherToDecoding
