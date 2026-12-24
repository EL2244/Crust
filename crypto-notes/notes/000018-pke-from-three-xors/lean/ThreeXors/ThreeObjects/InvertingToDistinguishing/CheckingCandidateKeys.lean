import ThreeXors.Background.Arithmetic.CombiningExponentialBounds
import ThreeXors.ThreeObjects.InvertingToDistinguishing.KeysAndSamples

/-! # Checking candidate keys

Anyone who has the samples can test a candidate key, by recomputing the outputs (Lemma 15.4(a)). So a small circuit can
pick from a list of candidates one that fits, and a short list that contains the key is as good as the key itself
(`exists_key_selector`). -/

set_option synthInstance.maxSize 4096
namespace KeySearch
open Pke
variable {α : Type} [Bits α] {u k M τ : ℕ}

/-- M hyperedges and a bit for each of them, which is what an inverter or a distinguisher is given. -/
abbrev EdgesWithOutputs (u k M : ℕ) : Type := (Fin M → Fin k → V u) × V M

/-- The key x produces the given output at each of the given hyperedges. -/
abbrev KeyFitsSamples (P : V k → F2) (samples : EdgesWithOutputs u k M) (x : Key u) : Prop :=
  (fun i => edgeOutput P x (samples.1 i)) = samples.2

/-- One output takes k lookups in the key and one in the truth table of P. The hyperedge a and the key x are both parts
of the circuit's input. -/
theorem hasCirc_edgeOutput (P : V k → F2) {a : α → Fin k → V u} {x : α → Key u} (ha : IsProj a) (hx : IsProj x) :
    HasCirc (fun w => edgeOutput P (x w) (a w)) (2 ^ k * (k + 2) + k * (2 ^ u * (u + 2))) := by
  have lookup (l : Fin k) : HasCirc (fun w => x w (a w l)) (2 ^ u * (u + 2)) :=
    (HasCirc.lookup (s := 0) (t := 0) hx.hasCirc (IsProj.hasCirc (by fun_prop))).mono (by simp)
  exact ((HasCirc.table P).comp (.pi_const lookup)).mono (by simp)

/-- A circuit of polynomial size tests a key: it recomputes the M outputs and compares them with the given ones. -/
theorem hasCirc_keyFitsSamples (P : V k → F2) (hu : u ≤ τ) (hk : k ≤ τ) (hM : M ≤ 2 ^ τ) :
    HasCirc (fun w : EdgesWithOutputs u k M × Key u => if KeyFitsSamples P w.1 w.2 then (1 : F2) else 0)
      (2 ^ (4 * τ + 3)) := by
  have recomputed := HasCirc.pi_const fun i : Fin M =>
    hasCirc_edgeOutput P (a := fun w : EdgesWithOutputs u k M × Key u => w.1.1 i) (by fun_prop) IsProj.id.snd
  refine (recomputed.eqTest (t := 0) IsProj.id.fst.snd.hasCirc).mono ?_
  set N := 2 ^ τ with hN
  have : τ < N := Nat.lt_two_pow_self
  have : 2 ^ k ≤ N * N := (Nat.pow_le_pow_right two_pos hk).trans (Nat.le_mul_self N)
  have : 2 ^ u ≤ N := Nat.pow_le_pow_right two_pos hu
  have : M ≤ N ^ 4 := hM.trans (Nat.le_self_pow (by omega) N)
  calc _ = M * (2 ^ k * (k + 2) + k * (2 ^ u * (u + 2))) + 2 * M := by simp
    _ ≤ N * (N * N * (3 * N) + N * (N * (3 * N))) + 2 * N ^ 4 := by gcongr <;> omega
    _ = 2 ^ (4 * τ + 3) := by rw [hN]; ring

/-- Given the samples and at most 2^τ candidate keys, a circuit of polynomial size finds a key that fits the samples,
provided that some candidate does. -/
theorem exists_key_selector (P : V k → F2) (L : Type) [Fintype L]
    (hu : u ≤ τ) (hk : k ≤ τ) (hM : M ≤ 2 ^ τ) (hL : Fintype.card L ≤ 2 ^ τ) :
    ∃ select : EdgesWithOutputs u k M × (L → Key u) → Key u, HasCirc select (2 ^ (10 * τ + 10)) ∧
      ∀ w l, KeyFitsSamples P w.1 (w.2 l) → KeyFitsSamples P w.1 (select w) := by
  classical
  -- Go through the candidates one by one. Each costs one test and one choice between two keys.
  have among (S : Finset L) : ∃ select : EdgesWithOutputs u k M × (L → Key u) → Key u,
      HasCirc select (S.card * (2 ^ (4 * τ + 3) + 3 * 2 ^ u)) ∧
      ∀ w, ∀ l ∈ S, KeyFitsSamples P w.1 (w.2 l) → KeyFitsSamples P w.1 (select w) := by
    induction S using Finset.induction with
    | empty => exact ⟨fun _ => 0, (IsProj.const _).hasCirc, by simp⟩
    | insert l S new ih =>
      obtain ⟨earlier, small, finds⟩ := ih
      have candidate : IsProj fun w : EdgesWithOutputs u k M × (L → Key u) => w.2 l := by fun_prop
      have test := (hasCirc_keyFitsSamples P hu hk hM).comp_proj (IsProj.id.fst.prodMk candidate)
      refine ⟨_, (test.ite (s := 0) candidate.hasCirc small).mono (le_of_eq ?_), fun w l' mem fits => ?_⟩
      · rw [Finset.card_insert_of_notMem new, show len (Key u) = 2 ^ u by simp]
        ring
      · by_cases passes : KeyFitsSamples P w.1 (w.2 l)
        · rwa [ite_eq_left (ite_eq_left passes)]
        · rw [ite_eq_right passes, ite_eq_right zero_ne_one]
          exact finds w l' (Finset.mem_of_mem_insert_of_ne mem fun same => passes (same ▸ fits)) fits
  obtain ⟨select, small, finds⟩ := among Finset.univ
  refine ⟨select, small.mono (raise_exponent _ (x := 5 * τ + 5) ?_), fun w l => finds w l (Finset.mem_univ l)⟩
  calc Fintype.card L * (2 ^ (4 * τ + 3) + 3 * 2 ^ u)
      ≤ 2 ^ τ * (2 ^ (4 * τ + 3) + 3 * 2 ^ (4 * τ + 3)) := by gcongr <;> omega
    _ = 2 ^ (5 * τ + 5) := by ring

/-! The project `block-ciphers` uses these short names for the rules of `CombiningExponentialBounds`. -/

alias pbm := mul_le_two_pow_add
alias pbu := raise_exponent
alias pbl := le_two_pow_of_le
alias pbs := absorb_factor
theorem pbp {a τ : ℕ} (h : a ≤ τ) : 2 ^ a ≤ 2 ^ τ := Nat.pow_le_pow_right two_pos h

end KeySearch
