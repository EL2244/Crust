import NoQuantumKEM.Encryption.Adversary
import NoQuantumKEM.Encryption.Classical
import Shared.LinearAlgebra.Growth

/-!
# A classical eavesdropper for two classical messages

The end of the proof of Corollary 11.2(a). If both messages are short strings and the key is one bit, then decision
trees approximate how often the eavesdropper of Theorem 1.1 answers 1.
-/

namespace NoQuantumKEM
open Matrix Finset Shared Shared.Quantum
open scoped ComplexOrder

theorem KEM.HasSize.mono {X Y : Register} [AddCommGroup Y] {M : KEM X Y} {S S' n n' : ℕ} (h : M.HasSize S n)
    (hS : S ≤ S') (hn : n ≤ n') : M.HasSize S' n' :=
  have longer : 2 ^ S ≤ 2 ^ S' := Nat.pow_le_pow_right two_pos hS
  ⟨fun pk => (h.queries pk).trans hn,
    h.keys.imp (fun short => ⟨short.1.trans longer, short.2.trans longer⟩) fun few => few.trans (Nat.cast_le.2 hS)⟩

/-- **The end of the proof of Corollary 11.2(a).** -/
theorem classical_eavesdropper : ClassicalEavesdropper := by
  obtain ⟨C, attack⟩ := main_theorem
  obtain ⟨C', polynomial⟩ := exists_polynomial_bound C 480 84 406
  refine ⟨fun t => 2 ^ 26 * (C' * (3 * t) ^ C' + 1) ^ 5 * (t + 3 * t + 2) ^ 3 * (3 * t) ^ 3, by fun_prop, ?_⟩
  rintro X Y _ ⟨PublicKey, SecretKey, _, Ciphertext, gen, enc, dec⟩ t ht size rfl diagonal short
  have t_pos : (0 : ℝ) < t := Nat.cast_pos.2 ht
  have unitary := isUnitary_standardOracle (X := X) (Y := Y)
  obtain ⟨eve, few, success⟩ : ∃ eve : PublicKey → QueryChannel (X × Y) Ciphertext Bool, _ :=
    attack X Y _ (3 * t * (3 * t)) (2 * (3 * t)) (1 / (3 * t : ℕ)) (by nlinarith) (by omega)
      (size.mono (by nlinarith) (by omega)) (by positivity)
      ((div_le_one (by positivity)).2 (Nat.one_le_cast.2 (by omega)))
  have density (H pk) : IsDensity ((enc pk).run (standardOracle H) 1) :=
    ((enc pk).isChannel_run (unitary H)).isDensity isDensity_unit
  let measured (H pk) : Law (Bool × Ciphertext) := (isPOVM_proj fun z => z).law (density H pk)
  have mass (H pk z) : (measured H pk).mass z = ((enc pk).run (standardOracle H) 1 z z).re := by
    rw [IsPOVM.mass_law, expectation_proj, sum_ite_eq', ite_eq_left (mem_univ z)]
  let f (c : PublicKey × Ciphertext) (H : X → Y) :=
    (eve c.1).prob (standardOracle H) (ketbra (ket c.2) (ket c.2)) (· = true)
  have accepts (c) : IsAcceptance (f c) (C' * (3 * t) ^ C' + 1) :=
    (((StateCosts.const (isState_ket c.2).isDensity).andThen (costs_run (eve c.1))).isAcceptance _).mono <|
      (zero_add _).trans_le <| Nat.le_succ_of_le <| Nat.cast_le.1 ((few c.1).trans (polynomial _ _ (by omega) le_rfl))
  obtain ⟨T, depth, close⟩ := exists_guessing_trees (C := ⟨PublicKey × Ciphertext⟩) (P := 3 * t)
    (fun H => (lawOf gen (unitary H)).bind fun pk => (measured H pk).map fun z => (z.1, pk, z.2)) short accepts
    (Nat.le_add_left 1 _) (by omega)
  refine ⟨fun pk c => T (pk, c), fun pk c => depth _, ?_⟩
  have quantum (H pk) : recovery (enc pk) (eve pk) (standardOracle H) =
      (measured H pk).ex fun z => if z.1 then f (pk, z.2) H else 1 - f (pk, z.2) H := by
    have channel := (eve pk).isChannel_run (unitary H)
    rw [recovery, Law.ex_eq_sum_mass, Fintype.sum_prod_type]
    refine sum_congr rfl fun K _ => ?_
    rw [eq_sum_of_isDiag (posSemidef_stateWith (enc pk) (unitary H) K).isHermitian (diagonal H pk K),
      QueryChannel.prob, channel.hasKraus.map_sum, expectation_sum_right]
    refine sum_congr rfl fun c _ => ?_
    rw [channel.hasKraus.map_real_smul, expectation_smul_right, mass]
    cases K
    exacts [congrArg _ (expectation_false (channel.isDensity (isState_ket c).isDensity)), rfl]
  have classical (H pk) (E : Bool × Ciphertext → Prop) :
      (enc pk).prob (standardOracle H) 1 E = (measured H pk).pr E := by
    classical
    simp only [QueryChannel.prob, expectation_proj, Law.pr_eq_sum, sum_filter, mass]
  have thirds : 1 / (t : ℝ) = 3 * (1 / (3 * t : ℕ)) := by push_cast; field_simp
  simp only [Law.ex_bind, Law.ex_map, Law.pr_bind, Law.pr_map, ex_lawOf] at close
  simp only [KEM.success, quantum] at success
  simp only [KEM.classicalSuccess, classical]
  linarith

end NoQuantumKEM
