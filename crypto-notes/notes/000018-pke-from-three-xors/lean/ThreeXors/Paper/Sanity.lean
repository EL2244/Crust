import ThreeXors.Paper.QuantumStatements
import ThreeXors.Paper.Translation.GateLists
import Shared.Cryptography.Noise.Elimination
import Shared.Cryptography.Noise.Local
import Shared.Cryptography.OneWay.FromKeyAgreement
import Shared.Cryptography.PublicKey.Notions
import Shared.Probability.Birthday
import Shared.Probability.Part
import Shared.Quantum.Circuits.Gates
import Shared.Quantum.Interactive.Classical

/-! # Tests of the statements

The conditions of the theorems can be met, the assumptions are not refuted by guessing but fail for a linear predicate,
and the conclusions are not to be had for free. `Main` shows that the predicate of the title is balanced, and `OtherAssumptions` derives the
assumptions of Theorem 11.3 from one-wayness. -/

noncomputable section
namespace ThreeXors.Paper
open Filter Complexity Cryptography Shared.Quantum

/-! ## The conditions can be met -/

/-- `outputs d n` is at most n^(1 + 1/d), and more than half of it. -/
theorem outputs_rounds_down {d : ℕ} (hd : 0 < d) (u : ℕ) :
    outputs d (2 ^ u) ^ d ≤ (2 ^ u) ^ (d + 1) ∧ (2 ^ u) ^ (d + 1) < (2 * outputs d (2 ^ u)) ^ d := by
  simp only [outputs, Nat.log_pow one_lt_two, ← pow_succ', ← pow_mul]
  exact ⟨Nat.pow_le_pow_right two_pos (by linarith [Nat.div_mul_le_self u d]),
    Nat.pow_lt_pow_right one_lt_two (by linarith [Nat.lt_mul_div_succ u hd])⟩

/-- Any exponent above 1 is allowed, such as the 1.1 of the introduction. -/
theorem power_has_polynomial_stretch {σ : ℝ} (hσ : 1 < σ) : HasPolynomialStretch fun n => ⌈(n : ℝ) ^ σ⌉₊ := by
  refine ⟨σ, ⌈σ⌉₊, hσ, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine ⟨Nat.le_ceil _, Nat.ceil_le.2 ?_⟩
  rw [Nat.cast_pow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn) (Nat.le_ceil σ)

/-- The finite gate sets of the paper are allowed. -/
theorem finite_gate_sets_are_allowed {G : Set QGate} (h : IsGateSet G) : IsAdmissible G :=
  ⟨h.contains, h.isUnitary⟩

/-- So is the set of all unitaries on at most three qubits. -/
theorem three_qubit_gates_are_allowed : IsAdmissible (gatesOn 3) :=
  ⟨toffoliHadamard_subset_gatesOn, fun _ h => h.2⟩

/-! ## Guessing does not refute the assumptions -/

/-- An inverter that looks only at the positions rarely succeeds: if the first t tuples have no position twice, then their outputs
are uniform. -/
theorem guessing_fails {k n m t : ℕ} [NeZero n] {P : Str k → F2} (balanced : IsBalanced P) (ht : t ≤ m)
    (guess : Tuples n m k → Str n) :
    ((unif (Tuples n m k)).ex fun T => (unif (Str n)).pr fun x => localFunction P T (guess T) = localFunction P T x) ≤
      (1 / 2) ^ t + (t * k) ^ 2 / n := by
  let positions (T : Tuples n m k) (p : Fin t × Fin k) : Fin n := T (Fin.castLE ht p.1) p.2
  have half (b : F2) : (unif (Str k)).pr (P · = b) = 1 / 2 := by
    rcases F2.eq_zero_or_one b with rfl | rfl
    · rw [(unif (Str k)).pr_congr fun x => (by decide : ∀ b : F2, b = 0 ↔ ¬b = 1) (P x), Law.pr_not, balanced]
      norm_num
    · exact balanced
  have distinct (T : Tuples n m k) (y : Str m) (inj : (positions T).Injective) :
      ((unif (Str n)).pr fun x => y = localFunction P T x) ≤ (1 / 2) ^ t := by
    have uniform : (law fun (x : Str n) i j => x (positions T (i, j))) = (unif (Str k)).iid (Fin t) :=
      ((law_comp (law_restrict inj) (Equiv.curry (Fin t) (Fin k) F2)).trans (law_bijective (Equiv.bijective _))).trans
        (unif_fun (Fin t) (Str k))
    calc _ ≤ (law fun (x : Str n) i j => x (positions T (i, j))).pr fun z => ∀ i, P (z i) = y (Fin.castLE ht i) :=
          (unif (Str n)).pr_mono fun x h i => (congrFun h (Fin.castLE ht i)).symm
      _ = ∏ i : Fin t, (unif (Str k)).pr (P · = y (Fin.castLE ht i)) := by
          rw [uniform]
          exact Law.pr_pi_forall _ fun i z => P z = y (Fin.castLE ht i)
      _ = (1 / 2) ^ t := by simp only [half, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have repeated : ((unif (Tuples n m k)).pr fun T => ¬(positions T).Injective) ≤ (t * k) ^ 2 / n := by
    have uniform : law positions = unif _ :=
      (law_comp (law_restrict (Fin.castLE_injective ht)) (Equiv.curry (Fin t) (Fin k) (Fin n)).symm).trans
        (law_bijective (Equiv.bijective _))
    have birthday := pr_not_injective (ι := Fin t × Fin k) (α := Fin n)
    rw [← uniform, pr_law] at birthday
    simpa using birthday
  exact (Law.ex_le_add_pr _ (by positivity) (fun _ => Law.pr_le_one _ _) fun T h => distinct T _ (not_not.1 h)).trans
    (add_le_add le_rfl repeated)

/-- In the hint problem, an attacker that ignores the labels does no better than a coin, whatever the circuit. -/
theorem labels_are_needed {n s : ℕ} [NeZero n] (A : Description n s (n * n) → Law F2) (g : Description n s (n * n)) :
    ∃ x, ((law (hintInstance g x)).bind fun p => A p.1).pr (· = x 0) ≤ 1 / 2 := by
  have total : (A g).pr (· = 0) = 1 - (A g).pr (· = 1) := by
    rw [← Law.pr_not]
    exact Law.pr_congr _ (by decide)
  simp only [Law.pr_bind, ex_law, hintInstance, Law.ex_const]
  rcases le_total ((A g).pr (· = 1)) (1 / 2) with rare | common
  exacts [⟨1, rare⟩, ⟨0, total.trans_le (by linarith)⟩]

/-! ## Without the AND gate the assumption fails -/

open scoped Matrix in
/-- Gaussian elimination finds a preimage whenever the predicate is a sum of bits. -/
theorem elimination_inverts {k n m S : ℕ} [NeZero n] {ε : ℝ} (le : n ≤ m)
    (size : 21 * m ^ 5 + m * (n * (k * (Nat.clog 2 n + 1))) + 2 * n * m ≤ S)
    (h : OneWayFamily (unif (Tuples n m k)) (localFunction fun x : Str k => ∑ j, x j) S ε) : 1 ≤ ε := by
  have p := IsProj.id (α := Tuples n m k × Str m)
  have matrix : HasCirc (fun q : Tuples n m k × Str m => incidence q.1) (m * (n * (k * (Nat.clog 2 n + 1)))) := by
    have entry (i : Fin m) (v : Fin n) := ringCirc_F2.sum Finset.univ fun j : Fin k =>
      (hasCirc_eq_const v).comp_proj (f := fun q : Tuples n m k × Str m => q.1 i j) (by fun_prop)
    simpa using Noise.hasCirc_matrix (f := fun q : Tuples n m k × Str m => incidence q.1) entry
  have inverse := (Noise.hasCirc_generalizedInverse (ι := Fin m) (κ := Fin n) (n := m) ringCirc_F2
    (IsProj.op (fun x _ => x⁻¹) .id .id) (by simp) (by simpa)).comp matrix
  have key := h (fun q => Noise.generalizedInverse (incidence q.1) *ᵥ q.2)
    ((ringCirc_F2.mulVec inverse (p.snd.hasCirc (s := 0))).mono (by simpa using size))
  have linear (G : Tuples n m k) (x : Str n) : localFunction (fun x : Str k => ∑ j, x j) G x = incidence G *ᵥ x :=
    (incidence_mulVec G x).symm
  simpa [linear, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Noise.mul_generalizedInverse_mul] using key

/-- So XOR gates alone do not make a hard function, at any polynomial stretch. -/
theorem and_gate_is_needed {k : ℕ} {m : ℕ → ℕ} (stretch : HasPolynomialStretch m) :
    ¬HardToInvert (fun x : Str k => ∑ j, x j) m Polynomially := fun hard => by
  obtain ⟨σ, c, hσ, stretch⟩ := stretch
  obtain ⟨u, hard, ⟨many, few⟩, large⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually
    ((hard (5 * c + 1)).and (stretch.and (eventually_ge_atTop (k + 25))))).exists
  have le : 2 ^ u ≤ m (2 ^ u) := by
    refine Nat.cast_le.1 (le_trans ?_ many)
    exact Real.self_le_rpow_of_one_le (by exact_mod_cast Nat.one_le_two_pow) hσ.le
  refine absurd (elimination_inverts le ?_ (hard u rfl)) (by norm_num)
  have log : Nat.clog 2 (2 ^ u) + 1 ≤ 2 ^ u := by
    rw [Nat.clog_pow _ _ one_lt_two]
    exact Nat.lt_two_pow_self
  generalize 2 ^ u = n at *
  have below (e : ℕ) (he : e ≤ 5) : (n ^ c) ^ e ≤ (n ^ c) ^ 5 := Nat.pow_le_pow_right (by omega) he
  calc 21 * m n ^ 5 + m n * (n * (k * (Nat.clog 2 n + 1))) + 2 * n * m n
      ≤ 21 * (n ^ c) ^ 5 + n ^ c * (n ^ c * (n ^ c * n ^ c)) + 2 * n ^ c * n ^ c := by gcongr <;> omega
    _ ≤ 24 * (n ^ c) ^ 5 := by nlinarith [below 4 (by omega), below 2 (by omega)]
    _ ≤ n * (n ^ c) ^ 5 := by gcongr; omega
    _ = n ^ (5 * c + 1) := by ring

/-! ## The conclusions are real ones -/

/-- For circuits, the notions with a parameter are those of the main theorem. -/
theorem circuits_agree {k : ℕ} (P : Str k → F2) (m : ℕ → ℕ) :
    circuits.HardToInvert P m (1 / 2) = HardToInvert P m ∧ circuits.CCAEncryptionExists = CCAEncryptionExists := ⟨rfl, rfl⟩

/-- One machine turns every list of gates, of any shape, into a description of the same function. -/
theorem gate_lists_have_descriptions :
    ∃ f : ∀ l s m, Gates (Fin l) (Fin m) s → Description l s m,
      Efficient (fun a : ℕ × ℕ × ℕ => f a.1 a.2.1 a.2.2) ∧ ∀ l s m C, 0 < l → (f l s m C).run = C.run := by
  have shape : PTime (ext enc fun a : ℕ × ℕ × ℕ => Gates (Fin a.1) (Fin a.2.2) a.2.1) fun p => p.1 := PTime.self.weaken
  exact ⟨fun _ _ _ => describe, polyTime_iff_ptime.2 (ptime_describe shape.fst shape.snd.fst shape.snd.snd .var),
    fun _ _ _ C pos => run_describe pos C⟩

/-- The obfuscator of the main theorem is one in the library's sense. -/
theorem conclusion_gives_obfuscation (h : AlmostPerfectObfuscationExists Exponentially) :
    ObfuscationExists Exponentially :=
  Attackers.GateListObfuscatorExists.obfuscationExists (V := circuits) h

/-- Writing out the truth table is correct and hides everything. So the obfuscators are worth having only because they
are smaller than that. -/
theorem truth_table_is_secure (l t : ℕ) : ∃ O : DescriptionObfuscator l t 0 (2 ^ l * t),
    (∀ ρ, O.CorrectWith ρ) ∧ (∀ S, O.Secure circuits S 0) ∧ ∀ T < 2 ^ l * t, ¬O.HasSize T := by
  let place : Str l × Fin t ≃ Fin (2 ^ l * t) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨⟨fun q i => q.1.run (place.symm i).1 (place.symm i).2, fun q o => q.1 (place (q.2, o))⟩,
    fun ρ c x => by simp, fun S c c' same => ?_, fun T small size => ?_⟩
  · simp only [same]
    exact Indist.refl _
  · exact absurd size.2.2.2 (by omega)

/-- Publishing the description is correct and hides nothing. -/
theorem description_is_not_secure {l t : ℕ} (pos : 0 < l) :
    let O : DescriptionObfuscator l t 0 (4 * (l + t + t) ^ 2) :=
      ⟨fun q => q.1.flatten, fun q => (Description.ofString q.1).run q.2⟩
    (∀ ρ, O.CorrectWith ρ) ∧ ∀ ε, O.Secure circuits 0 ε → 1 ≤ ε := by
  refine ⟨fun ρ c x => by simp, fun ε secure => ?_⟩
  -- The tables of the input wires are never read.
  let c : Description l t t := fun i _ _ _ => if i.val < l then 1 else 0
  have same : c.run = Description.run (s := t) 0 := by
    funext x o
    rw [Description.run, Description.run, Description.wire, Description.wire]
    simp [c, show ¬l + t + o.val < l by omega]
  let first : Fin (l + t + t) := ⟨0, by omega⟩
  simpa [c, first, pos, Law.pr_pure] using secure c 0 same (fun y => Description.ofString y first first 0 0)
    (IsProj.hasCirc (by fun_prop))

/-- The conclusion of the main theorem implies that one-way functions exist. -/
theorem conclusion_gives_one_way_function (h : CCAEncryptionExists Polynomially) : OneWayFunctionExists Polynomially :=
  h.encryptionExists.oneWayFunctionExists

/-- Quantum attackers can mount every classical attack, so the quantum conclusion includes the classical one. -/
theorem quantum_conclusion_is_stronger {G : Set QGate} {advice : Advice} (hG : toffoliHadamard ⊆ G)
    (h : (quantumCircuits G advice).CCAEncryptionExists Polynomially) : CCAEncryptionExists Polynomially :=
  PostQuantumCCAEncryptionExists.ccaEncryptionExists (h := h) hG

end ThreeXors.Paper
