import ThreeXors.Paper.OtherAssumptions
import ThreeXors.Paper.Translation.GateLists
import ThreeXors.Paper.Translation.Quantum
import ThreeXors.PostQuantum
import Shared.Cryptography.Spaces
import Shared.Quantum.Circuits.ChosenCiphertexts
import Shared.Quantum.Circuits.Indist
import Shared.Quantum.Circuits.Phases
import Shared.Quantum.Interactive.Classical

/-! # Tests of the quantum statements

The conclusions are those of the main theorem, the attackers include classical circuits, the assumption can fail, and the
small advantage of Theorem 11.3 can be met. `Sanity` has the gate sets of the paper. -/

noncomputable section
namespace ThreeXors.Paper
open Filter Complexity Cryptography Shared.Quantum
variable {G : Set QGate} {advice : Advice}

/-! ## The conclusions -/

/-- For circuits, the conclusions of `QuantumTheorem` are those of the main theorem. -/
theorem circuits_give_public_keys : circuits.GivesPublicKeys = GivesPublicKeys := rfl

/-- For quantum circuits, they give the library's notions. -/
theorem quantum_conclusions_in_library_terms :
    (quantumCircuits G advice).CCAEncryptionExists = PostQuantumCCAEncryptionExists G advice ∧
      ((quantumCircuits G advice).AlmostPerfectObfuscationExists Exponentially →
        QObfuscationExists G advice Exponentially) :=
  ⟨rfl, Attackers.GateListObfuscatorExists.obfuscationExists (V := quantumCircuits G advice)⟩

/-- A scheme that sends the message in the clear is not secure. -/
theorem clear_text_fails (hG : IsAdmissible G) {p s c : ℕ} (E : Cryptography.Encryption (Str p) (Str s) F2 (Str c))
    (j : Fin c) (clear : ∀ pk m, ∀ y ∈ (E.enc pk m).support, y j = m) {ε : ℝ} (hε : ε < 1) :
    ¬(quantumCircuits G advice).CCA E 2 ε :=
  not_postQuantumCCA_of_clear hG.1 advice E j clear hε

/-! ## The attackers -/

/-- The usual gates, with T beside Hadamard and Toffoli, are allowed. -/
theorem standard_gates_are_allowed : IsAdmissible standardGates :=
  ⟨isGateSet_standardGates.contains, isGateSet_standardGates.isUnitary⟩

/-- At every size, quantum circuits invert, distinguish and ask for decryptions as well as classical circuits that are
smaller by a constant factor. -/
theorem quantum_circuits_include_circuits (hG : IsAdmissible G) (S : ℕ) (ε : ℝ) :
    (∀ {K : Type} [Complexity.Bits K] {n m : ℕ} {index : Law K} {f : K → Str n → Str m},
      (quantumCircuits G advice).OneWay index f (9 * S + 2 * n) ε → circuits.OneWay index f S ε) ∧
    (∀ {X : Type} [Complexity.Bits X] {μ ν : Law X},
      (quantumCircuits G advice).Indist μ ν (9 * S + 2) ε → circuits.Indist μ ν S ε) ∧
    ∀ {p s c : ℕ} {E : Cryptography.Encryption (Str p) (Str s) F2 (Str c)},
      (quantumCircuits G advice).CCA E (12 * S + 20) ε → circuits.CCA E S ε := by
  refine ⟨fun hard A small => ?_, fun h => QIndist.indist hG.1 h le_rfl, fun h => PostQuantumCCA.cca h hG.1 le_rfl⟩
  exact hard _ ((small.hasQCirc hG.1).mono (by simp))

/-- All unitaries, on any number of qubits. -/
def allUnitaries : Set QGate := {g | IsUnitary g.matrix}

/-- With these, a single gate computes any function. -/
theorem one_gate_computes {X Y : Type} [Complexity.Bits X] [Complexity.Bits Y] [Faithful X] [Fintype X] (g : X → Y) :
    HasQCirc allUnitaries advice (fun x => Law.pure (g x)) (1 + len Y) := by
  classical
  obtain ⟨F, -, e⟩ := exists_circuit_on_bools (HasCirc.table g)
  let name := Fintype.equivFin (Idx X ⊕ Idx Y)
  let gate : PlacedGate allUnitaries (Idx X ⊕ Idx Y) :=
    ⟨⟨_, onWires name.toEmbedding (xorOracle F)⟩, (isUnitary_xorOracle F).onWires _, name.symm.toEmbedding⟩
  have op : QCircuit.op [gate] = xorOracle F := by
    refine (Matrix.one_mul _).trans ((onWires_onWires ..).trans ?_)
    rw [show name.toEmbedding.trans name.symm.toEmbedding = .refl _ from
      Function.Embedding.ext name.symm_apply_apply, onWires_refl]
  refine hasQCirc_iff.2 ⟨fun x => Law.pure (F x), ?_, fun x => by rw [Law.map_pure, ← e]⟩
  have small := QCircuit.implementable (a := 0) [gate] (QCircuit.depthAtMost_length _)
  rw [op] at small
  refine small.hasQCircuit Advice.permits_zeros .inr (fun x E => ?_) (by simp [card_idx])
  rw [inputState_zeros, xorOracle, basisMap_mulVec_ket, outcomeProb_ket, Law.pr_pure]
  exact if_congr (iff_of_eq (congrArg E (funext fun k => (Bool.false_xor _).symm))) rfl rfl

/-- So the assumption can fail: too many large gates invert the function. -/
theorem large_gates_invert {k : ℕ} (P : Str k → F2) (m : ℕ → ℕ) {η : ℝ} (hη : η < 1) :
    IsAdmissible allUnitaries ∧ ¬(quantumCircuits allUnitaries advice).HardToInvert P m η Polynomially := by
  classical
  refine ⟨⟨invertibleGates_toffoliHadamard.unitary, fun _ => id⟩, fun hard => ?_⟩
  obtain ⟨u, hard, pos⟩ := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually (hard 2)).and
    (eventually_ge_atTop 1)).exists
  let invert (p : Tuples (2 ^ u) (m (2 ^ u)) k × Str (m (2 ^ u))) : Str (2 ^ u) :=
    Classical.epsilon (localFunction P p.1 · = p.2)
  have two : 2 ≤ 2 ^ u := Nat.pow_le_pow_right (n := 2) two_pos pos
  have bound := hard u rfl _ ((one_gate_computes invert).mono (by simp; nlinarith))
  have always (T) (x : Str (2 ^ u)) : localFunction P T (invert (T, localFunction P T x)) = localFunction P T x :=
    Classical.epsilon_spec (p := (localFunction P T · = localFunction P T x)) ⟨x, rfl⟩
  simp only [Law.pr_pure, always, ite_true, Law.ex_const] at bound
  exact hη.not_ge bound

/-! ## One-wayness gives the generators of Theorem 11.3 -/

section
open PostQuantum Bridges
variable {k : ℕ} {Γ : GateSet}

/-- The size of a circuit that draws the positions and the outputs, for a key of n bits and at most n² outputs. -/
def samplerSize (k n : ℕ) : ℕ := n ^ 2 * (k * (n * (n + 2)) + 2 ^ k * (k + 2)) + n ^ 2 * (k * n) + n ^ 2 + n

theorem hasCirc_localFunction (P : Str k → F2) (n M : ℕ) :
    HasCirc (fun w : Tuples n M k × Str n => localFunction P w.1 w.2) (M * (k * (n * (n + 2)) + 2 ^ k * (k + 2))) := by
  have digits : len (Fin n) ≤ n := len_fin.trans_le (Nat.clog_le_of_le_pow n.lt_two_pow_self.le)
  have read (i : Fin M) (e : Fin k) : HasCirc (fun w : Tuples n M k × Str n => w.2 (w.1 i e)) (n * (n + 2)) := by
    have key : HasCirc (fun w : Tuples n M k × Str n => w.2) 0 := IsProj.hasCirc (by fun_prop)
    have position : HasCirc (fun w : Tuples n M k × Str n => w.1 i e) 0 := IsProj.hasCirc (by fun_prop)
    refine (key.lookup position).mono ?_
    rw [Fintype.card_fin, len_F2, Nat.zero_add]
    exact Nat.mul_le_mul_left _ (by omega)
  have output (i : Fin M) := (HasCirc.table P).comp
    (HasCirc.pi_const (f := fun (w : Tuples n M k × Str n) e => w.2 (w.1 i e)) (read i))
  refine (HasCirc.pi_const (f := fun w : Tuples n M k × Str n => localFunction P w.1 w.2) output).mono (le_of_eq ?_)
  simp [add_comm]

/-- A small circuit draws the positions and the outputs, so their pseudorandomness passes from the gates to quantum
circuits. -/
theorem pseudorandom_of_simulates (simulates : Simulates Γ G advice) {P : Str k → F2} {u M w S e : ℕ}
    (few : M ≤ (2 ^ u) ^ 2) (room : samplerSize k (2 ^ u) ≤ w) (le : 2 * w ≤ S)
    (h : AgainstGates.Pseudorandom Γ (InFull.goldreich P u M) S e) :
    (quantumCircuits G advice).Pseudorandom (K := Tuples (2 ^ u) M k) (localFunction P) w (1 / e + 1 / w) := by
  obtain ⟨tuples, proj, same⟩ := exists_tuples u M k
  have short : (2 ^ u).log2 ≤ 2 ^ u := Nat.log2_two_pow.trans_le Nat.lt_two_pow_self.le
  have positions : M * (k * (2 ^ u).log2) ≤ (2 ^ u) ^ 2 * (k * 2 ^ u) := Nat.mul_le_mul few (Nat.mul_le_mul_left k short)
  have gates := Nat.mul_le_mul_right (k * (2 ^ u * (2 ^ u + 2)) + 2 ^ k * (k + 2)) few
  have length : len (Tuples (2 ^ u) M k × Str M) = M * (k * (2 ^ u).log2) + M := by simp [Nat.clog_pow]
  have pos := Nat.two_pow_pos u
  rw [samplerSize] at room
  have sampler {a : ℕ} (f : Str (M * (k * (2 ^ u).log2)) × Str a → Tuples (2 ^ u) M k × Str M) (small : HasCirc f w)
      (coins : M * (k * (2 ^ u).log2) + a ≤ w) : HasSampler (law f) w := by
    let split (ρ : Str (M * (k * (2 ^ u).log2) + a)) : Str _ × Str a := (ρ ∘ Fin.castAdd a, ρ ∘ Fin.natAdd _)
    refine ⟨by omega, _, coins, fun ρ => f (split ρ), small.comp_proj (by fun_prop), (law_comp (law_bijective ?_) f).symm⟩
    exact (Fin.appendEquiv _ a (α := F2)).symm.bijective
  rw [pseudorandom_iff_of_uniform (law_bijective tuples.bijective) (same P)]
  have first {a : ℕ} : IsProj fun q : Str _ × Str a => tuples q.1 := proj.comp IsProj.id.fst
  refine simulates (by omega) (sampler _ ?_ (by omega)) (sampler _ (first.prodMk IsProj.id.snd).hasCirc (by omega)) ?_
  · simp only [← same]
    exact ((first.hasCirc (s := 0)).prodMk
      ((hasCirc_localFunction P _ M).comp_proj (first.prodMk IsProj.id.snd))).mono (by omega)
  · have flat := (fools_iff ((describes_bits _).pairs_unif (describes_bits _))
      ((describes_bits _).pairs_unif (describes_bits _)) _ _).1 h
    exact (flat.map_proj (f := fun y => ((tuples (y ∘ .inl), y ∘ .inr) : Tuples (2 ^ u) M k × Str M))
      ((proj.comp (by fun_prop)).prodMk (by fun_prop))).mono le le_rfl

/-- The loss is polynomial. -/
theorem pseudorandomness_carries_back (simulates : Simulates Γ G advice) (P : Str k → F2) (d : ℕ) {e : ℕ} (he : 0 < e) :
    Reduces (AgainstGates.GoldreichPseudorandom Γ P d e) fun allowed => UpTo allowed fun n _ S =>
      (quantumCircuits G advice).Pseudorandom (K := Tuples n (outputs d n) k) (localFunction P) S (2 / e) := by
  obtain ⟨K, loss⟩ := exists_loss 1 (b := fun n => 2 * (samplerSize k n + e)) (by unfold samplerSize; fun_prop)
  refine ⟨K, fun ℓ ℓ' room hard => eventually_atTop.1 ?_⟩
  filter_upwards [room, eventually_atTop.2 hard] with u room hard j allowed S _ smaller
  have loss := loss u (ℓ' u) (ℓ u) room
  have cost : 2 ^ j ≤ 2 ^ ℓ' u := Nat.pow_le_pow_right two_pos allowed
  rw [pow_one] at loss
  beta_reduce at loss ⊢
  rw [outputs_two_pow]
  refine QIndist.mono (pseudorandom_of_simulates simulates (w := samplerSize k (2 ^ u) + e + 2 ^ ℓ' u)
    (outputs_le_square u d) (by omega) (by omega) (hard _ le_rfl)) (by omega) ?_
  have : (1 / (samplerSize k (2 ^ u) + e + 2 ^ ℓ' u : ℕ) : ℝ) ≤ 1 / e :=
    one_div_le_one_div_of_le (Nat.cast_pos.2 he) (Nat.cast_le.2 (by omega))
  linarith [show (2 / e : ℝ) = 1 / e + 1 / e by ring]

end

/-- Goldreich's function is a local generator whose index map has no gates. -/
theorem generator_of_pseudorandom {V : Attackers} (natural : V.IsNatural) {k u M S : ℕ} {P : Str k → F2} {ε : ℝ}
    (h : V.Pseudorandom (K := Tuples (2 ^ u) M k) (localFunction P) S ε) :
    ∃ (p : ℕ) (F : Str p → LocalMap k (2 ^ u) M), HasCirc F ((2 ^ u) ^ 0) ∧ V.Pseudorandom (fun w => (F w).run) S ε := by
  let string := Equiv.ofBijective _ (Bridges.tupleString_bijective (m := M) (k := k) (two_pow_log2 u))
  have proj : IsProj string.symm :=
    (selects_of_surjective (Bridges.isProj_tupleString (two_pow_log2 u)) string.surjective).isProj_inverse
      (by simp [Nat.clog_pow]) string.apply_symm_apply
  refine ⟨_, fun w i => (string.symm w i, P),
    (IsProj.pi fun i => ((IsProj.apply i).comp proj).prodMk (.const P)).hasCirc,
    h.reindex natural (Bridges.isProj_tupleString (two_pow_log2 u)) (law_bijective string.bijective) (fun T => ?_) le_rfl⟩
  exact congrArg (localFunction P) (string.symm_apply_apply T)

/-- Theorem 11.3 against quantum circuits asks for a small advantage ε. For every ε > 0, one-wayness against quantum
circuits gives the assumption of part (b), and the generators of part (a). -/
theorem quantum_one_wayness_gives_generators (hG : IsAdmissible G) {η : ℝ} (hη : η < 1 / 2) {k : ℕ} {P : Str k → F2}
    {m : ℕ → ℕ} (balanced : IsBalanced P) (stretch : HasPolynomialStretch m) :
    ∃ (k' d : ℕ) (P' : Str k' → F2), 0 < d ∧ ∀ ε > 0, ∀ L ∈ ({Polynomially, Subexponentially} : Set Level),
      (quantumCircuits G advice).HardToInvert P m η L →
        (quantumCircuits G advice).GoldreichIsPseudorandom P' (outputs d) ε L ∧
        (quantumCircuits G advice).LocalGeneratorsExist k' (outputs d) ε L := by
  obtain ⟨Γ, simulates, forth⟩ := PostQuantum.one_wayness_carries_over advice ⟨hG.2, hG.1⟩ P stretch.at_powers_of_two hη
  -- The copy of Corollary 15.5(a) for attackers with the gates Γ.
  obtain ⟨k', d, (P' : Str k' → F2), hd, pseudorandom⟩ := LP.m1111.ThreeXors.InFull.pseudorandom_of_one_way Γ
    ((Bridges.isBalanced_iff P).2 balanced) stretch.at_powers_of_two
  refine ⟨k', d, P', hd, fun ε hε => ?_⟩
  obtain ⟨e, he, le⟩ : ∃ e : ℕ, 0 < e ∧ 2 / e ≤ ε :=
    let ⟨e, lt⟩ := exists_nat_gt (2 / ε)
    have pos : (0 : ℝ) < e := (by positivity : (0 : ℝ) < 2 / ε).trans lt
    ⟨e, Nat.cast_pos.1 pos, (div_le_comm₀ pos hε).2 lt.le⟩
  have back := pseudorandomness_carries_back simulates P' d he
  have conclude {allowed : ℕ → ℕ → Prop} (h : UpTo allowed fun n _ S => (quantumCircuits G advice).Pseudorandom
      (K := Tuples n (outputs d n) k') (localFunction P') S (2 / e)) :
      (UpTo allowed fun n _ S => (quantumCircuits G advice).Pseudorandom
        (K := Tuples n (outputs d n) k') (localFunction P') S ε) ∧
      UpTo allowed fun n _ S => ∃ (p : ℕ) (F : Str p → LocalMap k' n (outputs d n)),
        HasCirc F (n ^ 0) ∧ (quantumCircuits G advice).Pseudorandom (fun w => (F w).run) S ε :=
    ⟨h.imp fun _ h u large j allowed S pos small => QIndist.mono (h u large j allowed S pos small) le_rfl le,
      h.imp fun _ h u large j allowed S pos small => generator_of_pseudorandom quantumCircuits_isNatural
        (QIndist.mono (h u large j allowed S pos small) le_rfl le)⟩
  rintro _ (rfl | rfl) hard
  · have secure a := conclude (back.polynomial
      ((pseudorandom e he).1 (forth.polynomial fun a => quantum_oneWay (above_polynomialSize hard a))) a)
    exact ⟨UpTo.polynomially fun a => (secure a).1, 0, UpTo.polynomially fun a => (secure a).2⟩
  · obtain ⟨s, hs, hard⟩ := above_subexponentialSize hard
    have secure := conclude (back.subexponential (by omega)
      ((pseudorandom e he).2 (s * 2) (by omega) (forth.subexponential hs (quantum_oneWay hard))))
    exact ⟨secure.1.subexponentially (by omega), 0, secure.2.subexponentially (by omega)⟩

end ThreeXors.Paper
