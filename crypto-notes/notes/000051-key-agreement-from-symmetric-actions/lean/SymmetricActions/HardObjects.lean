import SymmetricActions.Quantum.Subroutines
import Shared.Quantum.Entropy.Holevo
import Shared.Quantum.Mixed.Laws

/-! # Hard objects exist

Hardness holds at exponential size, against circuits with or without quantum advice, for some action that is not efficient. -/

noncomputable section
namespace SymmetricActions
open Equiv Filter Matrix Complexity Cryptography Shared.Quantum
open scoped SymmetricActions.Quantum

/-! ## Few qubits hold few bits -/

section Advice
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Mixing two states adds the more entropy, the better they can be told apart on average. -/
theorem entropy_gain {ρ M : Bool → Op ι} (hρ : ∀ a, IsDensity (ρ a)) (hM : IsPOVM M) :
    2 / 5 - ∑ a, 2⁻¹ * expectation (M (!a)) (ρ a) ≤
      vonNeumannEntropy (∑ a, (2⁻¹ : ℝ) • ρ a) - ∑ a, 2⁻¹ * vonNeumannEntropy (ρ a) := by
  let μ : Law (Bool × Bool) := (unif Bool).bind fun a => (hM.law (hρ a)).map (Prod.mk a)
  have hμ (φ) : μ.ex φ = ∑ a, ∑ b, 2⁻¹ * expectation (M b) (ρ a) * φ (a, b) := by
    simp only [μ, Law.ex_bind, Law.ex_map, IsPOVM.ex_law, ex_unif_bool, Fintype.sum_bool]
    ring
  have total (a) : expectation (M true) (ρ a) + expectation (M false) (ρ a) = 1 := by
    rw [← (hρ a).re_trace, ← hM.sum_expectation, Fintype.sum_bool]
  have fair (a : Bool) : μ.pr (·.1 = a) = 2⁻¹ := by
    rw [Law.pr, hμ]; cases a <;> simp <;> linarith [total true, total false]
  have bound := holevo hρ hM μ (X := Prod.fst) (Y := Prod.snd) fun a b => by
    rw [fair, Law.pr, hμ]; cases a <;> cases b <;> simp
  have one : (μ.map Prod.fst).entropy = 1 := by
    simp only [Law.entropy_eq_sum, Law.mass_map, fair, Fintype.sum_bool, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    norm_num
  have wrong : (μ.pr fun p => p.2 ≠ p.1) = ∑ a, 2⁻¹ * expectation (M (!a)) (ρ a) := by rw [Law.pr, hμ]; simp
  have fano := (μ.fano_bit Prod.fst Prod.snd Fintype.card_bool fun b => b).trans
    (binaryEntropy_le_tangent (q := 1 / 3) (μ.pr_nonneg _) (μ.pr_le_one _) (by norm_num) (by norm_num))
  have three : Real.logb 2 3 ≤ 8 / 5 := by
    have := Real.logb_le_logb_of_le one_lt_two (by norm_num) (show (3 : ℝ) ^ 5 ≤ 2 ^ 8 by norm_num)
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two] at this
    push_cast at this
    linarith
  rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num, Real.logb_div two_ne_zero three_ne_zero, Real.logb_div one_ne_zero three_ne_zero,
    Real.logb_one, Real.logb_self_eq_one one_lt_two, wrong] at fano
  simp only [fair, Law.mutualInfo, one] at bound
  linarith

/-- Nayak's bound on random access codes, for the mean error over the positions. -/
theorem nayak_mean {ρ : (α → Bool) → Op ι} {M : α → Bool → Op ι} (hρ : ∀ x, IsDensity (ρ x)) (hM : ∀ i, IsPOVM (M i))
    (error : ∀ x, ∑ i, expectation (M i (!x i)) (ρ x) ≤ 3 / 8 * Fintype.card α) :
    Fintype.card α / 40 ≤ Real.logb 2 (Fintype.card ι) := by
  classical
  have average (T : Finset α) : ∀ x : α → Bool, ∃ μ : Law (α → Bool),
      (∀ i ∉ T, expectation (M i (!x i)) (averageState μ ρ) = μ.ex fun y => expectation (M i (!y i)) (ρ y)) ∧
      (μ.ex fun y => ∑ i ∈ T, (2 / 5 - expectation (M i (!y i)) (ρ y))) ≤ vonNeumannEntropy (averageState μ ρ) := by
    induction T using Finset.induction_on with
    | empty => exact fun x => ⟨.pure x, fun i _ => by simp, by simpa using vonNeumannEntropy_nonneg (hρ x)⟩
    | insert j T hj ih =>
      intro x
      choose μ same entropy using fun b => ih (Function.update x j b)
      have mix : averageState ((unif Bool).bind μ) ρ = ∑ b, (2⁻¹ : ℝ) • averageState (μ b) ρ := by
        simp [averageState_bind, averageState_eq_sum (unif Bool), mass_unif]
      refine ⟨(unif Bool).bind μ, fun i hi => ?_, ?_⟩
      · rw [Finset.mem_insert, not_or] at hi
        rw [averageState_bind, expectation_averageState]
        exact Law.ex_congr _ fun b => by simpa only [Function.update_of_ne hi.1] using same b i hi.2
      · have gain := entropy_gain (fun b => isDensity_averageState (μ b) hρ) (hM j)
        have read (b) := same b j hj
        simp only [Function.update_self] at read
        simp only [Fintype.sum_bool, read] at gain mix
        simp only [mix, Finset.sum_insert hj, Law.ex_bind, ex_unif_bool, Law.ex_add, Law.ex_sub, Law.ex_const]
        linarith [entropy true, entropy false]
  obtain ⟨μ, -, entropy⟩ := average Finset.univ fun _ => false
  refine le_trans (μ.const_le_ex fun y => ?_) (entropy.trans (vonNeumannEntropy_le_logb_card (isDensity_averageState μ hρ)))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [error y]

/-- The same for states that come with a classical label `c`, on which the way to read them may depend. -/
theorem nayak_labeled {K : Type} [Fintype K] {ι κ : K → Type} [∀ c, Fintype (ι c)] [∀ c, DecidableEq (ι c)] [∀ c, Fintype (κ c)]
    {V : α → ∀ c, Matrix (κ c) (ι c) ℂ} (hV : ∀ i c, IsIsometry (V i c)) (read : α → ∀ c, κ c → Bool) (c : (α → Bool) → K)
    {σ : ∀ x, Ket (ι (c x))} (hσ : ∀ x, IsState (σ x))
    (error : ∀ x, ∑ i, outcomeProb (V i (c x) *ᵥ σ x) (read i (c x) · = !x i) ≤ 3 / 8 * Fintype.card α) :
    Fintype.card α / 40 ≤ Real.logb 2 (Fintype.card (Σ c, ι c)) := by
  classical
  have prob {ι : K → Type} [∀ c, Fintype (ι c)] (c : K) (σ : Ket (ι c)) (E : (Σ c, ι c) → Prop) :
      outcomeProb (fun p : Σ c, ι c => Pi.single (M := fun c => Ket (ι c)) c σ p.1 p.2) E = outcomeProb σ fun z => E ⟨c, z⟩ := by
    rw [outcomeProb, Fintype.sum_sigma, Finset.sum_eq_single c (fun c' _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
    simp [outcomeProb]
  let ψ (x) : Ket (Σ c, ι c) := fun p => Pi.single (M := fun c => Ket (ι c)) (c x) (σ x) p.1 p.2
  have run (i x) : blockDiagonal' (V i) *ᵥ ψ x = fun p => Pi.single (M := fun c => Ket (κ c)) (c x) (V i (c x) *ᵥ σ x) p.1 p.2 := by
    ext ⟨c', z⟩
    rw [mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single c' (fun c'' _ ne => by simp [blockDiagonal'_apply_ne _ _ _ ne.symm])
      (by simp)]
    obtain rfl | ne := eq_or_ne c' (c x)
    · simp [ψ, mulVec, dotProduct]
    · simp [ψ, Pi.single_eq_of_ne ne]
  have iso (i) : IsIsometry (blockDiagonal' (V i)) := by
    rw [IsIsometry, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext (hV i))
  refine nayak_mean (ρ := fun x => ketbra (ψ x) (ψ x)) (fun x => IsState.isDensity ?_)
    (fun i => (isPOVM_proj fun p : Σ c, κ c => read i p.1 p.2).conj (iso i)) fun x => (error x).trans_eq' ?_
  · exact (outcomeProb_true _).symm.trans ((prob ..).trans ((outcomeProb_true _).trans (hσ x)))
  · simp only [← expectation_conj, conj_ketbra, expectation_proj_ketbra, run, prob]

/-- In particular for the advice of circuits, if the label tells the circuit, its inputs and how to read its output. -/
theorem nayak_circuits {G : Set QGate} (hG : ∀ g ∈ G, IsUnitary g.matrix) {K In Out : Type} [Fintype K] [Fintype In] [DecidableEq In]
    (C : K → CircuitAlgorithm G In Out) {s : ℕ} (small : ∀ c, (C c).size ≤ s) (input : α → K → In → Bool)
    (read : α → K → (Out → Bool) → Bool) (c : (α → Bool) → K) {σ : ∀ x, Ket (Fin (C (c x)).ancillas → Bool)}
    (hσ : ∀ x, IsState (σ x))
    (error : ∀ x, ∑ i, (C (c x)).probWithAdvice (σ x) (input i (c x)) (read i (c x) · = !x i) ≤ 3 / 8 * Fintype.card α)
    {E : ℕ} (few : Fintype.card K ≤ 2 ^ E) : Fintype.card α ≤ (E + s) * 40 := by
  have load {k : ℕ} (x : In → Bool) (σ : Ket (Fin k → Bool)) : basisMap (Sum.elim x) *ᵥ σ = inputState x σ := by
    ext z
    have iff (w) : z = Sum.elim x w ↔ z ∘ Sum.inl = x ∧ z ∘ Sum.inr = w :=
      ⟨fun e => e ▸ ⟨rfl, rfl⟩, fun ⟨e, e'⟩ => e ▸ e' ▸ (Sum.elim_comp_inl_inr z).symm⟩
    simp [mulVec, dotProduct, basisMap_apply, inputState, ket_apply, iff, ite_and]
  have bound := nayak_labeled (V := fun i c => (C c).circuit.op * basisMap (Sum.elim (input i c)))
    (fun i c => IsIsometry.mul ((C c).circuit.isUnitary_op hG) (isIsometry_basisMap fun _ _ e => funext fun j => congrFun e (.inr j)))
    (fun i c z => read i c (z ∘ (C c).output)) c hσ fun x => by simp only [← mulVec_mulVec, load]; exact error x
  have count : Fintype.card (Σ c, Fin (C c).ancillas → Bool) ≤ 2 ^ (E + s) := by
    rw [Fintype.card_sigma, pow_add]
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ s) fun c _ => ?_).trans (Nat.mul_le_mul_right _ few)
    simpa using Nat.pow_le_pow_right two_pos ((Nat.le_add_left ..).trans (small c))
  have := bound.trans ((Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨⟨c fun _ => true, default⟩⟩))).2
    (show _ ≤ (2 : ℝ) ^ ((E + s : ℕ) : ℝ) by exact_mod_cast count))
  exact_mod_cast (div_le_iff₀ (by norm_num)).1 this

end Advice

/-! ## Few circuits -/

/-- A circuit of size `s` is described by its number of ancillas, its gates with their qubits, and its output qubits. -/
theorem exists_circuit_code {G : Set QGate} {a : ℕ} (arity : ∀ g ∈ G, g.arity ≤ a) (In Out : Type) (s : ℕ) :
    ∃ code : {C : CircuitAlgorithm G In Out // C.size ≤ s} →
      Fin (s + 1) × (Fin s → Option (G × (Fin a → Option (In ⊕ Fin s)))) × (Out → In ⊕ Fin s), code.Injective := by
  let wire {k : ℕ} (le : k ≤ s) : In ⊕ Fin k → In ⊕ Fin s := Sum.map id (Fin.castLE le)
  have wire_inj {k : ℕ} (le : k ≤ s) : (wire le).Injective := Function.injective_id.sumMap (Fin.castLE_injective le)
  let gate {k : ℕ} (le : k ≤ s) (g : PlacedGate G (In ⊕ Fin k)) : G × (Fin a → Option (In ⊕ Fin s)) :=
    (⟨g.gate, g.mem⟩, fun i => if h : i.val < g.gate.arity then some (wire le (g.wires ⟨i, h⟩)) else none)
  have gate_inj {k : ℕ} (le : k ≤ s) : (gate le).Injective := by
    rintro ⟨g, mem, w⟩ ⟨g', mem', w'⟩ e
    obtain rfl : g = g' := congrArg (·.1.1) e
    obtain rfl : w = w' := DFunLike.ext _ _ fun i => wire_inj le <| by
      simpa [gate] using congrFun (congrArg Prod.snd e) (i.castLE (arity g mem))
    rfl
  have few (C : {C : CircuitAlgorithm G In Out // C.size ≤ s}) : C.1.ancillas ≤ s := (Nat.le_add_left ..).trans C.2
  refine ⟨fun C => (⟨_, Nat.lt_succ_of_le (few C)⟩, fun i => C.1.circuit[i.val]?.map (gate (few C)), wire (few C) ∘ C.1.output), ?_⟩
  rintro ⟨⟨k, C, out⟩, h⟩ ⟨⟨k', C', out'⟩, h'⟩ e
  obtain rfl : k = k' := congrArg (·.1.val) e
  obtain rfl : out = out' := DFunLike.coe_injective ((wire_inj _).comp_left (congrArg (·.2.2) e))
  obtain rfl : C = C' := List.ext_getElem? fun i => by
    by_cases lt : i < s
    · exact Option.map_injective (gate_inj _) (congrFun (congrArg (·.2.1) e) ⟨i, lt⟩)
    · simp only [CircuitAlgorithm.size] at h h'
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  rfl

/-- The symmetric group acts on itself, and `name` says how its elements are written. -/
def regular {p : ∀ n, Str (n * n) → Prop} (name : ∀ n, Perm (Fin n) ≃ {x // p n x}) : Action where
  length n := n * n
  IsObject := p
  relabel n :=
    { smul g x := name n (g * (name n).symm x)
      one_smul x := show name n (1 * _) = x by simp
      mul_smul g h x := show name n (g * h * _) = name n (g * (name n).symm (name n (h * _))) by simp [mul_assoc] }

theorem few_circuits (γ a : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ E, 80 * (E + 1 + 8 ^ n) < n.factorial ∧ n.factorial * ((8 ^ n + 1) *
    ((γ * (n * n + n * n + 8 ^ n + 1) ^ a + 1) ^ 8 ^ n * (n * n + n * n + 8 ^ n) ^ (n * Nat.clog 2 n))) ≤ 2 ^ E := by
  filter_upwards [Nat.eventually_mul_pow_lt_factorial_sub (80 * (4 * a + 16 + 2)) 16 0, eventually_gt_atTop γ] with n large lt
  have two : n < 2 ^ n := Nat.lt_two_pow_self
  have four : n * n < 4 ^ n := (Nat.mul_lt_mul'' two two).trans_eq (mul_pow 2 2 n).symm
  have pow (b c : ℕ) (h : 2 * b ≤ c) : 2 * b ^ n ≤ c ^ n :=
    (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)).trans ((mul_pow ..).symm.trans_le (Nat.pow_le_pow_left h n))
  have := pow 2 4 le_rfl
  have := pow 4 8 le_rfl
  have := pow 8 16 le_rfl
  have log : n * Nat.clog 2 n ≤ n * n := Nat.mul_le_mul_left n (Nat.clog_le_of_le_pow two.le)
  refine ⟨(4 * a + 16) * 16 ^ n, by rw [mul_assoc, add_mul, Nat.sub_zero] at large; omega, ?_⟩
  calc _ ≤ (16 ^ n) ^ n * (16 ^ n * ((16 ^ n * (16 ^ n) ^ a) ^ 8 ^ n * (16 ^ n) ^ (n * n))) := by
        refine Nat.mul_le_mul (n.factorial_le_pow.trans (Nat.pow_le_pow_left (by omega) n)) (Nat.mul_le_mul (by omega)
          (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ _) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) log))))
        calc _ ≤ γ * (16 ^ n) ^ a + (16 ^ n) ^ a :=
              Nat.add_le_add (Nat.mul_le_mul_left γ (Nat.pow_le_pow_left (by omega) a)) (Nat.one_le_pow _ _ (by omega))
          _ ≤ _ := (add_one_mul ..).symm.trans_le (Nat.mul_le_mul_right _ (by omega))
    _ = 2 ^ (4 * n * (n + 1 + (a + 1) * 8 ^ n + n * n)) := by
        rw [pow_mul 2 (4 * n), pow_mul 2 4 n, show (2 : ℕ) ^ 4 = 16 from rfl]
        generalize 16 ^ n = b
        ring
    _ ≤ _ := Nat.pow_le_pow_right two_pos <|
        calc _ ≤ 4 * 2 ^ n * ((a + 4) * 8 ^ n) := Nat.mul_le_mul (by omega) (by rw [add_mul, add_mul]; omega)
          _ = _ := by rw [show 16 ^ n = 2 ^ n * 8 ^ n from mul_pow 2 8 n]; ring

/-! ## A hard object -/

/-- If circuits fail on more than a third of the relabelings of one object, then that object is hard. -/
theorem WeaklyOneWay.hard {A : Action} {Q : QuantumModel} {n : ℕ} {x : A.Object n} {S p : ℝ} (h : WeaklyOneWay Q (.pure x) S p)
    (often : 1 / 3 < p) : Hard Q x S :=
  fun ⟨solver, size, solves⟩ => by linarith [((unif _).const_le_ex solves).trans (h solver size)]

/-- **Hard objects exist if the action need not be efficient.** The permutations are paired, and one bit for each pair says how
its two members are named. A circuit of size `8 ^ n` and its advice are too small to hold these bits. So the assumptions can hold
at exponential size, and `AtMostExponential` needs efficiency. -/
theorem exists_hard (Q : QuantumModel) : ∃ A : Action, (∀ n, A.length n = n * n) ∧
    ∀ᶠ n : ℕ in atTop, ∃ x : A.Object n, Hard Q x (8 ^ n) ∧ WeaklyOneWay Q (.pure x) (8 ^ n) (3 / 8) := by
  classical
  have write (n : ℕ) : Nonempty (Perm (Fin n) ↪ Str (n * n)) := Function.Embedding.nonempty_of_card_le <| by
    simp only [Fintype.card_perm, Fintype.card_fin, Fintype.card_fun, ZMod.card, pow_mul]
    exact n.factorial_le_pow.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  let first (n : ℕ) := Equiv.ofInjective _ (write n).some.injective
  let Solved (n : ℕ) (name : Perm (Fin n) ≃ (regular first).Object n) : Prop :=
    ∃ solver : Solver (regular first) n, Q.Computes solver (8 ^ n) ∧ 5 / 8 ≤ (unif _).ex fun g => (solver (name 1, name g)).mass g
  obtain ⟨a, arity⟩ := (Q.isGateSet.finite.image QGate.arity).bddAbove
  have unsolved : ∀ᶠ n : ℕ in atTop, ∃ name, ¬Solved n name := by
    filter_upwards [few_circuits (Nat.card Q.gates) a, eventually_ge_atTop 2] with n ⟨E, large, few⟩ two
    by_contra! solved
    let X := (regular first).Object n
    obtain ⟨m, hm⟩ : 2 ∣ n.factorial := Nat.dvd_factorial two_pos two
    have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have pairs : Bool × Fin m ≃ Perm (Fin n) := Fintype.equivOfCardEq (by simp [Fintype.card_perm, hm])
    let object : Bool × Fin m ≃ X := pairs.trans (first n)
    let flip (f : Fin m → Bool) : Perm (Bool × Fin m) :=
      Function.Involutive.toPerm (fun p => (xor p.1 (f p.2), p.2)) fun p => by simp
    let name (f : Fin m → Bool) : Perm (Fin n) ≃ X := (pairs.symm.trans (flip f).symm).trans object
    choose solver computes solves using fun f => solved (name f)
    have circuit (f) : HasQCirc Q.gates Q.advice (solver f) (8 ^ n) :=
      (computes f).elim fun s h => h.2.mono (by exact_mod_cast h.1)
    choose g hg eq using fun f => hasQCirc_iff.1 (circuit f)
    choose C σ size allowed runs using hg
    -- It is enough to look at one object of each pair.
    have half (f) : ∃ t, 5 / 8 ≤ (unif (Fin m)).ex fun i => (solver f (name f 1, object (t, i))).mass (pairs (xor t (f i), i)) := by
      have := (solves f).trans_eq ((ex_unif_equiv ((flip f).trans pairs) _).symm.trans (ex_unif_pair _))
      obtain ⟨t, le⟩ := Law.exists_ex_le _ _
      refine ⟨t, (this.trans le).trans_eq (Law.ex_congr _ fun i => ?_)⟩
      simp only [name, trans_apply, symm_apply_apply]
      rfl
    choose side often using half
    obtain ⟨code, inj⟩ := exists_circuit_code (fun g mem => arity ⟨g, mem, rfl⟩) (Idx (X × X)) (Idx (Perm (Fin n))) (8 ^ n)
    have : Finite Q.gates := Q.isGateSet.finite
    have : Finite X := .of_equiv _ (first n)
    have := Finite.of_injective _ inj
    let K := X × {C : CircuitAlgorithm Q.gates (Idx (X × X)) (Idx (Perm (Fin n))) // C.size ≤ 8 ^ n} × Bool
    have := Fintype.ofFinite K
    have objects : Nat.card X = n.factorial := (Nat.card_congr (first n)).symm.trans (by simp [Fintype.card_perm])
    have inputs : Nat.card (Idx (X × X)) = n * n + n * n := len_prod.trans (congrArg₂ _ (Nat.card_fin _) (Nat.card_fin _))
    have outputs : Nat.card (Idx (Perm (Fin n))) = n * Nat.clog 2 n := (len_fun (ι := Fin n) (α := Fin n)).trans (by simp)
    have circuits := Nat.card_le_card_of_injective _ inj
    simp only [Nat.card_prod, Nat.card_fun, Finite.card_option, Nat.card_sum, inputs, outputs, Nat.card_fin] at circuits
    have labels : Fintype.card K ≤ 2 ^ (E + 1) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_prod, objects, ← mul_assoc]
      exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ circuits).trans few) (by simp)
    have wrong (f i) : (C f).probWithAdvice (σ f) (toBools (name f 1, object (side f, i)))
        (fun z => decide (z = toBools (pairs (!side f, i))) = !f i) ≤
        1 - (solver f (name f 1, object (side f, i))).mass (pairs (xor (side f) (f i), i)) := by
      rw [← Law.mass_map_of_injective _ Quantum.toBools_injective, ← eq, Law.mass, ← Law.pr_not, ← runs]
      refine Law.pr_mono _ fun z h right => ?_
      rw [right] at h
      cases hf : f i <;> cases hs : side f <;> simp [hf, hs, Quantum.toBools_injective.eq_iff] at h
    have bound := nayak_circuits Q.isGateSet.isUnitary (fun c : K => c.2.1.1) (fun c => c.2.1.2)
      (fun i c => toBools (c.1, object (c.2.2, i))) (fun i c z => decide (z = toBools (pairs (!c.2.2, i))))
      (fun f => (name f 1, ⟨C f, size f⟩, side f)) (fun f => (Advice.allows_iff.1 (allowed f)).1) (fun f => by
        refine (Finset.sum_le_sum fun i _ => wrong f i).trans ?_
        rw [sum_eq_card_mul_ex_unif, Law.ex_sub, Law.ex_const, mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith [often f]) (Nat.cast_nonneg _)) labels
    rw [Fintype.card_fin] at bound
    omega
  have pick (n : ℕ) : ∃ name, (∃ name, ¬Solved n name) → ¬Solved n name := by
    by_cases h : ∃ name, ¬Solved n name
    exacts [h.imp fun _ h _ => h, ⟨first n, fun h' => (h h').elim⟩]
  choose name hard using pick
  refine ⟨regular name, fun _ => rfl, unsolved.mono fun n h => ?_⟩
  let x : (regular name).Object n := name n 1
  have act (k : Perm (Fin n)) : k • x = name n k := show name n (k * (name n).symm (name n 1)) = _ by simp
  have finds (solver : Solver (regular name) n) (g) : success solver x (g • x) = (solver (name n 1, name n g)).mass g := by
    simp only [success, act]
    exact Law.pr_congr _ fun k => (name n).injective.eq_iff
  have weak : WeaklyOneWay Q (.pure x) (8 ^ n) (3 / 8) := fun solver size =>
    (((unif _).ex_congr (finds solver)).trans_lt (not_le.1 fun le => hard n h ⟨solver, size, le⟩)).le.trans_eq (by norm_num)
  exact ⟨x, weak.hard (by norm_num), weak⟩

end SymmetricActions
