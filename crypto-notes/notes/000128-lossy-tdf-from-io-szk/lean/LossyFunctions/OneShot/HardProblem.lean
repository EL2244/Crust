import LossyFunctions.Cycle.WorstCase
import LossyFunctions.Setting.Passage
import LossyFunctions.OneShot.Definitions
import Shared.Quantum.Circuits.Indist
import Shared.Quantum.Entropy.Holevo

/-!
# Some problem is hard for quantum circuits

There are few circuits over a finite set of gates, and each solves few problems, even with the best advice. By Nayak's
bound it shatters no set of instances that is much larger than its advice, and the Sauer-Shelah lemma turns this into a
count.
-/

noncomputable section
namespace LossyFunctions
open Complexity Cryptography Filter Matrix Shared Shared.Quantum Finset

variable {G : Set QGate} {In P : Type} [Fintype In] [DecidableEq In] [Fintype P] [DecidableEq P]

open Classical in
/-- The sets of points `p x` that the circuit recognizes with some advice. -/
def recognized (A : CircuitAlgorithm G In Unit) (p : P → In → Bool) : Finset (Finset P) :=
  univ.filter fun t => ∃ σ, IsState σ ∧ ∀ x, 2 / 3 ≤ A.probWithAdvice σ (p x) fun o => o () = decide (x ∈ t)

/-- On a fixed input, a circuit is a measurement of its advice. -/
theorem exists_povm_on_advice (hG : UnitaryGates G) (A : CircuitAlgorithm G In Unit) (x : In → Bool) :
    ∃ M : Bool → Op (Fin A.ancillas → Bool),
      IsPOVM M ∧ ∀ b ψ, expectation (M b) (ketbra ψ ψ) = A.probWithAdvice ψ x fun o => o () = b := by
  have isometry := IsIsometry.mul (A.circuit.isUnitary_op hG)
    (isIsometry_basisMap (f := Sum.elim x) fun a b e => funext fun j => congrFun e (.inr j))
  have prepare (ψ : Ket (Fin A.ancillas → Bool)) : basisMap (Sum.elim x) *ᵥ ψ = inputState x ψ := funext fun y => by
    have split (a) : y = Sum.elim x a ↔ y ∘ Sum.inl = x ∧ a = y ∘ Sum.inr :=
      ⟨fun e => e ▸ ⟨rfl, rfl⟩, fun e => e.1 ▸ e.2 ▸ (Sum.elim_comp_inl_inr y).symm⟩
    by_cases e : y ∘ Sum.inl = x <;> simp [basisMap, mulVec, dotProduct, inputState, ket_apply, split, e]
  refine ⟨_, (isPOVM_proj fun y => y (A.output ())).conj isometry, fun b ψ => ?_⟩
  rw [← expectation_conj, mul_ketbra, ketbra_mul, conjTranspose_conjTranspose, expectation_proj_ketbra, ← mulVec_mulVec,
    prepare]
  rfl

theorem card_le_of_any_answers (hG : UnitaryGates G) {A : CircuitAlgorithm G In Unit} {p : P → In → Bool}
    (h : ∀ z : P → Bool, ∃ σ, IsState σ ∧ ∀ i, 2 / 3 ≤ A.probWithAdvice σ (p i) fun o => o () = z i) :
    Fintype.card P * (1 - binaryEntropy (1 / 3)) ≤ A.ancillas := by
  choose σ hσ right using h
  choose M hM same using fun i => exists_povm_on_advice hG A (p i)
  have error (z i) : expectation (M i (!z i)) (ketbra (σ z) (σ z)) ≤ 1 / 3 := by
    have total := (hM i).sum_expectation (ketbra (σ z) (σ z))
    have := (same i (z i) (σ z)).ge.trans' (right z i)
    rw [(hσ z).isDensity.re_trace, Fintype.sum_bool] at total
    cases e : z i <;> simp only [e, Bool.not_true, Bool.not_false] at this ⊢ <;> linarith
  have bound := nayak (fun z => (hσ z).isDensity) hM (by norm_num) error
  simpa using bound

theorem card_le_of_shatters (hG : UnitaryGates G) {A : CircuitAlgorithm G In Unit} {p : P → In → Bool} {U : Finset P}
    (h : (recognized A p).Shatters U) : U.card * (1 - binaryEntropy (1 / 3)) ≤ A.ancillas := by
  classical
  rw [← Fintype.card_coe]
  refine card_le_of_any_answers hG (p := fun i : U => p i) fun z => ?_
  obtain ⟨t, mem, e⟩ := h (t := U.filter fun x => ∃ hx : x ∈ U, z ⟨x, hx⟩ = true) (filter_subset _ _)
  obtain ⟨σ, hσ, right⟩ := (mem_filter.1 mem).2
  refine ⟨σ, hσ, fun i => ?_⟩
  have : decide (i.1 ∈ t) = z i := Bool.eq_iff_iff.2 (by simpa using Finset.ext_iff.1 e i)
  rw [← this]
  exact right i

theorem exists_card_recognized_le : ∃ K : ℕ, ∀ {G : Set QGate} {In : Type} [Fintype In] [DecidableEq In] {n : ℕ}, UnitaryGates G →
    ∀ (A : CircuitAlgorithm G In Unit) (p : (Fin n → Bool) → In → Bool),
      (recognized A p).card ≤ 2 ^ ((n + 1) * (K * A.ancillas)) := by
  have pos : 0 < 1 - binaryEntropy (1 / 3) := sub_pos.2 (binaryEntropy_lt_one (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / (1 - binaryEntropy (1 / 3)))
  refine ⟨K, fun {G In} _ _ n hG A p => ?_⟩
  have dimension : (recognized A p).vcDim ≤ K * A.ancillas := Finset.sup_le fun U hU => by
    have := card_le_of_shatters hG (mem_shatterer.1 hU)
    rw [← le_div_iff₀ pos, div_eq_mul_one_div, mul_comm] at this
    exact_mod_cast this.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))
  refine (card_le_card_shatterer _).trans (card_shatterer_le_sum_vcDim.trans ?_)
  refine (sum_le_card_nsmul _ _ ((2 ^ n) ^ (K * A.ancillas)) fun k hk => (Nat.choose_le_pow _ _).trans ?_).trans ?_
  · simpa using Nat.pow_le_pow_right (Nat.two_pow_pos n) ((mem_Iic.1 hk).trans dimension)
  · rw [Nat.card_Iic, smul_eq_mul, ← pow_mul, add_mul n, one_mul, pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ ((Nat.succ_le_succ dimension).trans Nat.lt_two_pow_self)

/-- There are few circuits of size `S`. -/
theorem exists_few_circuits (finite : G.Finite) : ∃ g : ℕ, ∀ (In : Type) [Fintype In] (S : ℕ),
    ∃ all : Finset (CircuitAlgorithm G In Unit), all.card ≤ 2 ^ (2 * S + (S + 1) * g * (Fintype.card In + S + 1)) ∧
      ∀ A, A ∈ all ↔ A.size ≤ S := by
  classical
  have := finite.fintype
  obtain ⟨k, arity⟩ := (finite.image QGate.arity).bddAbove
  refine ⟨Fintype.card G + k + 1, fun In _ S => ?_⟩
  let place {ι : Type} (x : Σ g : G, Fin g.1.arity ↪ ι) : PlacedGate G ι := ⟨x.1.1, x.1.2, x.2⟩
  let q := Fintype.card In + S + 1
  let candidates := (range (S + 1)).biUnion fun a => (range (S + 1)).biUnion fun l =>
    univ.image fun c : (Fin l → Σ g : G, Fin g.1.arity ↪ In ⊕ Fin a) × (Unit ↪ In ⊕ Fin a) =>
      (⟨a, List.ofFn fun j => place (c.1 j), c.2⟩ : CircuitAlgorithm G In Unit)
  refine ⟨candidates.filter (·.size ≤ S), (card_filter_le _ _).trans ?_, fun A => ⟨fun h => (mem_filter.1 h).2, fun h => ?_⟩⟩
  · have one (a) (ha : a ∈ range (S + 1)) (m) : Fintype.card (Fin m ↪ In ⊕ Fin a) ≤ 2 ^ (m * q) := by
      rw [Fintype.card_embedding_eq, mul_comm, pow_mul, Fintype.card_fin]
      refine (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (le_trans ?_ (Nat.lt_two_pow_self (n := q)).le) _)
      have := mem_range.1 ha
      simp [q]
      omega
    have gate (a) (ha : a ∈ range (S + 1)) : Fintype.card (Σ g : G, Fin g.1.arity ↪ In ⊕ Fin a) ≤ 2 ^ ((Fintype.card G + k) * q) := by
      rw [Fintype.card_sigma, add_mul, pow_add]
      refine (sum_le_card_nsmul _ _ (2 ^ (k * q)) fun g _ => (one a ha _).trans
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (arity ⟨_, g.2, rfl⟩)))).trans (Nat.mul_le_mul_right _ ?_)
      exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    refine (card_biUnion_le_card_mul _ _ _ fun a ha => card_biUnion_le_card_mul _ _
      (2 ^ ((S + 1) * (Fintype.card G + k + 1) * q)) fun l hl => card_image_le.trans ?_).trans ?_
    · rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_congr (Equiv.embeddingCongr (Equiv.ofUnique Unit (Fin 1)) (.refl _))]
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left (gate a ha) l) (one a ha 1)).trans ?_
      rw [← pow_mul, ← pow_add]
      have := mem_range.1 hl
      exact Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left ((Fintype.card G + k) * q) this.le])
    · rw [card_range, two_mul, pow_add, pow_add, mul_assoc (2 ^ S)]
      exact Nat.mul_le_mul Nat.lt_two_pow_self (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)
  · obtain ⟨a, C, out⟩ := A
    have size : C.length + a ≤ S := h
    refine mem_filter.2 ⟨mem_biUnion.2 ⟨a, mem_range.2 (by omega), mem_biUnion.2 ⟨C.length, mem_range.2 (by omega),
      mem_image.2 ⟨(fun j => ⟨⟨_, (C.get j).mem⟩, (C.get j).wires⟩, out), mem_univ _, ?_⟩⟩⟩, h⟩
    exact congrArg (CircuitAlgorithm.mk a · out) (List.ofFn_get C)

/-- For every finite set of gates, and either kind of advice, some problem is hard in the worst case. -/
theorem QuantumModel.exists_hard_problem (M : QuantumModel) (finite : M.gates.Finite) :
    ∃ A : PromiseProblem (List Bool), M.HardInWorstCase A := by
  classical
  let Solved (n S : ℕ) (T : Finset (Fin n → Bool)) : Prop := ∃ t ≤ S, ∃ D : Str t → Law Bool, M.Runs D S ∧
    ∀ x, 2 / 3 ≤ (D (input t (List.ofFn x))).pr (· = decide (x ∈ T))
  have unsolved (c : ℕ) : ∀ᶠ n in atTop, ∃ T, ¬ Solved n (n ^ c) T := by
    obtain ⟨K, few⟩ := exists_card_recognized_le
    obtain ⟨g, circuits⟩ := exists_few_circuits finite
    obtain ⟨d, bound⟩ := polyBounded_iff_eventually.1 (by fun_prop : PolyBounded fun n =>
      n ^ c + ((2 * n ^ c + (n ^ c + 1) * g * (n ^ c + n ^ c + 1)) + (n + 1) * (K * n ^ c)) + 1)
    filter_upwards [bound, eventually_pow_le_two_pow d] with n bound small
    by_contra! solved
    let _ (t) := Fintype.ofFinite (Idx (Str t))
    choose all card mem using fun t => circuits (Idx (Str t)) (n ^ c)
    have cover : (univ : Finset (Finset (Fin n → Bool))) ⊆ (range (n ^ c + 1)).biUnion fun t => (all t).biUnion fun A =>
        recognized A fun x => toBools (input t (List.ofFn x)) := fun T _ => by
      obtain ⟨t, le, D, runs, right⟩ := solved T
      obtain ⟨f, ⟨A, σ, size, allowed, prob⟩, same⟩ := hasQCirc_iff.1 runs
      refine mem_biUnion.2 ⟨t, mem_range.2 (by omega), mem_biUnion.2 ⟨A, (mem t A).2 size,
        mem_filter.2 ⟨mem_univ _, σ, (Advice.allows_iff.1 allowed).1, fun x => ?_⟩⟩⟩
      rw [← prob, same, Law.pr_map]
      exact (right x).trans (Law.pr_mono _ fun b e => by rw [← e]; cases b <;> rfl)
    have count := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ fun t ht =>
      (card_biUnion_le_card_mul _ _ (2 ^ ((n + 1) * (K * n ^ c))) fun A hA => (few M.unitary A _).trans
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          ((Nat.le_add_left _ _).trans ((mem t A).1 hA)))))).trans (Nat.mul_le_mul_right _ ((card t).trans
        (Nat.pow_le_pow_right two_pos (show _ ≤ 2 * n ^ c + (n ^ c + 1) * g * (n ^ c + n ^ c + 1) by
          have : Fintype.card (Idx (Str t)) = t := Fintype.card_eq_nat_card.trans (by simp : len (Str t) = t)
          have := mem_range.1 ht
          gcongr
          omega)))))
    rw [card_range, card_univ, Fintype.card_finset, ← pow_add] at count
    have := count.trans (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)
    rw [← pow_add, Nat.pow_le_pow_iff_right one_lt_two] at this
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    omega
  have hardest (n) : ∃ T, ∀ S, Solved n S T → ∀ T', Solved n S T' := by
    by_cases all : ∀ T, ∃ S, Solved n S T
    · obtain ⟨T, max⟩ := Finite.exists_max fun T => Nat.find (all T)
      refine ⟨T, fun S h T' => ?_⟩
      obtain ⟨t, le, D, runs, right⟩ := Nat.find_spec (all T')
      have less := (max T').trans (Nat.find_min' _ h)
      exact ⟨t, le.trans less, D, HasQCirc.mono runs less, right⟩
    · obtain ⟨T, never⟩ := not_forall.1 all
      exact ⟨T, fun S h => absurd ⟨S, h⟩ never⟩
  choose T hardest using hardest
  let A : PromiseProblem (List Bool) := .ofSet {w | ∃ n, ∃ x ∈ T n, List.ofFn x = w}
  have yes {n} (x : Fin n → Bool) : List.ofFn x ∈ A.yes ↔ x ∈ T n :=
    ⟨fun ⟨_, _, mem, e⟩ => by cases List.ofFn_inj'.1 e; exact mem, fun h => ⟨n, x, h, rfl⟩⟩
  let Solves (s S : ℕ) : Prop := ∃ t, s ≤ t ∧ t ≤ S ∧ ∃ D : Str t → Law Bool, M.Runs D S ∧ ∀ a, codeLength a ≤ t →
    2 / 3 ≤ (D (input t a)).pr fun answer => (a ∈ A.yes → answer = true) ∧ (a ∈ A.no → answer = false)
  have hard := hard_of_sizes (Solves := Solves) (s := fun n => 4 * n + 1) (fun ⟨t, low, high, D, runs, right⟩ le le' =>
    ⟨t, le.trans low, high.trans le', D, HasQCirc.mono runs le', right⟩) (by fun_prop) fun c =>
      (unsolved c).mono fun n ⟨T', fails⟩ ⟨t, low, high, D, runs, right⟩ => fails (hardest n _ ⟨t, high, D, runs, fun x => by
        have short : codeLength (List.ofFn x) ≤ 4 * n + 1 :=
          (codeLength_eq _).trans_le ((Tree.size_ofBits_le _).trans (by simp))
        refine (right _ (short.trans low)).trans (Law.pr_mono _ fun b h => ?_)
        by_cases mem : x ∈ T n
        · simp [mem, h.1 ((yes x).2 mem)]
        · simp [mem, h.2 (mt (yes x).1 mem)]⟩ T')
  refine ⟨A, fun c => ?_⟩
  filter_upwards [eventually_gt_atTop 0, hard (c + 1)] with t pos hard D runs
  by_contra right
  exact hard ⟨t, le_rfl, Nat.le_self_pow c.succ_ne_zero t, D, HasQCirc.mono runs (Nat.pow_le_pow_right pos c.le_succ),
    fun a short => not_lt.1 fun wrong => right ⟨a, short, wrong⟩⟩

end LossyFunctions
