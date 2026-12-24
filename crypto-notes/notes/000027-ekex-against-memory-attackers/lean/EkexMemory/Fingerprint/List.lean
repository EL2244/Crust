import EkexMemory.Fingerprint.Repeat

/-! # Finding a set: the collision search

Store the fingerprints of `L` images of the first code, from different cosets. Then search among the images of the second code for one
whose fingerprint is on the list. Eve prepares one fingerprint in each trial, and swap tests compare it with the whole list. -/

noncomputable section
namespace EkexMemory
open Matrix Complexity Shared.Quantum Assertion
open Equiv (Perm)
variable [Model] {Γ G Q X : Type} [Group Γ] [Group G] [Group Q] [Register Γ] [Register G] [Register Q] [Register X]
  {k r s L : ℕ} {P R C ε ε' η A a I : ℝ} {good : Oracle → X → Prop}

/-- **A comparison** of `k` targets with `r` references, at `C` gates. If the targets are an image of the references under `q`, it says so and
finds `q`, up to the error `ε`. If they hold values from different orbits, in whatever state, it says no, up to the error `η`. -/
def HasComparison (σ : Q →* Perm X) (k r : ℕ) (C ε η : ℝ) : Prop :=
  ∃ p : Program ((Fin k → X) × (Fin r → X)) (Bool × Q), p.cost ≤ C ∧ ∀ H,
    (∀ φ q, IsFree σ φ → p.Sends H ε (copies k (state (moved (σ q) φ)) ⊠ copies r (state φ)) (value (true, q))) ∧
    ∀ E : X → Prop, (∀ q Y, E Y → E (σ q Y)) → p.Sends H η (copies k (among E) ⊠ copies r (among (¬E ·))) (value (false, 1))

/-- A state inverter proposes an order, and a swap test on further copies confirms it. -/
theorem HasStateInverter.comparison {σ : Q →* Perm X} (inverter : HasStateInverter σ k r P R ε) (acts : Acts a σ) (pos : 0 < s) (w : ℕ) :
    HasComparison σ (k + s) (r + s * w) (P + R + s * a + testCost s w (len X) + 2 ^ 10 * (len Q + 1)) ε (testError s w) := by
  obtain ⟨S, _, pre, run, hP, hR, inverter⟩ := inverter
  obtain ⟨test, cost, tests⟩ := swap_test X pos w
  have report : Computes (2 ^ 10 * (len Q + 1)) fun y : Bool × Q => if y.1 then y else (false, 1) :=
    ⟨_, (HasCirc.ite ((IsProj.id.fst.bit (() : Idx Bool)).hasCirc (s := 0)) (IsProj.id.hasCirc (s := 0))
      ((IsProj.const ((false, 1) : Bool × Q)).hasCirc (s := 0))).congr fun ⟨b, _⟩ => by cases b <;> rfl, by
        simp only [len_prod, len_bool]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (len Q)]⟩
  apply Program.exists_of
  · refine fun H => ⟨fun φ q free => ?_, fun E invariant => ?_⟩
    · obtain ⟨ψ, -, stores, finds⟩ := inverter H φ free
      have undo := acts.sends_undo (H := H) s q (φ := moved (σ q) φ) (ψ := φ) (by rw [moved_moved, inv_mul_cancel, map_one, moved_one])
      have report : ((Program.of report.runs).andThen (.keep .second)).Sends H (0 + 0) (value true ⊠ value q) (value (true, q)) :=
        ((report.sends (true, q)).andThen (.keep Split.takes_second)).pre (value_pair _ _).ge
      steps [sends_cut k s (state (moved (σ q) φ)), sends_cut r (s * w) (state φ), stores, finds q, undo, (tests H).1 φ, report]
      simp
    · have undo : (Program.of (acts.onEach s).inverse).Sends H 0 (anything ⊠ copies s (among E)) (anything ⊠ copies s (among E)) := by
        simp only [copies, ← among_true, all_among, among_and]
        refine Program.sends_of _ fun ψ hψ => holds_among.2 fun y outside => ?_
        rw [controlled_mulVec, basisMap_equiv_mulVec]
        exact holds_among.1 hψ _ fun inside => outside ⟨True.intro, fun i => (σ y.1⁻¹).apply_symm_apply (y.2 i) ▸ invariant y.1⁻¹ _ (inside.2 i)⟩
      have rejects := (tests H).2 (among E) (among (¬E ·)) ((proj_mul_proj _ _).trans (by simp [proj]))
      have report : ((Program.of report.runs).andThen (.keep .second)).Sends H (0 + 0) (value false ⊠ (anything : Assertion Q))
          (value (false, 1)) := by
        refine .andThen ?_ (.keep (Split.takes_second (P := among fun _ => True)))
        simp only [value, ← among_true, among_and]
        exact Program.sends_among _ fun y no => by simp [no.1]
      steps [sends_cut k s (among E), sends_cut r (s * w) (among (¬E ·)), pre.sends_anything H (copies r (among (¬E ·))),
        run.sends_anything H (anything ⊠ copies k (among E)), undo, rejects, report]
      simp
  · count_gates; linarith

/-- The error of one trial that meets a good entry of the list. -/
def trialError (k r L : ℕ) (ε ε' η : ℝ) : ℝ := 2 * √k * ε + 2 * √((2 * √r * ε + ε') ^ 2 + L * η ^ 2) + ε

variable {σ : G × Q →* Perm X}

/-- **One trial.** Given a list for codes `Y j` in different orbits, and a code in one of these orbits, it finds out which, and the
group element. The labels `d j` name the entries, and `recover` computes `Y j` again from its label. -/
theorem look_up {D : Type} [Register D] (inverter : HasInverter (firstFactor σ) P R (errorOn good ε))
    (comparison : HasComparison (secondFactor σ) k r C ε' η) (invariant : ∀ H Y h, good H Y → good H (σ h Y))
    (free : ∀ Y, Function.Injective (σ · Y)) (action : FreeAction A (firstFactor σ)) (d : Fin L → D) {entry : D → X → X}
    (write : Computes (L * A) fun Y j => entry (d j) Y) (recover : Computes A fun x : (D × Q) × X => secondFactor σ x.1.2 (entry x.1.1 x.2)) :
    ∃ (S : Type) (_ : Register S) (pre : Program X S) (run : Program (S × X) (D × G × Q)),
      pre.cost ≤ L * (P + r * (2 * R + 5 * A) + A) ∧
      run.cost ≤ P + k * (2 * R + 5 * A) + R + 4 * A + L * (2 * C + 2 ^ 10 * (len D + len Q + 1)) ∧
      ∀ H Y, ∃ ψ, IsState ψ ∧ pre.Sends H 0 (value Y) (state ψ) ∧ ∀ j h, good H (entry (d j) Y) →
        (∀ i h, σ h (entry (d j) Y) = entry (d i) Y → i = j) →
          run.Sends H (trialError k r L ε ε' η) (state ψ ⊠ value (σ h (entry (d j) Y))) (value (d j, h)) := by
  obtain ⟨_, _, _, -, makeEntry, entryCost, entries⟩ := inverter.fingerprints action r
  obtain ⟨_, _, run, hR, makeTargets, targetsCost, targets⟩ := inverter.fingerprints action k
  obtain ⟨compare, hC, compares⟩ := comparison
  obtain ⟨S, _, store, load, storeCost, loadCost, pure⟩ := purify (makeEntry.andThen (.keep .second))
  obtain ⟨visit, visitCost, visits⟩ : ∃ p : Program ((Fin k → X) × S) (Bool × Q), p.cost ≤ C ∧ ∀ {H δ δ' T E E' O},
      load.Sends H δ E E' → compare.Sends H δ' (T ⊠ E') O → p.Sends H (δ + δ') (T ⊠ E) O := by
    apply Program.exists_of
    · intro H δ δ' T E E' O loads compares
      steps [loads, compares]
      simp
    · count_gates; linarith
  obtain ⟨scan, scanCost, scans⟩ := visit.scan L
  obtain ⟨pick, circuit, picks⟩ := exists_scan (test := fun j (y : Fin L → Bool × Q) => (y j).1) (result := fun j y => (d j, (y j).2))
    (fun j => IsProj.hasCirc (s := 0) (by fun_prop)) (by fun_prop)
  have L0 := Nat.cast_nonneg (α := ℝ) L
  have choose : Computes (L * (2 ^ 9 * (len D + len Q + 1)) + A) pick := ⟨_, circuit, by
    have := recover.len_le
    simp only [len_prod, len_fun, len_bool, Fintype.card_fin] at this ⊢; push_cast at this ⊢
    linarith [mul_nonneg L0 (Nat.cast_nonneg (len D)), mul_nonneg L0 (Nat.cast_nonneg (len Q)), Nat.cast_nonneg (α := ℝ) (len X)]⟩
  refine ⟨X × (Fin L → S), inferInstance, ?_⟩
  apply exists_stages
  · intro H Y
    choose ψ unit stores loads using fun j => pure H _ (isState_ket (entry (d j) Y))
    simp only [state_ket] at stores loads
    refine ⟨_, (isState_ket Y).tensor (isState_product unit), ?_, fun j (h, q) hY alone => ?_⟩ <;> rw [state_tensor, state_ket]
    · have write := write.sends (H := H) Y
      rw [← all_value] at write
      rw [state_product]
      steps [write, Program.Sends.each stores]
      simp
    obtain ⟨⟨χ, finds, targets⟩, -⟩ := targets H (σ (h, q) (entry (d j) Y))
    rw [errorOn, ite_eq_left (invariant H _ _ hY)] at finds targets
    rw [← moved_ket, fingerprint_moved] at targets
    have family := (isFree_ket (free (entry (d j) Y))).fingerprint
    -- Entry `j` matches. Any other holds only codes of another orbit, even if its preparation went wrong.
    have scan := scans H _ ψ (fun i => if i = j then (true, q) else (false, 1)) (fun i => if i = j then 2 * √r * ε + ε' else η)
      (isState_product fun _ : Fin k => (family.moved q).isState) unit fun i => by
        obtain ⟨⟨_, -, near⟩, inside⟩ := entries H (entry (d i) Y)
        rw [state_product]
        split_ifs with same
        · subst same
          rw [errorOn, ite_eq_left hY] at near
          simpa using visits (loads i (near.andThen (.keep Split.takes_second))) ((compares H).1 _ q family)
        · have rejects := (compares H).2 (fun Z => ∃ g, σ g (entry (d j) Y) = Z) fun q' _ ⟨g, e⟩ => ⟨(1, q') * g, e ▸ (act_act σ _ _ _).symm⟩
          refine (visits (loads i (inside.andThen (.keep Split.takes_second))) (rejects.pre (and_mono
            (all_mono fun _ => state_le (holds_among.2 fun Z outside => ?_)) (all_mono fun _ => among_mono ?_)))).weaken (by simp)
          · rw [← fingerprint_moved σ (1, q)]
            simp only [fingerprint, superposition, moved_ket, Pi.smul_apply, Finset.sum_apply]
            rw [Finset.sum_eq_zero, smul_zero]
            exact fun g _ => ket_of_ne fun e => outside ⟨(g, 1) * (1, q), (act_act σ _ _ _).symm.trans e.symm⟩
          · rintro _ ⟨g, rfl⟩ ⟨g', e⟩
            exact same (alone i ((g, 1)⁻¹ * g') (by rw [← act_act, e]; exact (act_act σ _ (g, 1) _).trans (by rw [inv_mul_cancel, map_one]; rfl)))
    rw [state_product] at scan
    have choose := choose.sends (H := H) fun i => if i = j then (true, q) else (false, 1)
    obtain ⟨i, hit, picked⟩ := picks (fun i => if i = j then (true, q) else (false, 1)) j (by simp)
    obtain rfl : i = j := by by_contra ne; simp [ne] at hit
    simp only [picked, ite_true] at choose
    have recover := recover.sends₂ (H := H) (f := fun (x : D × Q) Y => secondFactor σ x.2 (entry x.1 Y)) (d i, q) Y
    have finds := finds h⁻¹
    rw [show firstFactor σ h⁻¹ (σ (h, q) (entry (d i) Y)) = secondFactor σ q (entry (d i) Y) from (act_act σ (h⁻¹, 1) _ _).trans (by simp)] at finds
    have invert := action.inv.sends (H := H) h⁻¹
    simp only [inv_inv, value_pair] at choose recover invert ⊢
    steps [targets, scan, choose, recover, finds, invert]
    have : (∑ l, (if l = i then 2 * √r * ε + ε' else η) ^ 2) ≤ (2 * √r * ε + ε') ^ 2 + L * η ^ 2 :=
      (Finset.sum_le_sum (g := fun l => (if l = i then (2 * √r * ε + ε') ^ 2 else 0) + η ^ 2) fun l _ => by
        split_ifs <;> linarith [sq_nonneg η]).trans (by simp [Finset.sum_add_distrib])
    rw [trialError]; linarith [Real.sqrt_le_sqrt this]
  · count_gates
    simp only [Program.cost_each, Fintype.card_fin, storeCost, Program.cost_andThen, Program.cost_keep, len_prod, len_bool] at scanCost ⊢
    push_cast at scanCost
    constructor <;> linarith [mul_le_mul_of_nonneg_left entryCost L0, mul_le_mul_of_nonneg_left visitCost L0, action.large,
      mul_nonneg L0 (Nat.cast_nonneg (len D)), mul_nonneg L0 (Nat.cast_nonneg (len Q))]

end EkexMemory
