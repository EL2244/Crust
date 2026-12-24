import EkexMemory.Fingerprint.Inverter

/-! # Making an inverter reliable

Moving both codes by a uniform group element turns the error at one code into the mean error over its orbit. Independent
repetitions then multiply the errors, since an answer can be checked. -/

noncomputable section
namespace EkexMemory
open Matrix Complexity Shared.Quantum Assertion
open Equiv (Perm)

/-- A scan that returns a value whose test passes, if there is one. -/
theorem exists_scan {ι α β : Type} [Fintype ι] [Bits α] [Bits β] [Nonempty β] {s : ℕ} {test : ι → α → Bool} {result : ι → α → β}
    (tests : ∀ i, HasCirc (test i) s) (results : ∀ i, IsProj (result i)) :
    ∃ f : α → β, HasCirc f (Fintype.card ι * (s + 3 * len β)) ∧ ∀ x i, test i x → ∃ j, test j x ∧ f x = result j x := by
  classical
  suffices h : ∀ S : Finset ι, ∃ f : α → β, HasCirc f (S.card * (s + 3 * len β)) ∧ ∀ x, ∀ i ∈ S, test i x → ∃ j, test j x ∧ f x = result j x by
    simpa using h .univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨_, (IsProj.const (Classical.arbitrary β)).hasCirc, by simp⟩
  | insert i S new ih =>
    obtain ⟨f, circuit, ih⟩ := ih
    refine ⟨fun x => if test i x then result i x else f x,
      ((HasCirc.ite ((IsProj.id.bit (() : Idx Bool)).comp_circ (tests i)) ((results i).hasCirc (s := 0)) circuit).mono ?_).congr
        fun x => by cases test i x <;> rfl, fun x j mem passes => ?_⟩
    · rw [Finset.card_insert_of_notMem new]; exact le_of_eq (by ring)
    · by_cases first : test i x
      · exact ⟨i, first, ite_eq_left first⟩
      · simpa only [ite_eq_right first] using ih x j ((Finset.mem_insert.1 mem).resolve_left fun e => first (e ▸ passes)) passes

variable [Model] {Γ X : Type} [Group Γ] [Register Γ] [Register X] {ρ : Γ →* Perm X} {P R A : ℝ} {error : Oracle → X → ℝ}

/-- Whether `g` maps one code to another is as easy to test as to compute. -/
theorem FreeAction.test (action : FreeAction A ρ) : Computes (2 * A) fun x : Γ × X × X => decide (ρ x.1 x.2.1 = x.2.2) := by
  obtain ⟨s, circuit, cost⟩ := action.act
  refine ⟨_, HasCirc.of_bits fun _ => ((circuit.comp_proj (f := fun x : Γ × X × X => (x.1, x.2.1)) (by fun_prop)).eqTest
    (IsProj.id.snd.snd.hasCirc (s := 0))).congr fun x => by simp [bit_bool], ?_⟩
  simp only [len_prod, len_bool] at cost ⊢; push_cast at cost ⊢
  rcases Nat.eq_zero_or_pos (len X) with empty | pos
  · simp only [empty, Nat.cast_zero] at cost ⊢; linarith [action.large]
  · have : (1 : ℝ) ≤ len X := by exact_mod_cast pos
    linarith [Nat.cast_nonneg (α := ℝ) s, Nat.cast_nonneg (α := ℝ) (len Γ)]

theorem exists_stages {α β : Type 1} {a : α} {b : β} {p : α → Prop} {q : β → Prop} {spec : α → β → Prop} (correct : spec a b)
    (gates : p a ∧ q b) : ∃ a b, p a ∧ q b ∧ spec a b := ⟨a, b, gates.1, gates.2, correct⟩

namespace HasInverter

/-- **Random self-reduction.** -/
theorem randomize (inverter : HasInverter ρ P R error) (action : FreeAction A ρ) :
    HasInverter ρ (P + 3 * A) (R + 2 * A) fun H Y => √((∑ x, error H (ρ x Y) ^ 2) / Fintype.card Γ) := by
  obtain ⟨S, _, pre, run, hP, hR, inverter⟩ := inverter
  obtain ⟨moved, movedCost, moves⟩ : ∃ p : Program (Γ × X) S, p.cost ≤ A + P ∧ ∀ H x Y Q,
      pre.Sends H 0 (value (ρ x Y)) Q → p.Sends H 0 (value x ⊠ value Y) Q := by
    apply Program.exists_of
    · intro H x Y Q stores
      steps [action.act.sends₂ (f := fun g Y => ρ g Y) x Y, stores]
      simp
    · count_gates; linarith
  obtain ⟨back, backCost, returns⟩ : ∃ p : Program (Γ × (S × moved.Junk) × X) Γ, p.cost ≤ R + A ∧ ∀ H x g Y' ε Q Q',
      Program.fst.Sends H 0 Q Q' → run.Sends H ε (Q' ⊠ value Y') (value (g * x⁻¹)) → p.Sends H ε (value x ⊠ Q ⊠ value Y') (value g) := by
    apply Program.exists_of
    · intro H x g Y' ε Q Q' loads finds
      have multiply := action.mul.sends₂ (H := H) (f := (· * ·)) (g * x⁻¹) x
      rw [inv_mul_cancel_right] at multiply
      steps [loads, finds, multiply]
      simp
    · count_gates; linarith
  obtain ⟨V, reads, hV⟩ := moved.runs.readsFirst
  obtain ⟨mean, meanCost, averages⟩ := back.average
  have short := action.inv.len_value_le
  refine ⟨_, _, .of (((action.uniform.append X).andThen IsWiring.comm.runs).andThen reads), (Program.wire .assoc).andThen mean,
    by count_gates; linarith, by count_gates; linarith, fun H Y => ?_⟩
  have unit x := (moved.runs.isIsometry H).isState_mulVec ((isState_ket x).tensor (isState_ket Y))
  refine ⟨_, isState_overCoin unit, state_ket Y ▸ Program.sends_of_state _ ?_, fun g => ?_⟩
  · simp only [← hV, ← controlled_overCoin, ← mulVec_mulVec, append_mulVec, basisMap_equiv_mulVec]
    exact congrArg _ (funext fun _ => mul_comm _ _)
  · rw [← state_ket (ρ g Y), ← state_tensor]
    have regroup (ψ : Γ → Ket (S × moved.Junk)) := Program.sends_of_state (H := H) IsWiring.assoc.runs (φ := tensor (overCoin ψ) (ket (ρ g Y)))
      (ψ := overCoin fun x => tensor (ψ x) (ket (ρ g Y))) (by rw [basisMap_equiv_mulVec]; exact funext fun _ => mul_assoc _ _ _)
    refine ((regroup _).andThen
      (averages H _ (fun x => error H (ρ x Y)) g (fun x => (unit x).tensor (isState_ket (ρ g Y))) fun x => ?_)).weaken (zero_add _).le
    obtain ⟨ψ, -, stores, finds⟩ := inverter H (ρ x Y)
    have stores := moves H x Y _ stores
    rw [← state_ket, ← state_ket, ← state_tensor] at stores
    rw [state_tensor, state_ket]
    exact returns H x g _ _ _ _ stores.discard (by simpa only [act_act, inv_mul_cancel_right] using finds (g * x⁻¹))

/-- **Repetition.** -/
theorem repeated (inverter : HasInverter ρ P R error) (action : FreeAction A ρ) {m : ℕ} (pos : 0 < m) :
    HasInverter ρ (m * (P + A)) (m * (R + 6 * A)) fun H Y => error H Y ^ m := by
  obtain ⟨S, _, pre, run, hP, hR, inverter⟩ := inverter
  obtain ⟨s, circuit, cost⟩ := action.test
  obtain ⟨pick, circuit, picks⟩ := exists_scan (result := fun i (x : (X × X) × (Fin m → Γ)) => x.2 i)
    (fun i => circuit.comp_proj (f := fun x => (x.2 i, x.1)) (by fun_prop)) (by fun_prop)
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast pos
  have m0 : (0 : ℝ) ≤ m := by linarith
  have short := action.act.len_le
  have choose : Computes (m * (5 * A)) pick := ⟨_, circuit, by
    simp only [len_prod, len_fun, len_bool, Fintype.card_fin] at cost short ⊢; push_cast at cost short ⊢
    nlinarith [mul_le_mul_of_nonneg_left cost m0, mul_le_mul_of_nonneg_left short m0, action.large,
      mul_nonneg m0 (Nat.cast_nonneg (α := ℝ) (len X)), mul_nonneg m0 (Nat.cast_nonneg (α := ℝ) (len Γ))]⟩
  refine ⟨X × (Fin m → S), inferInstance, ?_⟩
  apply exists_stages
  · intro H Y
    obtain ⟨ψ, unit, stores, finds⟩ := inverter H Y
    refine ⟨_, (isState_ket Y).tensor (isState_product fun _ => unit), ?_, fun g => ?_⟩ <;> rw [state_tensor, state_ket, state_product]
    · steps [sends_fanOut m Y, Program.Sends.each fun _ : Fin m => stores]
      simp
    · have choose : (Program.of choose.runs).Sends H 0 ((value Y ⊠ value (ρ g Y)) ⊠ among fun y : Fin m → Γ => ∃ i, y i = g)
          (among (fun _ => True) ⊠ value g) := by
        simp only [value, among_and]
        refine Program.sends_among _ fun x ⟨⟨first, second⟩, i, right⟩ => ⟨trivial, ?_⟩
        obtain ⟨j, passes, picked⟩ := picks x i (by simp [first, second, right])
        exact picked.trans (action.free Y (by simpa [first, second] using passes))
      steps [sends_fanOut m (ρ g Y), sends_zip m (state ψ) (value (ρ g Y)), Program.Sends.some (E := fun _ y => y = g) fun _ : Fin m => finds g, choose]
      simp
  · count_gates
    simp only [Program.cost_each, Fintype.card_fin]
    constructor <;> linarith [mul_le_mul_of_nonneg_left action.act.len_value_le m0, mul_le_mul_of_nonneg_left hP m0,
      mul_le_mul_of_nonneg_left hR m0]

end HasInverter
end EkexMemory
