import RangeAvoidance.Statements
import RangeAvoidance.Smart.Stable
import Shared.Cryptography.Ideal.Basic

/-!
# A black-box algorithm must ask borderline questions

Pin down the output of a smart algorithm while some points are still free, and make this output the value of one of
them. The other free points are left for the next algorithm (Proposition 12.3).
-/

noncomputable section

namespace RangeAvoidance

open Finset Smart Complexity Cryptography

variable {X Y : Type} {q : ℕ}

theorem Smart.local_run {Z : Type} {T : QueryAlg X Y Z} (h : T.AtMost q) : Local q (T.run ·) := fun G =>
  ⟨T.asked G, h.length_le G, fun _ same => QueryAlg.run_congr same⟩

theorem BlackBoxAlgorithm.stable {M : BlackBoxAlgorithm X Y} {p k : ℕ} (h : M.AtMost q p k) :
    Stable (p + 3 * q * k) M.SmartlyOutputs := by
  induction M generalizing p k with
  | output y => exact (Stable.const y).mono le_rfl fun _ _ eq => Eq.symm eq
  | probe x next ih =>
    exact ((Stable.probe x).bind fun _ y _ => ih y (h.2 y)).mono (by have := h.1; omega) fun G _ out => ⟨G x, rfl, out⟩
  | ask V next ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h.1.ne'
    exact ((Stable.question (fun τ ω G => (V.check τ ω).run G) fun τ ω => local_run (h.2.1 τ ω)).bind
      fun _ b _ => ih b (h.2.2 b)).mono (by rw [Nat.add_sub_cancel, Nat.mul_add_one]; omega)
      fun _ _ out => Or.elim out (fun yes => ⟨true, yes⟩) fun no => ⟨false, no⟩

/-- An algorithm that asks no borderline question has only one possible output. -/
theorem BlackBoxAlgorithm.SmartlyOutputs.mayOutput_iff {M : BlackBoxAlgorithm X Y} {G : X → Y} {y : Y}
    (h : M.SmartlyOutputs G y) (y' : Y) : M.MayOutput G y' ↔ y' = y := by
  induction M with
  | output z => exact (show z = y from h) ▸ eq_comm
  | probe x next ih => exact ih _ h
  | ask V next ih =>
    have apart (yes : V.Yes G) : ¬V.No G := fun no => let ⟨τ, le⟩ := yes; absurd (le.trans (no τ)) (by norm_num)
    rcases h with ⟨yes, h⟩ | ⟨no, h⟩
    · simp [MayOutput, yes, apart yes, ih _ h]
    · simp [MayOutput, no, mt apart (not_not.2 no), ih _ h]

/-- Enough free points suffice to defeat `k` stable procedures. -/
theorem Smart.exists_defeating [Nonempty Y] {n k : ℕ} (Out : Fin k → (X → Y) → Y → Prop) (stable : ∀ i, Stable n (Out i))
    (free : Finset X) (G₀ : X → Y) (enough : (n + 2) ^ k ≤ #free + 1) :
    ∃ G : X → Y, (∀ x ∉ free, G x = G₀ x) ∧ ∀ i y, Out i G y → y ∈ Set.range G := by
  classical
  induction k generalizing free G₀ with
  | zero => exact ⟨G₀, fun _ _ => rfl, fun i => i.elim0⟩
  | succ k ih =>
    -- Colour the free points so that each colour has enough of them for the remaining algorithms.
    have pos : 0 < (n + 2) ^ k := by positivity
    obtain ⟨point, inside⟩ := Function.Embedding.exists_of_card_le_finset (s := free)
      (α := Fin (n + 1) × Fin ((n + 2) ^ k)) (by
        rw [pow_succ', Nat.add_one_mul (n + 1)] at enough
        simp only [Fintype.card_prod, Fintype.card_fin]
        omega)
    have : Nonempty (Fin ((n + 2) ^ k)) := ⟨⟨0, pos⟩⟩
    obtain ⟨G₁, extends₁, c, y, forced⟩ := (stable 0).force (fun x => (Function.invFun point x).1)
      (by simp) (𝒢 := {G | ∀ x ∉ free, G x = G₀ x}) ⟨G₀, fun _ _ => rfl⟩
    let part : Finset X := univ.image fun t => point (c, t)
    let x₀ := point (c, ⟨0, pos⟩)
    have mem₀ : x₀ ∈ part := mem_image_of_mem _ (mem_univ _)
    obtain ⟨G, extends₂, defeats⟩ := ih (fun i => Out i.succ) (fun _ => stable _) (part.erase x₀) (Function.update G₁ x₀ y) (by
      rw [card_erase_add_one mem₀, card_image_of_injective _ fun _ _ eq => (Prod.mk.inj (point.injective eq)).2]
      simp)
    have outside (x : X) (hx : ∀ t, point (c, t) ≠ x) : G x = G₁ x := by
      rw [extends₂ x (by simp [part, hx]), Function.update_of_ne (hx _).symm]
    have extends₀ (x : X) (hx : x ∉ free) : G x = G₀ x :=
      (outside x fun _ eq => hx (inside ⟨_, eq⟩)).trans (extends₁ x hx)
    refine ⟨G, extends₀, Fin.cases (fun y' out => ⟨x₀, ?_⟩) defeats⟩
    rw [extends₂ x₀ (notMem_erase _ _), Function.update_self]
    exact (forced G extends₀ (fun x ne => outside x fun t eq => ne (by
      rw [← eq, Function.leftInverse_invFun point.injective])) y' out).symm

/-- **Proposition 12.3.** -/
theorem borderline_needed : BorderlineNeeded := fun _ _ _ _ hq small M hM =>
  (exists_defeating _ (fun i => BlackBoxAlgorithm.stable (hM i)) univ 0
    ((Nat.pow_le_pow_left (by nlinarith) _).trans (small.trans (by simp)))).imp fun _ h => h.2

/-- The case of one algorithm. -/
theorem no_smart_algorithm : NoSmartAlgorithm := fun c => by
  have slow := (tendsto_pow_const_div_const_pow_of_one_lt (2 * c + 3) one_lt_two).eventually (gt_mem_nhds one_pos)
  filter_upwards [slow, Filter.eventually_ge_atTop (c + 6)] with N slow large M hM right
  have small : poly c N + 3 * poly c N * poly c N + 2 ≤ 2 ^ N := by
    have pos : 1 ≤ N ^ c := Nat.one_le_pow _ _ (by omega)
    have one : 1 ≤ poly c N := by unfold poly; omega
    have le : poly c N ≤ N ^ c * N := by unfold poly; nlinarith
    calc _ ≤ 6 * (poly c N * poly c N) := by nlinarith
      _ ≤ N * (N ^ c * N * (N ^ c * N)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul le le)
      _ = N ^ (2 * c + 3) := by ring
      _ ≤ _ := by exact_mod_cast ((div_lt_one (by positivity)).1 slow).le
  obtain ⟨G, -, defeats⟩ := exists_defeating (fun _ : Fin 1 => M.SmartlyOutputs) (fun _ => BlackBoxAlgorithm.stable hM) univ 0
    (by rw [pow_one]; exact small.trans (by simp))
  exact ⟨G, fun y out => right G y ((out.mayOutput_iff y).2 rfl) (defeats 0 y out)⟩

end RangeAvoidance
