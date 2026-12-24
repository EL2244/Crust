import AnyHardCode.Protocol.Simulation
import Shared.Complexity.PolyTime.Calculus.Coded

/-! # Eve learns the key only to the extent that she can read the top

If all the tops are writings of `0`, the key is independent of the transcript. We pass from the real tops to these one at a
time. -/

noncomputable section
namespace AnyHardCode.Run
open Complexity

section Hybrids
variable {σ D : Type} [Finite σ] [DecidableEq σ] [Coded σ] (top : F2 → Law D) (v : σ → F2)

/-- Writings of `0` in the first `h` places, and of the secrets `v` in the others. -/
def hybrid (h : ℕ) : Law (σ → D) := Law.pi fun s => top (if (allOf σ).idxOf s < h then 0 else v s)

/-- The same, with the challenge `y` in place `h` if a writing of `1` belongs there. -/
def plant (h : ℕ) (y : D) : Law (σ → D) :=
  Law.pi fun s => if (allOf σ).idxOf s = h ∧ v s = 1 then .pure y else top (if (allOf σ).idxOf s < h then 0 else v s)

theorem hybrid_zero : hybrid top v 0 = Law.pi fun s => top (v s) := rfl

theorem hybrid_last : hybrid top v (Nat.card σ + 1) = Law.pi fun _ => top 0 := by
  simp only [hybrid, Nat.lt_succ_iff, ← length_allOf, List.idxOf_le_length, ite_true]

omit [Coded σ] in
/-- An entry can be drawn before the others. -/
theorem bind_plant_eq (ν : Law D) (μ : σ → Law D) (P : σ → Prop) [DecidablePred P] (unique : ∀ s t, P s → P t → s = t) :
    (ν.bind fun y => Law.pi fun s => if P s then .pure y else μ s) = Law.pi fun s => if P s then ν else μ s := by
  by_cases! h : ∃ s, P s
  · obtain ⟨s, hs⟩ := h
    have update (ν : Law D) : (fun t => if P t then ν else μ t) = Function.update μ s ν := by grind
    simp only [update, Law.pi_update]
    exact Law.bind_comm ..
  · simp [h]

/-- A writing of `1` as the challenge gives one hybrid, and a writing of `0` gives the next. -/
theorem bind_plant (h : ℕ) :
    (top 1).bind (plant top v h) = hybrid top v h ∧ (top 0).bind (plant top v h) = hybrid top v (h + 1) := by
  have unique (s t : σ) (hs : (allOf σ).idxOf s = h ∧ v s = 1) (ht : (allOf σ).idxOf t = h ∧ v t = 1) : s = t :=
    (List.idxOf_inj (mem_allOf s)).1 (hs.1.trans ht.1.symm)
  constructor <;> exact (bind_plant_eq _ _ _ unique).trans <| congrArg Law.pi <| funext fun s => by
    have := F2.eq_zero_or_one (v s)
    grind

end Hybrids

variable {m K : ℕ} {D M Q R ι A B : Type} [Finite ι] (S : Staircase m D M Q R) (T : Attempt m ι A B)

/-- Whatever the tops are, the keys rarely differ. -/
theorem pr_fails (h : 0 ≤ T.correlation) (tops : (Fin K × ι → F2) → Law (Fin K × ι → D)) :
    (session S T tops).pr Session.Fails ≤ Real.exp (-(K * T.correlation ^ 2 / 2)) := by
  refine Law.ex_le_const (unif F2) fun key => le_trans (le_of_eq ?_) (T.pr_decrypt_ne h K key)
  refine (T.plans.iid (Fin K)).ex_congr fun w => ?_
  by_cases right : (T.decrypt (fun k => (w k).1) fun k => T.encrypt key (w k)) = key <;>
    simp [Session.Fails, Function.comp_def, right]

variable [Coded D] [Coded Q] [Coded R] [Coded ι] (E : Eve)

/-- The transcript, as bit strings, and Bob's key. -/
def game (tops : (Fin K × ι → F2) → Law (Fin K × ι → D)) : Law (List Word × F2) :=
  (session S T tops).map fun o => o.written.target

/-- If the tops say nothing about their secrets, the key is perfectly hidden. -/
theorem success_ideal (hides : T.Hides) (tops : Law (Fin K × ι → D)) : E.success (game S T fun _ => tops) = 1 / 2 := by
  let seen (key : F2) := (T.plans.iid (Fin K)).map fun w k => (T.view (w k), T.encrypt key (w k))
  let answer (seen : Fin K → Attempt.View m ι × Option F2) : Law F2 := do
    let first ← tops
    let rest ← fromRound S (Prod.fst ∘ seen) (Prod.snd ∘ seen) 0
    E ((.alice (.tops first) :: rest).map encode)
  have independent (key) : seen key = Law.pi fun _ : Fin K => T.plans.map fun w => (T.view w, T.encrypt key w) :=
    (Law.pi_map (fun _ => T.plans) fun _ w => (T.view w, T.encrypt key w)).symm
  have same : seen 1 = seen 0 := by rw [independent, independent, hides.encrypt_eq]
  show ((unif F2).ex fun key => ((seen key).bind answer).pr (· = key)) = _
  simp only [ex_unif_F2, same, ← F2.ne_one_iff, Law.pr_not]
  ring

theorem success_bind (ν : Law D) (tops : (Fin K × ι → F2) → D → Law (Fin K × ι → D)) :
    (ν.ex fun y => E.success (game S T fun v => tops v y)) = E.success (game S T fun v => ν.bind (tops v)) := by
  simp only [Eve.success, game, session, Law.bind_eq, Law.ex_map, Law.ex_bind]
  rw [Law.ex_comm]
  exact Law.ex_congr _ fun key => Law.ex_comm ..

variable [DecidableEq ι]

variable (K) in
/-- The simulator plants its challenge in a random place of the first message. -/
def simulate (y : D) : Law (List Word × F2) :=
  (unif (Fin (Nat.card (Fin K × ι) + 1))).bind fun h => game S T fun v : Fin K × ι → F2 => plant S.top v h y

/-- **Eve's advantage is a multiple of the simulator's gap** between the two writings at the top. -/
theorem advantage_eq (hides : T.Hides) :
    E.success (game S T fun v : Fin K × ι → F2 => Law.pi fun s => S.top (v s)) - 1 / 2 =
      (Nat.card (Fin K × ι) + 1 : ℕ) *
        (E.success ((S.top 1).bind (simulate K S T)) - E.success ((S.top 0).bind (simulate K S T))) := by
  let N := Nat.card (Fin K × ι) + 1
  let φ (h : ℕ) := E.success (game S T fun v : Fin K × ι → F2 => hybrid S.top v h)
  have mean (u : F2) : (N : ℝ) * E.success ((S.top u).bind (simulate K S T)) =
      ∑ h : Fin N, E.success (game S T fun v : Fin K × ι → F2 => (S.top u).bind (plant S.top v h)) := by
    rw [sum_eq_card_mul_ex_unif, Fintype.card_fin]
    simp only [← success_bind]
    rw [Law.ex_comm]
    rfl
  calc _ = φ 0 - φ N := by simp only [φ, N, hybrid_zero, hybrid_last, success_ideal S T E hides]
    _ = ∑ h : Fin N, (φ h - φ (h + 1)) := by rw [← Finset.sum_range_sub', Finset.sum_range]
    _ = _ := by
      rw [mul_sub, mean, mean, Finset.sum_sub_distrib]
      simp only [φ, bind_plant]

end AnyHardCode.Run
