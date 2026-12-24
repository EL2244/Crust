import EKEX.Cost.Samplers
import EKEX.Cost.Counting
import EKEX.DirectProduct.Inputs
import Shared.Complexity.Circuit.Bool

/-! # The experiments are drawn by small circuits -/

noncomputable section
namespace EKEX
open Complexity Finset Function

namespace Layout
variable {W : ℕ} (L : Layout W) (few : W ≤ 2 ^ 10) (S F : Finset (Fin W))
include few

theorem samples_relieve [Nonempty (Fin W)] (g : Bool) : Samples (L.relieve S F g) (2 ^ 55) := by
  obtain ⟨pick, hpick⟩ : ∃ pick : Finset (Fin W) → Law (Fin W), pick = fun A => (unif (Fin W)).cond fun j => (∃ i, i ∈ A) → j ∈ A :=
    ⟨_, rfl⟩
  have picked : Samples pick (2 ^ 54) := by
    rw [hpick]
    refine (Samples.cond (s := 2 ^ 30) (t := 2 ^ 30) (l := 2 ^ 20) (2 ^ 10) (fun A => ?_) (by circuit) (by circuit)
      (by circuit)).mono (by decide)
    obtain ⟨j, hj⟩ : ∃ j, (∃ i, i ∈ A) → j ∈ A := ⟨Classical.epsilon (· ∈ A), Classical.epsilon_spec⟩
    have := (unif (Fin W)).mass_le_pr (E := fun j => (∃ i, i ∈ A) → j ∈ A) hj
    rw [mass_unif, Fintype.card_fin, div_le_iff₀' (Nat.cast_pos.mpr j.pos)] at this
    exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) (Law.pr_nonneg _ _))
  have crowd : HasCirc (fun t => L.crowded S F g t) (2 ^ 45) := by circuit [crowded, load]
  have : Samples (fun t : Fin W → Bool => (pick (L.crowded S F g t)).map fun j i =>
      if j = i ∧ i ∈ L.crowded S F g t then !t i else t i) (2 ^ 55) := by circuit
  refine this.congr fun t => ?_
  unfold relieve
  split_ifs with some
  · have : pick (L.crowded S F g t) = unifOn _ some := by
      have holds : ∃ i, i ∈ L.crowded S F g t := some
      simp only [hpick, holds, true_imp_iff]
      rw [unif_cond _ (by simpa using some)]
      simp
    rw [this]
    refine Law.map_congr_support _ fun j hj => funext fun i => ?_
    rw [support_unifOn] at hj
    by_cases h : j = i
    · simp [← h, hj]
    · simp [h, Ne.symm h]
  · simp [not_nonempty_iff_eq_empty.mp some]

theorem samples_actual [Nonempty (Fin W)] : Samples (fun t => L.actual S F t) (2 ^ 70) := by
  have clipped (g) : Samples (fun t => L.clip S F g t) (2 ^ 65) := by
    suffices ∀ n, Samples (L.relieveTimes S F g n) (n * 2 ^ 55) from (this W).mono (by omega)
    intro n
    induction n with
    | zero => exact (Samples.pure Circuit.input).mono (Nat.zero_le _)
    | succ n ih =>
      exact ((L.samples_relieve few S F g).bind (L := fun _ => L.relieveTimes S F g n) (ih.after _ Circuit.snd)).mono (by omega)
  circuit [actual]

theorem hasCirc_balanced : HasCirc (fun t => L.Balanced t) (2 ^ 40) := by circuit [Balanced]

theorem hasCirc_even (M : ℕ) : HasCirc (fun t => L.Even S M t) (2 ^ 40) := by circuit [Even]

theorem hasCirc_near (o j : Fin W) (k : ℕ) : HasCirc (fun t => decide (L.Near o j k t)) (2 ^ 40) := by circuit [Near]

/-- A coin whose bias depends in any way on the sizes of four sets is drawn by tossing one coin for each possibility. -/
theorem samples_of_cards {α : Type} [Bits α] (A B C D : α → Finset (Fin W)) (K : α → ℕ → ℕ → ℕ → ℕ → Law Bool)
    (sets : HasCirc (fun x => (A x, B x, C x, D x)) (2 ^ 40)) (each : ∀ a b c d, Samples (fun x => K x a b c d) (2 ^ 20)) :
    Samples (fun x => K x #(A x) #(B x) #(C x) #(D x)) (2 ^ 70) := by
  let size (A : Finset (Fin W)) : Fin (W + 1) := ⟨#A, Nat.lt_succ_of_le ((card_le_univ A).trans_eq (Fintype.card_fin W))⟩
  have count : HasCirc size _ := Circuit.of_graph (n := 2 ^ 11) (l := 2 ^ 11) (s := 2 ^ 35) (by rw [Fintype.card_fin]; omega) (by circuit)
    fun v => (show HasCirc (fun A : Finset (Fin W) => #{i | i ∈ A} = v.val) (2 ^ 35) by circuit).congr fun _ => by
      simp [size, Fin.ext_iff]
  have sizes := (count.comp (Circuit.first sets)).prodMk ((count.comp (Circuit.first (Circuit.second sets))).prodMk
    ((count.comp (Circuit.first (Circuit.second (Circuit.second sets)))).prodMk
      (count.comp (Circuit.second (Circuit.second (Circuit.second sets))))))
  exact (Samples.cases (K := fun x (v : Fin (W + 1) × Fin (W + 1) × Fin (W + 1) × Fin (W + 1)) => K x v.1 v.2.1 v.2.2.1 v.2.2.2)
    (n := 2 ^ 45) (l := 2 ^ 20) sizes (by circuit) (by circuit) fun _ => each _ _ _ _).mono (by decide)

theorem samples_own (o : Fin W) (c : ℝ) : Samples (fun t => coin (L.own S F o t / c)) (2 ^ 70) := by
  let share (l m : ℕ) : ℝ := if L.degree ≤ l then (L.degree + m - l : ℕ) / (m + 1) else 1
  exact samples_of_cards few (fun t : Fin W → Bool => {j | L.half j = L.half o ∧ (j ∈ F ∨ update t o false j = true)})
    (fun t => L.movable S F (L.half o) (update t o false) true)
    (fun t => {j | L.half j = L.half o ∧ (j ∈ F ∨ update t o true j = false)})
    (fun t => L.movable S F (L.half o) (update t o true) false) (fun _ l m l' m' => coin (share l m * share l' m' / c))
    (by circuit [movable, update_apply]) fun _ _ _ _ => (Samples.bool _).mono (by decide)

theorem samples_other (o j : Fin W) (c : ℝ) : Samples (fun t => coin (L.other S F o j t / c)) (2 ^ 70) := by
  let share (l m : ℕ) : ℝ := if L.degree ≤ l then (L.degree + m - l : ℕ) / (m + 1) else 1
  refine samples_of_cards few (fun t : Fin W → Bool => {i | L.half i = L.half o ∧ (i ∈ F ∨ t i = t j)})
    (fun t => L.movable S F (L.half o) t (t j)) (fun _ => ∅) (fun _ => ∅)
    (fun t l m _ _ => coin ((if t o ≠ t j ∧ L.degree ≤ l then 2 * share l m / m else 0) / c)) (by circuit [movable]) fun l m _ _ => ?_
  exact ((Samples.ite (P := fun t : Fin W → Bool => t o ≠ t j ∧ L.degree ≤ l) (u := 2 ^ 15) (by circuit) (Samples.bool _) (Samples.bool _)
    len_bool.le).congr fun t => apply_ite (fun q => coin (q / c)) (t o ≠ t j ∧ L.degree ≤ l) (2 * share l m / m) 0).mono (by decide)

end Layout

namespace Pattern
variable {P : Protocol} {R : RunModel P} (π : Pattern R) {slack : ℕ} (pos : 0 < slack) (efficient : R.Efficient slack)
  (F : Finset (Fin P.runs)) (views : Fin P.runs → R.View) (o : Fin P.runs) (θ : ℝ)
include pos efficient

theorem samples_messages (ideal : Finset (Fin P.runs)) :
    Samples (fun x : R.View × P.String => π.messages ideal F (update views o x.1) x.2) (3 * 2 ^ 85 * slack) := by
  obtain ⟨few, plan, view, hidden, drawIdeal, assemble⟩ := efficient
  have each (i) : Samples (fun x : R.View × P.String => π.entry ideal F (update views o x.1) x.2 i) (2 ^ 72 * slack) := by
    have coin := Circuit.entry (Circuit.snd (α := R.View) (β := P.String)) i
    have wrap : HasCirc (fun y : (R.View × P.String) × R.Plan => (.inl y.2 : R.Plan ⊕ R.View)) 0 := Circuit.after Circuit.inl _ Circuit.snd
    unfold entry draw
    split_ifs
    · exact (Samples.pure (Circuit.after Circuit.inr _ (IsProj.hasCirc (s := 0)
        ((IsProj.apply i).comp (IsProj.update o (.const views) IsProj.id.fst))))).mono (by omega)
    · exact (drawIdeal.after _ (Circuit.const ())).map (f := fun _ => Sum.inl) wrap
    · exact (hidden.after _ coin).map (f := fun _ => Sum.inl) wrap
    · exact ((Samples.pure ((HasCirc.table (π.plan i)).comp coin)).map (f := fun _ => Sum.inl) wrap).mono (by rw [Fintype.card_bool, len_bool]; omega)
  exact ((Samples.pi (n := 2 ^ 10) (by simpa using few) each).bind (L := fun _ => R.assemble) (assemble.after _ Circuit.snd)).mono (by omega)

theorem samples_testInput (ideal J : Finset (Fin P.runs)) (a : P.String) :
    Samples (π.testInput F views o θ ideal J a) (2 ^ 87 * slack) := by
  classical
  have few := efficient.runs
  have coins : Samples (fun z : R.View × Bool => law fun (b : P.String) i => if i ∈ J then b i else update a o z.2 i) (2 ^ 40) := by
    circuit [update_apply]
  have := R.hasCirc_balanced few
  have rest : HasCirc (fun y : P.String × Bool => (π.key y.1, decide (y.2 = true ∧ R.Balanced y.1))) (2 ^ 50) := by unfold key; circuit
  have last : Samples (fun y : ((R.View × Bool) × P.String) × P.Messages =>
      (coin θ).map fun c => ((y.2, π.key y.1.2), decide (c = true ∧ R.Balanced y.1.2))) (2 ^ 52) := by
    have both := rest.comp_proj (f := fun y : (((R.View × Bool) × P.String) × P.Messages) × Bool => (y.1.1.2, y.2)) (by fun_prop)
    have output := ((IsProj.id.fst.snd.hasCirc (s := 0)).prodMk (Circuit.first both)).prodMk (Circuit.second both)
    refine Samples.mono (s := 4001 + (0 + 2 ^ 50 + 2 ^ 50)) ?_ (by decide)
    exact Samples.map (Samples.bool (coin θ)) output
  have drawn := (π.samples_messages pos efficient F views o ideal).after (fun y : (R.View × Bool) × P.String => (y.1.1, y.2))
    (IsProj.hasCirc (s := 0) (by fun_prop))
  refine Samples.mono (s := 2 ^ 40 + (3 * 2 ^ 85 * slack + 0 + 2 ^ 52)) ?_ (by omega)
  unfold testInput
  exact Samples.bind coins (Samples.bind drawn last)

theorem samples_predictorInput (M : ℕ) {E : P.String → Prop} [DecidablePred E] {ω : P.String → ℝ}
    (likely : 1 ≤ 2 ^ 20 * (unif P.String).pr E) (event : HasCirc (fun t => decide (E t)) (2 ^ 40))
    (biased : Samples (fun t => coin (ω t)) (2 ^ 70)) : Samples (π.predictorInput F views o θ M E ω) (2 ^ 87 * slack) := by
  have few := efficient.runs
  have : Nonempty (Fin P.runs) := ⟨o⟩
  have target : Samples (fun _ : R.View × Bool => (unif P.String).cond E) (2 ^ 73) :=
    (Samples.cond (s := 2 ^ 30) (l := 2 ^ 20) (E := fun _ => E) (2 ^ 20) (fun _ => by exact_mod_cast likely) (by circuit)
      (Circuit.after (Circuit.decides_iff.mpr (hasCirc_decide.mp event)) _ Circuit.snd) (by circuit)).mono (by decide)
  have := R.hasCirc_even few π.hidden M
  have signs : HasCirc (fun y : (((R.View × Bool) × P.String) × Bool) × Bool =>
      if R.Even π.hidden M y.1.1.2 ∧ y.1.2 = true ∧ y.2 = true then some (!y.1.1.1.2) else none) (2 ^ 50) := by circuit
  have drawn := (π.samples_messages pos efficient F views o ∅).after
    (fun y : ((((R.View × Bool) × P.String) × Bool) × Bool) × P.String => (y.1.1.1.1.1, y.2)) (IsProj.hasCirc (s := 0) (by fun_prop))
  have actual := (R.samples_actual few π.hidden F).after (fun y : (((R.View × Bool) × P.String) × Bool) × Bool => y.1.1.2)
    (IsProj.hasCirc (s := 0) (by fun_prop))
  have output := HasCirc.prodMk (f := fun y : (((((R.View × Bool) × P.String) × Bool) × Bool) × P.String) × P.Messages => (y.2, y.1.1.1.1.2))
    (IsProj.hasCirc (s := 0) (by fun_prop)) (signs.comp_proj IsProj.id.fst.fst)
  refine Samples.mono (s := 2 ^ 73 + (2 ^ 70 + 0 + (4001 + (2 ^ 70 + 0 + (3 * 2 ^ 85 * slack + 0 + (0 + 2 ^ 50)))))) ?_ (by omega)
  unfold predictorInput
  exact Samples.bind target (Samples.bind (biased.after _ Circuit.snd)
    (Samples.bind (Samples.bool (coin θ)) (Samples.bind actual (Samples.map drawn output))))

end Pattern
end EKEX
