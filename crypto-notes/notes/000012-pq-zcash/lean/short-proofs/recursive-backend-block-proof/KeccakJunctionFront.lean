import TerminalGroupedLayers

/-! FG.frontJ: the junction coins come with τ, unit i weighs u_i. -/
open Polynomial Finset Module
namespace SampledLists.TerminalLayers
open Pt BuiltInstances
open UniformProbability (Pr Pr_mono Pr_false)
variable {K Kp P U V G E I : Type} [Field K] [Fintype K] [Algebra Z2 K] [Field Kp] [Fintype Kp] [Algebra Z2 Kp] [Fintype P]
  [DecidableEq P] [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype G] [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  {ua : List ℕ} (B : FB K U) (pt : ℕ → K) (Γ : FG K P U V G E I ua) (Bp : FB Kp V) {Cm Cu : Type} [Fintype Cm] [Fintype Cu] (εm εu : ℚ)
  (Θ : Cm → K →ₗ[Z2] Kp) (u : Cu → Grid ua → K)
local notation "q" => (Fintype.card K : ℚ)
/-- u uniform (εu = 1/q), or 1 for a single unit (εu = 0) -/
noncomputable def FG.frontJ : Pt (Out P Kp) :=
  round (εu + 1 / q) Unit (Cu × (E ⊕ I → K)) inferInstance fun _ τ =>
  (digits pt 2 Unit ua (fun _ _ => 1) (0 : ℕ → ℕ → K) (∑ e, τ.2 (.inl e) * Γ.c e, 0) ()).bind fun o =>
  (runs B pt Γ.Ls Γ.J (o.1, ∑ i, o.1 i • ∑ e, τ.2 (.inl e) • Γ.A e i + (∑ i, o.1 i * u τ.1 i) • ∑ j, τ.2 (.inr j) • Γ.Jn j, o.2.1.1)).bind fun o =>
  o.elim (ret (False, 0, 0)) (Γ.fin Bp εm Θ)
lemma FG.labJ {S} (h1 : ∀ ε ∈ [εu + 1 / q, 1 / q, εm, 1 / Fintype.card Kp], ε ∈ S) (h3 : ∀ a ∈ ua, ∀ n ∈ [2 * a, 3 * a], (n : ℚ) / q ∈ S)
    (h : ∀ i < Γ.J, ∀ s ∈ (Γ.Ls i).ps, ((2 * s.1 : ℕ) : ℚ) / q ∈ S) : LabS S (Γ.frontJ B pt Bp εm εu Θ u) :=
  .round (h1 _ (by simp)) fun _ _ => (lab_digits _ _ _ _ _ fun a e => h3 a e _ (by simp)).bind fun _ =>
    (lab_runs _ _ (h1 _ (by simp)) (fun a e => h3 a e _ (by simp)) _ _ h).bind fun
      | none => .ret | some _ => .round (h1 _ (by simp)) fun _ _ => (lab_desc _ (h1 _ (by simp)) _ _).bind fun _ => .ret
variable {pt εm εu Θ u}
theorem FG.junction_sound {N : ℕ} (hp : Set.InjOn pt (Set.Iic N)) (hN : ∀ a ∈ ua, 1 ≤ a ∧ 3 * a ≤ N) (h0 : 0 ≤ εu)
    (hu : ∀ d : Grid ua → K, d ≠ 0 → Pr (fun c => ∑ i, u c i * d i = 0) ≤ εu) (hΘ : ∀ e ≠ 0, Pr (fun c => Θ c e = 0) ≤ εm) (Om : P → Kp) :
    Red (Γ.frontJ B pt Bp εm εu Θ u) (Γ.Rel fun p => Bp.e.repr (Om p)) (Out.no Om) (Out.yes Om) := by
  set W : P → V → Z2 := fun p => Bp.e.repr (Om p)
  have rest := fun s => (runs_rd B hp hN Γ.Ls _ Γ.J s).bind (z := (False, 0, 0)) False.elim False.elim (Γ.fin_rd Bp hΘ Om)
  have dg : Dg (fun t : (G → K) × (G → K) => t.1 ⬝ᵥ t.2) 2 := .sum _ fun g =>
    have l := Dg.lin (LinearMap.proj (R := K) (φ := fun _ => K) g); (l.comp (.fst K _ (G → K))).mul (l.comp (.snd K _ _))
  let d : Cu → E ⊕ I → K := fun c => Sum.elim (fun e => ∑ i, Γ.A e i ⬝ᵥ upb K (Γ.top W i) - Γ.c e) fun j => ∑ i, u c i * Γ.Jn j ⬝ᵥ upb K (Γ.top W i)
  refine .round (fun _ τ => ∑ s, τ.2 s * d τ.1 s = 0) (fun k _ => le_trans (Pr_step (fun c => d c = 0)
      (fun τ : Cu × (E ⊕ I → K) => ∑ s, τ.2 s * d τ.1 s = 0) (c := 1 / q) (by positivity) fun c e => Pr_aff (d := d c) (c := 0) (.inl e)) (add_le_add ?_ le_rfl))
    (fun k => ⟨(), fun τ => by simp [d, k.1, k.2]⟩) fun _ τ => .bind (.iff (digits_rd hp dg one_le_two 0 _ _ _ _ _
      (fun i => (∑ e, τ.2 (.inl e) • Γ.A e i + u τ.1 i • ∑ j, τ.2 (.inr j) • Γ.Jn j, upb K (Γ.top W i))) (fun a e => by have := hN a e; omega) fun _ => rfl) ?_)
      fun o => (rest _).iff ?_
  · by_cases r : ∀ i j, Γ.Jn j ⬝ᵥ upb K (Γ.top W i) = 0
    · rw [Pr_false fun c z => k ⟨fun e => sub_eq_zero.1 (congrFun z (.inl e)), r⟩]; exact h0
    · push Not at r
      obtain ⟨i, j, r⟩ := r
      exact (Pr_mono fun c z => congrFun z (.inr j)).trans (hu _ fun z => r (congrFun z i))
  · simp only [d, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_sub, sum_sub_distrib, wt_one, one_mul, add_dotProduct, sum_dotProduct,
      smul_dotProduct, mul_sum, smul_eq_mul, LinearMap.zero_apply, add_zero, sum_add_distrib, mul_left_comm (τ.2 _)]
    rw [sum_comm, sum_comm (s := (univ : Finset I))]
    constructor <;> intro y <;> linear_combination -y
  · change _ ↔ Cl (Γ.top W) _
    simp [Cl, tv_eq, Prod.fst_sum, Prod.snd_sum, sum_add_distrib, smul_smul, sum_smul]
end SampledLists.TerminalLayers
#print axioms SampledLists.TerminalLayers.FG.junction_sound
