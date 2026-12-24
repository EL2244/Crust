import Bisection.Certificate.LastStep
import Bisection.Certificate.RoundBounds
import Bisection.Rule.LastStep

/-! # The program bounds the last step from below

The number `lastStep`, times `κ² / 2 ^ 80`, is at most the right-hand side of (7.8). The program first adds up the views
of each kind, so that only a few pairs of tables are left to multiply. -/

noncomputable section

open Finset
open Complexity (sum_map_flatMap)

namespace Bisection.Certificate

variable {α β : Type}

private theorem nodup_eraseDups [DecidableEq α] : ∀ l : List α, l.eraseDups.Nodup
  | [] => by simp
  | a :: l => by
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], nodup_eraseDups _⟩
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem sum_map_zipIdx (l : List α) (f : α × ℕ → ℝ) (g : α → ℝ) (h : ∀ a i, l[i]? = some a → f (a, i) = g a) :
    (l.zipIdx.map f).sum = (l.map g).sum := by
  rw [List.map_congr_left (g := g ∘ Prod.fst) fun e mem => h e.1 e.2 (List.mem_zipIdx_iff_getElem?.1 mem),
    ← List.map_map, List.zipIdx_map_fst]

private theorem sum_map_filterMap (l : List α) (f : α → Option β) (g : β → ℝ) :
    ((l.filterMap f).map g).sum = (l.map fun a => (f a).elim 0 g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [h, ih]

/-- `edgeTotal` over the pairs of kinds that satisfy `G`. -/
private theorem edgeTotal_kinds_le [DecidableEq α] (S : ℕ) {X : ℕ} (hX : X ≤ 176) {kinds : List α}
    (distinct : kinds.Nodup) (terms : α → List Term) (G : α → α → Bool) :
    κ ^ 2 * (edgeTotal S X (kinds.map terms) (kinds.zipIdx.flatMap fun a => kinds.zipIdx.filterMap fun b =>
        if G a.1 b.1 then some (a.2, b.2) else none) / 2 ^ 80) ≤
      ∑ a ∈ kinds.toFinset, ∑ b ∈ kinds.toFinset, edgeSum (total (terms a)) (total (terms b)) * ind (G a b) := by
  refine (edgeTotal_le S hX _ _ fun pair mem => ?_).trans_eq ?_
  · simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at mem
    obtain ⟨a, -, b, hb, -, rfl⟩ := mem
    simpa using List.snd_lt_of_mem_zipIdx hb
  · simp only [sum_map_flatMap, sum_map_filterMap, List.sum_toFinset _ distinct]
    refine sum_map_zipIdx _ _ _ fun a i ha => sum_map_zipIdx _ _ _ fun b j hb => ?_
    cases h : G a b <;> simp [ind, ha, hb]

/-- The terms of one kind add up to at most the mass of the views of that kind. -/
theorem total_kind_le (c : Bool) (P : State) (kind : Kind) (x y : ℤ) :
    total (((kindsAndTerms c P).filter (·.1 = kind)).map (·.2)) x y ≤
      ∑ v ∈ views, viewMass P.masses P.masses v x y * ind (kindOf c v.1 v.2.1 v.2.2 = kind) := by
  refine le_trans (le_of_eq ?_) (terms_le_views P P _ (fun _ => ind_nonneg _) x y)
  rw [total, List.map_map, sum_map_filter_eq_mul_ind, kindsAndTerms]
  simp only [List.map_append, List.sum_append, sum_map_flatMap, List.map_map, sum_messageList, Function.comp_def,
    pinnedTerm, State.masses]

/-- A reply that is at least what a vertex needs gives it the color. -/
theorem takes_of_needs_le {c : Bool} (v w : View)
    (enough : (kindOf c v.1 v.2.1 v.2.2).needs ≤ w.sends c) : v.takes c (w.sends c) := by
  change (messageList.reverse.find? (v.takes c)).getD 6 ≤ _ at enough
  cases found : messageList.reverse.find? (v.takes c) with
  | none =>
    have : w.sends c ≤ 5 := (Ψ_range ..).2
    rw [found, Option.getD_none] at enough
    omega
  | some m =>
    rw [found] at enough
    exact (View.Le.refl v).takes enough (List.find?_some found)

/-- Sums over kinds, bounded by sums over what they are kinds of. -/
private theorem sum_kinds_le [DecidableEq β] {s : Finset α} (t : Finset β) {kind : α → β} {p : α → ℝ} {d : β → ℝ}
    (p₀ : ∀ a, 0 ≤ p a) (h : ∀ b, d b ≤ ∑ a ∈ s, p a * ind (kind a = b)) (g : β → ℝ) (g₀ : ∀ b, 0 ≤ g b) :
    ∑ b ∈ t, d b * g b ≤ ∑ a ∈ s, p a * g (kind a) := by
  refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (h b) (g₀ b)).trans ?_
  simp only [sum_mul]
  refine sum_comm.trans_le (sum_le_sum fun a _ => ?_)
  by_cases mem : kind a ∈ t <;> simp [ind, mem, mul_nonneg (p₀ a) (g₀ (kind a))]

/-- The program's result is at most the right-hand side of (7.8). -/
theorem lastStep_le_sum (c : Bool) (P : State) {F : Bool → Bool → Bool} (mono : IsIncreasing F) :
    κ ^ 2 * (lastStep c P F / 2 ^ 80) ≤ ∑ v ∈ views, ∑ w ∈ views,
      edgeSum (viewMass P.masses P.masses v) (viewMass P.masses P.masses w) * ind (v.meets c F w) := by
  have mass₀ (x y : ℤ) (v : View) := viewMass_nonneg P.masses_nonneg v x y
  refine le_trans (le_of_eq (by rw [lastStep, termsByKind, pairsOfKinds, kindList])) ((edgeTotal_kinds_le 352 le_rfl
    (nodup_eraseDups ((kindsAndTerms c P).map (·.1)))
    (fun kind => ((kindsAndTerms c P).filter (·.1 = kind)).map (·.2))
    fun a b => F (a.needs ≤ b.sends) (b.needs ≤ a.sends)).trans ?_)
  generalize ((kindsAndTerms c P).map (·.1)).eraseDups.toFinset = kinds
  rw [sum_edgeSum_mul, sum_edgeSum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_) (sq_nonneg κ)
  simp only [mul_assoc, ← mul_sum]
  refine (sum_kinds_le kinds (mass₀ x y) (total_kind_le c P · x y) _
    fun _ => sum_nonneg fun _ _ => mul_nonneg (total_nonneg ..) (ind_nonneg _)).trans ?_
  refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (mass₀ x y v)
  refine (sum_kinds_le kinds (mass₀ y x) (total_kind_le c P · y x) _ fun _ => ind_nonneg _).trans ?_
  refine sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ind_mono (mono _ _ _ _ ?_ ?_)) (mass₀ y x w)
  · exact fun enough => takes_of_needs_le v w (of_decide_eq_true enough)
  · exact fun enough => takes_of_needs_le w v (of_decide_eq_true enough)

end Bisection.Certificate
