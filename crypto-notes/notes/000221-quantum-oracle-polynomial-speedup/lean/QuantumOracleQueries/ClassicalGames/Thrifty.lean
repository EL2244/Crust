import QuantumOracleQueries.Fakes.Attacks
import Shared.Probability.Concentration.Jensen

/-!
# A short list of positions to blame

Suppose that the real oracle is uniform except on `q` positions `σ`, which Eve does not know. One of her fakes becomes a real
oracle when it is corrected on the positions of `σ` that she has not read, so the attack can tell the difference only if it looks
at those. But whenever she sees it look at one, she reads it, and that can happen only `q` times. So in a typical round the attack
pays them very little attention.
-/

noncomputable section
namespace QuantumOracleQueries
open Finset

/-- Jensen's inequality, for bounds of the form that the hybrid argument gives. -/
theorem close_bind_sqrt {Ξ α : Type} (μ : Law Ξ) {f g : Ξ → Law α} {K : ℝ} {p : Ξ → ℝ} (hK : 0 ≤ K) (hp : ∀ ξ, 0 ≤ p ξ)
    (h : ∀ ξ ∈ μ.support, Close (K * √(p ξ)) (f ξ) (g ξ)) : Close (K * √(μ.ex p)) (μ.bind f) (μ.bind g) := fun E =>
  calc |(μ.bind f).pr E - (μ.bind g).pr E|
      ≤ μ.ex fun ξ => |(f ξ).pr E - (g ξ).pr E| := by rw [Law.pr_bind, Law.pr_bind, ← Law.ex_sub]; exact Law.abs_ex_le _ _
    _ ≤ K * μ.ex fun ξ => √(p ξ) := (Law.ex_mono_support _ fun ξ hξ => h ξ hξ E).trans_eq (Law.ex_const_mul ..)
    _ ≤ K * √(μ.ex p) := mul_le_mul_of_nonneg_left (μ.jensen_sqrt fun ξ _ => hp ξ) hK

variable {X Y Out Out' : Type}

/-! ## Views -/

namespace ClassicalQueryAlgorithm
variable {B : ClassicalQueryAlgorithm X Y Out} {H : X → Y} {j : ℕ} {ρ : List (X × Y)}

theorem length_of_mem_view (h : ρ ∈ (B.view H j).support) : ρ.length = j := by
  induction j generalizing ρ with
  | zero => simpa [view] using h
  | succ j ih =>
    obtain ⟨before, hb, i, -, rfl⟩ := by simpa [view] using h
    simp [ih hb]

/-- The oracle agrees with the answers that it gave. -/
theorem reprogram_of_mem_view [DecidableEq X] (h : ρ ∈ (B.view H j).support) : reprogram ρ H = H := by
  induction j generalizing ρ with
  | zero => rw [List.length_eq_zero_iff.1 (length_of_mem_view h), reprogram_nil]
  | succ j ih =>
    obtain ⟨before, hb, i, -, rfl⟩ := by simpa [view] using h
    simp [reprogram_append, ih hb]

/-- Going back to round `j` is the same as stopping there. -/
theorem view_map_take {J : ℕ} (le : j ≤ J) : (B.view H J).map (·.take j) = B.view H j := by
  induction J, le using Nat.le_induction with
  | base => exact (Law.map_congr_support _ fun ρ h => List.take_of_length_le (length_of_mem_view h).le).trans (Law.map_id _)
  | succ J le ih =>
    refine (Law.bind_congr_support (B.view H J) (f := fun ρ => (B.next ρ).map fun i => (ρ ++ [(i, H i)]).take j)
      fun ρ h => ?_).trans ih
    simp only [List.take_append_of_le_length (le.trans (length_of_mem_view h).ge), Law.map_const]

end ClassicalQueryAlgorithm

/-! ## The argument -/

namespace Attack
variable [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] (A : Attack X Y Out) (B : ClassicalQueryAlgorithm X Y Out')
  (σ : List (X × Y))

/-- The probability that, after `j` rounds of `B`, the attack looks on a fake at an unread position of `σ`. -/
def discovery (j : ℕ) : ℝ := ((fake σ).bind (B.view · j)).ex fun ρ => (A.fakeLook ρ).pr (· ∈ dom σ \ dom ρ)

theorem discovery_nonneg (j : ℕ) : 0 ≤ A.discovery B σ j := Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _

/-- If a discovery is unlikely, then a fake is as good as the real oracle. -/
theorem close_of_discovery (j : ℕ) : Close (2 * A.queries * √(A.discovery B σ j))
    ((fake σ).bind A.run) (((fake σ).bind (B.view · j)).bind A.fakeRun) := by
  have corrected : (fake σ).bind A.run =
      ((fake σ).bind (B.view · j)).bind fun ρ => (unif (X → Y)).bind fun G => A.run (reprogram σ (reprogram ρ G)) :=
    Law.ext' fun φ => by simpa [fake_append, ex_fake] using B.ex_view_fake σ j fun _ H => (A.run H).ex φ
  rw [corrected]
  refine close_bind_sqrt _ (by positivity) (fun _ => Law.pr_nonneg _ _) fun ρ possible => ?_
  obtain ⟨H, hH, seen⟩ := Law.mem_support_bind.1 possible
  obtain ⟨G₀, -, rfl⟩ := Law.mem_support_map.1 hH
  refine close_bind_sqrt (unif (X → Y)) (g := fun G => A.run (reprogram ρ G))
    (p := fun G => (A.look (reprogram ρ G)).pr (· ∈ dom σ \ dom ρ)) (by positivity) (fun _ => Law.pr_nonneg _ _) fun G _ => ?_
  refine (A.hybrid (reprogram ρ G) _).symm.mono
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Law.pr_mono _ fun i differ => ?_)) (by positivity))
  -- The correction changes nothing outside `σ`, and nothing that has been read.
  have inσ : i ∈ dom σ := by_contra fun h => differ (reprogram_of_notMem h _).symm
  refine mem_sdiff.2 ⟨inσ, fun read => differ ?_⟩
  rw [reprogram_of_mem read G (reprogram σ G₀), ClassicalQueryAlgorithm.reprogram_of_mem_view seen]
  exact reprogram_of_mem inσ _ _

/-- An algorithm that reads wherever the attack looks makes at most one discovery for each position of `σ`. -/
theorem sum_discovery_le (reads : B.next = A.fakeLook) (R : ℕ) : ∑ j ∈ range R, A.discovery B σ j ≤ (dom σ).card := by
  suffices ∑ j ∈ range R, A.discovery B σ j = ((fake σ).bind (B.view · R)).ex fun ρ => (dom σ ∩ dom ρ).card from
    this.trans_le (Law.ex_le_const _ fun _ => Nat.cast_le.2 (card_le_card inter_subset_left))
  have count (ρ : List (X × Y)) (i : X) (y : Y) : ((dom σ ∩ dom (ρ ++ [(i, y)])).card : ℝ) =
      (dom σ ∩ dom ρ).card + if i ∈ dom σ \ dom ρ then 1 else 0 := by
    split_ifs with new
    · rw [show dom σ ∩ dom (ρ ++ [(i, y)]) = insert i (dom σ ∩ dom ρ) by ext; simp at new ⊢; grind,
        card_insert_of_notMem (by simp_all), Nat.cast_succ]
    · rw [show dom σ ∩ dom (ρ ++ [(i, y)]) = dom σ ∩ dom ρ by ext; simp at new ⊢; grind, add_zero]
  induction R with
  | zero => simp [ClassicalQueryAlgorithm.view]
  | succ R ih =>
    rw [sum_range_succ, ih]
    simp only [discovery, Law.ex_bind, B.ex_view_succ, count, Law.ex_add, Law.ex_const, reads, Law.pr_eq]

/-- **Stopping at a random round** brings Eve within `2 T √(q / R)` of the attack. -/
theorem close_thriftyEve {q : ℕ} (short : σ.length ≤ q) (R : ℕ) [NeZero R] :
    Close (2 * A.queries * √(q / R)) ((fake σ).bind A.run) ((fake σ).bind (thriftyEve A.look A.run R).run) := by
  set B := thriftyEve A.look A.run R
  have stops (H : X → Y) : B.run H = (unif (Fin R)).bind fun j => (B.view H j).bind A.fakeRun :=
    (Law.bind_comm ..).trans (Law.bind_congr _ fun j =>
      congrArg (·.bind A.fakeRun) (ClassicalQueryAlgorithm.view_map_take (B := B) (Nat.le_sub_one_of_lt j.2)))
  have average := close_bind_sqrt (unif (Fin R)) (by positivity) (fun j => A.discovery_nonneg B σ j)
    fun j _ => A.close_of_discovery B σ j
  rw [Law.bind_const] at average
  rw [funext stops, Law.bind_comm]
  refine average.mono (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
  rw [ex_unif, Fintype.card_fin, Fin.sum_univ_eq_sum_range (A.discovery B σ)]
  exact div_le_div_of_nonneg_right
    ((A.sum_discovery_le B σ rfl R).trans (Nat.cast_le.2 ((card_dom_le σ).trans short))) R.cast_nonneg

end Attack
end QuantumOracleQueries
