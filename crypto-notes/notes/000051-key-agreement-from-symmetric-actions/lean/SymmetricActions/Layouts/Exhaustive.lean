import SymmetricActions.Classes.Affected
import SymmetricActions.Layouts.Root
import SymmetricActions.Layouts.Usable

/-! # Trying every set with its tied points (Section 13)

In time `n ^ O(√n)` the parties try every set `Y` of `b` points, and every set `W` of at most `√n` points that might be tied
to it. If none of these is a false symmetry, then the points can be sorted with about `√n` guessed points. -/

noncomputable section
namespace SymmetricActions
open Equiv Filter Finset Complexity LocalSymmetries

namespace Layouts
variable {n b s r : ℕ} {K : Subgroup (Perm (Fin n))} {looksTrue : Claim n → Prop}

/-- Whenever `b` points look interchangeable while any one point outside `W` is held still, and `W` has at most `s` points,
symmetries that move only `W` are transitive on the `b` points. -/
def SmallSymmetriesAreTrue (K : Subgroup (Perm (Fin n))) (looksTrue : Claim n → Prop) (b s : ℕ) : Prop :=
  ∀ Y W : Finset (Fin n), #Y = b → Y ⊆ W → #W ≤ s →
    (∀ p ∉ W, ∀ σ : Perm (Fin n), (∀ a ∉ Y, σ a = a) → looksTrue (agrees σ (Y ∪ {p}))) →
    ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ∃ g ∈ K, g u = v ∧ g.support ⊆ W

/-- If small symmetries are true, then the points can be sorted (Lemma 13.8). -/
theorem SmallSymmetriesAreTrue.sortable (real : SmallSymmetriesAreTrue K looksTrue b s) (three : 3 ≤ b) (le : b ≤ s)
    (two : 2 ≤ n) (square : n < (s + 1) ^ 2) (log : n ^ 5 ≤ 2 ^ b) {B : ℝ} (budget : (s * (16 * b ^ 4) : ℕ) ≤ B) :
    Sortable K looksTrue (14 * (s * b ^ 2)) B := by
  obtain ⟨w, pos, below, above⟩ : ∃ w, 0 < w ∧ b * w ≤ s ∧ s < b * (w + 1) :=
    ⟨s / b, Nat.div_pos le (by omega), Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ (by omega)⟩
  have total : n < 2 * s * (2 * b * w) := square.trans_le (sq (s + 1) ▸ Nat.mul_le_mul (by omega) (by nlinarith))
  have few : n < 2 ^ b := (pow_one n).ge.trans_lt ((Nat.pow_lt_pow_right two (by decide)).trans_le log)
  have grows : s ≤ s * b ^ 2 := Nat.le_mul_of_pos_right s (by positivity)
  refine ⟨1, b, 4 * b ^ 2 / w, le_rfl, by positivity, le_trans ?_ budget, ?_⟩
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact_mod_cast (by linarith [Nat.mul_le_mul_left (4 * b ^ 3) total.le] : 4 * b ^ 2 * n * b ≤ s * (16 * b ^ 4) * w)
  rintro marks L single respects passes ⟨o, large⟩
  have large : s < #(L.classOf o) :=
    (Nat.le_mul_of_pos_right s (by positivity)).trans_lt (Nat.cast_lt.1 (budget.trans_lt large))
  refine or_iff_not_imp_left.2 fun stuck => ?_
  -- Without a free mark, every piece affects many points.
  have many (t : ℕ) (ht : 3 ≤ t) (hC : L.Resists (L.classOf o) t) (Y) (hY : Y ⊆ L.classOf o) (card : #Y = b)
      (free : L.Free ∅ Y) : b * w < #(L.affected Y) := below.trans_lt <| not_le.1 fun small => stuck <|
    hC.hasFreeMark_of_affected ht respects single (by omega) (by omega) (by omega)
      (fun Z hZ card _ small => real Z _ card (hC.subset_affected hZ) small fun p hp σ fix => passes _ _ <|
        union_comm {p} Z ▸ hC.holds_of_free hZ (not_not.1 (mt mem_affected.2 hp)) (by rw [card_singleton]; omega) fix)
      hY card free small
  obtain ⟨F, small, sub, paid⟩ := exists_halving_set (fun _ => classOf_eq) (below.trans_lt large) three pos
    (by simpa using few) (m := 4 * (s * b ^ 2))
    (by rw [Fintype.card_fin]; linarith [Nat.mul_lt_mul_of_pos_left total (show 0 < b by omega)]) (by omega) many
  refine ⟨pointMarks F, L.halved F, fun _ h => (card_of_mem_pointMarks h).le, ⟨o, sub (self_mem_classOf (by omega))⟩,
    halves_pointMarks small fun _ => mem_halved.1,
    fun p _ => few.trans_le (Nat.le_mul_of_pos_right _ (card_pos.2 ⟨p, self_mem_classOf (by omega)⟩)), ?_⟩
  have count : guesses (pointMarks F) ≤ 2 ^ (b * #F) :=
    (guesses_pointMarks_le two F).trans (by simpa only [pow_mul] using Nat.pow_le_pow_left log #F)
  refine le_trans (by rw [Real.rpow_natCast]; exact_mod_cast count)
    (Real.rpow_le_rpow_of_exponent_le (y := (b * #F : ℕ)) one_le_two ?_)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact_mod_cast (by linarith [Nat.mul_le_mul_left b paid] : b * #F * w ≤ 4 * b ^ 2 * #(L.halved F))

/-- The layout whose anchors and cells are the single points `o` and `Y`, and which leaves the points of `W` free. -/
abbrev pointLayout (o : Fin 3 → Fin n) (Y W : Finset (Fin n)) : Layout n := ⟨1, fun i _ => o i, (sorted Y).map ({·}), Wᶜ⟩

/-- The candidates of Construction 13.1. -/
def exhaustive (n : ℕ) : List (Layout n) :=
  (allOf ((Fin 3 → Fin n) × {Y : Finset (Fin n) // #Y ≤ n.sqrt} × {W : Finset (Fin n) // #W ≤ n.sqrt})).map
    fun c => pointLayout c.1 c.2.1 c.2.2

theorem ptime_exhaustive : PTime (clock Nat.sqrt) exhaustive := by
  have hn := ptime_degree (d := Nat.sqrt)
  have time : PTime (clock Nat.sqrt) fun n => n ^ n.sqrt := PTree.self.snd
  have sets : Listed (clock Nat.sqrt) fun n => {Y : Finset (Fin n) // #Y ≤ n.sqrt} :=
    .card_le (by ptime) (by ptime) <| ((time.pbound.pow 2).add (.const 2)).of_le fun n => by
      rw [Fintype.card_fin, pow_right_comm]
      obtain _ | _ | n := n
      exacts [by simp, by simp, (Nat.pow_le_pow_left (by nlinarith) _).trans (Nat.le_add_right _ _)]
  have anchors : Listed (clock Nat.sqrt) fun n => Fin 3 → Fin n := .piConst _ (by ptime)
  unfold exhaustive pointLayout
  ptime

/-- If no usable candidate is a false symmetry, then small symmetries are true (Lemma 13.6). -/
theorem smallSymmetriesAreTrue (three : 3 ≤ b) (le : b ≤ n.sqrt) (two : 2 ≤ n) (cells : n ≤ (b - 3) ^ r)
    (none : ∀ L ∈ exhaustive n, L.Valid → L.ζ ≤ 1 → n ≤ L.cells.length ^ r → #(L.points ∪ L.rest)ᶜ ≤ n.sqrt →
      #L.points ≤ b → ¬L.IsFalseSymmetry K looksTrue) : SmallSymmetriesAreTrue K looksTrue b n.sqrt := by
  rintro Y W rfl sub small looks u hu v hv ne
  obtain ⟨x, hx, new⟩ := exists_mem_notMem_of_card_lt_card (s := {u, v}) (card_le_two.trans_lt three)
  obtain ⟨xu, xv⟩ : x ≠ u ∧ x ≠ v := by simpa using new
  let L := pointLayout ![u, v, x] (Y \ {u, v, x}) W
  have points : L.points = Y := by
    ext p
    simp [Layout.mem_points, L, Fin.exists_fin_succ]
    grind
  have valid : L.Valid := by
    refine ⟨?_, List.pairwise_map.2 ((nodup_sorted _).imp disjoint_singleton.2), ?_, card_pos.1 ?_⟩
    · simp [L, Fin.forall_fin_succ, ne, ne.symm, xu, xu.symm, xv, xv.symm]
    · simp [L, Fin.forall_fin_succ]; grind
    · have := Nat.sqrt_lt_self two
      rw [card_compl, Fintype.card_fin]; omega
  have real := none L
    (List.mem_map.2 ⟨(_, ⟨_, (card_le_card sdiff_subset).trans le⟩, ⟨W, small⟩), mem_allOf _, rfl⟩) valid le_rfl
    (cells.trans (Nat.pow_le_pow_left (by
      rw [List.length_map, length_sorted]
      exact (Nat.sub_le_sub_left card_le_three _).trans (le_card_sdiff _ _)) r))
    ((card_le_card fun p => by simp [L]).trans small) (congrArg card points).le
  obtain ⟨g, hg, agrees⟩ := not_not.1 <| not_and.1 real <| by
    have rotates (β : Cluster n 1) (hβ : ∀ k, β k ∈ Y) (p) (hp : p ∈ Wᶜ) : looksTrue (L.claim β {p}) := by
      rw [Layout.claim, points]
      exact looks p (mem_compl.1 hp) _ fun a ha =>
        rotation_apply_of_ne (fun _ e => ha (e ▸ hu)) (fun _ e => ha (e ▸ hv)) fun k e => ha (e ▸ hβ k)
    exact ⟨rotates _ fun _ => hx, List.forall_mem_map.2 fun y hy =>
      ⟨fun _ => y, fun i j _ => Subsingleton.elim (α := Fin 1) i j, fun _ => mem_singleton_self y,
        rotates _ fun _ => (mem_sdiff.1 (mem_sorted.1 hy)).1⟩⟩
  have agrees (p : Fin n) (hp : p ∈ Y ∪ Wᶜ) := agrees p _ (mem_agrees.2 ⟨points.symm ▸ hp, rfl⟩)
  refine ⟨g, hg, (agrees u (mem_union_left _ hu)).trans
    (rotation_apply_first (valid.apart_anchors (by decide)) (valid.apart_anchors (by decide)) (0 : Fin 1)),
    fun p moved => ?_⟩
  by_contra hp
  exact Perm.mem_support.1 moved ((agrees p (by simp [hp])).trans
    (rotation_apply_of_ne (fun _ e => hp (e ▸ sub hu)) (fun _ e => hp (e ▸ sub hv)) fun _ e => hp (e ▸ sub hx)))

end Layouts

open Layouts in
/-- **Step 3 for Theorem 5.1.** Parties with time `n ^ O(√n)` have enough layouts for a solver with time `2 ^ n ^ e`. -/
theorem enoughLayouts_power {e : ℝ} (half : 1 / 2 < e) : EnoughLayouts Nat.sqrt fun n => (n : ℝ) ^ e := by
  obtain ⟨r, pos, budget⟩ := exists_sqrt_mul_root_le (lt_min half one_half_lt_one) 16 4
  have hn := ptime_degree (d := Nat.sqrt)
  obtain ⟨layouts, usable, narrow, complete⟩ :=
    exists_usable (w := root r) (by ptime) (by unfold root; ptime) ptime_exhaustive 1 (2 * r)
  refine ⟨layouts, usable, fun C => ?_⟩
  filter_upwards [budget, eventually_ge_atTop 2, eventually_lt_root pos 5, eventually_pow_le_two_pow_root pos 5,
    eventually_pow_le_two_pow_root pos C] with n budget two six log logC
  have one : (1 : ℝ) ≤ n := by exact_mod_cast one_le_two.trans two
  have fits := budget.trans (Real.rpow_le_rpow_of_exponent_le one (min_le_right _ _))
  rw [Real.rpow_one, Nat.cast_le] at fits
  have cells := lt_root_pow pos n
  have narrow := narrow n
  have complete := complete n
  generalize root r n = b at *
  have square : n < (n.sqrt + 1) ^ 2 := n.lt_succ_sqrt'
  have sqrt_pos : 0 < n.sqrt := Nat.le_sqrt.2 (by omega)
  have grows {i j : ℕ} (h : i ≤ j) : n.sqrt * b ^ i ≤ n.sqrt * b ^ j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have le : b ≤ n.sqrt := by nlinarith [grows (show 1 ≤ 4 by decide)]
  have wide := grows (Nat.zero_le 2)
  refine ⟨14 * (n.sqrt * b ^ 2), by linarith, by linarith [grows (show 2 ≤ 4 by decide)], ?_,
    fun L hL => by linarith [narrow L hL], fun K looksTrue none => ?_⟩
  all_goals replace budget := budget.trans (Real.rpow_le_rpow_of_exponent_le one (min_le_left _ _))
  · refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le one_le_two budget)
    rw [Real.rpow_natCast, pow_mul]
    exact_mod_cast (Nat.pow_le_pow_left logC _).trans <| (pow_mul ..).ge.trans <|
      Nat.pow_le_pow_right two_pos (by linarith [grows (show 3 ≤ 4 by decide), Nat.zero_le (n.sqrt * b ^ 4)])
  · refine (smallSymmetriesAreTrue (by omega) le two ?_ fun L hL valid ζ cells free points =>
      none L (complete L hL valid ζ cells free points)).sortable (by omega) le two square log budget
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ b by omega)
    rw [pow_mul, Nat.add_sub_cancel]
    exact cells.le.trans (Nat.pow_le_pow_left (by nlinarith) r)

end SymmetricActions
