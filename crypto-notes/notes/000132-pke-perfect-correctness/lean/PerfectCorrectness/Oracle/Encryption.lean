import PerfectCorrectness.Oracle.Scheme
import PerfectCorrectness.Oracle.Stages

/-!
# Encryption survives the changes (Theorem 5.1(a))

At the security parameter `n`, the scheme uses the largest active level `ℓ ≤ n ^ θ`. The stages that start at or below `ℓ`
make few changes, and the changes of the later stages are out of the attacker's reach.
-/

noncomputable section
namespace PerfectCorrectness.Separation.Gaps
open Complexity Cryptography Filter Oracle

open Classical in
/-- The largest active level that is at most `N`. -/
def top (G : Gaps) (N : ℕ) : ℕ := Nat.findGreatest G.Active N

variable {G : Gaps} {B O : Oracle} {s : ℕ → ℕ} {θ ℓ N j : ℕ}

theorem active_top : G.Active (G.top N) :=
  open Classical in Nat.findGreatest_spec (P := G.Active) N.zero_le fun _ h => (Nat.not_lt_zero _ h).elim

theorem le_top (active : G.Active ℓ) (le : ℓ ≤ N) : ℓ ≤ G.top N := open Classical in Nat.le_findGreatest le active

/-- Inside a gap, the scheme falls back on the level just below it. -/
theorem top_cases (G : Gaps) (N : ℕ) : G.top N = N ∨ ∃ j, G.top N = G.start j ∧ G.start j < N ∧ N ≤ G.stop j := by
  have le : G.top N ≤ N := open Classical in Nat.findGreatest_le N
  by_cases active : G.Active N
  · exact .inl (le.antisymm (le_top active le_rfl))
  simp only [Active, not_forall, not_lt] at active
  obtain ⟨j, above, below⟩ := active
  exact .inr ⟨j, le_antisymm (not_lt.1 fun h => (active_top j h).not_ge (le.trans below))
    (le_top (G.active_start j) above.le), above, below⟩

/-- The honest parties find their level by asking for the marks. -/
theorem Reprogrammed.computes_top (h : G.Reprogrammed B O) (base : IsBase G B) (θ : ℕ) :
    O.Computes enc fun n => G.top (n ^ θ) := by
  have mark (ℓ : ℕ) : O (List.replicate (96 * ℓ + 1) false) = true ↔ G.Active ℓ := by
    obtain ⟨_, -, changed⟩ := h
    have length : (List.replicate (96 * ℓ + 1) false).length = 96 * ℓ + 1 := List.length_replicate
    generalize List.replicate (96 * ℓ + 1) false = w at length ⊢
    have at_level : ℓ = level w := by unfold level; omega
    rw [show O w = B w from by_contra fun ne => let ⟨_, _, free⟩ := changed w ne; free.2.2 (by omega), at_level]
    exact ⟨fun yes => by_contra fun gap => by simp [base.silent w gap] at yes, fun active => base.marked w active (by omega)⟩
  have bound : PTime enc fun n : ℕ => n ^ θ := by ptime
  have marks : O.Computes enc fun n : ℕ => (List.range (n ^ θ + 1)).map fun ℓ => O (List.replicate (96 * ℓ + 1) false) :=
    OTime.map (f := fun _ ℓ => O (List.replicate (96 * ℓ + 1) false)) (by ptime) (Computes.ask (by ptime))
  refine ((Computes.of_ptime bound).pair marks).post fun e h => ?_
  have search {N : ℕ → ℕ} {l : ℕ → List Bool} (hN : PTime e N) (hl : PTime e l) :
    PTime e fun n => Nat.findGreatest (fun ℓ => (l n).getD ℓ false = true) (N n) := by ptime
  refine (search h.fst h.snd).congr fun n => ?_
  have congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] {N : ℕ} (same : ∀ ℓ < N + 1, P ℓ ↔ Q ℓ) :
      Nat.findGreatest P N = Nat.findGreatest Q N := by
    induction N with
    | zero => rfl
    | succ N ih => simp only [Nat.findGreatest_succ, same _ (Nat.lt_succ_self _), ih fun ℓ h => same ℓ (by omega)]
  exact open Classical in congr fun ℓ lt => by simp [lt, mark]

/-- The stages that start at or below the level `ℓ` make at most `4 ^ ℓ` changes. -/
theorem Reprogrammed.exists_early_changes (h : G.Reprogrammed B O) (large : 5 ≤ ℓ) : ∃ Δ : Finset (List Bool),
    Δ.card ≤ 4 ^ ℓ ∧ ∀ w, (∀ j, ℓ < G.start j → level w ≤ G.stop j) → O w ≠ B w → w ∈ Δ := by
  obtain ⟨Δ, few, changed⟩ := h
  refine ⟨((Finset.range (ℓ + 1)).filter (G.start · ≤ ℓ)).biUnion Δ, ?_, fun w low ne => ?_⟩
  · have linear : (ℓ + 1) * 2 ≤ 2 ^ ℓ := by
      induction ℓ, large using Nat.le_induction with
      | base => norm_num
      | succ ℓ _ ih => rw [pow_succ]; omega
    calc _ ≤ _ * (2 * 2 ^ ℓ) := Finset.card_biUnion_le_card_mul _ _ _ fun j hj =>
          (few j).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right two_pos (Finset.mem_filter.1 hj).2))
      _ ≤ (ℓ + 1) * (2 * 2 ^ ℓ) := Nat.mul_le_mul_right _ ((Finset.card_filter_le ..).trans (by simp))
      _ ≤ 2 ^ ℓ * 2 ^ ℓ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ linear
      _ = 4 ^ ℓ := (mul_pow 2 2 ℓ).symm
  · obtain ⟨j, mem, free⟩ := changed w ne
    have early : G.start j ≤ ℓ := not_lt.1 fun late => free.1.not_ge (low j late)
    exact Finset.mem_biUnion.2 ⟨j, by simpa [early, Nat.lt_succ_iff] using (G.le_start j).trans early, mem⟩

theorem Reprogrammed.damage_le (h : G.Reprogrammed B O) (large : 5 ≤ ℓ) :
    damage (interface O ℓ) (interface B ℓ) ≤ 1 / (4 ^ ℓ : ℕ) := by
  obtain ⟨Δ, few, covers⟩ := h.exists_early_changes large
  refine (Separation.damage_le few fun w here => covers w fun j late =>
    here.trans_le (late.le.trans (G.start_le_stop j))).trans ?_
  have linear := linear_le_four_pow large
  rw [card_secret]
  generalize 4 ^ ℓ = Q at linear
  have pos : 0 < Q := by omega
  have count : 2 * Q * Q ≤ Q ^ 16 := calc
    _ ≤ Q * Q * Q := by gcongr; omega
    _ = Q ^ 3 := by ring
    _ ≤ _ := Nat.pow_le_pow_right pos (by omega)
  rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.2 (Nat.pow_pos pos)) (Nat.cast_pos.2 pos), one_mul]
  exact_mod_cast count

/-- Nothing is changed at the level just below a gap. -/
theorem Reprogrammed.damage_start (h : G.Reprogrammed B O) :
    damage (interface O (G.start j)) (interface B (G.start j)) ≤ 0 := by
  obtain ⟨_, -, changed⟩ := h
  refine (Separation.damage_le (Δ := ∅) (k := 0) le_rfl fun w here ne => ?_).trans (by simp)
  obtain ⟨i, -, above, below, -⟩ := changed w ne
  have := G.two_pow_lt_start (G.strictMono_start.lt_iff_lt.1 ((G.start_le_stop i).trans_lt (above.trans_eq here)))
  unfold level at here
  omega

theorem Reprogrammed.correct (h : G.Reprogrammed B O) (base : IsBase G B) (large : 5 ≤ G.top N) :
    (scheme (interface O (G.top N))).Correct (1 / 2 ^ N) := by
  obtain ⟨H, ideal⟩ := base.ideal (G.top N) active_top
  refine (correct_scheme _ H).mono ?_
  rw [← ideal]
  obtain top | ⟨j, top, -⟩ := G.top_cases N
  · refine (h.damage_le large).trans ?_
    rw [top]
    exact_mod_cast one_div_natCast_le (Nat.two_pow_pos N) (Nat.pow_le_pow_left (by decide : 2 ≤ 4) N)
  · rw [top]
    exact h.damage_start.trans (by positivity)

/-- An attacker that cannot reach the changes of the later stages has advantage at most `2 ^ -ℓ`. -/
theorem Reprogrammed.hides (h : G.Reprogrammed B O) (base : IsBase G B) (active : G.Active ℓ) (large : 5 ≤ ℓ) {S : ℕ}
    (small : S ≤ 2 ^ ℓ) (reach : ∀ j, ℓ < G.start j → S ≤ G.stop j) : IndistWith O.gates S (1 / (2 ^ ℓ : ℕ))
      ((scheme (interface O ℓ)).view fun _ => 0) ((scheme (interface O ℓ)).view fun _ => 1) := by
  obtain ⟨Δ, few, covers⟩ := h.exists_early_changes large
  have changes : FewChanges B O (S + 1) (4 ^ ℓ) :=
    ⟨Δ, few, fun w short => covers w fun j late => le_trans (by unfold level; omega) (reach j late)⟩
  have room : 6 * 2 ^ ℓ ≤ 4 ^ ℓ :=
    (Nat.mul_le_mul_right _ (le_trans (by decide) (Nat.pow_le_pow_right two_pos large))).trans (mul_pow 2 2 ℓ).ge
  have pos := Nat.two_pow_pos ℓ
  have ideal := indist_view _ (base.resists ℓ large active O (S + 1) (by omega) changes)
  have close (x : F2) := ((close_view _ _ x).mono (h.damage_le large)).indistWith (G := O.gates) (s := S)
  refine (((close 0).trans ideal).trans (close 1).symm).mono le_rfl ?_
  calc _ = (6 / (4 ^ ℓ : ℕ) : ℝ) := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) (Nat.cast_pos.2 pos), one_mul]
      exact_mod_cast room

/-- **Theorem 5.1(a).** -/
theorem Reprogrammed.hasEncryption (h : G.Reprogrammed B O) (base : IsBase G B) (bound : SizeBound s) (pos : 0 < θ)
    (suit : G.Suit s θ) : O.HasEncryption (fun n => 1 / 2 ^ n) (AtSize s) := by
  have le_pow (n : ℕ) : n ≤ n ^ θ := Nat.le_self_pow pos.ne' n
  -- The level resists circuits of size `s n`, even inside a gap.
  have enough : ∀ᶠ n in atTop, 0 < s n ∧ s n ≤ 2 ^ G.top (n ^ θ) ∧ 5 ≤ G.top (n ^ θ) := by
    filter_upwards [bound.between, eventually_ge_atTop 32] with n between large
    have le : s n ≤ 2 ^ G.top (n ^ θ) := by
      obtain top | ⟨j, top, above, below⟩ := G.top_cases (n ^ θ) <;> rw [top]
      exacts [between.2.trans (Nat.pow_le_pow_right two_pos (le_pow n)), suit.narrow j n above below]
    exact ⟨by omega, le, (Nat.pow_le_pow_iff_right one_lt_two).1 (by omega)⟩
  obtain ⟨gen, enc, dec⟩ := efficient_scheme (h.computes_top base θ)
  refine ⟨_, _, _, fun n => scheme (interface O (G.top (n ^ θ))), gen, enc, dec,
    enough.mono fun n ⟨_, _, large⟩ => ?_, enough.mono fun n ⟨pos, small, large⟩ => ?_⟩
  · exact (h.correct base large).mono (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (le_pow n)))
  · exact (h.hides base active_top large small fun j late =>
      suit.wide j n (le_of_not_ge fun le => late.not_ge (le_top (G.active_start j) le))).mono le_rfl
      (one_div_natCast_le pos small)

end PerfectCorrectness.Separation.Gaps
