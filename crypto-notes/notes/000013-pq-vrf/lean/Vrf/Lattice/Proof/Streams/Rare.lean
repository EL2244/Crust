import Vrf.Lattice.Proof.Streams.Plan
import Vrf.Math.Streams.Rare
/-! # Streams rarely run out -/
noncomputable section
namespace Vrf.Lattice.Streams
open Classical Common Vrf.Streams Finset
variable {L : ℕ}

/-- Consecutive words of one size are independent and uniform. -/
theorem run_law (h : Words) (L start size n : ℕ) (hn : n ≤ (L - start) / size) :
    ((unif (Stream L)).map fun s (j : Fin n) => word s (start + size * j) size) = each n fun _ => anyWord size := by
  have := congrArg (PMF.map Prod.fst) (h L n (fun j => start + size * j) (fun _ => size) (fun j => by
    have a : size * (j + 1) ≤ size * ((L - start) / size) := Nat.mul_le_mul_left _ (j.isLt.trans_le hn)
    have b := Nat.mul_div_le (L - start) size
    have c : 0 < (L - start) / size := (Nat.zero_le _).trans_lt (j.isLt.trans_le hn)
    have d : 0 < L - start := Nat.pos_of_ne_zero fun e => by simp [e] at c
    rw [Nat.mul_add_one] at a; omega) fun i j ne => by
      rcases lt_or_gt_of_ne ne with l | l
      · have := Nat.mul_le_mul_left size (show i.val + 1 ≤ j from l); rw [Nat.mul_add_one] at this; left; omega
      · have := Nat.mul_le_mul_left size (show j.val + 1 ≤ i from l); rw [Nat.mul_add_one] at this; right; omega)
  rwa [both_fst, PMF.map_comp] at this
theorem length_filter_range (N : ℕ) (f : ℕ → ℕ) (M : ℕ) :
    (((List.range N).map f).filter (· < M)).length = #{j : Fin N | f j < M} := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.filter_append, List.length_append, ih, card_filter, card_filter,
      Fin.sum_univ_castSucc]
    by_cases c : f N < M <;> simp [c]
theorem pow_width (M : ℕ) : 256 ^ width M = 2 ^ (8 * width M - bits M) * 2 ^ bits M := by
  rw [← pow_add, Nat.sub_add_cancel (by unfold width; omega), pow_mul]; norm_num
theorem rare_of (h : Words) : Rare := by
  refine ⟨fun L start M n t hr => ?_, fun L start b n hn s hs => ?_⟩
  · have e : runOut L start M n = (each (room L start M) fun _ => anyWord (width M)).toOuterMeasure
        {y | #{j | y j % 2 ^ bits M < M} < n} := by
      rw [← run_law h L start (width M) _ le_rfl, PMF.toOuterMeasure_map_apply]
      unfold runOut RunsOut tries
      simp only [length_filter_range]; rfl
    have p : (0 : ℝ) < (2 ^ bits M : ℕ) := by positivity
    rw [e]
    convert few (anyWord (width M)) (· % 2 ^ bits M < M) (r := (2 ^ bits M - M : ℕ) / (2 ^ bits M : ℕ)) (by positivity) ?_ ?_
    · have := unif_ge (2 ^ bits M) M
      rw [← unif_mod (pow_width M), PMF.toOuterMeasure_map_apply] at this
      rw [anyWord, PMF.toOuterMeasure_map_apply]; exact this
    · refine le_of_mul_le_mul_right ?_ p
      have : (((t + n) * 2 ^ bits M + 2 * (2 ^ bits M - M) * room L start M : ℕ) : ℝ) ≤
        ((room L start M + 1) * 2 ^ bits M : ℕ) := Nat.cast_le.2 hr
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at this
      refine le_of_eq_of_le ?_ this
      field_simp
  · have hb : bits (2 ^ b) = b := by
      unfold bits
      rcases b with _ | b
      · rfl
      · have := Nat.one_le_two_pow (n := b)
        exact le_antisymm (Nat.size_le.2 (by omega)) (Nat.lt_size.2 (by omega))
    unfold RunsOut tries at hs
    rw [List.filter_eq_self.2 fun a ha => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      rw [hb]; exact decide_eq_true (Nat.mod_lt _ (by positivity)), List.length_map, List.length_range] at hs
    exact hs.not_ge hn
instance (L start M n t : ℕ) : Decidable (Room L start M n t) := inferInstanceAs (Decidable (_ ≤ _))
theorem sets_of (h : Rare) : Sets := by
  refine ⟨?_, fun P hP u hu => h.1 _ _ _ _ _ (hP.1 u hu)⟩
  unfold Long
  decide +kernel
end Vrf.Lattice.Streams
