import Vrf.Lattice.Proof.Streams.Words
import Vrf.Math.Streams.Weight
/-! # Fixed weight -/
noncomputable section
namespace Vrf.Lattice.Streams
open Classical Common Vrf.Streams Finset
variable {L : ℕ}

theorem fixedWeight_eq (s : Stream L) : ∀ n w start,
    fixedWeight s n w start = List.ofFn (picks (2 ^ 191) n w fun i => word s (start + 24 * i) 24)
  | 0, _, _ => rfl
  | n + 1, w, start => by
    have e : (Fin.tail fun i : Fin (n + 1) => word s (start + 24 * i) 24) = fun i : Fin n => word s (start + 24 + 24 * i) 24 :=
      funext fun i => by simp only [Fin.tail, Fin.val_succ]; congr 1; ring
    rw [fixedWeight, picks, List.ofFn_cons, e, fixedWeight_eq s n, fixedWeight_eq s n, pick, Fin.val_zero, mul_zero, add_zero]
    split_ifs with h h' <;> first | rfl | exact absurd h' (by simp) | contradiction
theorem fixedWeight_fits (s : Stream L) : ∀ n w start, w ≤ n → (fixedWeight s n w start).length = n ∧
    (fixedWeight s n w start).countP (· ≠ 0) = w ∧ ∀ a ∈ fixedWeight s n w start, a = -1 ∨ a = 0 ∨ a = 1
  | 0, _, _, h => ⟨rfl, by simp [fixedWeight]; omega, by simp [fixedWeight]⟩
  | n + 1, w, start, h => by
    rw [fixedWeight]
    have lt := word_lt s start 24
    generalize word s start 24 = u at lt
    split_ifs with c
    · obtain ⟨a, b, d⟩ := fixedWeight_fits s n (w - 1) (start + 24) (by omega)
      refine ⟨by rw [List.length_cons, a], ?_, List.forall_mem_cons.2 ⟨?_, d⟩⟩
      · rw [List.countP_cons_of_pos (by simp), b]; omega
      · rcases neg_one_pow_eq_or ℤ u with e | e <;> simp [e]
    · have : u / 2 * (n + 1) / 2 ^ 191 < n + 1 :=
        Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right (Nat.div_lt_of_lt_mul (lt.trans_eq (by norm_num))) n.succ_pos)
      obtain ⟨a, b, d⟩ := fixedWeight_fits s n w (start + 24) (by omega)
      exact ⟨by rw [List.length_cons, a], by rw [List.countP_cons_of_neg (by simp), b], List.forall_mem_cons.2 ⟨by simp, d⟩⟩
theorem weight_of (h : Words) : Weight := fun L n w start hw => ⟨fun s => fixedWeight_fits s n w start hw, fun hL => by
  have W := h L n (fun i => start + 24 * i) (fun _ => 24) (fun i => by have := i.isLt; omega)
    fun i j ne => by have := Fin.val_ne_of_ne ne; dsimp only; omega
  have e : (fun k => ∃ i : Fin n, start + 24 * i ≤ k ∧ k < start + 24 * i + 24) = fun k => start ≤ k ∧ k < start + 24 * n :=
    funext fun k => propext ⟨fun ⟨i, a, b⟩ => by have := i.isLt; omega,
      fun ⟨a, b⟩ => ⟨⟨(k - start) / 24, by omega⟩, by dsimp only; omega, by dsimp only; omega⟩⟩
  dsimp only at W
  rw [e] at W
  have V := congrArg (PMF.map fun x => (picks (2 ^ 191) n w x.1, id x.2)) W
  rw [both_map, PMF.map_comp, PMF.map_id] at V
  have e' : (fun (s : Stream L) (i : Fin n) => (fixedWeight s n w start).getD i 0) =
      fun s => picks (2 ^ 191) n w fun i => word s (start + 24 * i) 24 := by
    funext s i; simp [fixedWeight_eq]
  unfold Near
  rw [e']
  refine (congrArg (statDist · _) V).trans_le ((statDist_both ..).trans ?_)
  rw [statDist_self, add_zero]
  exact (statDist_picks (N := 256 ^ 24) (K := 2 ^ 191) (by norm_num) hw).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])⟩
end Vrf.Lattice.Streams
