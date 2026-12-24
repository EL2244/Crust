import Vrf.Vole.Proof.Hide.CountFake
/-! # More than t fresh proofs share the sent part -/
noncomputable section
namespace Vrf.Vole
open Classical Common Fintype Gadget Shape
open scoped ENNReal

/-- The mean number of k-sets among c hits and n trials that each hit with chance ρ. -/
def sets (ρ : ℝ≥0∞) (c : ℕ) : ℕ → ℕ → ℝ≥0∞
  | 0, k => c.choose k
  | _ + 1, 0 => 1
  | n + 1, k + 1 => sets ρ c n (k + 1) + ρ * sets ρ c n k
variable (ρ : ℝ≥0∞)
theorem sets_zero (c n : ℕ) : sets ρ c n 0 = 1 := by cases n <;> simp [sets]
theorem sets_succ (c n k : ℕ) : sets ρ (c + 1) n (k + 1) = sets ρ c n (k + 1) + sets ρ c n k := by
  induction n generalizing k with
  | zero => simp [sets, Nat.choose_succ_succ', add_comm]
  | succ n ih => cases k <;> simp only [sets, ih, sets_zero] <;> ring
theorem sets_start (n k : ℕ) : sets ρ 0 n k = n.choose k * ρ ^ k := by
  induction n generalizing k with
  | zero => cases k <;> simp [sets]
  | succ n ih => cases k <;> simp only [sets, ih, Nat.choose_succ_succ', Nat.cast_add] <;> [simp; ring]
theorem choose_le_sets (c n k : ℕ) : (c.choose (k + 1) : ℝ≥0∞) ≤ sets ρ c n (k + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans le_self_add

namespace Setup
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X} (A : Setup R X ζ)
theorem late_leaves (s sent σ) : Leaves (fun r => ∀ m ∈ r, m.π.sent = sent ∧ m.σ = σ) (A.late s sent σ) := fun p => by
  show Leaves _ (match A.F.found p with | some (i, c) => _ | _ => _)
  split
  · refine Hop.leaves_bind (Hop.leaves_true _) fun o _ => Hop.leaves_bind (Hop.leaves_true _) fun d _ => Hop.leaves_bind (Hop.leaves_true _) fun y _ => ?_
    rcases y with _ | y
    · exact nofun
    · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_map _ fun _ m e => by cases e; exact ⟨rfl, rfl⟩
  · exact nofun
theorem crowd_rare : A.Crowd := fun hU hc G α RG E B q n hB => by
  let ρ := (card X.Sent : ℝ≥0∞)⁻¹
  let cnt (l : A.Sim) (a : X.Sent) := l.countP fun y => ∃ m ∈ y.2, m.π.sent = a
  refine (A.Γ.potential Pt.law 0 q (Inv := fun _ _ _ => True) (f := fun L t => ind (crowd (L, t)))
    (Ψ := fun _ n _ t _ => ∑ a, sets ρ (cnt t.sim a) n (A.t + 1))
    (fun q n L t T z _ _ => mean_le _ fun r hr => by rw [(A.Γ.mem_query _ hr).1]) (fun q n L t T s w _ _ _ => ?_)
    (fun _ _ _ _ _ _ _ => Hop.leaves_true _) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => Finset.sum_le_sum fun _ _ => le_self_add)
    (fun _ n L t _ _ _ => ?_) E B hB (by simp) trivial).trans ?_
  · refine step_le hU (s := s) (l := t.sim) _ (c := ∑ a, sets ρ (cnt t.sim a) (n + 1) (A.t + 1))
      (φ := fun l _ => ∑ a, sets ρ (cnt l a) n (A.t + 1)) (fun o => Finset.sum_le_sum fun _ _ => le_self_add) ?_
    rw [fresh, nonce_fresh hc]
    refine (mean_lawWith_sample_seq ..).trans_le <| (mean_mono _ (g' := fun sent => ∑ a, (sets ρ (cnt t.sim a) n (A.t + 1) + ind (sent = a) * sets ρ (cnt t.sim a) n A.t))
      fun sent _ => mean_le _ fun r hr => Finset.sum_le_sum fun a _ => ?_).trans ?_
    · have := lawWith_leaves (P := fun r => ∀ m ∈ r, m.π.sent = sent) (Hop.leaves_bind (Hop.leaves_true _) fun σ _ =>
        Nizk.leaves_mono (A.late_leaves s sent σ) fun _ h m e => (h m e).1) _ r hr
      rw [show cnt ((s, r.1) :: t.sim) a = _ from List.countP_cons]
      split
      · next h =>
        obtain ⟨m, hm, e⟩ := of_decide_eq_true h
        rw [sets_succ, ind_pos ((this m hm).symm.trans e), one_mul]
      · exact le_self_add
    · rw [mean_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [mean_add, mean_const, mean_mul_const, mean_ind_eq, unif_apply]; rfl
  · by_cases h : crowd (L, t)
    · obtain ⟨a, ha⟩ := h
      refine (ind_le_one _).trans (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (α := X.Sent) a)))
      exact le_trans (by exact_mod_cast Nat.choose_pos ha) (choose_le_sets ..)
    · rw [ind_neg h]; exact zero_le
  · show ∑ _a : X.Sent, sets ρ 0 n (A.t + 1) ≤ _
    have h0 : (card X.Sent : ℝ≥0∞) ≠ 0 := by simp
    rw [sets_start, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, pow_succ, mul_left_comm, mul_left_comm (card X.Sent : ℝ≥0∞),
      ENNReal.mul_inv_cancel h0 (by simp), mul_one, ← ENNReal.inv_pow, ← div_eq_mul_inv]
end Setup
end Vrf.Vole
