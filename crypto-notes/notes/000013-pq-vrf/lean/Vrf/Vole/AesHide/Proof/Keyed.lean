import Vrf.Vole.AesHide.Statement.Keyed
import Vrf.Vole.AesHide.Proof.Miss
import Vrf.Qrom.Keyed
/-! # Hidden entries as keyed calls: the loads -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Qrom Qrom.Keyed Function
open scoped ENNReal
variable {U J : Type} [Fintype U] [Fintype J]

theorem offset_le (u : U) {f : Blk → Blk} (hf : Injective f) (y : Blk) :
    mean (unif (Secret U J)) (fun s => ind (f (s.1 u) = y)) ≤ 1 / 2 ^ 128 := by
  refine le_trans (mean_mono _ fun s _ => ind_mono fun h => ?_) (mean_shift (fun s : Secret U J => s.1 u)
    (fun t => Equiv.addRight (fun _ => t, 0)) (fun _ _ => rfl) (invFun f y))
  rw [← h, leftInverse_invFun hf]
theorem pad_le (j : J) {f : Blk → Blk} (hf : Injective f) (y : Blk) :
    mean (unif (Secret U J)) (fun s => ind (f (s.2 j) = y)) ≤ 1 / 2 ^ 128 := by
  refine le_trans (mean_mono _ fun s _ => ind_mono fun h => ?_) (mean_shift (fun s : Secret U J => s.2 j)
    (fun t => Equiv.addRight (0, fun _ => t)) (fun _ _ => rfl) (invFun f y))
  rw [← h, leftInverse_invFun hf]
theorem call_load_le {k : Blk} {f : Secret U J → Blk} (h : ∀ y, mean (unif (Secret U J)) (fun s => ind (f s = y)) ≤ 1 / 2 ^ 128)
    (a : Σ _ : Blk, Blk) : ((unif (Secret U J)).map (fun s => (⟨k, f s⟩ : Σ _ : Blk, Blk)) a).toReal ≤ if k = a.1 then 1 / 2 ^ 128 else 0 := by
  rw [← mean_ind_eq, mean_map]
  obtain ⟨k', y⟩ := a
  split
  · refine ENNReal.toReal_le_of_le_ofReal (by positivity) (((mean_mono _ fun s _ => ind_mono fun e => ?_).trans (h y)).trans_eq ?_)
    · exact eq_of_heq (Sigma.mk.inj e).2
    · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  · rename_i ne
    exact ENNReal.toReal_le_of_le_ofReal le_rfl (mean_le _ fun s _ => (ind_neg fun e => ne (Sigma.mk.inj e).1).trans_le zero_le)
theorem sum_le_count {β : Type} (l : List β) (f : β → ℝ) (p : β → Prop) [DecidablePred p] (c : ℝ) (h : ∀ r ∈ l, f r ≤ if p r then c else 0) :
    (l.map f).sum ≤ l.countP (p ·) * c := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have a := h r (.head _); have b := ih fun r hr => h r (.tail _ hr)
    rw [List.map_cons, List.sum_cons, List.countP_cons]
    by_cases e : p r <;> simp only [e, if_true, if_false, decide_true, decide_false, Bool.false_eq_true] at a ⊢ <;> push_cast <;> linarith
theorem wild_of_bad {Q ν : ℕ} {s : Secret U J} {l} (h : Bad (unif (Secret U J)) Q (ν / 2 ^ 128) s l) : Wild Q ν s l := by
  by_contra w
  simp only [Wild, not_or, not_exists, not_and, not_lt, not_not, not_forall] at w
  obtain ⟨w1, w2, w3, w4⟩ := w
  have form (r) (hr : r ∈ l) : (∀ y, mean (unif (Secret U J)) (fun s => ind (r.1.z s = y)) ≤ 1 / 2 ^ 128) ∧
      ∀ y, mean (unif (Secret U J)) (fun s => ind ((r.1.turn s).symm (r.2 - r.1.lam s) = y)) ≤ 1 / 2 ^ 128 := by
    obtain ⟨c, v⟩ := r
    by_cases n : ∀ u k up x b, c ≠ nodeCall u k up x b
    · obtain ⟨u, j, k, x, rfl⟩ := w2 _ hr n
      exact ⟨offset_le u (add_left_injective x), pad_le j sub_right_injective⟩
    · simp only [not_forall, not_not] at n
      obtain ⟨u, k, up, x, b, rfl⟩ := n
      exact ⟨offset_le u ((add_left_injective x).comp (add_left_injective up)),
        offset_le u (sub_right_injective.comp ((orth_inj b).comp (add_left_injective up)))⟩
  have fin (k : Blk) : (l.countP (·.1.key = k) : ℝ) * (1 / 2 ^ 128) ≤ ν / 2 ^ 128 := by
    rw [mul_one_div]; gcongr; exact_mod_cast w3 k
  rcases h with h | ⟨a, h⟩ | ⟨a, h⟩ | h
  · omega
  · exact h.not_ge ((sum_le_count l _ (·.1.key = a.1) _ fun r hr => call_load_le (k := r.1.key) (f := r.1.z) (form r hr).1 a).trans (fin _))
  · unfold loadOut at h
    exact h.not_ge ((sum_le_count l _ (·.1.key = a.1) _ fun r hr =>
      call_load_le (k := r.1.key) (f := fun s => (r.1.turn s).symm (r.2 - r.1.lam s)) (form r hr).2 a).trans (fin _))
  · refine h (List.Nodup.of_map (fun a : Σ _ : Blk, Blk => (a.1, a.2)) ?_)
    rwa [List.map_map]
theorem keyedTrees : KeyedTrees := fun U J G α _ _ RG E a p q d h b Q ν V hν ta ct cb => by
  have ν1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have := inGames.2 Blk _ _ G α _ _ RG (unif (Secret U J)) tested E a p q d h b Q (ν / 2 ^ 128) (1 / 2 ^ 128) V ta (by positivity)
    (fun x => by
      rw [Core.mass, ← mean_ind]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (((mean_mono _ fun s _ => ind_mono fun e => ?_).trans
        (offset_le x.1 injective_id x.2)).trans_eq ?_)
      · simpa [tested] using e
      · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]) ct cb
  refine this.trans (add_le_add (le_of_eq ?_) ?_)
  · have z : √(Core.work q (max d b : ℕ) h * (1 / 2 ^ 128 - 2 * (ν / 2 ^ 128))) = 0 := Real.sqrt_eq_zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by rw [← mul_div_assoc, ← sub_div]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
    simp only [Nat.cast_max] at z ⊢
    rw [z, add_zero]; congr 1
    · congr 1; ring
    · ring
  · refine ENNReal.toReal_mono ?_ (PMF.toOuterMeasure_mono _ fun r hr => wild_of_bad hr.1)
    exact (mean_ind _ _).symm.trans_ne (mean_ind_ne_top _ _)
theorem keyedAnswers : KeyedAnswers := fun P g σ s => by
  refine ⟨fun i n j up b => ?_, fun a a' x => ?_⟩
  · simp only [nodeCall, node, under, val_map, val_bind, add_assoc]
  · simp only [padCall, under, val_bind]
    rw [add_add_add_comm, blk_add_self, add_zero]
end Vrf.Vole.Cipher
