import Vrf.Select.Proof.GrindTop
/-! # Expansion that follows the context, and the form of grinding with two points -/
noncomputable section
namespace Vrf.Select
open Classical Common Quantum Function Finset Vrf.Qrom
open scoped ENNReal
attribute [-instance] Subtype.instDecidableEq

theorem expandEach : ExpandEach := by
  intro C D _ _ ε δ hδ hε
  refine ⟨fun X Y V _ _ ν pt read L inj h => union_le _ _ (tail_pos ..).le fun c => ?_,
    fun ι B _ _ _ ctr L κ hκ inj h k => union_le _ _ (tail_pos ..).le fun c => ?_⟩
  · have := expandPoints Unit D X Y V ν (pt c) (read c) (fun _ => L c) ε δ hδ hε (inj c) fun _ s => h c s
    rw [Fintype.card_unit, Nat.cast_one, one_mul] at this
    exact le_of_mass this
  · have := crowded_le (fun _ : Unit => L c) (fun s (P : Equiv.Perm B) i => P (ctr c s i)) (mul_nonneg hκ hε) hδ
      fun _ s => perm_ratio (inj c s) _ hκ (h c s) k
    rw [Fintype.card_unit, Nat.cast_one, one_mul] at this
    exact le_of_mass this

theorem put_update {Z K : Type} {V : Z → Type} {J} {D : Fin J → Type} (C : Chain V K D) (g k w) (z : C.Cell k) (v : V z) :
    C.put g k (update w z v) = update (C.put g k w) z v := by
  funext y
  by_cases e : y = z
  · subst e; simp [Chain.put, z.2]
  · rw [update_of_ne e]; unfold Chain.put; split_ifs with c
    · exact update_of_ne (fun k => e (congrArg Subtype.val k)) _ _
    · rfl
theorem grindPageAny (core : GrindDigests) : GrindPageAny := by
  intro Z G H I R K α V RG _ _ _ _ _ _ J D _ _ C _ ν E a o o' p test script T at' Δ rest q d h ρ ε h0 hH hI hR hg hT hD hE hp good
  have hρ : 0 ≤ ρ := le_trans (by positivity) hg
  have := core Z G H I R K α V RG J D C ν E a o o' p test script _ ∅ (fun _ _ => False) q d h
    ((1 + 1 / 2 ^ 20) * ρ * ε) (2 ^ 256) _ 0 (by positivity) (by positivity) le_rfl (fun i => by rw [hD]; norm_num) hE
    (grindAtAny H I R T ρ hH hI hR hg hT) hp fun π hπ => ?_
  · rwa [add_zero] at this
  obtain ⟨m, ok, ap, luck, few, imp⟩ := good π
  refine ⟨m, ⟨ok.counts, ok.later, ok.used, ok.last, fun t m k => ?_⟩, fun _ => ap, by simp [ind], fun t f y hy u => .inr (imp t f y hy u)⟩
  by_cases c : (C π).cell (.inr (at' k)) = k ∧ (C π).cell (.inl (Δ k)) = k
  swap
  · exact (mean_le _ fun w _ => (if_neg fun l => c ⟨(luck _ _ _ l).1, (luck _ _ _ l).2.1⟩).le).trans zero_le
  let u : (C π).Cell k := ⟨_, c.1⟩
  let w : (C π).Cell k := ⟨_, c.2⟩
  let A (f : R) := π (at' k).1 ((at' k).2, f) ∈ T (at' k).1 (at' k).2
  have ne : u ≠ w := fun e => by simp [u, w] at e
  rw [tables_fresh _ w, ENNReal.ofReal_mul (by positivity)]
  refine (mean_mono _ (g' := fun x => ind (A (x u)) * .ofReal ε) fun x _ => ?_).trans ?_
  · refine le_trans (mean_mono _ fun v _ => ?_) ((Common.mean_mul ..).trans_le (mul_le_mul_right (few ((C π).put t k x) m k) _))
    rw [← ind_and, put_update]
    refine ind_mono fun l => ⟨?_, by convert (luck _ _ _ l).2.2.2⟩
    simpa [shifted, w, A, Chain.put, c.1] using (luck _ _ _ l).2.2.1
  · rw [mean_mul_const, tables_fresh _ u]
    refine mul_le_mul_left (mean_le _ fun x _ => ?_) _
    simp only [update_self]
    exact share_le A fun v => hπ ⟨_, _, by convert v⟩
theorem grindPage (core : GrindDigests) : GrindPage :=
  fun Z G H I R K α V RG _ _ _ _ _ _ J D _ _ C _ ν E a o o' p test script T at' Δ rest q d h _ ε h0 hH hI hR hg =>
    grindPageAny core Z G H I R K α V RG J D C ν E a o o' p test script T at' Δ rest q d h _ ε h0 hH hI hR (density_ge hg)
end Vrf.Select
