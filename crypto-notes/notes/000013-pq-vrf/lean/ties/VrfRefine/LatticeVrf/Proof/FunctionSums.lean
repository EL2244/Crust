import VrfRefine.LatticeVrf.Proof.FunctionDot
/-! # The sums of Dot, limb by limb -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open function
variable [X : Ext]
abbrev Sums := Array (Array I64 8#usize) 4#usize
def cell (s : Sums) (i j : ℕ) : ℤ := (s.val[i]!.val[j]!).val
/-- Limb j of element l of b. -/
def limb (h : HashedInput) (l j : ℕ) : Poly := h.b.val[l]!.val[j]!
def Limbs (h : HashedInput) : Prop := h.b.val.length = 36 ∧ ∀ l < 36, ∀ j < 8, In 0 (2 ^ 25) (limb h l j)
def term (h : HashedInput) (z : Slice Poly) (l i j : ℕ) : ℤ := at' (poly z.val[l]! * poly (limb h l j)) i
theorem dot_inner_spec (h : HashedInput) (hh : Limbs h) (z : Slice Poly) (s : Sums) (l i : Usize) (hl : l.val < 36) (hi : i.val < 4)
    (c : Poly) (hc : ∀ n < 256, (c.val[n]!).val = column z.val[l.val]! i.val n) (hz : In (-2 ^ 23) (2 ^ 23) z.val[l.val]!)
    (hs : ∀ j < 8, |cell s i.val j| ≤ 35 * 2 ^ 56) : HashedInput.dot_loop0_loop0_loop0 ⟨0#usize, LIMBS⟩ h s l i c ⦃ r => r.1 = h ∧
      (∀ j < 8, |term h z l.val i.val j| ≤ 2 ^ 56) ∧
      ∀ i' j, cell r.2 i' j = cell s i' j + if i' = i.val ∧ j < 8 then term h z l.val i.val j else 0 ⦄ := by
  have := limbs_val
  have hb : In (-2 ^ 23) (2 ^ 23) c := fun n hn => by
    rw [hc n hn, column]; split
    · exact hz _ (by omega)
    · have := hz (256 + i.val - n) (by omega); omega
  refine index_loop _ (fun k r => (∀ j < k, |term h z l.val i.val j| ≤ 2 ^ 56) ∧
    ∀ i' j, cell r i' j = cell s i' j + if i' = i.val ∧ j < k then term h z l.val i.val j else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' x hj e ⟨h1, h2⟩
    simp only [HashedInput.dot_loop0_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    have := hh.1
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    have e1 : a1 = limb h l.val j.val := by rw [limb, ← get_bang ha, ← get_bang ha1]
    refine WP.spec_bind (inner_product_spec a1 c (e1 ▸ hh.2 _ hl _ (by omega)) hb) ?_
    rintro p ⟨hp, hp'⟩
    rw [Finset.sum_congr rfl fun n hn => by rw [hc n (Finset.mem_range.1 hn)], column_sum _ _ (by omega), e1, ← term] at hp
    step as ⟨a2, ha2⟩
    step as ⟨y, hy⟩
    have e2 : y.val = cell s i.val j.val := by
      have := h2 i.val j.val
      rwa [if_neg (by omega), add_zero, cell, ← get_bang ha2, ← get_bang hy] at this
    have := abs_le.1 (hs j.val (by omega)); have := abs_le.1 hp'
    step as ⟨t, ht⟩
    step as ⟨a3, back, ha3, hback⟩
    step as ⟨a4, ha4⟩
    refine ⟨_, rfl, fun j' hj' => ?_, fun i' j' => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with c | rfl
      · exact h1 _ c
      · rw [← hp]; exact hp'.trans (by norm_num)
    · have := h2 i' j'
      rw [cell] at this
      rw [hback, ha4, cell, Array.set_val_eq, get_set _ (by scalar_tac)]
      split
      · subst i'
        rw [Array.set_val_eq, get_set _ (by scalar_tac), get_bang ha3]
        split
        · subst j'; rw [ht, e2, hp, if_pos (by omega)]
        · rw [this]; congr 1; exact if_congr (by omega) rfl rfl
      · rw [this]; congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' x e ⟨h1, h2⟩
    simp only [HashedInput.dot_loop0_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    rw [limbs_val] at h1 h2
    exact ⟨_, rfl, rfl, h1, h2⟩
theorem dot_middle_spec (h : HashedInput) (hh : Limbs h) (z : Slice Poly) (s : Sums) (l : Usize) (hl : l.val < 36)
    (hn : z.val.length = 36) (hz : Within (-2 ^ 23) (2 ^ 23) z.val) (hs : ∀ i < 4, ∀ j < 8, |cell s i j| ≤ 35 * 2 ^ 56) :
    HashedInput.dot_loop0_loop0 ⟨0#usize, params.SCALARS⟩ h z s l ⦃ r => r.1 = h ∧
      ∀ i < 4, ∀ j < 8, |term h z l.val i j| ≤ 2 ^ 56 ∧ cell r.2 i j = cell s i j + term h z l.val i j ⦄ := by
  have := scalars_val
  refine index_loop _ (fun k r => r.1 = h ∧ (∀ i < k, ∀ j < 8, |term h z l.val i j| ≤ 2 ^ 56) ∧
    ∀ i, ∀ j < 8, cell r.2 i j = cell s i j + if i < k then term h z l.val i j else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨_, x⟩ hi e ⟨rfl, h1, h2⟩
    simp only [HashedInput.dot_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    obtain rfl := get_bang ha
    refine WP.spec_bind (coefficient_map_spec _ i (by omega) (hz _ (by omega))) fun c hc => ?_
    refine WP.spec_bind (dot_inner_spec _ hh z x l i hl (by omega) c hc (hz _ (by omega)) fun j hj => ?_) ?_
    · rw [h2 _ j hj, if_neg (by omega), add_zero]; exact hs _ (by omega) j hj
    rintro ⟨_, y⟩ ⟨rfl, h3, h4⟩
    simp only [uncurry_apply_pair, WP.spec_ok]
    refine ⟨_, rfl, rfl, fun i' hi' => ?_, fun i' j hj => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with c | rfl
      exacts [h1 _ c, h3]
    · rw [h4, h2 _ _ hj]
      by_cases c : i' = i.val
      · simp [c, hj]
      · rw [if_neg (show ¬(i' = i.val ∧ j < 8) from fun h => c h.1), add_zero]; congr 1; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨_, x⟩ e ⟨rfl, h1, h2⟩
    simp only [HashedInput.dot_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    rw [scalars_val] at h1 h2
    exact ⟨_, rfl, rfl, fun i hi j hj => ⟨h1 i hi j hj, by rw [h2 i j hj, if_pos hi]⟩⟩
theorem dot_outer_spec (h : HashedInput) (hh : Limbs h) (z : Slice Poly) (s : Sums) (n : Usize) (hn' : n.val = 36)
    (hn : z.val.length = 36) (hz : Within (-2 ^ 23) (2 ^ 23) z.val) (hs : ∀ i < 4, ∀ j < 8, cell s i j = 0) :
    HashedInput.dot_loop0 ⟨0#usize, n⟩ h z s ⦃ r => ∀ i < 4, ∀ j < 8, cell r i j = ∑ l ∈ Finset.range 36, term h z l i j ⦄ := by
  refine index_loop _ (fun k r => r.1 = h ∧ ∀ i < 4, ∀ j < 8, |cell r.2 i j| ≤ (k : ℤ) * 2 ^ 56 ∧
    cell r.2 i j = ∑ l ∈ Finset.range k, term h z l i j) _ _ _ _ (by simp) ⟨rfl, fun i hi j hj => by simp [hs i hi j hj]⟩ ?_ ?_
  · rintro l it it' ⟨_, x⟩ hl e ⟨rfl, h1⟩
    simp only [HashedInput.dot_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine WP.spec_bind (dot_middle_spec _ hh z x l (by omega) hn hz fun i hi j hj => (h1 i hi j hj).1.trans (by omega)) ?_
    rintro ⟨_, y⟩ ⟨rfl, h2⟩
    simp only [uncurry_apply_pair, WP.spec_ok]
    refine ⟨_, rfl, rfl, fun i hi j hj => ?_⟩
    obtain ⟨h3, h4⟩ := h1 i hi j hj
    obtain ⟨h5, h6⟩ := h2 i hi j hj
    refine ⟨?_, by rw [h6, h4, Finset.sum_range_succ]⟩
    rw [h6]; rw [abs_le] at *; dsimp only at *; push_cast; omega
  · rintro it it' ⟨_, x⟩ e ⟨rfl, h1⟩
    simp only [HashedInput.dot_loop0.body, e, bind_tc_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨_, rfl, fun i hi j hj => hn' ▸ (h1 i hi j hj).2⟩
end VrfRefine.LatticeVrf
