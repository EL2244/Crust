import VrfRefine.TableVrfHash.Proof.Compress
import VrfRefine.TableVrf.Proof.Words
/-! # The compression function on sixteen lanes -/
namespace VrfRefine.TableVrfHash
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust table_vrf_hash Vrf.Hash
open Common (Bytes)
open TableVrf (lane lane_get get_set array_ext)

theorem eq_lane {n : Usize} {a : TableVrf.Wide n} {i : ℕ} {x : Array U32 n} (h : ∀ j < n.val, x.val[j]! = a.val[j]!.val[i]!) :
    x = lane a i := array_ext fun j hj => (h j hj).trans (lane_get a i hj).symm
theorem read_state (s : Array node.Lanes 8#usize) (k : Usize) (hk : k.val < 16) (z) :
    sha256.compress.lanes_loop0_loop0 ⟨0#usize, 8#usize⟩ s k z ⦃ y => y = lane s k.val ⦄ := by
  refine spec_mono (fill_loop _ (fun j x => x = s.val[j]!.val[k.val]!) _ _ z (by simp) (by simp) ?_ ?_) fun y h =>
    eq_lane fun j hj => h.1 j (by simp) hj
  · intro i it it' x _ hi e _ _
    have : i.val < 8 := by simpa using hi
    simp only [sha256.compress.lanes_loop0_loop0.body, e, bind_tc_ok]
    step*
    rw [a_post, i1_post, getElem!_pos s.val i.val (by simpa), getElem!_pos _ k.val (by simpa)]; simp only [l_post]
  · intro it it' x e; simp [sha256.compress.lanes_loop0_loop0.body, e]
theorem read_block (s : Array node.Lanes 16#usize) (k : Usize) (hk : k.val < 16) (z) :
    sha256.compress.lanes_loop0_loop1 ⟨0#usize, 16#usize⟩ s k z ⦃ y => y = lane s k.val ⦄ := by
  refine spec_mono (fill_loop _ (fun j x => x = s.val[j]!.val[k.val]!) _ _ z (by simp) (by simp) ?_ ?_) fun y h =>
    eq_lane fun j hj => h.1 j (by simp) hj
  · intro i it it' x _ hi e _ _
    have : i.val < 16 := by simpa using hi
    simp only [sha256.compress.lanes_loop0_loop1.body, e, bind_tc_ok]
    step*
    rw [a_post, i1_post, getElem!_pos s.val i.val (by simpa), getElem!_pos _ k.val (by simpa)]; simp only [l_post]
  · intro it it' x e; simp [sha256.compress.lanes_loop0_loop1.body, e]
theorem write_state (s : Array node.Lanes 8#usize) (k : Usize) (hk : k.val < 16) (z : Array U32 8#usize) :
    sha256.compress.lanes_loop0_loop2 ⟨0#usize, 8#usize⟩ s k z ⦃ y => lane y k.val = z ∧ ∀ i ≠ k.val, lane y i = lane s i ⦄ := by
  refine spec_mono (fill_loop _ (fun j x => x = s.val[j]!.set k z.val[j]!) _ _ s (by simp) (by simp) ?_ ?_) fun y h =>
    ⟨(eq_lane fun j hj => ?_).symm, fun i hi => eq_lane fun j hj => ?_⟩
  · intro i it it' x _ hi e _ h2
    have : i.val < 8 := by simpa using hi
    simp only [sha256.compress.lanes_loop0_loop2.body, e, bind_tc_ok]
    step as ⟨i1, i1_post⟩
    step as ⟨l, back, l_post, hb⟩
    step as ⟨a, a_post⟩
    rw [hb, a_post, i1_post, l_post, ← h2 _ (.inr le_rfl), getElem!_pos x.val i.val (by simpa), getElem!_pos z.val i.val (by simpa)]
  · intro it it' x e; simp [sha256.compress.lanes_loop0_loop2.body, e]
  · rw [h.1 j (by simp) hj, get_set _ _ _ hk, if_pos rfl]
  · rw [lane_get _ _ hj, h.1 j (by simp) hj, get_set _ _ _ hk, if_neg hi]
theorem lanes_spec (h : Array node.Lanes 8#usize) (b : Array node.Lanes 16#usize) : sha256.compress.lanes h b ⦃ y =>
    ∀ i < 16, sha256.compress.single (lane h i) (lane b i) = ok (lane y i) ⦄ := by
  have n : node.LANES.val = 16 := by simp [node.LANES]
  refine index_loop _ (fun k s => (∀ i < k, sha256.compress.single (lane h i) (lane b i) = ok (lane s i)) ∧
    ∀ i, k ≤ i → lane s i = lane h i) _ _ _ h (by simp) ⟨by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro k it it' s hk e ⟨h1, h2⟩
    rw [n] at hk
    simp only [sha256.compress.lanes_loop0.body, e, bind_tc_ok]
    refine spec_bind (read_state s k hk _) ?_; rintro _ rfl
    refine spec_bind (read_block b k hk _) ?_; rintro _ rfl
    obtain ⟨z, hz, -⟩ := spec_imp_exists (single_spec (lane s k.val) (lane b k.val))
    rw [hz, bind_tc_ok]
    refine spec_bind (write_state s k hk z) fun y ⟨u, v⟩ => (spec_ok _).2 ⟨y, rfl, fun i hi => ?_, fun i hi => ?_⟩
    · by_cases c : i = k.val
      · rw [c, u, ← h2 _ le_rfl, hz]
      · rw [v i c, h1 i (by omega)]
    · rw [v i (by omega), h2 i (by omega)]
  · rintro it it' s e ⟨h1, -⟩
    simp only [sha256.compress.lanes_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, fun i hi => h1 i (by omega)⟩
end VrfRefine.TableVrfHash
