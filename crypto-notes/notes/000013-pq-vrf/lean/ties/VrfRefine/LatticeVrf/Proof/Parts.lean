import VrfRefine.LatticeVrf.Proof.Abs
/-! # Parts of an element -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
/-- The strides and radices of the four layers of Fan. -/
def Fans (L : params.FanLayer) : Prop := (L.stride.val, L.radix.val) ∈ [(1, 4), (4, 4), (16, 4), (64, 2)]
theorem copy_run_spec (s t : Poly) (a b n : Usize) (ha : a.val + n.val ≤ 256) (hb : b.val + n.val ≤ 256) :
    expand.fan.FanLayer.copy_part_loop0_loop0 ⟨0#usize, n⟩ s t a b ⦃ r => ∀ k < 256, r.val[k]! =
      if b.val ≤ k ∧ k < b.val + n.val then s.val[k - b.val + a.val]! else t.val[k]! ⦄ := by
  unfold expand.fan.FanLayer.copy_part_loop0_loop0
  refine index_loop _ (fun i (r : Poly) => ∀ k < 256, r.val[k]! =
    if b.val ≤ k ∧ k < b.val + i then s.val[k - b.val + a.val]! else t.val[k]!) _ _ _ _ (by simp)
    (fun k _ => (if_neg (by simp)).symm) ?_ ?_
  · intro i it it' r hi en h
    unfold expand.fan.FanLayer.copy_part_loop0_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    step as ⟨j', hj'⟩
    step as ⟨r', hr⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    by_cases c : k = j'.val
    · rw [if_pos (by omega), show k - b.val + a.val = j.val by omega, hr, c, hx]; simp_lists
    · rw [hr, ← if_congr (show b.val ≤ k ∧ k < b.val + i.val ↔ _ by omega) rfl rfl, ← h k hk]; simp_lists
  · intro it it' r en h
    unfold expand.fan.FanLayer.copy_part_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, h⟩
theorem copy_part_spec (L : params.FanLayer) (hL : Fans L) (s t : Poly) (a b : Usize) (ha : a.val < L.radix.val) (hb : b.val < L.radix.val) :
    expand.fan.FanLayer.copy_part L s a t b ⦃ r => ∀ n < 256, r.val[n]! =
      if n / L.stride.val % L.radix.val = b.val then s.val[n - b.val * L.stride.val + a.val * L.stride.val]! else t.val[n]! ⦄ := by
  obtain ⟨_, radix, τ⟩ := L
  simp only [Fans, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hL
  dsimp only at ha hb ⊢
  unfold expand.fan.FanLayer.copy_part expand.fan.FanLayer.copy_part_loop0
  simp only [ring.DEGREE]
  have : 0 < radix.val * τ.val ∧ radix.val * τ.val ≤ 256 := by
    rcases hL with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> omega
  step as ⟨p, hp⟩
  step as ⟨m, hm⟩
  refine index_loop _ (fun i (r : Poly) => ∀ n < 256, r.val[n]! = if n < i * p.val ∧ n / τ.val % radix.val = b.val then
    s.val[n - b.val * τ.val + a.val * τ.val]! else t.val[n]!) _ _ _ _ (by simp) (fun k _ => (if_neg (by simp)).symm) ?_ ?_
  · intro i it it' r hi en h
    unfold expand.fan.FanLayer.copy_part_loop0.body
    simp only [en, bind_tc_ok]
    have bd : i.val * p.val + a.val * τ.val + τ.val ≤ 256 ∧ i.val * p.val + b.val * τ.val + τ.val ≤ 256 := by
      rw [hm] at hi; rw [hp] at hi ⊢
      rcases hL with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp only [e, e'] at ha hb hi ⊢ <;> omega
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨x, hx⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨y, hy⟩
    step with copy_run_spec as ⟨r', hr⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    rw [hr k hk, h k hk, hx, hy, h1, h2, h3, h4, hp]
    rcases hL with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp only [e, e'] at ha hb ⊢ <;> split_ifs <;>
      first | rfl | omega | (congr 1; omega)
  · intro it it' r en h
    unfold expand.fan.FanLayer.copy_part_loop0.body
    simp only [en, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, fun n hn => ?_⟩
    have : m.val * p.val = 256 := by
      rw [hm, hp]; rcases hL with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    rw [h n hn, this]; simp only [hn, true_and]
end VrfRefine.LatticeVrf
