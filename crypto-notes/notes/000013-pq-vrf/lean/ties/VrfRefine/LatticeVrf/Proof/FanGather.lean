import VrfRefine.LatticeVrf.Proof.FanRound
/-! # Fan: gathering the parts -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open expand.fan Aeneas.Std.WP Vrf.Lattice.Moves
theorem Fans.facts {L : params.FanLayer} (h : Fans L) : L.radix.val * L.stride.val ∣ 256 ∧ L.stride.val ∣ 256 ∧ 0 < L.stride.val ∧
    L.stride.val ≤ 64 ∧ L.radix.val ≤ 4 ∧ L.radix.val * L.stride.val ≤ 128 := by
  simp only [Fans, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> decide
/-- Step 3 of Fan, by coefficients. -/
theorem gather_coef {τ r : ℕ} (h : (τ, r) ∈ [(1, 4), (4, 4), (16, 4), (64, 2)]) {d : ℕ} (hd : d < r) (ζ : ℕ → R) (u : Fin 256) :
    (∑ a : Fin r, Vrf.Lattice.X ^ (a.val * τ) * part τ r d (ζ a) : R) u = at' (ζ (u / τ % r)) (u - u / τ % r * τ + d * τ) ∧
      u / τ % r < r ∧ u - u / τ % r * τ + d * τ < 256 := by
  have hu := u.isLt
  have f : r * τ ∣ 256 ∧ u / τ % r < r ∧ u - u / τ % r * τ + d * τ < 256 ∧ (u - u / τ % r * τ) / τ % r = 0 := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by decide, by omega, by omega, by omega⟩
  refine ⟨?_, f.2.1, f.2.2.1⟩
  rw [Digest.Poly.sum_apply, Fintype.sum_eq_single (⟨_, f.2.1⟩ : Fin r) fun a ha => ?_]
  · rw [shift_apply f.1 (pattern_part _ _) f.2.1, if_pos rfl, at', dif_pos (by omega)]
    simp only [part, Digest.Poly.of_apply, f.2.2.2, if_true]
  · rw [shift_apply f.1 (pattern_part _ _) a.isLt, if_neg fun e => ha (Fin.ext e.symm)]
theorem gather_spec (L : params.FanLayer) (hL : Fans L) (n : ℕ) (hn : L.number.val < 7 ∧ params.RANKS.val[L.number.val]!.val = n)
    (hn' : n ≤ 36) (ρ : Slice Poly) (hρ : ρ.val.length = L.radix.val * n) (hw : Within 0 8388588 ρ.val) (d : Usize) (hd : d.val < L.radix.val)
    (band : I32) (hb : 0 ≤ band.val ∧ band.val ≤ 256) (r) : gather L ρ d band r ⦃ v r' => v.val.length = n ∧ Within 0 8388588 v.val ∧
      (∀ i < n, poly v.val[i]! = ∑ a : Fin L.radix.val, Vrf.Lattice.X ^ (a.val * L.stride.val) *
        part L.stride.val L.radix.val d.val (poly ρ.val[n * a + i]!)) ∧
      (Fine r' ↔ Fine r ∧ ∀ i < n, ∀ u, Keeps (poly v.val[i]! u) band.val 8388588) ⦄ := by
  unfold gather gather_loop0
  obtain ⟨-, -, -, -, h4, -⟩ := hL.facts
  step as ⟨rank, hrank⟩
  have hrank : rank.val = n := by rw [hrank, ← getElem!_pos]; exact hn.2
  refine index_loop _ (fun k (x : ct.RangeChecks × alloc.vec.Vec Poly) => x.2.val.length = k ∧
      (∀ i < k, In 0 8388588 x.2.val[i]! ∧ poly x.2.val[i]! = ∑ a : Fin L.radix.val, Vrf.Lattice.X ^ (a.val * L.stride.val) *
        part L.stride.val L.radix.val d.val (poly ρ.val[n * a + i]!)) ∧
      (Fine x.1 ↔ Fine r ∧ ∀ i < k, ∀ u, Keeps (poly x.2.val[i]! u) band.val 8388588))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨s, v⟩ hi e ⟨h1, h2, h3⟩
    enter_body gather_loop0.body e
    dsimp only at h1 h2 h3
    have lt {a : ℕ} (ha : a < L.radix.val) : n * a + i.val < ρ.val.length := by
      rw [hρ, mul_comm _ n]; have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt ha); rw [Nat.mul_succ] at this; omega
    have g1 : gather_loop0_loop0 ⟨0#usize, L.radix⟩ L.number L.radix L.stride ρ d rank i (Array.repeat 256#usize 0#i32) ⦃ x =>
        ∀ u < 256, let a := u / L.stride.val % L.radix.val
          a < L.radix.val → x.val[u]! = ρ.val[n * a + i.val]!.val[u - a * L.stride.val + d.val * L.stride.val]! ⦄ := by
      unfold gather_loop0_loop0
      refine index_loop _ (fun k (x : Poly) => ∀ u < 256, let a := u / L.stride.val % L.radix.val
          a < k → x.val[u]! = ρ.val[n * a + i.val]!.val[u - a * L.stride.val + d.val * L.stride.val]!) _ _ _ _ (by simp) (fun u _ h => absurd h (Nat.not_lt_zero _)) ?_ ?_
      · intro a it it' x ha e hx
        enter_body gather_loop0_loop0.body e
        have := lt ha
        have : a.val * rank.val ≤ 4 * 36 := Nat.mul_le_mul (by omega) (by omega)
        step as ⟨p, hp⟩; step as ⟨q, hq⟩
        have hq : q.val = n * a.val + i.val := by rw [hq, hp, hrank, mul_comm]
        step as ⟨y, hy⟩
        step with copy_part_spec L hL y x d a hd ha as ⟨t, ht⟩
        refine ⟨_, rfl, fun u hu => ?_⟩
        intro hb'
        rw [ht u hu]
        split_ifs with h
        · simp only [h, hy, ← hq, getElem!_pos ρ.val q.val (by omega)]
        · exact hx u hu (by omega)
      · intro it it' x e hx
        enter_body gather_loop0_loop0.body e
        exact ⟨_, rfl, hx⟩
    step with g1 as ⟨x, hx⟩
    have hx1 : In 0 8388588 x := fun u hu => by
      obtain ⟨-, a1, a2⟩ := gather_coef hL hd (fun _ => 0) ⟨u, hu⟩
      rw [hx u hu a1]; exact hw _ (lt a1) _ a2
    have g2 : gather_loop0_loop1 ⟨0#usize, ring.DEGREE⟩ band s x ⦃ t => Fine t ↔ Fine s ∧ ∀ u < 256, Keeps (x.val[u]!).val band.val 8388588 ⦄ := by
      unfold gather_loop0_loop1
      refine index_loop _ (fun k (t : ct.RangeChecks) => Fine t ↔ Fine s ∧ ∀ u < k, Keeps (x.val[u]!).val band.val 8388588)
        _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro u it it' t hu e ht
        enter_body gather_loop0_loop1.body e
        rw [deg256] at hu
        have hM : params.MAX_QUOTIENT.val = 8388588 := by simp [params.MAX_QUOTIENT]
        step as ⟨y, hy⟩
        rw [← getElem!_pos] at hy
        have := hx1 u hu
        step with keeps_spec t y band params.MAX_QUOTIENT (by rw [hy, abs_lt]; omega) (by rw [abs_lt]; omega) (by rw [hM]; norm_num) as ⟨t', ht'⟩
        exact ⟨_, rfl, by rw [ht', ht, forall_lt_succ, hy, hM, and_assoc]⟩
      · intro it it' t e ht
        enter_body gather_loop0_loop1.body e
        exact ⟨_, rfl, by rwa [deg256] at ht⟩
    step with g2 as ⟨t, ht⟩
    step as ⟨w, hw'⟩
    have old {j} (hj : j < i.val) : w.val[j]! = v.val[j]! := by rw [hw', get_snoc, if_neg (by omega)]
    have new : w.val[i.val]! = x := by rw [hw', get_snoc, if_pos h1.symm]
    refine ⟨_, rfl, by simp [hw', h1], forall_lt_succ.2 ⟨fun j hj => by dsimp only; rw [old hj]; exact h2 j hj, ?_⟩, ?_⟩
    · dsimp only; rw [new]
      refine ⟨hx1, Digest.Poly.ext fun u => ?_⟩
      obtain ⟨a0, a1, a2⟩ := gather_coef hL hd (fun a => poly ρ.val[n * a + i.val]!) u
      rw [a0, at_poly _ a2, ← hx u u.isLt a1]; rfl
    · dsimp only
      rw [ht, h3, forall_lt_succ (n := i.val), new, and_assoc]
      refine and_congr_right' (and_congr (forall₂_congr fun j hj => by rw [old hj]) ⟨fun h u => h u u.isLt, fun h u hu => h ⟨u, hu⟩⟩)
  · rintro it it' ⟨s, v⟩ e ⟨h1, h2, h3⟩
    enter_body gather_loop0.body e
    rw [hrank] at h1 h2 h3
    exact ⟨_, rfl, h1, fun i hi => (h2 i (h1 ▸ hi)).1, fun i hi => (h2 i hi).2, h3⟩

end VrfRefine.LatticeVrf
