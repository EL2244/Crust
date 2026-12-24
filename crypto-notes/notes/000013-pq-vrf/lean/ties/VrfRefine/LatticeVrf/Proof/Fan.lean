import VrfRefine.LatticeVrf.Proof.FanGather
/-! # Fan -/
noncomputable section
namespace VrfRefine.LatticeVrf
open Aeneas Aeneas.Std Result Rust lattice_vrf Vrf.Lattice
open Common (Bytes)
open expand.fan Aeneas.Std.WP
theorem clone_empty : (core.clone.CloneallocvecVec (core.clone.CloneArray 256#usize core.clone.CloneI32)).clone (alloc.vec.Vec.new Poly) =
    ok (alloc.vec.Vec.new Poly) := by
  obtain ⟨s, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneArray 256#usize core.clone.CloneI32).clone)
    (s := (alloc.vec.Vec.new Poly).slice) fun _ h => absurd (show _ ∈ (alloc.vec.Vec.new Poly).val from h) (by simp))
  simp only [alloc.vec.CloneVec.clone, e, bind_tc_ok]
def Good {n : ℕ} (Z : ℕ → Vec n) (w : alloc.vec.Vec (alloc.vec.Vec Poly)) (j : ℕ) : Prop :=
  (w.val[j]!.val.length = n ∧ vec n w.val[j]!.val = Z j) ∧ Within 0 8388588 w.val[j]!.val
def G2 {n : ℕ} (Z : ℕ → Vec n) (c : Poly) (L : params.FanLayer) (j : ℕ) : Prop := ∀ i k, Keeps (Z j i k) (odds (poly c) j (L.radix.val * L.stride.val)) 8388588
theorem children_spec (L : params.FanLayer) (hL : Fans L) {n : ℕ} (hn : L.number.val < 7 ∧ params.RANKS.val[L.number.val]!.val = n)
    (n36 : n ≤ 36) (c : Poly) (j : Usize) (hj : j.val < L.stride.val) (ζ : alloc.vec.Vec Poly) (z1 : ζ.val.length = L.radix.val * n) (z2 : Within 0 8388588 ζ.val)
    (Z : ℕ → Vec n) (hZ : ∀ d < L.radix.val, ∀ i, Z (j.val + d * L.stride.val) i = ∑ a : Fin L.radix.val, Vrf.Lattice.X ^ (a.val * L.stride.val) * part L.stride.val L.radix.val d (poly ζ.val[n * a + i]!))
    (s1 w) (h1 : w.val.length = L.radix.val * L.stride.val) (h2 : ∀ i < L.radix.val * L.stride.val, i % L.stride.val < j.val → Good Z w i) :
    fan_layer_loop0_loop0 ⟨0#usize, L.radix⟩ L.number L.radix L.stride c s1 w j ζ ⦃ t w' => w'.val.length = L.radix.val * L.stride.val ∧
      (∀ i < L.radix.val * L.stride.val, i % L.stride.val < j.val ∨ i % L.stride.val = j.val ∧ i / L.stride.val < L.radix.val → Good Z w' i) ∧ (Fine t ↔ Fine s1 ∧ ∀ d < L.radix.val, G2 Z c L (j.val + d * L.stride.val)) ⦄ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hL.facts
  unfold fan_layer_loop0_loop0
  refine index_loop _ (fun k (x : ct.RangeChecks × alloc.vec.Vec (alloc.vec.Vec Poly)) => x.2.val.length = L.radix.val * L.stride.val ∧
    (∀ i < L.radix.val * L.stride.val, i % L.stride.val < j.val ∨ i % L.stride.val = j.val ∧ i / L.stride.val < k → Good Z x.2 i) ∧ (Fine x.1 ↔ Fine s1 ∧ ∀ d < k, G2 Z c L (j.val + d * L.stride.val)))
    _ _ _ _ (by simp) ⟨h1, fun i hi h => h2 i hi (by simpa using h), by simp⟩ ?_ ?_
  · rintro d it it' ⟨t, w'⟩ hd e ⟨k1, k2, k3⟩
    enter_body fan_layer_loop0_loop0.body e
    dsimp only at k1 k2 k3
    have : (d.val + 1) * L.stride.val ≤ L.radix.val * L.stride.val := Nat.mul_le_mul_right _ hd
    rw [add_mul, one_mul] at this
    step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩
    step with band_spec c i2 i3 (e3 ▸ f1) (by omega) as ⟨b', c1, c2, c3⟩
    step with gather_spec L hL n hn n36 ζ.deref (by simpa using z1) (by simpa using z2) d hd b' ⟨c2, c3⟩ t as ⟨u, t', u1, u2, u3, u4⟩
    step as ⟨i4, e4⟩; step as ⟨i5, e5⟩
    step as ⟨old, back, _, hback⟩
    have m1 : (j.val + d.val * L.stride.val) % L.stride.val = j.val := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    have m2 : (j.val + d.val * L.stride.val) / L.stride.val = d.val := by rw [Nat.add_mul_div_right _ _ f3, Nat.div_eq_of_lt hj, zero_add]
    have uz : vec n u.val = Z (j.val + d.val * L.stride.val) := by
      funext i
      rw [hZ d hd i, vec, u3 i i.isLt, deref_val]
    have i5' : i5.val = j.val + d.val * L.stride.val := by omega
    have get (i : ℕ) : (back u).val[i]! = if i = i5.val then u else w'.val[i]! := by
      rw [hback]
      split_ifs with h
      · simp [h, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (show i5.val < w'.val.length by omega)]
      · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]
    refine ⟨_, rfl, by simpa [hback] using k1, fun i hi h => ?_, ?_⟩
    · simp only [Good, get]
      split_ifs with h'
      · rw [h', i5']; exact ⟨⟨u1, uz⟩, u2⟩
      · refine k2 i hi (h.imp_right fun h => ⟨h.1, lt_of_le_of_ne (by omega) fun e => h' ?_⟩)
        rw [i5', ← h.1, ← e, Nat.mod_add_div']
    · dsimp only
      rw [u4, k3, forall_lt_succ (n := d.val), and_assoc, c1, e2, e1, e3, G2]
      refine and_congr_right' (and_congr_right' ⟨fun h i k => ?_, fun h i hi k => ?_⟩)
      · rw [← uz]; exact h i i.isLt k
      · have := h ⟨i, hi⟩ k
        rwa [← uz] at this
  · rintro it it' ⟨t, w'⟩ e h
    enter_body fan_layer_loop0_loop0.body e
    exact ⟨_, rfl, h⟩

variable [X : Ext] [D : Cache] {g : Oracle} (V : Views X g)
/-- v holds the vectors z j for j < m. -/
def HoldsAll (m n : ℕ) (v : List (alloc.vec.Vec Poly)) (z : ℕ → Vec n) : Prop :=
  v.length = m ∧ ∀ j < m, v[j]!.val.length = n ∧ vec n v[j]!.val = z j
theorem fan_layer_spec (L : params.FanLayer) (hL : Fans L) {n n' : ℕ} (hn : L.number.val < 7 ∧ params.RANKS.val[L.number.val]!.val = n)
    (hn' : L.radix.val * n ≤ 72) (k : keys.PublicKey) (index : Usize) (hi : index.val + 1 = L.number.val) (K : Layer L.radix.val n n')
    (hK : IsLayer k index K) (c : Poly) (v : Slice (alloc.vec.Vec Poly)) (z) (hv : HoldsAll L.stride.val n' v.val z) (r) :
    fan_layer k L c v r ⦃ w r' => HoldsAll (L.radix.val * L.stride.val) n w.val (fanLayer cat1.q cat1.Δ L.stride.val K (poly c) z) ∧
      (∀ j < L.radix.val * L.stride.val, Within 0 8388588 w.val[j]!.val) ∧
      (Fine r' ↔ Fine r ∧ FanGuard cat1.q cat1.Δ cat1.p L.stride.val K (poly c) z) ⦄ := by
  unfold fan_layer fan_layer_loop0
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hL.facts
  have n36 : n ≤ 36 := by
    have : 2 ≤ L.radix.val := by have := hL; simp only [Fans, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this; omega
    have := Nat.mul_le_mul_right n this; omega
  step as ⟨m, hm⟩
  step with alloc.vec.from_elem_spec _ _ m clone_empty as ⟨w0, _, hw0⟩
  obtain ⟨Z, hZ0⟩ : ∃ Z, Z = fanLayer cat1.q cat1.Δ L.stride.val K (poly c) z := ⟨_, rfl⟩
  obtain ⟨G1, hG1⟩ : ∃ G1 : ℕ → Prop, G1 = fun j => ∀ a i k, Keeps (fanPhase cat1.q L.stride.val K (poly c) z j a i k % cat1.Δ) (odds (poly c) j L.stride.val) cat1.Δ := ⟨_, rfl⟩
  have fin : FanGuard cat1.q cat1.Δ cat1.p L.stride.val K (poly c) z ↔ (∀ j < L.stride.val, G1 j) ∧ ∀ j < L.radix.val * L.stride.val, G2 Z c L j := by rw [hG1, hZ0]; rfl
  rw [fin, ← hZ0]
  refine index_loop _ (fun k (x : ct.RangeChecks × alloc.vec.Vec (alloc.vec.Vec Poly)) => x.2.val.length = L.radix.val * L.stride.val ∧
      (∀ j < L.radix.val * L.stride.val, j % L.stride.val < k → Good Z x.2 j) ∧ (Fine x.1 ↔ Fine r ∧ (∀ j < k, G1 j) ∧ ∀ j < L.radix.val * L.stride.val, j % L.stride.val < k → G2 Z c L j))
    _ _ _ _ (by simp) ⟨by simpa [hm] using hw0, by simp, by simp⟩ ?_ ?_
  · rintro j it it' ⟨s, w⟩ hj e ⟨h1, h2, h3⟩
    enter_body fan_layer_loop0.body e
    dsimp only at h1 h2 h3
    step as ⟨i, hi'⟩
    have : i = index := by scalar_tac
    subst this
    step with share_spec c j L.stride f2 hj as ⟨a, ha⟩
    have := hv.1
    step as ⟨y, hy⟩
    rw [← getElem!_pos] at hy
    obtain ⟨y1, y2⟩ := hv.2 j hj
    step with hK a y.deref (by rw [deref_val, hy, y1]) as ⟨φ, p1, p2, p3⟩
    rw [deref_val, hy, y2, ha] at p3
    have p4 (a : Fin L.radix.val) (i : Fin n) : poly φ.val[n * a.val + i.val]! = fanPhase cat1.q L.stride.val K (poly c) z j a i := congrFun₂ p3 a i
    step with band_spec c j L.stride f2 hj as ⟨b, b1, b2, b3⟩
    step with round_all_spec φ.deref (by simpa using p2) (by simpa [p1] using hn') b ⟨b2, b3⟩ s as ⟨ζ, s1, z1, z2, z3, z4⟩
    rw [deref_val, p1] at z1 z3 z4
    have lt (a : Fin L.radix.val) (i : Fin n) : n * a.val + i.val < L.radix.val * n := by
      rw [mul_comm L.radix.val]; have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt a.isLt); rw [Nat.mul_succ] at this; omega
    have g1 : (∀ i < L.radix.val * n, ∀ u, Keeps (poly φ.val[i]! u % 2 ^ 25) b.val (2 ^ 25)) ↔ G1 j := by
      rw [b1, hG1]
      refine ⟨fun h a i k => by rw [← p4]; exact h _ (lt a i) k, fun h i hi u => ?_⟩
      have n0 : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at hi
      have := h ⟨i / n, Nat.div_lt_of_lt_mul (mul_comm L.radix.val n ▸ hi)⟩ ⟨i % n, Nat.mod_lt _ n0⟩ u
      rwa [← p4, Nat.div_add_mod] at this
    have hZ : ∀ d < L.radix.val, ∀ i, Z (j.val + d * L.stride.val) i = ∑ a : Fin L.radix.val, Vrf.Lattice.X ^ (a.val * L.stride.val) * part L.stride.val L.radix.val d (poly ζ.val[n * a + i]!) := by
      intro d hd i
      have m1 : (j.val + d * L.stride.val) % L.stride.val = j.val := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      have m2 : (j.val + d * L.stride.val) / L.stride.val = d := by rw [Nat.add_mul_div_right _ _ f3, Nat.div_eq_of_lt hj, zero_add]
      simp only [hZ0, fanLayer, m1, m2]
      exact Finset.sum_congr rfl fun a _ => by rw [z3 _ (lt a i), p4]; rfl
    step with children_spec L hL hn n36 c j hj ζ z1 z2 Z hZ s1 w h1 h2 as ⟨t, w', k1, k2, k3⟩
    have dv {i} (hi : i < L.radix.val * L.stride.val) : i / L.stride.val < L.radix.val := Nat.div_lt_of_lt_mul (mul_comm L.radix.val L.stride.val ▸ hi)
    refine ⟨_, rfl, k1, fun i hi h => k2 i hi (by have := dv hi; omega), ?_⟩
    dsimp only
    rw [k3, z4, h3, g1, forall_lt_succ (n := j.val)]
    have : (∀ i < L.radix.val * L.stride.val, i % L.stride.val < j.val + 1 → G2 Z c L i) ↔ (∀ i < L.radix.val * L.stride.val, i % L.stride.val < j.val → G2 Z c L i) ∧ ∀ d < L.radix.val, G2 Z c L (j.val + d * L.stride.val) := by
      refine ⟨fun h => ⟨fun i hi hh => h i hi (by omega), fun d hd => h _ ?_ ?_⟩, fun h i hi hh => ?_⟩
      · have : (d + 1) * L.stride.val ≤ L.radix.val * L.stride.val := Nat.mul_le_mul_right _ hd
        rw [add_mul, one_mul] at this; omega
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]; omega
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hh with e | e
        · exact h.1 i hi e
        · have := h.2 _ (dv hi); rwa [← e, Nat.mod_add_div'] at this
    rw [this]; clear * -; tauto
  · rintro it it' ⟨s, w⟩ e ⟨h1, h2, h3⟩
    enter_body fan_layer_loop0.body e
    have md (j) : j % L.stride.val < L.stride.val := Nat.mod_lt _ f3
    exact ⟨_, rfl, ⟨h1, fun j hj => (h2 j hj (md j)).1⟩, fun j hj => (h2 j hj (md j)).2,
      h3.trans (and_congr_right' (and_congr_right' ⟨fun h j hj => h j hj (md j), fun h j hj _ => h j hj⟩))⟩
theorem fan_spec {k K K7 pk} (hk : IsKey V k K K7 pk) (c : Poly) (z : alloc.vec.Vec Poly) (hz : z.val.length = 9) (r) :
    expand.fan.fan k c z r ⦃ v r' => v.val.length = 128 ∧ (∀ j < 128, v.val[j]!.val.length = 36 ∧ Within 0 8388588 v.val[j]!.val ∧
      vec _ v.val[j]!.val = fan K (poly c) (vec _ z.val) j) ∧ (Fine r' ↔ Fine r ∧ FanGuards K (poly c) (vec _ z.val)) ⦄ := by
  unfold expand.fan.fan fan_loop
  step as ⟨v0, hv0⟩
  let Z := vec cat1.n2 z.val
  let F3 := FanGuard cat1.q cat1.Δ cat1.p 1 K.K3 (poly c) fun _ => Z
  let F4 := FanGuard cat1.q cat1.Δ cat1.p 4 K.K4 (poly c) (fan3 K (poly c) Z)
  let F5 := FanGuard cat1.q cat1.Δ cat1.p 16 K.K5 (poly c) (fan4 K (poly c) Z)
  refine index_loop _ (fun i (x : ct.RangeChecks × alloc.vec.Vec (alloc.vec.Vec Poly)) => match i with
      | 0 => HoldsAll 1 _ x.2.val (fun _ => Z) ∧ (Fine x.1 ↔ Fine r)
      | 1 => HoldsAll 4 _ x.2.val (fan3 K (poly c) Z) ∧ (Fine x.1 ↔ Fine r ∧ F3)
      | 2 => HoldsAll 16 _ x.2.val (fan4 K (poly c) Z) ∧ (Fine x.1 ↔ Fine r ∧ F3 ∧ F4)
      | 3 => HoldsAll 64 _ x.2.val (fan5 K (poly c) Z) ∧ (Fine x.1 ↔ Fine r ∧ F3 ∧ F4 ∧ F5)
      | _ => HoldsAll 128 _ x.2.val (fan K (poly c) Z) ∧ (∀ j < 128, Within 0 8388588 x.2.val[j]!.val) ∧
          (Fine x.1 ↔ Fine r ∧ FanGuards K (poly c) Z))
    _ _ _ _ (by simp) ⟨⟨by simp [hv0], fun j hj => by obtain rfl : j = 0 := by omega
                                                      simp [hv0, hz, Z]; rfl⟩, Iff.rfl⟩ ?_ ?_
  · rintro i it it' ⟨s, w⟩ hi e h
    enter_body fan_loop.body e
    step as ⟨L, hL⟩
    have hi : i.val < 4 := hi
    have rk : ∀ i < 7, params.RANKS.val[i]!.val = [3, 4, 9, 9, 9, 9, 36][i]! := by simp only [params.RANKS]; decide
    obtain e | e | e | e : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    all_goals simp only [e] at hL h ⊢
    all_goals simp [params.FAN_LAYERS, Array.make] at hL
    all_goals subst hL
    · step with fan_layer_spec ⟨3#usize, 4#usize, 1#usize⟩ (by simp [Fans]) ⟨by simp, rk 3 (by omega)⟩ (by simp) k 2#usize (by simp) K.K3 hk.l3 c
        w.deref _ (by simpa using h.1) s as ⟨w', t, a, _, b⟩
      exact ⟨_, rfl, a, by rw [b, h.2]; rfl⟩
    · step with fan_layer_spec ⟨4#usize, 4#usize, 4#usize⟩ (by simp [Fans]) ⟨by simp, rk 4 (by omega)⟩ (by simp) k 3#usize (by simp) K.K4 hk.l4 c
        w.deref _ (by simpa using h.1) s as ⟨w', t, a, _, b⟩
      exact ⟨_, rfl, a, by rw [b, h.2, and_assoc]; rfl⟩
    · step with fan_layer_spec ⟨5#usize, 4#usize, 16#usize⟩ (by simp [Fans]) ⟨by simp, rk 5 (by omega)⟩ (by simp) k 4#usize (by simp) K.K5 hk.l5 c
        w.deref _ (by simpa using h.1) s as ⟨w', t, a, _, b⟩
      exact ⟨_, rfl, a, by rw [b, h.2, and_assoc, and_assoc]; rfl⟩
    · step with fan_layer_spec ⟨6#usize, 2#usize, 64#usize⟩ (by simp [Fans]) ⟨by simp, rk 6 (by omega)⟩ (by simp) k 5#usize (by simp) K.K6 hk.l6 c
        w.deref _ (by simpa using h.1) s as ⟨w', t, a, a', b⟩
      exact ⟨_, rfl, a, a', by rw [b, h.2, and_assoc, and_assoc, and_assoc]; rfl⟩
  · rintro it it' ⟨s, w⟩ e ⟨h1, h2, h3⟩
    enter_body fan_loop.body e
    exact ⟨_, rfl, h1.1, fun j hj => ⟨(h1.2 j hj).1, h2 j hj, (h1.2 j hj).2⟩, h3⟩
end VrfRefine.LatticeVrf
