import VrfRefine.Primitives.Proof.Shake
/-! # Keccak-f on eight states -/
namespace VrfRefine.Primitives
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Fips204 Fips204.Keccak vrf_primitives
open Refine.Mldsa.Round

theorem lane_state (s : keccak8.States) (i : Fin 8) (l : ℕ) (h : l < 25) : lane (state s i) l = (word s.val[l]! i).bv := by
  simp [lane, state, h]
/-- What two reads give. -/
theorem state_read {s : keccak8.States} {l : ℕ} {i : Usize} (hi : i.val < 8) {a : Array U64 8#usize} {x : U64} {h h'}
    (ha : a = s.val[l]'h) (hx : x = a.val[i.val]'h') : UScalar.bv x = lane (state s ⟨_, hi⟩) l := by
  rw [lane_state _ _ _ (by simpa using h), getElem!_pos s.val l h, ← ha, word, getElem!_pos a.val _ h', hx]
/-- What a write to lane l of state i changes. -/
theorem state_write (s : keccak8.States) (l i : Usize) (hi : i.val < 8) {a : Array U64 8#usize} {h} (ha : a = s.val[l.val]'h)
    (v : U64) (j : Fin 8) : state (Std.Array.set s l (a.set i v)) j =
      if j = ⟨_, hi⟩ then (state s j).setIfInBounds l.val v.bv else state s j := by
  have hl : l.val < 25 := by simpa using h
  refine lane_ext fun m hm => ?_
  rw [lane_state _ _ _ hm, Array.set_val_eq]
  by_cases c : l.val = m
  · subst c
    rw [getElem!_pos _ _ (by simpa using hl), List.getElem_set_self, word, Array.set_val_eq]
    split
    · subst_vars; rw [lane_set, if_pos ⟨rfl, hl⟩, getElem!_pos _ _ (by simpa using hi), List.getElem_set_self]
    · rename_i c
      have : i.val ≠ j.val := fun e => c (Fin.ext e.symm)
      rw [lane_state _ _ _ hl, getElem!_pos s.val _ h, ← ha, word]
      simp [this]
  · have : lane (state s j) m = (word (s.val.set l.val (a.set i v))[m]! j).bv := by
      rw [lane_state _ _ _ hm]; simp [List.getElem!_eq_getElem?_getD, c]
    split
    · rw [lane_set, if_neg fun x => c x.1, this]
    · rw [this]

theorem parities_run (a : keccak8.States) (i : Usize) (hi : i.val < 8) :
    keccak8.parities a i ⦃ c => ∀ x < 5, lanes5 c x = parity (state a ⟨_, hi⟩) x ⦄ := by
  unfold keccak8.parities keccak8.parities_loop
  refine index_loop _ (fun k (q : keccak8.States × Array U64 5#usize) => q.1 = a ∧ ∀ x < k, lanes5 q.2 x = parity (state a ⟨_, hi⟩) x)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro x it it' ⟨_, c⟩ hx e ⟨rfl, h⟩
    have hx : x.val < 5 := by simpa using hx
    simp only [keccak8.parities_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, rfl, fun y hy => ?_⟩
    rw [a6_post, lanes5_set _ _ _ _ (by omega)]
    split
    · subst_vars
      rw [i13_post1, i10_post1, i7_post1, i4_post1, state_read hi rfl rfl, state_read hi rfl rfl, state_read hi rfl rfl,
        state_read hi rfl rfl, state_read hi rfl rfl, i2_post, i5_post, i8_post, i11_post, parity_lt _ _ hx]
    · exact h y (by omega)
  · rintro it it' ⟨_, c⟩ e ⟨rfl, h⟩
    simp only [keccak8.parities_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨c, rfl, h⟩
theorem row0_run (a : keccak8.States) (c b : Array U64 5#usize) (y i : Usize) (hy : y.val < 5) (hi : i.val < 8)
    (hc : ∀ x < 5, lanes5 c x = parity (state a ⟨_, hi⟩) x) :
    keccak8.row_loop0 y { start := 0#usize, «end» := 5#usize } a c i b ⦃ r =>
      ∀ x < 5, lanes5 r x = lane (pi (rho (theta (state a ⟨_, hi⟩)))) (x + 5 * y.val) ⦄ := by
  unfold keccak8.row_loop0
  refine index_loop _ (fun k (q : keccak8.States × Array U64 5#usize) => q.1 = a ∧
    ∀ x < k, lanes5 q.2 x = lane (pi (rho (theta (state a ⟨_, hi⟩)))) (x + 5 * y.val)) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro x it it' ⟨_, b⟩ hx e ⟨rfl, h⟩
    have hx : x.val < 5 := by simpa using hx
    simp only [keccak8.row_loop0.body, e, bind_tc_ok, RHO_eq]
    step*
    refine ⟨_, rfl, rfl, fun z hz => ?_⟩
    rw [a2_post, lanes5_set _ _ _ _ (by omega)]
    split
    · rename_i hzx
      rw [hzx, prt_at _ _ _ «from».val hx hy (by omega), i17_post, rotl_bv, i13_post1, d_post1, i9_post, rotl_bv,
        state_read hi a1_post i12_post, i5_post, i8_post, lanes5_index c i4.val (by simp; omega),
        lanes5_index c i7.val (by simp; omega), hc _ (by omega), hc _ (by omega), i16_post, rho_get i15.val (by omega),
        show i11.val = «from».val + 5 * x.val by omega, show i15.val % 5 = «from».val by omega,
        show i15.val / 5 = x.val by omega, rotateLeft_mod, show i4.val = («from».val + 4) % 5 by omega,
        show i7.val = («from».val + 1) % 5 by omega, dcol]
      rfl
    · exact h z (by omega)
  · rintro it it' ⟨_, c⟩ e ⟨rfl, h⟩
    simp only [keccak8.row_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨c, rfl, h⟩
/-- The first n lanes of state i are those of A, and the other states are those of o. -/
def Part (o : keccak8.States) (i : Fin 8) (A : State) (n : ℕ) (s : keccak8.States) : Prop :=
  (∀ m < n, lane (state s i) m = lane A m) ∧ ∀ j ≠ i, state s j = state o j
theorem row1_run (B : State) (o out : keccak8.States) (b : Array U64 5#usize) (y i : Usize) (hy : y.val < 5) (hi : i.val < 8)
    (hb : ∀ x < 5, lanes5 b x = lane B (x + 5 * y.val)) (h : Part o ⟨_, hi⟩ (chi B) (5 * y.val) out) :
    keccak8.row_loop1 y { start := 0#usize, «end» := 5#usize } i out b ⦃ r => Part o ⟨_, hi⟩ (chi B) (5 * y.val + 5) r ⦄ := by
  unfold keccak8.row_loop1
  refine index_loop _ (fun k s => Part o ⟨_, hi⟩ (chi B) (5 * y.val + k) s) _ _ _ _ (by simp) h ?_ ?_
  · intro x it it' s hx e hs
    simp only [keccak8.row_loop1.body, e, bind_tc_ok]
    have hx : x.val < 5 := by simpa using hx
    step*
    refine ⟨_, rfl, fun m hm => ?_, fun j hj => ?_⟩
    · rw [index_mut_back_post, a1_post, state_write s i11 i hi a_post, if_pos rfl, lane_set]
      split_ifs with c
      · rw [← c.1, show i11.val = x.val + 5 * y.val by omega, chi_at _ _ _ hx hy, show i12.bv = _ from i12_post1, i9_post1, i5_post,
          show UScalar.bv (~~~i4) = ~~~ UScalar.bv i4 by simp, i1_post, i4_post, i8_post,
          lanes5_index b x.val (by simp; omega), lanes5_index b i3.val (by simp; omega), lanes5_index b i7.val (by simp; omega),
          hb _ hx, hb _ (by omega), hb _ (by omega), show i3.val = (x.val + 1) % 5 by omega,
          show i7.val = (x.val + 2) % 5 by omega]
      · exact hs.1 m (by omega)
    · rw [index_mut_back_post, a1_post, state_write s i11 i hi a_post, if_neg hj, hs.2 j hj]
  · intro it it' s e hs
    simp only [keccak8.row_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, hs⟩
theorem row_run (a o out : keccak8.States) (c : Array U64 5#usize) (y i : Usize) (hy : y.val < 5) (hi : i.val < 8)
    (hc : ∀ x < 5, lanes5 c x = parity (state a ⟨_, hi⟩) x)
    (h : Part o ⟨_, hi⟩ (chi (pi (rho (theta (state a ⟨_, hi⟩))))) (5 * y.val) out) :
    keccak8.row y a c i out ⦃ r => Part o ⟨_, hi⟩ (chi (pi (rho (theta (state a ⟨_, hi⟩))))) (5 * y.val + 5) r ⦄ := by
  unfold keccak8.row
  step with row0_run a c (Std.Array.repeat 5#usize 0#u64) y i hy hi hc as ⟨b, hb⟩
  exact row1_run _ o out b y i hy hi hb h
theorem STREAMS_val : keccak8.STREAMS.val = 8 := by unfold keccak8.STREAMS; rfl
theorem round8_run (a out : keccak8.States) (c : U64) :
    keccak8.round a c out ⦃ r => ∀ i, state r i = Keccak.round (state a i) c.bv ⦄ := by
  unfold keccak8.round keccak8.round_loop
  refine index_loop _ (fun k s => ∀ i : Fin 8, i.val < k → state s i = Keccak.round (state a i) c.bv) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro i it it' s hi e hs
    simp only [keccak8.round_loop.body, e, bind_tc_ok]
    rw [STREAMS_val] at hi
    step with parities_run a i hi as ⟨d, hd⟩
    refine spec_bind (row_run a s s d 0#usize i (by simp) hi hd ⟨by simp, fun _ _ => rfl⟩) fun r0 h0 => ?_
    refine spec_bind (row_run a s r0 d 1#usize i (by simp) hi hd h0) fun r1 h1 => ?_
    refine spec_bind (row_run a s r1 d 2#usize i (by simp) hi hd h1) fun r2 h2 => ?_
    refine spec_bind (row_run a s r2 d 3#usize i (by simp) hi hd h2) fun r3 h3 => ?_
    refine spec_bind (row_run a s r3 d 4#usize i (by simp) hi hd h3) fun r4 h4 => ?_
    step*
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [index_mut_back_post, a3_post, state_write r4 0#usize i hi a2_post]
    split
    · rename_i c0
      subst c0
      have h0 : U64.bv i1 = (state r4 ⟨_, hi⟩)[0] := (state_read hi a1_post i1_post).trans (by simp [lane])
      rw [Keccak.round, ← lane_ext h4.1, iota, ← h0, show U64.bv i2 = U64.bv i1 ^^^ U64.bv c from i2_post1]
      exact Vector.ext fun l hl => by simp [Vector.getElem_setIfInBounds, Vector.getElem_set]
    · rename_i c0
      rw [h4.2 j c0, hs j (by have : j.val ≠ i.val := fun e => c0 (Fin.ext e); omega)]
  · intro it it' s e hs
    simp only [keccak8.round_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, fun i => hs i (by rw [STREAMS_val]; exact i.isLt)⟩
theorem permute_run (a : keccak8.States) : keccak8.permute a ⦃ r => ∀ i, state r i = keccakF (state a i) ⦄ := by
  unfold keccak8.permute keccak8.permute_loop
  have hl : mldsa.keccak.RC.val.length = 24 := by simp
  refine index_loop _ (fun k (q : keccak8.States × keccak8.States) => ∀ i, state q.1 i = rounds 0 (2 * k) (state a i))
    _ _ _ _ (by simp) (fun _ => rfl) ?_ ?_
  · rintro i it it' ⟨a1, e1⟩ hi e h
    simp only [keccak8.permute_loop.body, e, bind_tc_ok, RC_eq]
    have hi' : i.val < 12 := by simpa using hi
    step as ⟨i1, hi1⟩
    step as ⟨c, hc⟩
    step with round8_run a1 e1 c as ⟨e2, he2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨c', hc'⟩
    step with round8_run e2 a1 c' as ⟨a2, ha2⟩
    refine ⟨(a2, e2), rfl, fun j => ?_⟩
    rw [show 2 * (i.val + 1) = 2 * i.val + 1 + 1 by omega, rounds_succ, rounds_succ, ← h, ha2, he2, hc, hc',
      rc_get, rc_get, show 0 + 2 * i.val = i1.val by omega, show 0 + (2 * i.val + 1) = i4.val by omega]
  · rintro it it' ⟨a1, e1⟩ e h
    simp only [keccak8.permute_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨a1, rfl, fun i => (h i).trans (keccakF_rounds _)⟩
end VrfRefine.Primitives
