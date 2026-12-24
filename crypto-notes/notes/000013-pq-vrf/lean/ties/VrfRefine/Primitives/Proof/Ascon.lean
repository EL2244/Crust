import VrfRefine.Primitives.Statement
import Rust.Std.Spec
/-! # Ascon's rounds over a lawful lane -/
namespace VrfRefine.Primitives
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust vrf_primitives Vrf.Ascon
variable {L K : Type} [CommRing K] {I : ascon.Lane L} {val : L → Lane K}

theorem five (s : ascon.State L) : ∃ a b c d e, s = Array.make 5#usize [a, b, c, d, e] := by
  have : ∀ l : List L, l.length = 5 → ∃ a b c d e, l = [a, b, c, d, e]
    | [a, b, c, d, e], _ => ⟨a, b, c, d, e, rfl⟩
  obtain ⟨a, b, c, d, e, h⟩ := this s.val s.property
  exact ⟨a, b, c, d, e, Aeneas.Std.Array.ext _ _ (by simpa using h)⟩
omit [CommRing K] in
theorem lanes_make (a b c d e : L) : lanes val (Array.make 5#usize [a, b, c, d, e]) = ![val a, val b, val c, val d, val e] := by
  funext i; fin_cases i <;> rfl
theorem idx (a b c d e : L) : let s := Array.make 5#usize [a, b, c, d, e]
    s.index_usize 0#usize = ok a ∧ s.index_usize 1#usize = ok b ∧ s.index_usize 2#usize = ok c ∧
    s.index_usize 3#usize = ok d ∧ s.index_usize 4#usize = ok e := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem chi_run (h : Lawful I val) (a b c) : ascon.chi I a b c ⦃ y => val y = fun j => chi (val a j) (val b j) (val c j) ⦄ := by
  unfold ascon.chi
  step with Lawful.not h as ⟨t, ht⟩
  step with Lawful.and h as ⟨u, hu⟩
  step with Lawful.xor h as ⟨v, hv⟩
  rw [hv, hu, ht]; rfl
theorem constant_run (r : Usize) (h : r.val < 12) : ascon.round_constant r ⦃ c => c.bv = rc r.val ⦄ := by
  suffices ascon.round_constant r ⦃ c => c.val = 0xf0 - 15 * r.val ⦄ from
    spec_mono this fun c hc => BitVec.eq_of_toNat_eq (hc.trans (rc_toNat h).symm)
  unfold ascon.round_constant ascon.ROUNDS
  step
  step as ⟨i, hi⟩
  have : i.val = r.val := by rw [hi]; simp
  step*
theorem xor_lanes (h : Lawful I val) (s t) : ascon.State.xor I s t ⦃ u => lanes val u = lanes val s + lanes val t ⦄ := by
  obtain ⟨a, b, c, d, e, rfl⟩ := five s
  obtain ⟨a', b', c', d', e', rfl⟩ := five t
  simp only [ascon.State.xor, idx, bind_tc_ok]
  iterate 5 step with Lawful.xor h
  simp only [lanes_make, *]
  funext i; fin_cases i <;> rfl
theorem add_constant_run (h : Lawful I val) (s) (r : Usize) (hr : r.val < 12) :
    ascon.State.add_constant I s r ⦃ t => lanes val t = lanes val s + const r.val ⦄ := by
  obtain ⟨a, b, c, d, e, rfl⟩ := five s
  simp only [ascon.State.add_constant, idx, bind_tc_ok]
  step with constant_run as ⟨k, hk⟩
  step with Lawful.ofBits h as ⟨x, hx⟩
  step with Lawful.xor h as ⟨y, hy⟩
  step as ⟨z, hz⟩
  rw [hz, show (Array.make 5#usize [a, b, c, d, e]).set 2#usize y = Array.make 5#usize [a, b, y, d, e] from rfl]
  simp only [lanes_make, hy, hx]
  funext i j
  fin_cases i <;> simp [const, hk]
theorem sbox_run (h : Lawful I val) (s) : ascon.State.sbox I s ⦃ t => lanes val t = layer chiBox (lanes val s) ⦄ := by
  obtain ⟨a, b, c, d, e, rfl⟩ := five s
  simp only [ascon.State.sbox, idx, bind_tc_ok]
  iterate 3 step with Lawful.xor h
  iterate 5 step with chi_run h
  iterate 2 step with Lawful.xor h
  step with Lawful.not h
  step with Lawful.xor h
  simp only [lanes_make, *]
  funext i j; fin_cases i <;> rfl
theorem unbox_run (h : Lawful I val) (s) : ascon.State.inverse_sbox I s ⦃ t => lanes val t = layer chiUnbox (lanes val s) ⦄ := by
  obtain ⟨a, b, c, d, e, rfl⟩ := five s
  simp only [ascon.State.inverse_sbox, idx, bind_tc_ok]
  step with Lawful.xor h
  step with Lawful.not h
  iterate 2 step with Lawful.xor h
  iterate 10 step with chi_run h
  iterate 3 step with Lawful.xor h
  simp only [lanes_make, *]
  funext i j; fin_cases i <;> rfl

theorem rot_get : ∀ i : Fin 5, ∀ n : Fin 6, ∀ k : Fin 2,
    ((((ascon.ROTATIONS.val[i.val]!).val[k.val]!).val <<< n.val % U32.size % 64 : ℕ) : ZMod 64) =
      2 ^ n.val * (if k = 0 then (turns i).1 else (turns i).2) := by
  unfold ascon.ROTATIONS; simp only [U32.size, U32.numBits]; decide +kernel
theorem squared_run (h : Lawful I val) (s) (n : U32) (hn : n.val < 6) :
    ascon.State.linear_squared I s n ⦃ t => lanes val t = spread (2 ^ n.val) (lanes val s) ⦄ := by
  unfold ascon.State.linear_squared ascon.State.linear_squared_loop
  refine index_loop _ (fun k t => ∀ i : Fin 5, lanes val t i = if i.val < k then spread (2 ^ n.val) (lanes val s) i else lanes val s i)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' t hi e ht
    have hi : i.val < 5 := by simpa using hi
    simp only [ascon.State.linear_squared_loop.body, e, bind_tc_ok]
    step as ⟨r, r_post⟩
    step as ⟨a, a_post⟩
    step as ⟨i1, i1_post⟩
    step as ⟨i2, i2_post, _⟩
    step as ⟨i3, i3_post⟩
    step as ⟨a1, a1_post⟩
    step as ⟨i4, i4_post⟩
    step as ⟨i5, i5_post, _⟩
    step as ⟨i6, i6_post⟩
    step with Lawful.turn h as ⟨y, hy⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, fun k => ?_⟩
    have h0 := rot_get ⟨_, hi⟩ ⟨_, hn⟩ 0
    have h1 := rot_get ⟨_, hi⟩ ⟨_, hn⟩ 1
    have hi' := ht ⟨_, hi⟩
    have hk := ht k
    rw [getElem!_pos ascon.ROTATIONS.val _ (by simpa using hi), getElem!_pos _ _ (by simp)] at h0 h1
    have e3 : (i3.val : ZMod 64) = 2 ^ n.val * (turns ⟨_, hi⟩).1 := by rw [i3_post, i2_post, i1_post]; subst a_post; exact h0
    have e6 : (i6.val : ZMod 64) = 2 ^ n.val * (turns ⟨_, hi⟩).2 := by rw [i6_post, i5_post, i4_post]; subst a1_post; exact h1
    rw [if_neg (lt_irrefl _)] at hi'
    by_cases c : k = ⟨_, hi⟩
    · subst c
      rw [if_pos (Nat.lt_succ_self _), show lanes val z ⟨_, hi⟩ = val y by simp [lanes, hz], hy, e3, e6,
        show val r = lanes val s ⟨_, hi⟩ by rw [← hi', r_post]; rfl]
      rfl
    · have c' : i.val ≠ k.val := fun e => c (Fin.ext e.symm)
      rw [show lanes val z k = lanes val t k by simp [lanes, hz, List.getElem_set_ne c'], hk]
      congr 1; simp; omega
  · intro it it' t e ht
    simp only [ascon.State.linear_squared_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨t, rfl, funext fun i => by simpa using ht i⟩
theorem lin_run (h : Lawful I val) (s) : ascon.State.linear I s ⦃ t => lanes val t = lin (lanes val s) ⦄ :=
  squared_run h s 0#u32 (by simp)
/-- The first k factors of the inverse. -/
def squares (s : State K) : ℕ → State K
  | 0 => s
  | k + 1 => spread (2 ^ k) (squares s k)
theorem squares_six (s : State K) : squares s 6 = unlin s := by
  show spread 32 (spread 16 (spread 8 (spread 4 (spread 2 (spread 1 s))))) = _
  rw [unlin, spread_comm 32 16, spread_comm 32 8, spread_comm 32 4, spread_comm 32 2, spread_comm 32 1, spread_comm 16 8,
    spread_comm 16 4, spread_comm 16 2, spread_comm 16 1, spread_comm 8 4, spread_comm 8 2, spread_comm 8 1, spread_comm 4 2,
    spread_comm 4 1, spread_comm 2 1]
theorem unlin_run (h : Lawful I val) (s) : ascon.State.inverse_linear I s ⦃ t => lanes val t = unlin (lanes val s) ⦄ := by
  unfold ascon.State.inverse_linear ascon.State.inverse_linear_loop
  refine span_loop steps32 _ (fun k t => lanes val t = squares (lanes val s) k) _ _ _ _ rfl ?_ ?_
  · intro i it it' t _ hi e ht
    simp only [ascon.State.inverse_linear_loop.body, e, bind_tc_ok]
    step with squared_run h t i (by simpa using hi) as ⟨u, hu⟩
    exact .inl ⟨_, rfl, by rw [hu, ht]; rfl⟩
  · intro it it' t e ht
    simp only [ascon.State.inverse_linear_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨t, rfl, ht.trans (squares_six _)⟩
theorem fwd_run (h : Lawful I val) (s) (a b : Usize) (hb : b.val ≤ 12) :
    ascon.State.forwards I s a b ⦃ t => lanes val t = chiFwd a.val (b.val - a.val) (lanes val s) ⦄ := by
  unfold ascon.State.forwards ascon.State.forwards_loop ascon.ROUNDS
  step
  refine span_loop stepsSize _ (fun k t => lanes val t = chiFwd a.val (k - a.val) (lanes val s)) _ _ _ _ (by simp [chiFwd]) ?_ ?_
  · intro i it it' t ha hi e ht
    simp only [ascon.State.forwards_loop.body, e, bind_tc_ok]
    step with add_constant_run h as ⟨u, hu⟩
    step with sbox_run h as ⟨v, hv⟩
    step with lin_run h as ⟨w, hw⟩
    refine .inl ⟨_, rfl, ?_⟩
    rw [hw, hv, hu, ht, show i.val + 1 - a.val = i.val - a.val + 1 by omega, chiFwd, show a.val + (i.val - a.val) = i.val by omega]
    rfl
  · intro it it' t e ht
    simp only [ascon.State.forwards_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨t, rfl, by rwa [show max a.val b.val - a.val = b.val - a.val by omega] at ht⟩
theorem back_run (h : Lawful I val) (s) (a b : Usize) (hb : b.val ≤ 12) :
    ascon.State.backwards I s a b ⦃ t => lanes val t = chiBack a.val (b.val - a.val) (lanes val s) ⦄ := by
  unfold ascon.State.backwards ascon.State.backwards_loop ascon.ROUNDS
  step
  apply loop.spec_decr_nat (fun q => q.2.val) (fun q => q.2.val ≤ 12 ∧
    chiBack a.val (q.2.val - a.val) (lanes val q.1) = chiBack a.val (b.val - a.val) (lanes val s))
  · rintro ⟨t, r⟩ ⟨h1, h2⟩
    simp only [ascon.State.backwards_loop.body] at h1 h2 ⊢
    split
    · have : a.val < r.val := by scalar_tac
      step as ⟨r1, hr⟩
      step with unlin_run h as ⟨u, hu⟩
      step with unbox_run h as ⟨v, hv⟩
      step with add_constant_run h as ⟨w, hw⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [← h2, hw, hv, hu, show r.val - a.val = r1.val - a.val + 1 by omega, chiBack, show a.val + (r1.val - a.val) = r1.val by omega]
      rfl
    · have : r.val - a.val = 0 := by scalar_tac
      rw [this] at h2
      exact (spec_ok _).2 h2
  · exact ⟨hb, rfl⟩
theorem evaluates (h : Lawful I val) : Evaluates I val :=
  ⟨xor_lanes h, add_constant_run h, sbox_run h, unbox_run h, lin_run h, unlin_run h, fwd_run h, back_run h⟩

theorem lane_not (x : BitVec 64) : lane (~~~x) = lane x + 1 := by
  funext j; simp only [lane, BitVec.getLsbD_not, show j.val < 64 from j.val_lt, Pi.add_apply, Pi.one_apply]
  cases x.getLsbD j.val <;> decide
theorem words : Lawful Words bitsOf where
  ofBits x := (spec_ok _).2 rfl
  xor a b := (spec_ok _).2 (lane_xor _ _)
  and a b := (spec_ok _).2 (lane_and _ _)
  not a := (spec_ok _).2 (lane_not _)
  turn x a b _ _ := by
    simp only [U64.Insts.Vrf_primitivesAsconLane.add_rotations, lift, bind_tc_ok, spec_ok]
    funext j
    show lane (x.bv ^^^ x.bv.rotateRight a.val ^^^ x.bv.rotateRight b.val) j = _
    simp only [lane_xor, Pi.add_apply, lane_rot]; rfl
theorem bitsOf_inj {x y : U64} (h : bitsOf x = bitsOf y) : x = y := by
  refine (UScalar.eq_equiv_bv_eq ..).2 (BitVec.eq_of_getLsbD_eq fun j hj => ?_)
  have := congrFun h j
  simp only [bitsOf, lane, ZMod.val_cast_of_lt hj] at this
  revert this
  show (if x.bv.getLsbD j then (1 : ZMod 2) else 0) = (if y.bv.getLsbD j then 1 else 0) → x.bv.getLsbD j = y.bv.getLsbD j
  cases x.bv.getLsbD j <;> cases y.bv.getLsbD j <;> decide
theorem lanes_inj {s t : ascon.State U64} (h : lanes bitsOf s = lanes bitsOf t) : s = t := by
  obtain ⟨a, b, c, d, e, rfl⟩ := five s
  obtain ⟨a', b', c', d', e', rfl⟩ := five t
  obtain rfl := bitsOf_inj (congrFun h 0 : bitsOf a = bitsOf a')
  obtain rfl := bitsOf_inj (congrFun h 1 : bitsOf b = bitsOf b')
  obtain rfl := bitsOf_inj (congrFun h 2 : bitsOf c = bitsOf c')
  obtain rfl := bitsOf_inj (congrFun h 3 : bitsOf d = bitsOf d')
  obtain rfl := bitsOf_inj (congrFun h 4 : bitsOf e = bitsOf e')
  rfl
theorem asconAll : Ascon where
  generic _ _ _ _ _ := evaluates
  words := words
  constant := constant_run
  fwd s a b hb := by simpa only [chiFwd_bits] using fwd_run words s a b hb
  back s a b hb := by simpa only [chiBack_bits] using back_run words s a b hb
  standard s a h := spec_mono (fwd_run words s a 12#usize (by simp)) fun t ht => by
    have := fwd_last (12 - a.val) (by omega) (lanes bitsOf s)
    rw [show 12 - (12 - a.val) = a.val by omega] at this
    rw [ht, chiFwd_bits, ← strings.2 (Standards.Sp800232.Ascon_p ..), ← this]; rfl
  inverse s a b hb := by
    constructor
    · obtain ⟨t, e, ht⟩ := spec_imp_exists (fwd_run words s a b hb)
      obtain ⟨u, e', hu⟩ := spec_imp_exists (back_run words t a b hb)
      rw [e, bind_tc_ok, e', lanes_inj (t := s) (hu.trans (by rw [ht, chiFwd_bits, chiBack_bits, (inverse _ _ _).1]))]
    · obtain ⟨t, e, ht⟩ := spec_imp_exists (back_run words s a b hb)
      obtain ⟨u, e', hu⟩ := spec_imp_exists (fwd_run words t a b hb)
      rw [e, bind_tc_ok, e', lanes_inj (t := s) (hu.trans (by rw [ht, chiFwd_bits, chiBack_bits, (inverse _ _ _).2]))]
end VrfRefine.Primitives
