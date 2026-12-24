import VrfRefine.AsconRing.Proof.Field
/-! # Ascon's lanes over the field -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el Lawful lanes bitsOf Words)
open Common (Bytes)
open Vrf.Ascon (Lane State chiFwd chiBack lin)
open circuit.WireLane.Insts

theorem get_bang {α : Type} [Inhabited α] (l : List α) (i : ℕ) (h : i < l.length) : l[i] = l[i]! := (getElem!_pos l i h).symm
theorem slice_bang {α : Type} [Inhabited α] (l : List α) {a b k : ℕ} (h : a + k < b) : (l.slice a b)[k]! = l[a + k]! := by
  simp only [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos (show k < b - a by omega)]
theorem set_bang {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) (v : α) (j : ℕ) :
    (l.set i v)[j]! = if j = i then v else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set, h, if_true, eq_comm (a := i)]; split <;> rfl
theorem repeat_bang {α : Type} [Inhabited α] (n : Usize) (x : α) {j : ℕ} (h : j < n.val) : (Array.repeat n x).val[j]! = x := by
  simp only [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, h, if_true]; rfl
theorem add_ok {a b : Usize} (c : Usize) (h : a.val + b.val = c.val) : a + b = ok c := by
  obtain ⟨z, e, hz⟩ := spec_imp_exists (Usize.add_spec (x := a) (y := b) (by scalar_tac))
  rw [e, show z = c by scalar_tac]
theorem mul_ok {a b : Usize} (c : Usize) (h : a.val * b.val = c.val) : a * b = ok c := by
  obtain ⟨z, e, hz⟩ := spec_imp_exists (Usize.mul_spec (x := a) (y := b) (by scalar_tac))
  rw [e, show z = c by scalar_tac]
theorem then_ok {α : Type} (x : Result α) : (do let a ← x; ok a) = x := bind_pure x
theorem sum_lane {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∑ j : ZMod 64, f j.val = ∑ j ∈ range 64, f j :=
  Fin.sum_univ_eq_sum_range f 64
attribute [simp] circuit.STATE_BITS circuit.K2 circuit.K3 circuit.K1_AND_K2 circuit.INPUT_6 circuit.KEY_6 circuit.KEY_11
  circuit.SELECTOR circuit.GAPS circuit.ONE_HOT circuit.PACKED_KEY circuit.BOOLEAN ring.PLACES ring.PACKED_KEY_LEN
  ring.ONE_HOT_CONSTRAINTS

/-- A lane of wires as 64 elements. -/
def wires (l : circuit.WireLane) : Lane (Gf 128) := fun j => el l.val[j.val]!
abbrev OnWires := circuit.WireLane.Insts.Vrf_primitivesAsconLane
/-- Bits in the field. -/
abbrev inK : ZMod 2 →+* Gf 128 := algebraMap _ _

theorem from_bits_run (x : U64) : Vrf_primitivesAsconLane.from_bits x ⦃ y => wires y = fun j => inK (bitsOf x j) ⦄ := by
  unfold Vrf_primitivesAsconLane.from_bits Vrf_primitivesAsconLane.from_bits_loop
  simp only [then_ok]
  refine spec_mono (fill_loop _ (fun j v => el v = inK (bit x.val j)) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' w _ hi e _ _
    simp only [Vrf_primitivesAsconLane.from_bits_loop.body, e, bind_tc_ok]
    step as ⟨a, ha, _⟩
    step as ⟨b, hb, _⟩
    have hb' : b.val = x.val >>> i.val % 2 := by rw [hb, ← ha]; simp
    step as ⟨g, hg⟩
    step as ⟨z, hz⟩
    refine ⟨g, ?_, by rw [hz]⟩
    rw [hg, hb']; simp [bit, Nat.testBit]
  · intro it it' x e
    simp [Vrf_primitivesAsconLane.from_bits_loop.body, e]
  · exact fun r h => funext fun j => h.1 j.val (Nat.zero_le _) j.val_lt
theorem xor_run (a b) : Vrf_primitivesAsconLane.xor a b ⦃ c => wires c = wires a + wires b ⦄ := by
  unfold Vrf_primitivesAsconLane.xor Vrf_primitivesAsconLane.xor_loop
  simp only [then_ok]
  refine index_loop _ (fun k s => s.1 = b ∧ ∀ j < 64, el s.2.val[j]! = el a.val[j]! + if j < k then el b.val[j]! else 0)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨_, w⟩ hi e ⟨rfl, h⟩
    simp only [Vrf_primitivesAsconLane.xor_loop.body, e, bind_tc_ok]
    step as ⟨g, back, hg, hback⟩
    step as ⟨g1, hg1⟩
    step as ⟨g2, hg2⟩
    refine ⟨_, rfl, rfl, fun j hj => ?_⟩
    have h1 := h j hj
    dsimp only at h1 ⊢
    rw [hback, Array.set_val_eq, set_bang (by scalar_tac)]
    split
    · subst j; rw [hg2, hg, hg1, get_bang, get_bang, h1]; simp
    · rw [h1]; congr 2; simp; omega
  · rintro it it' ⟨_, w⟩ e ⟨rfl, h⟩
    simp only [Vrf_primitivesAsconLane.xor_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, funext fun j => (h j.val j.val_lt).trans (by rw [if_pos (by exact j.val_lt)]; rfl)⟩
theorem and_run (a b) : Vrf_primitivesAsconLane.and a b ⦃ c => wires c = wires a * wires b ⦄ := by
  unfold Vrf_primitivesAsconLane.and
  step as ⟨c, hc⟩
  exact funext fun j => hc j.val j.val_lt
theorem not_run (a) : Vrf_primitivesAsconLane.not a ⦃ c => wires c = wires a + 1 ⦄ := by
  unfold Vrf_primitivesAsconLane.not Vrf_primitivesAsconLane.not_loop
  simp only [then_ok]
  refine spec_mono (fill_loop _ (fun j v => el v = el a.val[j]! + 1) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' w _ hi e _ h
    simp only [Vrf_primitivesAsconLane.not_loop.body, e, bind_tc_ok]
    step as ⟨g, back, hg, hback⟩
    step as ⟨g1, hg1⟩
    refine ⟨g1, ?_, by rw [hback]⟩
    rw [hg1, hg, get_bang, h _ (.inr le_rfl), el_ONE]
  · intro it it' x e
    simp [Vrf_primitivesAsconLane.not_loop.body, e]
  · exact fun r h => funext fun j => h.1 j.val (Nat.zero_le _) j.val_lt
theorem turn_run (x) (a b : U32) (ha : a.val < 64) (hb : b.val < 64) : Vrf_primitivesAsconLane.add_rotations x a b
    ⦃ y => wires y = fun j => wires x j + wires x (j + a.val) + wires x (j + b.val) ⦄ := by
  unfold Vrf_primitivesAsconLane.add_rotations Vrf_primitivesAsconLane.add_rotations_loop
  step as ⟨a1, ha1⟩
  step as ⟨b1, hb1⟩
  simp only [then_ok]
  replace ha1 : a1.val = a.val := by rw [ha1]; simp
  replace hb1 : b1.val = b.val := by rw [hb1]; simp
  refine spec_mono (fill_loop _ (fun j v => el v = el x.val[j]! + el x.val[(j + a.val) % 64]! + el x.val[(j + b.val) % 64]!)
    _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' w _ hi e _ h
    simp only [Vrf_primitivesAsconLane.add_rotations_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, ?_, by simp only [*]; rfl⟩
    simp only [*, get_bang]
  · intro it it' x e
    simp [Vrf_primitivesAsconLane.add_rotations_loop.body, e]
  · refine fun r h => funext fun j => (h.1 j.val (Nat.zero_le _) j.val_lt).trans ?_
    simp only [wires, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
theorem wires_lawful : Lawful OnWires wires where
  ofBits x := spec_mono (from_bits_run x) fun y h => h.trans (funext fun j => by
    simp only [bitsOf, Vrf.Ascon.lane]; split <;> simp)
  xor := xor_run
  and := and_run
  not := not_run
  turn := turn_run

@[step] theorem read_run (p : Slice U128) (s n : Usize) (h : s.val + n.val ≤ p.val.length) (hn : n.val ≤ 64) :
    circuit.WireLane.read p s n ⦃ y => wires y = fun j => if j.val < n.val then el p.val[s.val + j.val]! else 0 ⦄ := by
  unfold circuit.WireLane.read circuit.WireLane.read_loop
  simp only [then_ok]
  refine spec_mono (fill_loop _ (fun j v => el v = el p.val[s.val + j]!) _ _ _ (by simp) (by simpa) ?_ ?_) ?_
  · intro i it it' w _ hi e _ _
    simp only [circuit.WireLane.read_loop.body, e, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨g, hg⟩
    step as ⟨z, hz⟩
    exact ⟨g, by rw [hg, get_bang, hk], by rw [hz]⟩
  · intro it it' x e
    simp [circuit.WireLane.read_loop.body, e]
  · refine fun r h => funext fun j => ?_
    unfold wires
    split
    · rw [h.1 _ (Nat.zero_le _) ‹_›]
    · rw [h.2 _ (.inr (by omega))]; rw [repeat_bang _ _ (by exact j.val_lt), el_ZERO]
@[step] theorem select_run (a) (x : U64) : circuit.WireLane.select a x ⦃ y => wires y = (fun j => inK (bitsOf x j)) * wires a ⦄ := by
  unfold circuit.WireLane.select
  step with from_bits_run as ⟨b, hb⟩
  step with and_run as ⟨c, hc⟩
  rw [hc, hb]
@[step] theorem read_state_run (p : Slice U128) (s : Usize) (h : s.val + 320 ≤ p.val.length) :
    circuit.read_state p s ⦃ y => lanes wires y = fun i j => el p.val[s.val + 64 * i.val + j.val]! ⦄ := by
  unfold circuit.read_state
  step*
  rw [Primitives.lanes_make]
  funext i j
  fin_cases i <;> simp [*, show j.val < 64 from j.val_lt]
@[step] theorem gap_run (s t) (a : Usize) (h : a.val ≤ 7) :
    circuit.gap s a t ⦃ y => lanes wires y = gap a.val 3 2 (lanes wires s) (lanes wires t) ⦄ := by
  have := wires_lawful
  unfold circuit.gap
  step*
  simp [*, gap]
@[step] theorem weigh_run (w : Slice U128) (a : Usize) (s) (h : a.val + 320 ≤ w.val.length) : circuit.weigh w a s
    ⦃ y => el y = ∑ i : Fin 5, ∑ j : ZMod 64, el w.val[a.val + 64 * i.val + j.val]! * lanes wires s i j ⦄ := by
  unfold circuit.weigh circuit.weigh_loop
  refine index_loop _ (fun k q => q.1 = s ∧ el q.2 = ∑ i ∈ range k, ∑ j ∈ range 64,
    el w.val[a.val + 64 * i + j]! * el (s.val[i]!).val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨_, x⟩ hi e ⟨rfl, hx⟩
    simp only [circuit.weigh_loop.body, e, bind_tc_ok]
    step*
    refine ⟨_, rfl, rfl, ?_⟩
    have hl : s.val.length = 64 := by scalar_tac
    rw [sum_range_succ, ← hx, sum1_post, g_post, hl]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [s_post, slice_bang _ (by simp at hj; omega), s1_post, wl_post, get_bang, i2_post, i1_post,
      Array.val_to_slice]
  · rintro it it' ⟨_, x⟩ e ⟨rfl, hx⟩
    simp only [circuit.weigh_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hx.trans ?_⟩
    rw [show (5#usize).val = 5 from rfl, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_lane]; simp only [Primitives.lanes, wires, get_bang]

section Key
variable {L K : Type} [CommRing K] {I : vrf_primitives.ascon.Lane L} {val : L → Lane K} (h : Lawful I val) (k : function.Key L)
include h
theorem zero_run : I.from_bits 0#u64 ⦃ y => val y = 0 ⦄ := spec_mono (h.ofBits _) fun y e => e.trans (funext fun j => by simp)
theorem start_run (s) : function.Key.start I k s ⦃ t => lanes val t = lanes val s + inLanes (val k.k1) (val k.k2) (val k.k3) ⦄ := by
  unfold function.Key.start
  step with zero_run h as ⟨z, hz⟩
  step as ⟨t, ht⟩
  rw [ht, Primitives.lanes_make, hz]; rfl
theorem output_run : function.Key.output_lanes I k ⦃ t => lanes val t = outLanes (val k.k1) (val k.k2) 0 ⦄ := by
  unfold function.Key.output_lanes
  step with zero_run h as ⟨z, hz⟩
  rw [Primitives.lanes_make, hz]; rfl
theorem finish_run (s) (r : Usize) : function.Key.finish I k s r ⦃ t =>
    lanes val t = chiFwd r.val (12 - r.val) (lanes val s) + lin (outLanes (val k.k1) (val k.k2) 0) ⦄ := by
  unfold function.Key.finish vrf_primitives.ascon.ROUNDS
  step with output_run h as ⟨z, hz⟩
  step*
end Key
end VrfRefine.AsconRing
