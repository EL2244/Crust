import VrfRefine.AsconVrf.Proof.AsconWires
import VrfRefine.AsconVrf.Proof.AsconState
/-! # The layers that meet the key -/
noncomputable section
namespace VrfRefine.AsconVrf.Fn
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust ascon_vrf Vrf.Vole Vrf.Symmetric Vrf.Symmetric.Coded
open Common (Bytes Prog)
open Vrf.Math (bit Gf)
open Cipher (Blk Dg num mno)
open Vrf.Symmetric.AsconVrf (Wit wire St Block high quad)
open VrfRefine.Primitives (el Lawful lanes bitsOf Words words_lawful)
open Vrf.Ascon (Lane State)
open ascon ascon.constraints ascon.wires
open Vrf.Ascon (layer sbox unbox const chiBox_bits chiUnbox_bits)
open AsconVrf (lifted affine)

/-- The four lanes hold the wires of the lifted key. -/
def KeyIs (a : Array Wires 4#usize) (x : Wit → Gf 128) : Prop := ∀ n < 4, ∀ j < 64, el a.val[n]!.val[j]! = lifted x (64 * n + j)
theorem lanes_wv (s : vrf_primitives.ascon.State Wires) (i : Fin 5) : lanes wv s i = wv s.val[i.val]! := by
  rw [getElem!_pos s.val i.val (by simp)]; rfl
/-- What a layer does to a public state. -/
def acts (l : Layer) (p : Block) (k : Keys.Key) : Block := match l with
  | .First => layer sbox (p + Keys.place k + const 0)
  | .Last => layer unbox (p + Vrf.Ascon.put 3 (k.1, k.2.1)) + const 11
@[step] theorem apply_spec (l : Layer) (p a b c) : l.apply p a b c ⦃ s => sv s = acts l (sv p) (secret ⟨a, b, c⟩) ⦄ := by
  unfold Layer.apply
  have := words_lawful
  cases l <;> step* <;> simp only [sv, chiBox_bits, chiUnbox_bits] at * <;> simp only [*] <;> rfl
theorem secret_mk (a b c) : secret ⟨a, b, c⟩ = (bitsOf a, bitsOf b, fun j : Fin 8 => bit c.val j) := rfl
theorem bitsOf_max : bitsOf core.num.U64.MAX = 1 := by decide +kernel
theorem byte_zero : (fun j : Fin 8 => bit (0#u8).val j) = 0 := by decide +kernel
theorem byte_max : (fun j : Fin 8 => bit core.num.U8.MAX.val j) = 1 := by decide +kernel
/-- r holds the affine form of f. -/
def Layered (r : KeyedLayer) (f : Keys.Key → Block) : Prop :=
  let c := f (0, 0, 0); let a := f (1, 0, 0) + c; let b := f (0, 1, 0) + c
  sv r.constant = c ∧ sv r.coefficients.val[0]! = a ∧ sv r.coefficients.val[1]! = b ∧
    sv r.coefficients.val[2]! = f (1, 1, 0) + c + a + b ∧ sv r.coefficients.val[3]! = f (0, 0, 1) + c
@[step] theorem keyed_new_spec (l : Layer) (p) : KeyedLayer.new l p ⦃ r => Layered r (acts l (sv p)) ⦄ := by
  unfold KeyedLayer.new
  have := words_lawful
  step*
  simp only [secret_mk, bitsOf_max, bitsOf_zero, byte_zero, byte_max, sv] at *
  refine ⟨constant_post, ?_, ?_, ?_, ?_⟩
  · show lanes bitsOf k1 = _; simp only [*]
  · show lanes bitsOf k2 = _; simp only [*]
  · show lanes bitsOf s5 = _; simp only [*]
  · show lanes bitsOf k3 = _; simp only [*]
theorem set_set {T : Type} {N : Usize} (x : Array T N) (i : Usize) (v w : T) : (x.set i v).set i w = x.set i w :=
  Aeneas.Std.Array.ext _ _ (by simp)
/-- A loop that changes place i of an array at each turn. -/
theorem place_loop {T : Type} [Inhabited T] {N : Usize} (body : Span × Array T N → Result (ControlFlow (Span × Array T N) (Array T N)))
    (I : ℕ → T → Prop) (i b : Usize) (x : Array T N) (v : T) (h0 : I 0 v)
    (hs : ∀ (n : Usize) it it' w, n.val < b.val → nextOf it = ok (some n, it') → I n.val w →
      body (it, x.set i w) ⦃ r => ∃ u, I (n.val + 1) u ∧ r = .cont (it', (x.set i w).set i u) ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) ⦃ r => r = .done y ⦄) :
    loop body (⟨0#usize, b⟩, x.set i v) ⦃ r => ∃ u, I b.val u ∧ r = x.set i u ⦄ := by
  refine index_loop body (fun k y => ∃ u, I k u ∧ y = x.set i u) _ _ b _ (by simp) ⟨v, h0, rfl⟩ ?_ ?_
  · rintro n it it' _ hn e ⟨w, h, rfl⟩
    exact spec_mono (hs n it it' w hn e h) fun _ ⟨u, a, r⟩ => ⟨_, r, u, a, set_set ..⟩
  · rintro it it' _ e h
    exact spec_mono (hd it it' _ e) fun _ r => ⟨_, r, h⟩
@[step] theorem keyed_at_spec (r : KeyedLayer) (k) {f x} (h : Layered r f) (hk : KeyIs k x) :
    r.at k ⦃ s => lanes wv s = affine x f ⦄ := by
  unfold KeyedLayer.at KeyedLayer.at_loop0
  step as ⟨g, _, _⟩
  step with fill_loop (N := 5#usize) _ (fun i (v : Wires) => wv v = fun j => emb (bitsOf r.constant.val[i]! j) +
    ∑ n ∈ Finset.range 4, emb (bitsOf r.coefficients.val[n]!.val[i]! j) * wv k.val[n]! j) 0#usize 5#usize _ (by simp) le_rfl as ⟨w, h1, _⟩
  · intro i it it' y _ hi e _ _
    simp only [KeyedLayer.at_loop0.body, e, bind_tc_ok, KeyedLayer.at_loop0_loop0]
    step as ⟨c, hc⟩
    step as ⟨w, hw⟩
    step as ⟨a, ha⟩
    subst ha
    step with place_loop _ (fun m (v : Wires) => wv v = fun j => emb (bitsOf r.constant.val[i.val]! j) +
      ∑ n ∈ Finset.range m, emb (bitsOf r.coefficients.val[n]!.val[i.val]! j) * wv k.val[n]! j) i 4#usize y w as ⟨u, z, hu, hz⟩
    · simp [hw, hc, bang]
    · intro n it it' v hn e hv
      simp only [KeyedLayer.at_loop0_loop0.body, e, bind_tc_ok]
      step*
      refine ⟨w2, ?_, by rw [index_mut_back_post]⟩
      simp only [bang] at *
      rw [get_set _ _ hi, if_pos rfl] at w_post
      simp only [Finset.sum_range_succ, ← add_assoc, *]; rfl
    · intro it it' x e
      simp [KeyedLayer.at_loop0_loop0.body, e]
    · exact ⟨u, hu, by rw [hz]⟩
  · intro it it' x e
    simp [KeyedLayer.at_loop0.body, e]
  · funext i j
    obtain ⟨a0, a1, a2, a3, a4⟩ := h
    have := j.val_lt
    rw [lanes_wv, h1 _ (by simp) i.isLt]
    simp only [affine, AsconVrf.up, Vrf.Ascon.map]
    rw [← a4, ← a3, ← a2, ← a1, ← a0]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, wv, hk _ (by omega : 0 < 4) _ this,
      hk _ (by omega : 1 < 4) _ this, hk _ (by omega : 2 < 4) _ this, hk _ (by omega : 3 < 4) _ this, sv_apply, bitsOf_apply, add_assoc,
      Nat.mul_zero, Nat.mul_one, Nat.reduceMul]

/-! ## The masked state -/
/-- The sum of the four wires from place a that the bits of u select. -/
def pick (w : Wires) (a u : ℕ) : Gf 128 := ∑ t ∈ Finset.range 4, emb (bit u t) * el w.val[a + t]!
theorem pick_add (w a) : ∀ t < 4, ∀ u < 2 ^ t, pick w a (2 ^ t + u) = pick w a u + el w.val[a + t]! := by
  intro t ht u hu
  have : ∀ t < 4, ∀ u < 2 ^ t, ∀ i < 4, bit (2 ^ t + u) i = bit u i + if i = t then 1 else 0 := by decide +kernel
  simp only [pick]
  rw [Finset.sum_congr rfl fun i hi => by rw [this t ht u hu i (by simpa using hi), emb, map_add, add_mul], Finset.sum_add_distrib]
  simp [apply_ite, ht]
@[step] theorem subset_sums_spec (w : Wires) (a : Usize) (h : a.val + 4 ≤ 64) :
    subset_sums w a ⦃ r => ∀ u < 16, el r.val[u]! = pick w a.val u ⦄ := by
  unfold subset_sums subset_sums_loop0
  step as ⟨g, _, hg⟩
  refine index_loop _ (fun t q => q.1 = w ∧ ∀ u < 2 ^ t, el q.2.val[u]! = pick w a.val u) _ _ _ _ (by simp) ⟨rfl, ?_⟩ ?_ ?_
  · intro u hu
    obtain rfl : u = 0 := by simpa using hu
    rw [get_repeat _ _ (by simp), hg]; simp [pick, bit]
  · rintro t it it' ⟨w, x⟩ ht e ⟨⟨⟩, hx⟩
    have ht : t.val < 4 := ht
    have p : 2 ^ t.val ≤ 8 := Nat.pow_le_pow_right (n := 2) (j := 3) (by omega) (by omega)
    have sh : 1 <<< t.val % Usize.size = 2 ^ t.val := by
      rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt]; have := usize_big; scalar_tac
    have nb : t.val < System.Platform.numBits := by rcases System.Platform.numBits_eq with c | c <;> omega
    simp only [subset_sums_loop0.body, e, bind_tc_ok, subset_sums_loop0_loop0]
    step as ⟨n, hn, _⟩
    rw [sh] at hn
    step with index_loop _ (fun m (q : Wires × Array U128 16#usize) => q.1 = w ∧ ∀ u < 2 ^ t.val + m, el q.2.val[u]! = pick w a.val u)
      (fun q : Wires × Array U128 16#usize => q.1 = w ∧ ∀ u < 2 ^ (t.val + 1), el q.2.val[u]! = pick w a.val u) 0#usize n (w, x) (by simp) ⟨rfl, hx⟩ as ⟨w', y, e1, e2⟩
    · rintro m it it' ⟨_, y⟩ hm e ⟨⟨⟩, hy⟩
      simp only [subset_sums_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨g, g_post⟩
      iterate 3 step
      step as ⟨i1, h1, _⟩
      rw [sh] at h1
      step as ⟨i2, h2⟩
      step as ⟨z, hz⟩
      refine ⟨_, rfl, rfl, fun u hu => ?_⟩
      simp only [hz, bang] at *
      rw [get_set _ _ (by simp; omega)]
      split
      · subst u; rw [h2, h1, pick_add _ _ _ ht _ (by omega), g2_post, g_post, g1_post, hy _ (by omega), i_post]
      · exact hy u (by omega)
    · rintro it it' ⟨_, y⟩ e ⟨⟨⟩, hy⟩
      simp only [subset_sums_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, fun u hu => hy u (by omega)⟩
    · exact ⟨_, rfl, e1, e2⟩
  · rintro it it' ⟨_, x⟩ e ⟨rfl, hx⟩
    simp only [subset_sums_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx⟩
/-- The tables hold the sums of each four wires. -/
def Picks (t : Array (Array U128 16#usize) 50#usize) (k : Array Wires 4#usize) : Prop :=
  ∀ n < 50, ∀ u < 16, el t.val[n]!.val[u]! = pick k.val[n / 16]! (4 * (n % 16)) u
@[step] theorem row_sum_spec (t row) {k x} (h : Picks t k) (hk : KeyIs k x) :
    row_sum t row ⦃ r => el r = ∑ c : Fin 200, emb (bit row.val[c.val / 64]!.val (c.val % 64)) * lifted x c ⦄ := by
  unfold row_sum row_sum_loop
  step as ⟨g, _, hg⟩
  step as ⟨m, hm⟩
  let f (c : ℕ) := emb (bit row.val[c / 64]!.val (c % 64)) * lifted x c
  refine index_loop _ (fun n r => el r = ∑ n ∈ Finset.range n, ∑ t ∈ Finset.range 4, f (4 * n + t)) _ _ _ _ (by simp) (by simpa) ?_ ?_
  · rintro n it it' y hn e hy
    simp only [row_sum_loop.body, e, bind_tc_ok]
    step as ⟨i, i_post⟩
    iterate 3 step
    step as ⟨i4, h4, _⟩
    iterate 2 step
    have h6 : i6.val = i5.val := by 
      rw [i6_post, UScalar.cast_val_eq, Nat.mod_eq_of_lt]
      exact lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (n := 2) (i := 4) (by omega) (by rcases System.Platform.numBits_eq with c | c <;> simp [c]))
    step*
    refine ⟨_, rfl, ?_⟩
    simp only [bang] at *
    rw [Finset.sum_range_succ, sum1_post, hy, g_post, a_post, h _ (by omega) _ (by omega), pick]
    refine congrArg _ (Finset.sum_congr rfl fun u hu => ?_)
    have hu : u < 4 := by simpa using hu
    rw [hk _ (by omega) _ (by omega), h6, i5_post, show 16 = 2 ^ 4 from rfl, bit_mod, if_pos hu, h4, bit_shift, i1_post, i_post, i3_post, i2_post]
    simp only [f]
    rw [show (4 * n.val + u) / 64 = n.val / 16 by omega, show (4 * n.val + u) % 64 = 4 * (n.val % 16) + u by omega]
    congr 2; omega
  · rintro it it' y e hy
    simp only [row_sum_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hy, hm, sum_blocks, Finset.sum_range]⟩
@[step] theorem masked_at_spec (r : MaskedState) (k) {x} (hk : KeyIs k x) (l : r.matrix.val.length = 320) :
    r.at k ⦃ s => lanes wv s = fun i j => emb (sv r.masked i j) +
      ∑ c : Fin 200, emb (bit r.matrix.val[64 * i.val + j.val]!.val[c.val / 64]!.val (c.val % 64)) * lifted x c ⦄ := by
  unfold MaskedState.at MaskedState.at_loop0 MaskedState.at_loop1
  step as ⟨g, _, _⟩
  step as ⟨m, hm⟩
  step with fill_loop (N := 50#usize) _ (fun n (v : Array U128 16#usize) => ∀ u < 16, el v.val[u]! = pick k.val[n / 16]! (4 * (n % 16)) u)
    0#usize m _ (by simp) (by simp [hm]) as ⟨t, ht, _⟩
  · intro i it it' y _ hi e _ _
    simp only [MaskedState.at_loop0.body, e, bind_tc_ok]
    step*
    simp only [bang] at *
    exact ⟨_, by simpa only [w_post, i_post, i2_post, i1_post] using a_post, by rw [a1_post]⟩
  · intro it it' x e
    simp [MaskedState.at_loop0.body, e]
  have ht : Picks t k := fun n hn => ht n (by simp) (by omega)
  step as ⟨g, _, _⟩
  let f (n : ℕ) := ∑ c : Fin 200, emb (bit r.matrix.val[n]!.val[c.val / 64]!.val (c.val % 64)) * lifted x c
  step with fill_loop (N := 5#usize) _ (fun i (v : Wires) => wv v = fun j => emb (bitsOf r.masked.val[i]! j) + f (64 * i + j.val))
    0#usize 5#usize _ (by simp) le_rfl as ⟨w, h1, _⟩
  · intro i it it' y _ hi e _ _
    simp only [MaskedState.at_loop1.body, e, bind_tc_ok, MaskedState.at_loop1_loop0]
    step as ⟨c, hc⟩
    step as ⟨w, hw⟩
    step as ⟨a, ha⟩
    subst ha
    step with place_loop _ (fun m (v : Wires) => ∀ j < 64, el v.val[j]! = el w.val[j]! + if j < m then f (64 * i.val + j) else 0)
      i 64#usize y w as ⟨u, z, hu, hz⟩
    · intro n it it' v hn e hv
      simp only [MaskedState.at_loop1_loop0.body, e, bind_tc_ok]
      step*
      refine ⟨_, fun j hj => ?_, by rw [index_mut_back_post]⟩
      simp only [bang] at *
      rw [get_set _ _ hi, if_pos rfl] at w_post
      rw [index_mut_back1_post, get_set _ _ hn, w_post]
      split
      · subst j; rw [g2_post, g_post, w_post, hv _ hj, if_neg (by omega), if_pos (by omega), add_zero, g1_post, a_post, i2_post, i1_post]
      · rw [hv j hj]; congr 2; simp; omega
    · intro it it' x e
      simp [MaskedState.at_loop1_loop0.body, e]
    · refine ⟨u, funext fun j => ?_, by rw [hz]⟩
      rw [wv, hu _ j.val_lt, if_pos j.val_lt, ← hc.trans (bang _), ← congrFun hw j, wv]
  · intro it it' x e
    simp [MaskedState.at_loop1.body, e]
  · funext i j
    rw [lanes_wv, h1 _ (by simp) i.isLt, sv_apply]; rfl
end VrfRefine.AsconVrf.Fn
