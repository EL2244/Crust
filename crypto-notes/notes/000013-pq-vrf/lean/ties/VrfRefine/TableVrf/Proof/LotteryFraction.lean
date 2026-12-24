import VrfRefine.TableVrf.Statement.Lottery
import Rust.Std.Spec
/-! # Fractions as numbers -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace VrfRefine.TableVrf.Lottery
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust table_vrf Vrf.Hash Vrf.Hash.Lottery lottery
open Finset fraction Rust.Scalar
/-- The number that the first k limbs hold. -/
def limbs (l : List U64) (k : ℕ) : ℕ := ∑ i ∈ range k, l[i]!.val * (2 ^ 64) ^ i
/-- A fraction as its multiple of 2^-256. -/
def num (a : Fraction) : ℕ := limbs a.val 4
theorem limbs_succ (l : List U64) (k : ℕ) : limbs l (k + 1) = limbs l k + l[k]!.val * (2 ^ 64) ^ k := sum_range_succ _ _
theorem limb_lt (x : U64) : x.val < 2 ^ 64 := x.hBounds
theorem limbs_lt (l : List U64) (k : ℕ) : limbs l k < (2 ^ 64) ^ k := by
  induction k with
  | zero => simp [limbs]
  | succ k ih => rw [limbs_succ, pow_succ (2 ^ 64)]; have := limb_lt l[k]!; nlinarith
theorem num_lt (a : Fraction) : num a < 2 ^ 256 := (limbs_lt a.val 4).trans_eq (by norm_num)
theorem limbs_put {l l' : List U64} {j k : ℕ} {x : U64} (h : ∀ t, l'[t]! = if t = j then x else l[t]!) (hj : j < k) :
    limbs l' k + l[j]!.val * (2 ^ 64) ^ j = limbs l k + x.val * (2 ^ 64) ^ j := by
  unfold limbs
  rw [← add_sum_erase _ _ (mem_range.2 hj), ← add_sum_erase _ _ (mem_range.2 hj), h j, if_pos rfl,
    sum_congr rfl fun t ht => by rw [h t, if_neg (ne_of_mem_erase ht)]]
  ring
theorem at_spec {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) :
    a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
theorem put_spec {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (x : T) (h : i.val < N.val) :
    a.update i x ⦃ r => ∀ j, r.val[j]! = if j = i.val then x else a.val[j]! ⦄ := by
  refine spec_mono (Array.update_spec a i x (by simpa using h)) fun r hr j => ?_
  rw [hr, Array.set_val_eq]
  by_cases e : j = i.val
  · subst e; simp [h]
  · simp [e, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem zero_at (N : Usize) (j : ℕ) : (Array.repeat N 0#u64).val[j]!.val = 0 := by
  by_cases h : j < N.val
  · rw [getElem!_pos _ j (by simpa using h)]; simp only [Array.repeat_val, List.getElem_replicate]; rfl
  · rw [getElem!_neg _ j (by simpa using h)]; rfl
theorem limbs_zero (N : Usize) (k : ℕ) : limbs (Array.repeat N 0#u64).val k = 0 := sum_eq_zero fun i _ => by rw [zero_at, zero_mul]
theorem num_zero : num Fraction.ZERO = 0 := by unfold Fraction.ZERO; exact limbs_zero _ _

/-- Opens one turn of a loop on a range. -/
macro "turn " e:ident f:ident : tactic => `(tactic| (dsimp only [nextOf] at *; unfold $f; rw [$e:ident]; simp only [bind_tc_ok]))
@[step] theorem wide_64 (x : U64) : lift (core.convert.num.FromU128U64.from x) ⦃ r => r.val = x.val ⦄ := by simp [lift]
@[step] theorem wide_32 (x : U32) : lift (core.convert.num.FromU128U32.from x) ⦃ r => r.val = x.val ⦄ := by simp [lift]
@[step] theorem long_32 (x : U32) : lift (core.convert.num.FromU64U32.from x) ⦃ r => r.val = x.val ⦄ := by simp [lift]
theorem low_64 (x : U128) : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := UScalar.cast_val_eq _ x
/-- Closes a loop on a range. -/
macro "leave " e:ident f:ident : tactic => `(tactic| (turn $e $f; refine (spec_ok _).2 ⟨_, rfl, ?_⟩))

@[step] theorem multiply_add_spec (a b c d : U64) : multiply_add a b c d ⦃ lo hi =>
    lo.val + 2 ^ 64 * hi.val = a.val * b.val + c.val + d.val ⦄ := by
  have h : a.val * b.val + c.val + d.val < 2 ^ 128 := by
    have := limb_lt a; have := limb_lt b; have := limb_lt c; have := limb_lt d
    have : a.val * b.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  unfold multiply_add
  step*
  simp only [*, low_64, Nat.shiftRight_eq_div_pow]
  omega
@[step] theorem floor_times_spec (a : Fraction) (f : U64) : Fraction.floor_times a f ⦃ r => r.val = num a * f.val / 2 ^ 256 ⦄ := by
  unfold Fraction.floor_times Fraction.floor_times_loop
  refine index_loop _ (fun k s => s.1 = a ∧ s.2.val = limbs a.val k * f.val / (2 ^ 64) ^ k) _ _ _ _ (by simp) ⟨rfl, by simp [limbs]⟩ ?_ ?_
  · rintro i it it' ⟨_, c⟩ hi e ⟨rfl, h⟩
    turn e Fraction.floor_times_loop.body
    step with at_spec as ⟨x, hx⟩
    step as ⟨lo, hi', h'⟩
    refine ⟨_, rfl, rfl, ?_⟩
    have := limb_lt lo
    rw [limbs_succ, pow_succ (2 ^ 64), ← Nat.div_div_eq_div_mul, add_mul, mul_right_comm, Nat.add_mul_div_right _ _ (by positivity), ← h, ← hx]
    simp at h' ⊢; omega
  · rintro it it' ⟨_, c⟩ e ⟨rfl, h⟩
    leave e Fraction.floor_times_loop.body
    simpa [num] using h
@[step] theorem mask_new_spec (c : Bool) : Mask.new c ⦃ m => Scalar.Mask m (c = true) ⦄ := by
  unfold Mask.new
  step*
  refine Scalar.Mask.of_val ?_
  cases c <;> simp_all
theorem lt_limb {p q x y b : ℕ} (hp : p < b) (hq : q < b) : p + x * b < q + y * b ↔ x < y ∨ x = y ∧ p < q := by
  rcases lt_trichotomy x y with h | rfl | h
  · simp only [h, true_or, iff_true]; nlinarith
  · simp
  · simp only [h.not_gt, h.ne', false_and, or_false, iff_false, not_lt]; nlinarith
@[step] theorem is_below_spec (a b : Fraction) : Fraction.is_below a b ⦃ m => Scalar.Mask m (num a < num b) ⦄ := by
  unfold Fraction.is_below Fraction.is_below_loop
  refine spec_bind (index_loop _ (fun k s => s.1 = a ∧ s.2.1 = b ∧ (s.2.2 = true ↔ limbs a.val k < limbs b.val k))
    (fun r => r = true ↔ num a < num b) _ _ _ (by simp) ⟨rfl, rfl, by simp [limbs]⟩ ?_ ?_) ?_
  · rintro i it it' ⟨_, _, c⟩ hi e ⟨rfl, rfl, h⟩
    turn e Fraction.is_below_loop.body
    step with at_spec as ⟨x, hx⟩
    step with at_spec as ⟨y, hy⟩
    step as ⟨d, f, h1⟩
    step as ⟨bb, h2⟩
    step as ⟨d', f', h3⟩
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    rw [limbs_succ, limbs_succ, lt_limb (limbs_lt _ _) (limbs_lt _ _), ← h, ← hx, ← hy]
    have := limb_lt y
    have : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
    cases c <;> split_ifs at h1 h3 <;> simp [h1.2, h3.2] at * <;> omega
  · rintro it it' ⟨_, _, c⟩ e ⟨rfl, rfl, h⟩
    leave e Fraction.is_below_loop.body
    exact h
  · intro r hr
    exact spec_mono (mask_new_spec r) fun m hm => hm.congr hr
theorem choose {ty : UScalarTy} {m : UScalar ty} {c : Prop} [Decidable c] (h : Scalar.Mask m c) (x y : UScalar ty) :
    (m &&& x ||| ~~~m &&& y) = (if c then x else y) ∧ (x &&& m ||| y &&& ~~~m) = if c then x else y := by
  constructor <;> refine ueq ?_
  · show (m.bv &&& x.bv) ||| (~~~m.bv &&& y.bv) = _
    rw [h]; by_cases hc : c <;> simp [hc]
  · show (x.bv &&& m.bv) ||| (y.bv &&& ~~~m.bv) = _
    rw [h]; by_cases hc : c <;> simp [hc]
@[step] theorem select_spec (m : fraction.Mask) (a b : Fraction) {c : Prop} [Decidable c] (h : Scalar.Mask m c) :
    Mask.select m a b ⦃ r => num r = if c then num a else num b ⦄ := by
  unfold Mask.select Mask.select_loop
  refine spec_bind (index_loop _ (fun k s => s.1 = m ∧ s.2.1 = a ∧ s.2.2.1 = b ∧
    ∀ j < k, s.2.2.2.val[j]! = if c then a.val[j]! else b.val[j]!)
    (fun r => num r = if c then num a else num b) _ _ _ (by simp) ⟨rfl, rfl, rfl, by simp⟩ ?_ ?_) (by simp)
  · rintro i it it' ⟨_, _, _, l⟩ hi e ⟨rfl, rfl, rfl, hl⟩
    turn e Mask.select_loop.body
    simp only [lift, bind_tc_ok]
    step with at_spec as ⟨x, hx⟩
    step with at_spec as ⟨y, hy⟩
    step with put_spec as ⟨z, hz⟩
    refine ⟨_, rfl, rfl, rfl, rfl, fun j hj => ?_⟩
    rw [hz, (choose h x y).1]
    by_cases c' : j = i.val
    · rw [if_pos c', c', hx, hy]
    · rw [if_neg c', hl j (by omega)]
  · rintro it it' ⟨_, _, _, l⟩ e ⟨rfl, rfl, rfl, hl⟩
    leave e Mask.select_loop.body
    unfold num limbs
    split_ifs at hl ⊢ <;> exact sum_congr rfl fun j hj => by rw [hl j (mem_range.1 hj)]
@[step] theorem bit_spec (m : fraction.Mask) {c : Prop} [Decidable c] (h : Scalar.Mask m c) :
    Mask.bit m ⦃ r => r.val = if c then 1 else 0 ⦄ := by
  unfold Mask.bit
  simp only [lift, bind_tc_ok, spec_ok]
  rw [UScalar.cast_val_eq, h.and_left]
  split_ifs <;> rfl
@[step] theorem top_spec (a : Fraction) : Fraction.top a ⦃ r => r.val = num a / 2 ^ 192 ⦄ := by
  unfold Fraction.top
  refine spec_mono (at_spec a _ (by simp)) fun r hr => ?_
  have := limbs_lt a.val 3
  rw [num, limbs_succ, hr]; simp at this ⊢; omega
@[step] theorem from_ratio_spec (n d : U32) (h : n.val < d.val) : Fraction.from_ratio n d ⦃ r => num r = n.val * 2 ^ 256 / d.val ⦄ := by
  unfold Fraction.from_ratio Fraction.from_ratio_loop
  step as ⟨n', hn⟩
  step as ⟨d', hd⟩
  refine spec_bind (index_loop _ (fun k s => s.1.val < d.val ∧ (∀ t, t + k < 4 → s.2.val[t]!.val = 0) ∧
    num s.2 * d.val + s.1.val * (2 ^ 64) ^ (4 - k) = n.val * 2 ^ 256)
    (fun r => num r = n.val * 2 ^ 256 / d.val) _ _ _ (by simp)
    ⟨by simp [hn, h], fun t _ => zero_at _ t, by rw [num, limbs_zero]; simp [hn]⟩ ?_ ?_) (by simp)
  · rintro i it it' ⟨r, l⟩ hi e ⟨h1, h2, h3⟩
    turn e Fraction.from_ratio_loop.body
    step as ⟨r1, e1⟩
    step as ⟨q, e2⟩
    step as ⟨j, e3⟩
    step as ⟨q', e4⟩
    step with put_spec as ⟨z, hz⟩
    step as ⟨r2, e5⟩
    have hd32 : d.val < 2 ^ 32 := d.hBounds
    have hi4 : i.val < 4 := hi
    have e1' : r1.val = r.val * 2 ^ 64 := by
      rw [e1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
    have hq : q'.val = r1.val / d.val := by
      rw [e4, low_64, e2, hd, Nat.mod_eq_of_lt]; rw [Nat.div_lt_iff_lt_mul (by omega), e1']; nlinarith
    refine ⟨_, rfl, by rw [e5, hd]; exact Nat.mod_lt _ (by omega), fun t ht => by rw [hz, if_neg (by omega), h2 t (by omega)], ?_⟩
    have p := limbs_put hz (k := 4) (by omega)
    rw [h2 _ (by omega), hq, zero_mul, add_zero] at p
    rw [← h3, num, p, e5, hd, show 4 - i.val = j.val + 1 by omega, show 4 - (i.val + 1) = j.val by omega, pow_succ (2 ^ 64), num]
    have := Nat.div_add_mod r1.val d.val
    generalize (2 ^ 64) ^ j.val = w at *
    linear_combination w * this + w * e1'
  · rintro it it' ⟨r, l⟩ e ⟨h1, h2, h3⟩
    leave e Fraction.from_ratio_loop.body
    rw [← h3, add_comm, Nat.add_mul_div_right _ _ (by omega)]; simp [Nat.div_eq_of_lt h1]

theorem times_row (a b : Fraction) (w : Array U64 8#usize) (i : Usize) (hi : i.val < 4) :
    Fraction.times_loop0_loop0 ⟨0#usize, 4#usize⟩ a b w i 0#u64 ⦃ r => r.1 = a ∧ r.2.1 = b ∧
      (∀ t, i.val + 4 ≤ t → r.2.2.1.val[t]! = w.val[t]!) ∧
      limbs r.2.2.1.val 8 + r.2.2.2.val * (2 ^ 64) ^ (i.val + 4) = limbs w.val 8 + a.val[i.val]!.val * (2 ^ 64) ^ i.val * num b ⦄ := by
  unfold Fraction.times_loop0_loop0
  refine index_loop _ (fun k r => r.1 = a ∧ r.2.1 = b ∧ (∀ t, i.val + k ≤ t → r.2.2.1.val[t]! = w.val[t]!) ∧
      limbs r.2.2.1.val 8 + r.2.2.2.val * (2 ^ 64) ^ (i.val + k) = limbs w.val 8 + a.val[i.val]!.val * (2 ^ 64) ^ i.val * limbs b.val k)
    _ _ _ _ (by simp) ⟨rfl, rfl, fun _ _ => rfl, by simp [limbs]⟩ ?_ ?_
  · rintro j it it' ⟨_, _, v, c⟩ hj e ⟨rfl, rfl, h1, h2⟩
    turn e Fraction.times_loop0_loop0.body
    have hj4 : j.val < 4 := hj
    step with at_spec as ⟨x, hx⟩
    step with at_spec as ⟨y, hy⟩
    step as ⟨k, hk⟩
    step with at_spec as ⟨z, hz⟩
    step as ⟨lo, hi', h⟩
    step as ⟨k', hk'⟩
    step with put_spec as ⟨v', hv⟩
    refine ⟨_, rfl, rfl, rfl, fun t ht => by rw [hv, if_neg (by omega), h1 t (by omega)], ?_⟩
    have p := limbs_put hv (k := 8) (by omega)
    rw [hk', ← hk, ← hz, hk] at p
    rw [limbs_succ _ j.val, ← hx, ← hy, ← add_assoc, pow_succ (2 ^ 64)]
    rw [← hx] at h2
    simp only [pow_add (2 ^ 64)] at *
    generalize (2 ^ 64) ^ i.val = u at *
    generalize (2 ^ 64) ^ j.val = u' at *
    zify at p h2 h ⊢
    linear_combination p + h2 + u * u' * h
  · rintro it it' ⟨_, _, v, c⟩ e h
    leave e Fraction.times_loop0_loop0.body
    exact h
@[step] theorem times_spec (a b : Fraction) : Fraction.times a b ⦃ r => num r = num a * num b / 2 ^ 256 ⦄ := by
  unfold Fraction.times Fraction.times_loop0
  refine spec_bind (index_loop _ (fun k s => s.1 = a ∧ s.2.1 = b ∧ (∀ t, k + 4 ≤ t → s.2.2.val[t]!.val = 0) ∧
    limbs s.2.2.val 8 = limbs a.val k * num b) (fun r => limbs r.val 8 = num a * num b) _ _ _ (by simp)
    ⟨rfl, rfl, fun t _ => zero_at _ t, by rw [limbs_zero]; simp [limbs]⟩ ?_ ?_) ?_
  · rintro i it it' ⟨_, _, v⟩ hi e ⟨rfl, rfl, h1, h2⟩
    turn e Fraction.times_loop0.body
    have hi4 : i.val < 4 := hi
    refine spec_bind (times_row _ _ v i hi4) ?_
    rintro ⟨_, _, v', c⟩ ⟨rfl, rfl, h3, h4⟩
    dsimp only at *
    step as ⟨k, hk⟩
    step with put_spec as ⟨z, hz⟩
    refine ⟨_, rfl, rfl, rfl, fun t ht => by rw [hz, if_neg (by omega), h3 t (by omega), h1 t (by omega)], ?_⟩
    have p := limbs_put hz (k := 8) (by omega)
    rw [h3 _ (by omega), h1 _ (by omega), hk, h4, h2] at p
    rw [limbs_succ _ i.val]; linear_combination p
  · rintro it it' ⟨_, _, v⟩ e ⟨rfl, rfl, h1, h2⟩
    leave e Fraction.times_loop0.body
    exact h2
  · intro w hw
    iterate 4 (step with at_spec as ⟨_, h⟩; subst h)
    have := limbs_lt w.val 4
    rw [← hw, limbs_succ _ 7, limbs_succ _ 6, limbs_succ _ 5, limbs_succ _ 4]
    simp [num, limbs, sum_range_succ, Array.make] at this ⊢
    omega
theorem sum_foldl {n : ℕ} (y : Fin n → Fin 256) :
    ∑ i : Fin n, (y i).val * 256 ^ (n - 1 - i) = (List.ofFn y).foldl (fun a b => a * 256 + b.val) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, List.ofFn_succ', List.concat_eq_append, List.foldl_append, ← ih, List.foldl_cons, List.foldl_nil, sum_mul]
    congr 1
    · exact sum_congr rfl fun i _ => by
        rw [mul_assoc, ← pow_succ]; congr 2; have := i.2; simp only [Fin.val_castSucc]; omega
    · simp
theorem foldl_word (a : ℕ) (x : U32) : (be 4 x.val).foldl (fun a b => a * 256 + b.val) a = a * 2 ^ 32 + x.val := by
  have : x.val < 2 ^ 32 := x.hBounds
  simp [be, List.range_succ]; omega
theorem val_full (y : Words 8#usize) : Lottery.val (full y) = ∑ i ∈ range 8, y.val[i]!.val * (2 ^ 32) ^ (7 - i) := by
  have hl : y.val.length = 8 := y.property
  unfold full
  generalize y.val = l at *
  obtain ⟨a, b, c, d, e, f, g, h, rfl⟩ : ∃ a b c d e f g h, l = [a, b, c, d, e, f, g, h] := by
    match l, hl with
    | [a, b, c, d, e, f, g, h], _ => exact ⟨a, b, c, d, e, f, g, h, rfl⟩
  rw [Lottery.val, sum_foldl, ofFn_fix _ _ (by simp [spell, be])]
  simp only [spell, List.flatMap_cons, List.flatMap_nil, List.foldl_append, foldl_word, List.foldl_nil]
  simp [sum_range_succ]; ring
@[step] theorem from_node_spec (y : Words 8#usize) : Fraction.from_node y ⦃ r => num r = Lottery.val (full y) ⦄ := by
  unfold Fraction.from_node Fraction.from_node_loop
  refine spec_bind (index_loop _ (fun k s => s.1 = y ∧
    ∀ j < k, s.2.val[j]!.val = y.val[7 - 2 * j]!.val + y.val[6 - 2 * j]!.val * 2 ^ 32)
    (fun r => num r = Lottery.val (full y)) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) (by simp)
  · rintro i it it' ⟨_, l⟩ hi e ⟨rfl, hl⟩
    turn e Fraction.from_node_loop.body
    have hi4 : i.val < 4 := hi
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step with at_spec as ⟨x, hx⟩
    step as ⟨x', hx'⟩
    step as ⟨x'', hx''⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step with at_spec as ⟨z, hz⟩
    step as ⟨z', hz'⟩
    simp only [lift, bind_tc_ok]
    step with put_spec as ⟨v, hv⟩
    refine ⟨_, rfl, rfl, fun j hj => ?_⟩
    rw [hv]
    by_cases c' : j = i.val
    · have : x.val < 2 ^ 32 := x.hBounds
      have : z.val < 2 ^ 32 := z.hBounds
      rw [if_pos c', c', ← e3, ← e4, e3, ← e1, ← e2, ← hx, ← hz, UScalar.val_or, Nat.or_comm, ← UScalar.val_or,
        or_high (k := 32) (v := x.val) (by omega), hz']
      rw [hx'', hx', Nat.shiftLeft_eq, Nat.mod_eq_of_lt]; simp only [U64.size, U64.numBits, UScalarTy.numBits]; omega
    · rw [if_neg c', hl j (by omega)]
  · rintro it it' ⟨_, l⟩ e ⟨rfl, hl⟩
    leave e Fraction.from_node_loop.body
    rw [val_full]
    simp only [num, limbs, sum_range_succ, range_zero, sum_empty, hl 0 (by simp), hl 1 (by simp), hl 2 (by simp), hl 3 (by simp)]
    ring
end VrfRefine.TableVrf.Lottery
