import Vrf.Ring.Proof.Selector
import Vrf.Math.Ascon.Main
namespace Vrf.Ring
open Vrf.Ascon Finset
section Map
variable {K K' : Type} [CommRing K] [CommRing K'] (φ : K →+* K') {c : Fin 9 → ℕ}
def Key.map (k : Key K) : Key K' := ⟨fun j => φ (k.k1 j), fun j => φ (k.k2 j), fun j => φ (k.k3 j)⟩
def Wires.map (w : Wires c K) : Wires c K' :=
  ⟨w.k.map φ, fun j => φ (w.z j), Ascon.map φ w.in6, Ascon.map φ w.key6, Ascon.map φ w.key11, fun a j => φ (w.s a j)⟩
theorem map_half (x : Fin 32 → K) (j) : φ (half x j) = half (fun i => φ (x i)) j := by unfold half; split_ifs <;> simp
theorem map_inLanes (a b e : Lane K) :
    Ascon.map φ (inLanes a b e) = inLanes (fun j => φ (a j)) (fun j => φ (b j)) fun j => φ (e j) := by
  ext i j; fin_cases i <;> simp [Ascon.map, inLanes]
theorem map_outLanes (a b e : Lane K) :
    Ascon.map φ (outLanes a b e) = outLanes (fun j => φ (a j)) (fun j => φ (b j)) fun j => φ (e j) := by
  ext i j; fin_cases i <;> simp [Ascon.map, outLanes]
theorem map_out (k : Key K) : Ascon.map φ k.out = (k.map φ).out := by rw [Key.out, map_lin, map_outLanes]; rfl
theorem map_affine {f : (Fin 5 → K) → Fin 5 → K} {f' : (Fin 5 → K') → Fin 5 → K'}
    (hf : ∀ s, Ascon.map φ (layer f s) = layer f' (Ascon.map φ s)) {l l'}
    (hl : ∀ a b e : Lane K, Ascon.map φ (l a b e) = l' (fun j => φ (a j)) (fun j => φ (b j)) fun j => φ (e j))
    (p) (k : Key K) (z) :
    Ascon.map φ (affine f l p k z) = affine f' l' (Ascon.map φ p) (k.map φ) fun j => φ (z j) := by
  ext i j
  have h : ∀ u v w : K, φ (layer f (p + l (fun _ => u) (fun _ => v) fun _ => w) i j) =
      layer f' (Ascon.map φ p + l' (fun _ => φ u) (fun _ => φ v) fun _ => φ w) i j := fun u v w => by
    have := congrFun (congrFun (hf (p + l (fun _ => u) (fun _ => v) fun _ => w)) i) j
    rw [Ascon.map_add, hl] at this; exact this
  simp [Ascon.map, affine, h, Key.map, map_half]
theorem map_afterFirst (h) (k : Key K) (z) :
    Ascon.map φ (afterFirst h k z) = afterFirst (Ascon.map φ h) (k.map φ) fun j => φ (z j) := by
  rw [afterFirst, map_lin, map_affine φ (map_layer_sbox φ) (map_inLanes φ), Ascon.map_add, Ascon.map_const]; rfl
theorem map_beforeLast (h) (k : Key K) (z) :
    Ascon.map φ (beforeLast h k z) = beforeLast (Ascon.map φ h) (k.map φ) fun j => φ (z j) := by
  rw [beforeLast, Ascon.map_add, map_affine φ (map_layer_unbox φ) (map_outLanes φ), map_unlin, Ascon.map_const]; rfl
theorem map_gap (a f b) (s s' : State K) : Ascon.map φ (gap a f b s s') = gap a f b (Ascon.map φ s) (Ascon.map φ s') := by
  simp [gap]
theorem map_pack (β : Fin 128 → K) (s r) : φ (pack β s r) = pack (fun i => φ (β i)) (Ascon.map φ s) r := by
  simp only [pack, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [Ascon.map]
theorem map_full {t} {c : Fin t → ℕ} (s : Sel c K) (a j) : φ (full s a j) = full (fun a j => φ (s a j)) a j := by
  refine Fin.lastCases ?_ (fun j => ?_) j <;> simp [full]
theorem map_lookUp {t} {c : Fin t → ℕ} (T : Digits c → K) (s : Sel c K) :
    φ (lookUp T s) = lookUp (fun i => φ (T i)) fun a j => φ (s a j) := by simp [lookUp, map_full]
theorem map_at (β : Fin 128 → K) (u : Public c K) (w : Wires c K) (n : Check c) :
    φ (n.at β u w) = n.at (fun i => φ (β i)) (u.map φ) (w.map φ) := by
  cases n with
  | product j => simp [Check.at, Wires.map, Key.map]
  | gap g i j =>
    have e : ∀ s : State K, φ (s i j) = Ascon.map φ s i j := fun _ => rfl
    fin_cases g <;> simp only [Check.at, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      rw [e, map_gap] <;> (try simp only [map_afterFirst, map_beforeLast]) <;> rfl
  | oneHot p => simp [Check.at, Wires.map, oneHot]
  | key r => simp only [Check.at, _root_.map_add, map_pack, map_lookUp, Ascon.map_add, map_chiFwd, map_out]; rfl
theorem read_map (x : Wire c → K) : (Wires.read x).map φ = Wires.read fun n => φ (x n) := rfl
end Map

/-! ## On bits -/
theorem column_in (c : State (ZMod 2)) (a b e : Lane (ZMod 2)) (j) :
    column (c + inLanes a b e) j = column (c + inLanes (fun _ => a j) (fun _ => b j) fun _ => e j) j := by
  ext i; fin_cases i <;> simp [column, inLanes]
theorem column_out (c : State (ZMod 2)) (a b e : Lane (ZMod 2)) (j) :
    column (c + outLanes a b e) j = column (c + outLanes (fun _ => a j) (fun _ => b j) fun _ => e j) j := by
  ext i; fin_cases i <;> simp [column, outLanes]
theorem sbox_affine : ∀ (p : Fin 5 → ZMod 2) (a b e : ZMod 2) (i : Fin 5),
    let g := fun u v w : ZMod 2 => sbox (p + ![u, 0, w, 0, v]) i
    g 0 0 0 + (g 0 0 0 + g 1 0 0) * a + (g 0 0 0 + g 0 1 0) * b + (g 0 0 0 + g 0 0 1) * e +
      (g 0 0 0 + g 1 0 0 + g 0 1 0 + g 1 1 0) * (a * b) = g a b e := by decide +kernel
theorem unbox_affine : ∀ (p : Fin 5 → ZMod 2) (a b e : ZMod 2) (i : Fin 5),
    let g := fun u v (_ : ZMod 2) => unbox (p + ![0, 0, 0, u, v]) i
    g 0 0 0 + (g 0 0 0 + g 1 0 0) * a + (g 0 0 0 + g 0 1 0) * b + (g 0 0 0 + g 0 0 1) * e +
      (g 0 0 0 + g 1 0 0 + g 0 1 0 + g 1 1 0) * (a * b) = g a b e := by decide +kernel
theorem afterFirst_bits (h) (k : Key (ZMod 2)) : afterFirst h k (k.k1 * k.k2) = fwd 0 1 (h + k.in) := by
  have : affine sbox inLanes (h + const 0) k (k.k1 * k.k2) = layer sbox (h + k.in + const 0) := by
    ext i j
    have e : ∀ u v w : ZMod 2, column (h + const 0 + inLanes (fun _ => u) (fun _ => v) fun _ => w) j =
        column (h + const 0) j + ![u, 0, w, 0, v] := fun u v w => by ext i; fin_cases i <;> simp [column, inLanes]
    rw [add_right_comm, Key.in]
    simp only [affine, layer, Pi.mul_apply]
    rw [column_in _ k.k1]
    simp only [e]
    exact sbox_affine _ _ _ _ i
  rw [afterFirst, this]; rfl
theorem beforeLast_bits (y) (k : Key (ZMod 2)) : beforeLast y k (k.k1 * k.k2) = back 11 1 (y + k.out) := by
  have : affine unbox outLanes (unlin y) k (k.k1 * k.k2) = layer unbox (unlin y + outLanes k.k1 k.k2 0) := by
    ext i j
    have e : ∀ u v w : ZMod 2, column (unlin y + outLanes (fun _ => u) (fun _ => v) fun _ => w) j =
        column (unlin y) j + ![0, 0, 0, u, v] := fun u v w => by ext i; fin_cases i <;> simp [column, outLanes]
    simp only [affine, layer, Pi.mul_apply]
    rw [column_out _ k.k1]
    simp only [e]
    exact unbox_affine _ _ _ _ i
  rw [beforeLast, this]; simp only [back, unround, add_zero, Key.out, unlin_add, unlin_lin]
theorem gap_zero (a f b) (s s' : State (ZMod 2)) : gap a f b s s' = 0 ↔ fwd a (f + b) s = s' := by
  rw [gap, chiFwd_bits, chiBack_bits, add_eq_zero_iff, eq_back_iff, fwd_add]

theorem pack_add {K : Type} [CommRing K] (β : Fin 128 → K) (s s' r) : pack β (s + s') r = pack β s r + pack β s' r := by
  simp only [pack, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [mul_add]
theorem pack_zero {K : Type} [Field K] [Algebra (ZMod 2) K] {β : Fin 128 → K} (hβ : LinearIndependent (ZMod 2) β)
    (s : State (ZMod 2)) (h : ∀ r, pack β (Ascon.map (algebraMap _ K) s) r = 0) : s = 0 := by
  ext i j
  have hj : j.val < 64 := ZMod.val_lt j
  have hi := i.2
  let r : Fin 3 := ⟨(64 * i.val + j.val) / 128, by omega⟩
  let ix : Fin 5 × ZMod 64 → Fin 128 := fun p => ⟨(64 * p.1.val + p.2.val) % 128, Nat.mod_lt _ (by decide)⟩
  let S : Finset (Fin 5 × ZMod 64) := univ.filter fun p => (64 * p.1.val + p.2.val) / 128 = r.val
  have inj : Set.InjOn ix S := fun p hp q hq e => by
    have h1 := (mem_filter.1 hp).2; have h2 := (mem_filter.1 hq).2
    have h3 := congrArg Fin.val e
    have hp2 : p.2.val < 64 := ZMod.val_lt _; have hq2 : q.2.val < 64 := ZMod.val_lt _
    simp only [ix] at h3
    exact Prod.ext (Fin.ext (by omega)) (ZMod.val_injective _ (by omega))
  have li : LinearIndependent (ZMod 2) fun p : S => β (ix p) := hβ.comp _ fun p q e => Subtype.ext (inj p.2 q.2 e)
  have := Fintype.linearIndependent_iff.1 li (fun p => s p.1.1 p.1.2) (by
    rw [← h r, pack, ← Finset.sum_product', Finset.univ_product_univ, ← Finset.sum_filter,
      Finset.sum_coe_sort S fun p => s p.1 p.2 • β (ix p)]
    exact Finset.sum_congr rfl fun p _ => by rw [Algebra.smul_def, mul_comm]; rfl) ⟨(i, j), by simp [S, r]⟩
  exact this

theorem write_read {K} {c : Fin 9 → ℕ} (x : Wire c → K) : (Wires.read x).write = x := by
  funext n; cases n with
  | state g i j => fin_cases g <;> rfl
  | _ => rfl

theorem circuitExact : CircuitExact := fun K _ _ β hβ c u x => by
  haveI : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  set φ := algebraMap (ZMod 2) K
  have inj : Function.Injective φ := φ.injective
  have keyAt : ∀ (w : Wires c (ZMod 2)) (i : Digits c), w.s = selector i → ∀ r,
      (Check.key r).at β (u.map φ) (w.map φ) = pack β (Ascon.map φ (fwd 11 1 w.key11 + w.k.out + u.table i)) r := by
    intro w i hs r
    have : (w.map φ).s = selector i := by
      funext a j; simp only [Wires.map, hs, selector]; split_ifs <;> simp
    rw [← chiFwd_bits]
    simp only [Check.at, this, lookUp_selector, Ascon.map_add, pack_add, map_chiFwd, map_out]; rfl
  have plainAt : ∀ (w : Wires c (ZMod 2)) (n : Check c), (∀ r, n ≠ .key r) →
      (n.at β (u.map φ) (w.map φ) = 0 ↔ n.at 0 u w = 0) := by
    intro w n hn
    rw [← map_eq_zero_iff φ inj, map_at]
    cases n with
    | key r => exact absurd rfl (hn r)
    | _ => rfl
  constructor
  · intro h
    have : ∀ n, ∃ b : ZMod 2, x n = φ b := fun n => by
      have h1 : x n * (x n + 1) = 0 := by rw [mul_add, mul_one]; exact h (.inr n)
      rcases mul_eq_zero.1 h1 with h0 | h0
      · exact ⟨0, by simp [h0]⟩
      · exact ⟨1, by rw [map_one, ← add_zero (x n), ← CharTwo.add_self_eq_zero (1 : K), ← add_assoc, h0, zero_add]⟩
    choose y hy using this
    obtain rfl : x = fun n => φ (y n) := funext hy
    set w := Wires.read y with hw
    have hc : ∀ n : Check c, n.at β (u.map φ) (w.map φ) = 0 := fun n => h (.inl n)
    have hz : w.z = w.k.k1 * w.k.k2 := funext fun j =>
      (CharTwo.add_eq_zero.1 ((plainAt w (.product j) (by simp)).1 (hc _)))
    have hg := fun g i j => (plainAt w (.gap g i j) (by simp)).1 (hc _)
    have g0 : gap 1 3 2 (afterFirst u.hIn w.k w.z) w.in6 = 0 := funext₂ (hg 0)
    have g1 : gap 6 3 2 w.in6 (beforeLast u.v w.k w.z) = 0 := funext₂ (hg 1)
    have g2 : gap 1 3 2 (afterFirst u.hKey w.k w.z) w.key6 = 0 := funext₂ (hg 2)
    have g3 : gap 6 3 2 w.key6 w.key11 = 0 := funext₂ (hg 3)
    rw [gap_zero] at g0 g1 g2 g3
    rw [hz, afterFirst_bits] at g0 g2
    rw [hz, beforeLast_bits, eq_back_iff, ← g0] at g1
    rw [← g2] at g3
    obtain ⟨i, hs⟩ := ((selectorExact (ZMod 2) 9 c).1 w.s (fun a j => by generalize w.s a j = b; revert b; decide)).1
      fun p => (plainAt w (.oneHot p) (by simp)).1 (hc _)
    have hk := (add_eq_zero_iff _ _).1 (pack_zero hβ _ fun r => (keyAt w i hs r).symm.trans (hc _))
    refine ⟨w.k, i, ?_, ?_, ?_⟩
    · rw [← hk, ← g3, asconF, perm_eq]; rfl
    · have : perm (u.hIn + w.k.in) = u.v + w.k.out := (perm_eq _).trans g1
      rw [asconF, this, add_assoc, add_self, add_zero]
    · have : Wires.honest u.hKey u.hIn w.k i = w := by
        rw [Wires.honest, ← hz, ← hs]
        have a0 : fwd 0 6 (u.hIn + w.k.in) = w.in6 := g0
        have a2 : fwd 0 6 (u.hKey + w.k.in) = w.key6 := g2
        have a3 : fwd 0 11 (u.hKey + w.k.in) = w.key11 := g3
        rw [a0, a2, a3]
      rw [this, hw, write_read]
  · rintro ⟨k, i, h1, h2, rfl⟩ n
    set w := Wires.honest u.hKey u.hIn k i
    cases n with
    | inr n =>
      show φ _ * φ _ + φ _ = 0
      rw [← map_mul, ← _root_.map_add, map_eq_zero_iff φ inj]; generalize w.write n = b; revert b; decide
    | inl n =>
      show n.at β (u.map φ) (w.map φ) = 0
      cases n with
      | key r =>
        rw [keyAt w i rfl, ← h1]
        have : fwd 11 1 w.key11 + w.k.out = asconF k u.hKey := by rw [asconF, perm_eq]; rfl
        rw [this, add_self, Ascon.map_zero]; simp [pack]
      | product j => exact (plainAt w _ (by simp)).2 (CharTwo.add_self_eq_zero _)
      | oneHot p => exact (plainAt w _ (by simp)).2 (oneHot_selector i p)
      | gap g a j =>
        refine (plainAt w _ (by simp)).2 ?_
        have g0 : ∀ h, gap 1 3 2 (afterFirst h k (k.k1 * k.k2)) (fwd 0 6 (h + k.in)) = 0 := fun h => by
          rw [gap_zero, afterFirst_bits]; rfl
        have g1 : gap 6 3 2 w.in6 (beforeLast u.v k (k.k1 * k.k2)) = 0 := by
          rw [gap_zero, beforeLast_bits, eq_back_iff, ← h2, asconF, add_assoc, add_self, add_zero, perm_eq]; rfl
        have g3 : gap 6 3 2 w.key6 w.key11 = 0 := by rw [gap_zero]; rfl
        fin_cases g
        · exact congrFun₂ (g0 _) a j
        · exact congrFun₂ g1 a j
        · exact congrFun₂ (g0 _) a j
        · exact congrFun₂ g3 a j

end Vrf.Ring
