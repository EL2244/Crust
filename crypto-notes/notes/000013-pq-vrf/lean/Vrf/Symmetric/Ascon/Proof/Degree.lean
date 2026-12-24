import Vrf.Symmetric.Proof.Plain
import Vrf.Math.Ascon.Degree
/-! # The degrees of the constraints, and their values on bits -/
noncomputable section
namespace Vrf.Ascon
open Math.Sumcheck
variable {K : Type} [CommRing K] {d : ℕ} {s : K → State K}
theorem isPoly_chi {d e : ℕ} {a b c : K → K} (ha : Math.Sumcheck.IsPoly d a) (hb : Math.Sumcheck.IsPoly d b) (hc : Math.Sumcheck.IsPoly e c) :
    Math.Sumcheck.IsPoly (d + e) fun t => chi (a t) (b t) (c t) := (ha.mono (by omega)).add ((hb.add (Math.Sumcheck.IsPoly.const _ _)).mul hc)
theorem Deg.chiBox (h : Deg d s) : Deg (2 * d) fun t => layer chiBox (s t) := fun i j => by
  have a := (h 0 j).add (h 4 j); have b := h 1 j; have c := (h 2 j).add (h 1 j); have e := h 3 j; have f := (h 4 j).add (h 3 j)
  rw [two_mul]
  fin_cases i
  exacts [(isPoly_chi a b c).add (isPoly_chi f a b), (isPoly_chi b c e).add (isPoly_chi a b c),
    (isPoly_chi c e f).add (Math.Sumcheck.IsPoly.const _ _), (isPoly_chi e f a).add (isPoly_chi c e f), isPoly_chi f a b]
theorem Deg.chiUnbox (h : Deg d s) : Deg (3 * d) fun t => layer chiUnbox (s t) := fun i j => by
  have a := (h 0 j).add (h 4 j); have c := (h 2 j).add (Math.Sumcheck.IsPoly.const d 1); have f := h 4 j
  have b := (h 1 j).add a; have e := (h 3 j).add c
  have a' := isPoly_chi a b (isPoly_chi c e f); have b' := isPoly_chi b c (isPoly_chi e f a)
  have c' := isPoly_chi c e (isPoly_chi f a b); have e' := isPoly_chi e f (isPoly_chi a b c)
  have f' := isPoly_chi f a (isPoly_chi b c e)
  rw [show 3 * d = d + (d + d) by omega]
  fin_cases i
  exacts [a'.add (f'.add e'), b', c'.add b', e', f'.add e']
theorem Deg.chiFwd (h : Deg d s) (a n) : Deg (2 ^ n * d) fun t => chiFwd a n (s t) := by
  induction n with
  | zero => exact h.mono (by omega)
  | succ n ih => exact (ih.add (Deg.const _ _)).chiBox.lin.mono (by rw [pow_succ]; nlinarith)
theorem Deg.chiBack (h : Deg d s) (a n) : Deg (3 ^ n * d) fun t => chiBack a n (s t) := by
  induction n generalizing s d with
  | zero => exact h.mono (by omega)
  | succ n ih => exact (ih (h.unlin.chiUnbox.add (Deg.const _ _))).mono (by rw [pow_succ]; nlinarith)
end Vrf.Ascon

namespace Vrf.Symmetric.AsconVrf
open Vole Vrf.Ascon Math.Sumcheck
variable {In K : Type}
theorem deg_gap [CommRing K] {a m z : K → State K} (ha : Deg 1 a) (hm : Deg 1 m) (hz : Deg 1 z) (b) :
    Deg 9 fun t => gap (a t) (m t) (z t) b := by
  cases b
  · exact ((ha.lin.chiFwd 1 3).mono (by norm_num)).add (hm.chiBack 4 2)
  · exact ((hm.chiFwd 6 3).mono (by norm_num)).add (hz.chiBack 9 2)
section
variable [Field K] [Algebra F2 K] (w v : Wit → K)
omit [Algebra F2 K] in
theorem deg_wire (n) : Math.Sumcheck.IsPoly 1 fun t => wire (w + t • v) n := by
  unfold wire; split_ifs
  exacts [isPoly_coord w v _, isPoly_coord w v _, Math.Sumcheck.IsPoly.const _ _]
omit [Algebra F2 K] in
theorem deg_lifted (n) : Math.Sumcheck.IsPoly 1 fun t => lifted (w + t • v) n := by unfold lifted; split_ifs <;> exact deg_wire w v _
theorem deg_affine (f) : Deg 1 fun t => affine (w + t • v) f := fun _ _ =>
  ((((Math.Sumcheck.IsPoly.const _ _).add ((deg_lifted w v _).smul _)).add ((deg_lifted w v _).smul _)).add ((deg_lifted w v _).smul _)).add
    ((deg_lifted w v _).smul _)
theorem deg_unmask (s : St In) : Deg 1 fun t => unmask (w + t • v) s := fun i j => by
  simp only [unmask]
  split_ifs <;> exact (Math.Sumcheck.IsPoly.const _ _).add (Math.Sumcheck.IsPoly.sum _ fun _ _ => (deg_lifted w v _).smul _)
theorem graded : (rel In K).Graded 9 := graded_plain
  (fun _ n w v => by
    show Math.Sumcheck.IsPoly 2 fun t => quad (w + t • v) n
    unfold quad
    split_ifs <;> exact ((deg_wire w v _).mul (deg_wire w v _)).add ((deg_wire w v _).mono (by omega)))
  fun s n w v => by
    show Math.Sumcheck.IsPoly 9 fun t => high (w + t • v) s n
    unfold high
    split_ifs
    · exact deg_gap (deg_affine w v _) (fun _ _ => deg_wire w v _) (deg_affine w v _) _ _ _
    · exact deg_gap (deg_affine w v _) (fun _ _ => deg_wire w v _) (deg_unmask w v s) _ _ _
end
theorem Wit.num_lt (i : Wit) : i.num < 840 := by rcases i with i | i <;> simp only [Wit.num] <;> omega
theorem wire_num [CommRing K] (x : Wit → K) (i : Wit) : wire x i.num = x i := by
  rcases i with i | i
  · simp [wire, Wit.num]
  · have := i.2; simp [wire, Wit.num]; omega
theorem boolean [Field K] [Algebra F2 K] : (rel In K).Boolean := fun _ _ _ x h _ i => by
  have : quad (x ∘ .inl) ⟨i.num, by have := i.num_lt; omega⟩ = 0 := h _
  simp only [quad, i.num_lt, if_true, wire_num, Function.comp] at this
  have h2 : (2 : K) = 0 := by rw [← map_ofNat (algebraMap F2 K) 2]; exact (congrArg _ (by decide)).trans (map_zero _)
  linear_combination this - x (.inl i) * h2

/-! ## Ring maps pass -/
section
variable [CommRing K] [Algebra F2 K] (w : Wit → F2)
local notation "φ" => algebraMap F2 K
theorem map_wire (n) : wire (φ ∘ w) n = φ (wire w n) := by unfold wire; split_ifs <;> simp
theorem map_lifted (n) : lifted (φ ∘ w) n = φ (lifted w n) := by unfold lifted; split_ifs <;> exact map_wire w _
theorem map_affine (f) : affine (φ ∘ w) f = map φ (affine w f) := by
  ext i j; simp only [affine, up, map, map_lifted, _root_.map_add, map_mul, Algebra.algebraMap_self, RingHom.id_apply]
theorem map_state (a) : state (φ ∘ w) a = map φ (state w a) := by ext i j; exact map_wire w _
theorem map_unmask (s : St In) : unmask (φ ∘ w) s = map φ (unmask w s) := by
  ext i j; simp only [unmask, map]
  split_ifs <;> simp only [map_lifted, _root_.map_add, map_mul, map_sum, Algebra.algebraMap_self, RingHom.id_apply]
theorem map_gap (a m z : Block) (b) : gap (map φ a) (map φ m) (map φ z) b = map φ (gap a m z b) := by
  cases b <;> simp [gap]
theorem map_quad (n) : quad (φ ∘ w) n = φ (quad w n) := by unfold quad; split_ifs <;> simp [map_wire]
theorem map_high (s : St In) (n) : high (φ ∘ w) s n = φ (high w s n) := by
  unfold high start finish
  split_ifs <;> simp only [map_affine, map_state, map_unmask, map_gap] <;> rfl
end
theorem holds_bits [Field K] [Algebra F2 K] (s : St In) (a w) :
    (rel In K).Holds (s, a) w ↔ (∀ n, quad w n = 0) ∧ ∀ n, high w s n = 0 := by
  refine (holds_plain _ _ s a w).trans ?_; simp only [map_quad, map_high, map_eq_zero]
end Vrf.Symmetric.AsconVrf
