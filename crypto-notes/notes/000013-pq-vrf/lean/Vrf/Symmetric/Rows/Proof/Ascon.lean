import Vrf.Symmetric.Rows.Statement.Short
import Vrf.Symmetric.Rows.Proof.Row
import Vrf.Symmetric.Ascon.Proof.Frame
import Vrf.Math.Ascon.Degree
/-! # The circuit of Ascon's 128-bit form is exact -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Common Vrf.Core Vole
variable {K : Type} [Field K] [Algebra F2 K] {ℓ : ℕ}

/-- The first n wires. -/
def front {A : Type} [Zero A] (n : ℕ) (x : Fin ℓ → A) : Fin n → A := fun i => wire x i
theorem wire_up (w : Bits (Fin ℓ)) (j) : wire (algebraMap F2 K ∘ w) j = algebraMap F2 K (wire w j) := by
  unfold wire; split_ifs <;> simp
omit [Algebra F2 K] in
theorem deg_wire (j) : Deg 1 fun x : Fin ℓ → K => wire x j := Deg.dite _ (fun _ => .coord _) fun _ => .const _ _
namespace Ascon128
open Vrf.Ascon
variable (w : Bits (Fin ℓ))

theorem lane_up (a) : lane (algebraMap F2 K ∘ w) a = fun j => algebraMap F2 K (lane w a j) := funext fun _ => wire_up w _
theorem product_iff (a) : (∀ j, product a (algebraMap F2 K ∘ w) j = 0) ↔ lane w a = (key w).1 * (key w).2 := by
  simp only [product, key, lane_up, ← map_mul, ← _root_.map_add, map_eq_zero, CharTwo.add_eq_zero, funext_iff, Pi.mul_apply]
  exact forall_congr' fun _ => eq_comm
theorem meets_iff (h y : Block) {a} (b) (p : lane w a = (key w).1 * (key w).2) :
    (∀ c, meets h y a b (algebraMap F2 K ∘ w) c = 0) ↔ y = F (key w) h ∧ state w b = middle (key w) h := by
  have e : ∀ c, meets h y a b (algebraMap F2 K ∘ w) c = algebraMap F2 K (call h y (key w) (lane w a) (state w b) c.1 c.2.1 c.2.2) :=
    fun c => by
      refine Eq.trans ?_ (congrFun (congrFun (map_call (algebraMap F2 K) h y (key w) (lane w a) (state w b) c.1) c.2.1) c.2.2).symm
      have a1 : key (algebraMap F2 K ∘ w) = mapKey (algebraMap F2 K) (key w) := Prod.ext (lane_up w _) (lane_up w _)
      have a2 : state (algebraMap F2 K ∘ w) b = map (algebraMap F2 K) (state w b) := funext fun _ => lane_up w _
      rw [meets, a1, a2, lane_up]; unfold Ascon.map; with_reducible rfl
  rw [← callExact, ← p]
  simp only [e, map_eq_zero, funext_iff, Prod.forall]; rfl
omit [Algebra F2 K] in
theorem deg_product (a j) : Rows.Deg 2 fun x : Fin ℓ → K => product a x j :=
  ((deg_wire _).mul (deg_wire _)).add ((deg_wire _).mono one_le_two)
theorem deg_meets (h y a b c) : Rows.Deg 9 fun x : Fin ℓ → K => meets h y a b x c := deg_iff.2 fun e x hx =>
  have l : ∀ n, Math.Sumcheck.IsPoly e fun t => wire (x t) n := fun n => ((deg_wire n).poly hx).mono (one_mul _).le
  Ascon.Deg.call (k := fun t => key (x t)) (z := fun t => lane (x t) a) (s := fun t => state (x t) b) _ _
    (fun _ => l _) (fun _ => l _) (fun _ => l _) (fun _ _ => l _) c.1 c.2.1 c.2.2
/-- Reading a lane or a state from a string that holds it. -/
theorem lane_eq {a} {z : Lane F2} (l : a + 64 ≤ ℓ) (c : (a : ZMod 64) = 0) (h : ∀ n : Fin ℓ, a ≤ n → n < a + 64 → w n = z n.val) :
    lane w a = z := funext fun j => by
  have := ZMod.val_lt j
  rw [lane, wire, dif_pos (by omega), h _ (by simp) (by simpa)]; simp [c]
theorem state_eq {a} {z : Block} (l : a + 320 ≤ ℓ) (h : ∀ n : Fin ℓ, a ≤ n → n < a + 320 → w n = flat z (n - a)) :
    state w a = z := funext fun i => funext fun j => by
  have := ZMod.val_lt j; have := i.2
  rw [state, lane, wire, dif_pos (by omega), h _ (by simp; omega) (by simp; omega), flat]
  congr 1
  · exact Fin.ext (by simp; omega)
  · rw [show a + 64 * i.val + j.val - a = 64 * i.val + j.val by omega, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      show ((64 : ℕ) : ZMod 64) = 0 by decide, zero_mul, zero_add]
theorem key_eq {n} {k : Bits (Fin n)} (l : 128 ≤ ℓ) (h : ∀ i : Fin ℓ, i.val < 128 → w i = wire k i) : key w = key k :=
  Prod.ext (funext fun j => have := ZMod.val_lt j; (dif_pos (by omega)).trans (h _ (by simp; omega)))
    (funext fun j => have := ZMod.val_lt j; (dif_pos (by omega)).trans (h _ (by simp; omega)))
theorem key_front {n} (l : 128 ≤ ℓ) (l' : 128 ≤ n) : key w = key (front n w) :=
  key_eq w l fun i hi => by simp [front, wire, hi.trans_le l']

theorem short_exact (In : Type) : (short In).Exact (shortCircuit In K) 9 := by
  refine ⟨⟨fun s j => deg_product _ j, fun s c => .ite _ (deg_meets _ _ _ _ _) (deg_meets _ _ _ _ _)⟩, fun s k v => ?_, fun s w c => ?_⟩
  · generalize e : (short In).witness s k = w
    have a : key w = key k := key_eq w (by omega) fun i hi => e ▸ if_pos hi
    have p : lane w 128 = (key w).1 * (key w).2 :=
      a ▸ lane_eq w (by omega) (by decide) fun i h h' => e ▸ (if_neg (by omega)).trans (if_pos h')
    refine ⟨(product_iff w _).2 p, fun | (true, c) => ?_ | (false, c) => ?_⟩
    · exact (meets_iff w _ _ _ p).2 ⟨a ▸ v.2, a ▸ state_eq w (by omega) fun i h _ =>
        e ▸ (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_neg (by omega)))⟩ c
    · exact (meets_iff w _ _ _ p).2 ⟨a ▸ v.1.symm, a ▸ state_eq w (by omega) fun i h h' =>
        e ▸ (if_neg (by omega)).trans ((if_neg (by omega)).trans (if_pos h'))⟩ c
  · have p := (product_iff w 128).1 c.1
    have a := key_front w (n := 128) (by omega) le_rfl
    exact ⟨front 128 w, (((meets_iff w _ _ _ p).1 fun n => c.2 (false, n)).1.trans (congrArg (F · s.d) a)).symm,
      ((meets_iff w _ _ _ p).1 fun n => c.2 (true, n)).1.trans (congrArg (F · s.h) a)⟩
theorem short_opens (In : Type) : (short In).Opens := fun g y hy => by
  obtain ⟨s, -, hy⟩ := (mem_fixed_bind g).1 hy
  obtain ⟨k, -, hy⟩ := (mem_fixed_bind g).1 hy
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
  rfl
theorem exact : Exact := fun In _ _ _ => ⟨short_exact In, short_opens In⟩
end Ascon128
end Vrf.Symmetric.Rows
