import Proof.Game.Joint
import Proof.Game.Sampler
import Proof.ByteWeight

/-! # The inverse with uniform bytes as coins -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

/-- Drawing the coins through a map e costs the distance of e from uniform. -/
theorem jointDist_comp_le {X Y Ω Ω' : Type} [Fintype X] [Fintype Y] [Nonempty Y] [Fintype Ω] [Nonempty Ω]
    [Fintype Ω'] [Nonempty Ω'] (f : X → Y) (S : Y → Ω → X) (e : Ω' → Ω) :
    Game.jointDist f (fun y ω => S y (e ω)) ≤ Game.jointDist f S + tv e := by
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hΩ' : (0 : ℝ) < Fintype.card Ω' := by exact_mod_cast Fintype.card_pos
  have key (y : Y) : ∑ x, |(#{ω | S y ω = x} : ℝ) / (Fintype.card Y * Fintype.card Ω)
      - (#{ω | S y (e ω) = x} : ℝ) / (Fintype.card Y * Fintype.card Ω')| ≤ 2 * tv e / Fintype.card Y := by
    rw [tv, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul, ← sum_fiberwise (s := univ) (g := S y), sum_div]
    refine sum_le_sum fun x _ => ?_
    have h : #{ω | S y (e ω) = x} = ∑ ω ∈ univ.filter fun ω => S y ω = x, fibre e ω := by
      rw [← fibre_comp (S y)]; unfold fibre; congr
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hY.le)
    rw [abs_sub_comm, ← abs_of_pos hY, ← abs_div, abs_of_pos hY, h, sum_sub_distrib, ← sum_div, sum_const,
      nsmul_eq_mul]
    push_cast
    congr 1; field_simp
  have tot := sum_le_sum (s := univ) fun y _ => key y
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hY.ne', sum_comm] at tot
  unfold Game.jointDist
  have := sum_le_sum (s := univ) fun x (_ : x ∈ univ) => sum_le_sum (s := univ) fun y (_ : y ∈ univ) =>
    abs_sub_le ((if f x = y then 1 else 0 : ℝ) / Fintype.card X)
      ((#{ω | S y ω = x} : ℝ) / (Fintype.card Y * Fintype.card Ω))
      ((#{ω | S y (e ω) = x} : ℝ) / (Fintype.card Y * Fintype.card Ω'))
  simp only [sum_add_distrib] at this
  linarith

variable {C : Curve} [C.Layout]

/-- One try with a bit and a string as coins: z is read from the string as a half is. -/
noncomputable def Consts.attemptBytes (k : Consts C) (P : C.Point) (c : Bool × Bytes C) : Option (C.F × C.F) :=
  k.attempt P (c.1, toField c.2)

/-- The coins of m tries, read from bytes. -/
def readCoins (m : ℕ) (c : (Fin m → Bool × Bytes C) × Pad C × Pad C) : (Fin m → Bool × C.F) × Pad C × Pad C :=
  (fun i => ((c.1 i).1, toField (c.1 i).2), c.2)

theorem retry_comp {α Ω Ω' : Type*} (s : Ω → Option α) (e : Ω' → Ω) :
    ∀ (m : ℕ) (c : Fin m → Ω'), retry (fun ω => s (e ω)) m c = retry s m fun i => e (c i)
  | 0, _ => rfl
  | m + 1, c => by simp only [retry, retry_comp s e m]; rfl

theorem tv_readCoins_le (m : ℕ) : tv (readCoins (C := C) m) ≤ m * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) := by
  have h := tv_le_of_fibre_le (f := id) (g := readCoins (C := C) m) (pads C ^ m) fun y => by
    have h1 : fibre id y = 1 := by unfold fibre; rw [card_eq_one]; exact ⟨y, by ext; simp⟩
    rw [h1, mul_one]
    have := card_le_card_of_injOn (s := (univ : Finset (Fin m → Pad C))) (t := univ.filter fun b => readCoins m b = y)
      (fun a => (fun i => ((y.1 i).1, ofField (y.1 i).2 (a i)), y.2)) (fun a _ => by rw [mem_coe, mem_filter_univ]; simp [readCoins, toField_ofField])
      (fun a _ b _ e => funext fun i => (Prod.ext_iff.1 (ofField_injective (a₁ := (_, a i)) (a₂ := (_, b i))
        (Prod.ext_iff.1 (congrFun (Prod.ext_iff.1 e).1 i)).2)).2)
    simpa [fibre_eq] using this
  rw [tv_id, zero_add] at h
  refine h.trans ?_
  have hu : (C.p : ℝ) < 2 ^ C.bits := by exact_mod_cast C.p_upper
  have hP : (0 : ℝ) < Fintype.card (Pad C × Pad C) := by exact_mod_cast Fintype.card_pos
  have b := one_add_mul_le_pow (a := (C.p : ℝ) / 2 ^ C.bits - 1)
    (by have : (0 : ℝ) ≤ C.p / 2 ^ C.bits := by positivity
        linarith) m
  rw [← one_sub_eq]
  simp only [Fintype.card_prod _ (Pad C × Pad C), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_prod Bool, card_F, Fintype.card_bool]
  push_cast
  rw [show (256 : ℝ) ^ C.bytes = 2 ^ (8 * C.bytes - C.bits) * 2 ^ C.bits by exact_mod_cast pow_bytes (C := C)]
  rw [add_sub_cancel, div_pow] at b
  have e : ((2 : ℝ) ^ (8 * C.bytes - C.bits)) ^ m * ((2 * C.p) ^ m * Fintype.card (Pad C × Pad C))
      / ((2 * (2 ^ (8 * C.bytes - C.bits) * 2 ^ C.bits)) ^ m * Fintype.card (Pad C × Pad C))
      = C.p ^ m / (2 ^ C.bits) ^ m := by
    simp only [mul_pow]; field_simp
  rw [e]; linarith

theorem Consts.toBytes_attemptBytes (k : Consts C) (m : ℕ) (P c) :
    toBytes k.attemptBytes m P c = toBytes k.attempt m P (readCoins m c) := by
  simp only [toBytes, readCoins]
  rw [← retry_comp (k.attempt P) fun c : Bool × Bytes C => (c.1, toField c.2)]; rfl

theorem Consts.jointDist_bytes_le (k : Consts C) (m : ℕ) :
    Game.jointDist (derive k) (toBytes k.attemptBytes m)
      ≤ Game.jointDist (derive k) (toBytes k.attempt m) + m * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) := by
  rw [funext₂ (k.toBytes_attemptBytes m)]
  exact (jointDist_comp_le _ _ _).trans (add_le_add_right (tv_readCoins_le m) _)

end HashToGroup.Proof
