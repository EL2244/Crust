import Proof.Game.Simulators

/-! # The joint law of a string and its point, real against simulated -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

variable {C : Curve} [C.Layout]

theorem halves_join (b : Bytes C × Bytes C) : halves (join b) = b := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact Fin.append_left _ _ i
  · exact Fin.append_right _ _ i

theorem join_bijective : Function.Bijective (join (C := C)) := by
  refine ⟨fun a b h => by rw [← halves_join a, h, halves_join], fun b => ⟨halves b, ?_⟩⟩
  exact halves_bijective.1 (halves_join _)

theorem tv_post {α β β' : Type*} [Fintype α] [Fintype β] [Fintype β'] (f : α → β) {e : β → β'}
    (he : Function.Bijective e) : tv (e ∘ f) = tv f := by
  have h1 : Fintype.card β = Fintype.card β' := Fintype.card_of_bijective he
  have h2 (y) : fibre (e ∘ f) (e y) = fibre f y := by
    unfold fibre
    congr 1; ext a; simp [he.1.eq_iff]
  unfold tv
  rw [← (Equiv.ofBijective e he).sum_comp]
  simp only [Equiv.ofBijective_apply, h1, h2]

section
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem card_toBytes (attempt : C.Point → Ω → Option (C.F × C.F)) (k : ℕ) (P : C.Point) (b : Input C) :
    ∑ ω : (Fin k → Ω) × Pad C × Pad C, (if toBytes attempt k P ω = b then 1 else 0 : ℝ)
      = (if (fun _ => 0) = b then Fintype.card (Pad C × Pad C) * retryCount (attempt P) k none else 0)
        + ∑ c : (C.F × C.F) × Pad C × Pad C,
            if join (encode c) = b then retryCount (attempt P) k (some c.1) else 0 := by
  have h (c : Fin k → Ω) (pad : Pad C × Pad C) : (if toBytes attempt k P (c, pad) = b then 1 else 0 : ℝ)
      = (if (fun _ => 0) = b then (if retry (attempt P) k c = none then 1 else 0) else 0)
        + ∑ a, if join (encode (a, pad)) = b then (if retry (attempt P) k c = some a then 1 else 0) else 0 := by
    unfold toBytes
    cases retry (attempt P) k c with
    | none => simp
    | some a0 =>
      rw [sum_eq_single a0 (fun a _ ha => by simp [Ne.symm ha]) (by simp)]
      simp
  rw [Fintype.sum_prod_type]
  simp only [h, sum_add_distrib]
  congr 1
  · split_ifs
    · simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, retryCount]
    · simp
  · rw [Fintype.sum_prod_type, sum_comm, sum_comm (s := (univ : Finset (C.F × C.F)))]
    refine sum_congr rfl fun pad _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    split_ifs
    · unfold retryCount; congr!
    · simp

theorem jointDist_toBytes_le (f : C.F × C.F → C.Point) (attempt : C.Point → Ω → Option (C.F × C.F))
    (sound : ∀ P ω a, attempt P ω = some a → f a = P) (k : ℕ) :
    Game.jointDist (fun b : Input C => fromBytes f (halves b)) (toBytes attempt k)
      ≤ (1 / 2) * (∑ a, |∑ P, retryProb (attempt P) k (some a) / Fintype.card C.Point
          - 1 / Fintype.card (C.F × C.F)| + ∑ P, retryProb (attempt P) k none / Fintype.card C.Point)
        + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) := by
  have hN : (0 : ℝ) < Fintype.card C.Point := by exact_mod_cast Fintype.card_pos
  have hP : (0 : ℝ) < Fintype.card (Pad C × Pad C) := by exact_mod_cast Fintype.card_pos
  have hO : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ k := pow_pos (by exact_mod_cast Fintype.card_pos) _
  set succ : Input C → C.Point → ℝ := fun b P => ∑ c : (C.F × C.F) × Pad C × Pad C,
    if join (encode c) = b then
      retryProb (attempt P) k (some c.1) / Fintype.card C.Point * (1 / Fintype.card (Pad C × Pad C)) else 0
    with hsucc
  set fail : Input C → C.Point → ℝ := fun b P =>
    if (fun _ => 0) = b then retryProb (attempt P) k none / Fintype.card C.Point else 0 with hfail
  have hc : (Fintype.card ((Fin k → Ω) × Pad C × Pad C) : ℝ)
      = (Fintype.card Ω : ℝ) ^ k * Fintype.card (Pad C × Pad C) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have mass (b : Input C) (P : C.Point) :
      (∑ ω : (Fin k → Ω) × Pad C × Pad C, (if toBytes attempt k P ω = b then 1 else 0 : ℝ))
        / (Fintype.card C.Point * Fintype.card ((Fin k → Ω) × Pad C × Pad C)) = fail b P + succ b P := by
    rw [card_toBytes, hc, add_div, sum_div]
    congr 1
    · simp only [hfail, retryProb]
      split_ifs
      · field_simp
      · simp
    · refine sum_congr rfl fun c _ => ?_
      simp only [retryProb]
      split_ifs
      · field_simp
      · simp
  have zero (b : Input C) (P : C.Point) (h : fromBytes f (halves b) ≠ P) : succ b P = 0 := by
    refine sum_eq_zero fun c _ => ?_
    split_ifs with e
    · subst e
      rw [halves_join, fromBytes_encode] at h
      rw [retryProb_eq_zero (sound P) h]; simp
    · rfl
  have fnn (b P) : 0 ≤ fail b P := by
    simp only [hfail]; split_ifs
    · exact div_nonneg (retryProb_nonneg _ _ _) hN.le
    · rfl
  have row (b : Input C) :
      ∑ P, |(if fromBytes f (halves b) = P then 1 else 0 : ℝ) / Fintype.card (Input C) - (fail b P + succ b P)|
      ≤ |∑ P, succ b P - 1 / Fintype.card (Input C)| + ∑ P, fail b P := by
    have e1 : ∑ P, succ b P = succ b (fromBytes f (halves b)) :=
      sum_eq_single _ (fun P _ h => zero b P (Ne.symm h)) (by simp)
    have e2 : ∑ P, |(if fromBytes f (halves b) = P then 1 else 0 : ℝ) / Fintype.card (Input C) - succ b P|
        = |succ b (fromBytes f (halves b)) - 1 / Fintype.card (Input C)| := by
      rw [sum_eq_single (fromBytes f (halves b)) (fun P _ h => by
        rw [zero b P (Ne.symm h), if_neg (Ne.symm h)]; simp) (by simp), if_pos rfl, abs_sub_comm]
    rw [e1, ← e2, ← sum_add_distrib]
    refine sum_le_sum fun P _ => ?_
    have := fnn b P
    rw [abs_le]
    constructor
    · have := neg_abs_le ((if fromBytes f (halves b) = P then 1 else 0 : ℝ) / Fintype.card (Input C) - succ b P)
      linarith
    · have := le_abs_self ((if fromBytes f (halves b) = P then 1 else 0 : ℝ) / Fintype.card (Input C) - succ b P)
      linarith
  have sfail : ∑ b, ∑ P, fail b P = ∑ P, retryProb (attempt P) k none / Fintype.card C.Point := by
    rw [sum_comm]
    refine sum_congr rfl fun P _ => ?_
    simp only [hfail, sum_ite_eq, mem_univ, if_true]
  have h1 := push_l1_le (join ∘ encode (C := C)) fun c =>
    (∑ P, retryProb (attempt P) k (some c.1) / Fintype.card C.Point) * (1 / Fintype.card (Pad C × Pad C))
  have h2 : ∑ c : (C.F × C.F) × Pad C × Pad C,
      |(∑ P, retryProb (attempt P) k (some c.1) / Fintype.card C.Point) * (1 / Fintype.card (Pad C × Pad C))
        - 1 / Fintype.card ((C.F × C.F) × Pad C × Pad C)|
      = ∑ a, |∑ P, retryProb (attempt P) k (some a) / Fintype.card C.Point - 1 / Fintype.card (C.F × C.F)| := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.card_prod (C.F × C.F), Nat.cast_mul, ← one_div_mul_one_div]
    simp only [← sub_mul, sum_const, card_univ, nsmul_eq_mul, abs_mul, abs_of_pos (one_div_pos.2 hP)]
    field_simp
  have h3 (b : Input C) : ∑ P, succ b P = ∑ c ∈ univ.filter (fun c => (join ∘ encode (C := C)) c = b),
      (∑ P, retryProb (attempt P) k (some c.1) / Fintype.card C.Point) * (1 / Fintype.card (Pad C × Pad C)) := by
    rw [sum_filter, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    by_cases e : join (encode c) = b
    · simp only [e, Function.comp, if_true, sum_mul]
    · simp [e]
  have h4 := tv_encode_le (C := C)
  rw [h2, tv_post _ join_bijective] at h1
  have tot := sum_le_sum (s := univ) fun b _ => row b
  rw [sum_add_distrib, sfail] at tot
  simp only [h3] at tot
  have e : Game.jointDist (fun b : Input C => fromBytes f (halves b)) (toBytes attempt k) = (1 / 2) * ∑ b, ∑ P,
      |(if fromBytes f (halves b) = P then 1 else 0 : ℝ) / Fintype.card (Input C) - (fail b P + succ b P)| := by
    unfold Game.jointDist
    congr 1
    refine sum_congr rfl fun b _ => sum_congr rfl fun P _ => ?_
    rw [← mass, sum_boole]
    congr!
  rw [e]
  linarith

end

namespace Consts
variable (k : Consts C)

theorem attempt_eq (hp : C.p % 8 = 7) : k.attempt = k.simTry := by
  funext P c
  unfold attempt simTry sampleMixed
  split_ifs with h
  · rfl
  · rw [k.trySpec_eq hp h]

theorem jointDist_le (hp : C.p % 8 = 7) (m : ℕ) :
    Game.jointDist (derive k) (toBytes k.attempt m)
      ≤ (tv k.mapMixed + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits))
        + ((((C.p : ℝ) + 1 - 2 * (min (trace C) 0 : ℤ)) / (2 * C.p)) ^ m + 5 / C.n) := by
  rw [k.attempt_eq hp]
  have h1 := jointDist_toBytes_le k.mapMixed k.simTry k.simTry_sound m
  have h2 := k.fieldMixed_le m
  have e : derive k = fun b : Input C => fromBytes k.mapMixed (halves b) := rfl
  rw [e]
  linarith

end Consts

theorem jointDist_384 :
    Game.jointDist (derive k384.toConsts) (toBytes k384.toConsts.attempt 256) ≤ 1 / 2 ^ 195 + 1 / 2 ^ 255 :=
  (Consts.jointDist_le _ (by decide +kernel) _).trans
    (add_le_add (boundMixed k384.toConsts 195 (by decide +kernel)) (tail_le P384 256 255 (by decide +kernel) (by decide +kernel)))

theorem jointDist_521 :
    Game.jointDist (derive k521.toConsts) (toBytes k521.toConsts.attempt 320) ≤ 1 / 2 ^ 263 + 1 / 2 ^ 319 :=
  (Consts.jointDist_le _ (by decide +kernel) _).trans
    (add_le_add (boundMixed k521.toConsts 263 (by decide +kernel)) (tail_le P521 320 319 (by decide +kernel) (by decide +kernel)))

end HashToGroup.Proof
