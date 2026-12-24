import Proof.Instances

/-! # The retry loop and the simulator

A map is regular if its output on uniform input is close to uniform, and samplable if a uniform point
can be turned into a nearly uniform preimage. These are the two ingredients of indifferentiability. -/
namespace HashToGroup.Proof
open NistP Finset
open scoped Classical

section Generic
variable {α β Ω : Type*}

/-- Up to k tries; the first success is returned. -/
def retry (sample : Ω → Option α) : (k : ℕ) → (Fin k → Ω) → Option α
  | 0, _ => none
  | k + 1, c => (sample (c 0)).or (retry sample k (Fin.tail c))

theorem retry_some {sample : Ω → Option α} {a : α} :
    ∀ {k : ℕ} {c : Fin k → Ω}, retry sample k c = some a → ∃ ω, sample ω = some a
  | 0, _, h => by simp [retry] at h
  | k + 1, c, h => by
    simp only [retry] at h
    cases e : sample (c 0) with
    | none => rw [e] at h; exact retry_some h
    | some b => rw [e] at h; exact ⟨c 0, by rw [e]; simpa using h⟩

variable [Fintype α] [Fintype β] [Fintype Ω]

/-- The number of coin sequences with outcome o. -/
noncomputable def retryCount (sample : Ω → Option α) (k : ℕ) (o : Option α) : ℝ :=
  ∑ c : Fin k → Ω, if retry sample k c = o then 1 else 0

/-- The probability of outcome o. -/
noncomputable def retryProb (sample : Ω → Option α) (k : ℕ) (o : Option α) : ℝ :=
  retryCount sample k o / (Fintype.card Ω : ℝ) ^ k

theorem retryCount_succ (sample : Ω → Option α) (k : ℕ) (o : Option α) :
    retryCount sample (k + 1) o = ∑ ω, if (sample ω).isSome then
      (if sample ω = o then (Fintype.card Ω : ℝ) ^ k else 0) else retryCount sample k o := by
  unfold retryCount
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Ω).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun ω _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, retry, Fin.cons_zero, Fin.tail_cons]
  cases e : sample ω with
  | none => simp only [Option.none_or, Option.isSome_none, Bool.false_eq_true, if_false]; rfl
  | some b =>
    by_cases h : some b = o
    · subst h; simp
    · simp [h]

theorem retryCount_none (sample : Ω → Option α) (k : ℕ) :
    retryCount sample k none = (Fintype.card Ω - (#{ω | (sample ω).isSome} : ℝ)) ^ k := by
  induction k with
  | zero => simp [retryCount, retry]
  | succ k ih =>
    rw [retryCount_succ, ih, pow_succ]
    have (ω : Ω) : (if (sample ω).isSome then (if sample ω = none then (Fintype.card Ω : ℝ) ^ k else 0)
        else (Fintype.card Ω - (#{ω | (sample ω).isSome} : ℝ)) ^ k)
        = (Fintype.card Ω - (#{ω | (sample ω).isSome} : ℝ)) ^ k * (1 - if (sample ω).isSome then 1 else 0) := by
      cases sample ω <;> simp
    simp only [this, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sum_boole]

theorem retryCount_some {f : α → β} {y : β} {sample : Ω → Option α} (h : ExactOn f Set.univ y sample)
    {a : α} (ha : f a = y) (k : ℕ) :
    (#{ω | (sample ω).isSome} : ℝ) * retryCount sample k (some a)
      = (Fintype.card Ω : ℝ) ^ k - (Fintype.card Ω - (#{ω | (sample ω).isSome} : ℝ)) ^ k := by
  induction k with
  | zero => simp [retryCount, retry]
  | succ k ih =>
    obtain ⟨ω0, e0, hu⟩ := h.2 a trivial ha
    have (ω : Ω) : (if (sample ω).isSome then (if sample ω = some a then (Fintype.card Ω : ℝ) ^ k else 0)
        else retryCount sample k (some a))
        = (if ω = ω0 then (Fintype.card Ω : ℝ) ^ k else 0)
          + retryCount sample k (some a) * (1 - if (sample ω).isSome then 1 else 0) := by
      by_cases q : ω = ω0
      · subst q; simp [e0]
      · have : sample ω ≠ some a := fun e => q (hu ω e)
        cases e : sample ω with
        | none => simp [q]
        | some b => rw [e] at this; simp [q, this]
    rw [retryCount_succ]
    simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum, sum_sub_distrib, sum_const,
      card_univ, nsmul_eq_mul, mul_one, sum_boole]
    linear_combination (Fintype.card Ω - (#{ω | (sample ω).isSome} : ℝ)) * ih

variable [Nonempty Ω]

theorem retryProb_nonneg (sample : Ω → Option α) (k o) : 0 ≤ retryProb sample k o :=
  div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)

theorem sum_retryProb (sample : Ω → Option α) (k : ℕ) :
    retryProb sample k none + ∑ a, retryProb sample k (some a) = 1 := by
  have hc : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ k := pow_pos (by exact_mod_cast Fintype.card_pos) _
  rw [← Fintype.sum_option (retryProb sample k)]
  unfold retryProb retryCount
  rw [← sum_div, sum_comm, div_eq_one_iff_eq hc.ne']
  simp

/-- The loop returns only preimages. -/
theorem retryProb_eq_zero {f : α → β} {y : β} {sample : Ω → Option α}
    (h : ∀ ω a, sample ω = some a → f a = y) {a : α} (ha : f a ≠ y) (k : ℕ) :
    retryProb sample k (some a) = 0 := by
  unfold retryProb retryCount
  rw [sum_eq_zero, zero_div]
  intro c _
  rw [if_neg]
  intro e
  obtain ⟨ω, e⟩ := retry_some e
  exact ha (h ω a e)

variable [Nonempty α] [Nonempty β]

theorem ExactOn.card_isSome {f : α → β} {y : β} {sample : Ω → Option α} (h : ExactOn f Set.univ y sample) :
    #{ω | (sample ω).isSome} = fibre f y := by
  rw [h.card_success]; unfold fibre; congr 1; ext; simp

/-- The failure probability of k tries. -/
theorem ExactOn.retry_fail {f : α → β} {y : β} {sample : Ω → Option α} (h : ExactOn f Set.univ y sample)
    (k : ℕ) : retryProb sample k none = (1 - (fibre f y : ℝ) / Fintype.card Ω) ^ k := by
  have hc : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [retryProb, retryCount_none, h.card_isSome, ← div_pow, sub_div, div_self hc.ne']

/-- Every preimage is returned with the same probability. -/
theorem ExactOn.retry_uniform {f : α → β} {y : β} {sample : Ω → Option α} (h : ExactOn f Set.univ y sample)
    {a : α} (ha : f a = y) (k : ℕ) :
    retryProb sample k (some a) = (1 - retryProb sample k none) / fibre f y := by
  have hc : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ k := pow_pos (by exact_mod_cast Fintype.card_pos) _
  have hf : (0 : ℝ) < fibre f y := by
    have : 0 < fibre f y := card_pos.2 ⟨a, by simp [ha]⟩
    exact_mod_cast this
  have := retryCount_some h ha k
  rw [← retryCount_none, h.card_isSome] at this
  unfold retryProb
  field_simp
  linear_combination this

/-- The law of the output for a uniform target, against the uniform law, failure counted. -/
theorem sim_dist_le (f : α → β) (sample : β → Ω → Option α) (bad : Finset β) (k : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (sound : ∀ y ω a, sample y ω = some a → f a = y)
    (exact : ∀ y ∉ bad, ExactOn f Set.univ y (sample y))
    (fail : ∀ y ∉ bad, retryProb (sample y) k none ≤ ε) :
    (1 / 2) * (∑ a, |∑ y, retryProb (sample y) k (some a) / Fintype.card β - 1 / Fintype.card α|
      + ∑ y, retryProb (sample y) k none / Fintype.card β)
      ≤ tv f + ε + 3 / 2 * #bad / Fintype.card β := by
  have hN : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have e1 (a : α) : ∑ y, retryProb (sample y) k (some a) / Fintype.card β
      = retryProb (sample (f a)) k (some a) / Fintype.card β :=
    sum_eq_single _ (fun y _ hy => by rw [retryProb_eq_zero (sound y) (Ne.symm hy), zero_div]) (by simp)
  have le1 (y : β) : retryProb (sample y) k none ≤ 1 := by
    have := sum_retryProb (sample y) k
    have := sum_nonneg (s := univ) fun a _ => retryProb_nonneg (sample y) k (some a)
    linarith
  have inv (y : β) : ∑ a ∈ univ.filter (fun a => f a = y), 1 / (fibre f y : ℝ) ≤ 1 := by
    rw [sum_const, nsmul_eq_mul, mul_one_div]; exact div_self_le_one (fibre f y : ℝ)
  have per (y : β) : ∑ a ∈ univ.filter (fun a => f a = y),
      |retryProb (sample y) k (some a) - 1 / (fibre f y : ℝ)| + retryProb (sample y) k none
      ≤ 2 * ε + if y ∈ bad then 3 else 0 := by
    split_ifs with hy
    · have h1 : ∑ a ∈ univ.filter (fun a => f a = y), |retryProb (sample y) k (some a) - 1 / (fibre f y : ℝ)|
          ≤ ∑ a ∈ univ.filter (fun a => f a = y), (retryProb (sample y) k (some a) + 1 / (fibre f y : ℝ)) :=
        sum_le_sum fun a _ => by
          have := retryProb_nonneg (sample y) k (some a)
          have : (0 : ℝ) ≤ 1 / (fibre f y : ℝ) := by positivity
          rw [abs_le]; constructor <;> linarith
      have h2 : ∑ a ∈ univ.filter (fun a => f a = y), retryProb (sample y) k (some a)
          ≤ ∑ a, retryProb (sample y) k (some a) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => retryProb_nonneg _ _ _
      rw [sum_add_distrib] at h1
      have := sum_retryProb (sample y) k
      have := inv y
      linarith
    · have h0 := retryProb_nonneg (sample y) k none
      have h1 : ∑ a ∈ univ.filter (fun a => f a = y), |retryProb (sample y) k (some a) - 1 / (fibre f y : ℝ)|
          = retryProb (sample y) k none * ∑ a ∈ univ.filter (fun a => f a = y), 1 / (fibre f y : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun a ha => ?_
        rw [(exact y hy).retry_uniform (mem_filter.1 ha).2, ← sub_div, sub_sub_cancel_left, neg_div, abs_neg,
          abs_of_nonneg (by positivity), mul_one_div]
      have := mul_le_mul_of_nonneg_left (inv y) h0
      have := fail y hy
      linarith
  have tot : ∑ a, |retryProb (sample (f a)) k (some a) - 1 / (fibre f (f a) : ℝ)|
      + ∑ y, retryProb (sample y) k none ≤ 2 * ε * Fintype.card β + 3 * #bad := by
    rw [← sum_fiberwise (s := univ) (g := f), ← sum_add_distrib]
    refine le_trans (sum_le_sum fun y _ => le_trans (le_of_eq ?_) (per y)) (le_of_eq ?_)
    · congr 1
      exact sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2]
    · simp [sum_add_distrib, mul_comm]
  have tri : ∑ a, |∑ y, retryProb (sample y) k (some a) / Fintype.card β - 1 / Fintype.card α|
      ≤ ∑ a, (|retryProb (sample (f a)) k (some a) - 1 / (fibre f (f a) : ℝ)| / Fintype.card β
        + |1 / ((Fintype.card β : ℝ) * fibre f (f a)) - 1 / Fintype.card α|) :=
    sum_le_sum fun a _ => by
      rw [e1]
      refine (abs_sub_le _ (1 / ((Fintype.card β : ℝ) * fibre f (f a))) _).trans (le_of_eq ?_)
      congr 1
      rw [← abs_of_pos hN, ← abs_div, abs_of_pos hN, sub_div, div_div, mul_comm (fibre f (f a) : ℝ)]
  rw [sum_add_distrib, ← sum_div] at tri
  have p := preimage_law f
  have z : (0 : ℝ) ≤ (#{y | fibre f y = 0} : ℝ) / Fintype.card β := by positivity
  have t2 := div_le_div_of_nonneg_right tot hN.le
  rw [add_div, add_div, mul_div_assoc, div_self hN.ne'] at t2
  rw [← sum_div]
  have : 3 / 2 * (#bad : ℝ) / Fintype.card β = 1 / 2 * (3 * #bad / Fintype.card β) := by ring
  linarith

end Generic

variable {C : Curve}

/-- The probability of the byte string b for a uniform point, at most m tries and uniform padding. -/
noncomputable def retryLaw [C.Layout] {Ω : Type*} [Fintype Ω] (attempt : C.Point → Ω → Option (C.F × C.F)) (m : ℕ)
    (b : Bytes C × Bytes C) : ℝ :=
  ∑ c ∈ univ.filter (fun c => encode c = b),
    (∑ P, retryProb (attempt P) m (some c.1) / Fintype.card C.Point) * (1 / Fintype.card (Pad C × Pad C))

theorem retryLaw_dist_le [C.Layout] {Ω : Type*} [Fintype Ω] (attempt : C.Point → Ω → Option (C.F × C.F)) (m : ℕ) :
    ∑ b, |retryLaw attempt m b - 1 / Fintype.card (Bytes C × Bytes C)|
      ≤ ∑ a, |∑ P, retryProb (attempt P) m (some a) / Fintype.card C.Point - 1 / Fintype.card (C.F × C.F)|
        + 4 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits) := by
  have h1 := push_l1_le (encode (C := C)) fun c =>
    (∑ P, retryProb (attempt P) m (some c.1) / Fintype.card C.Point) * (1 / Fintype.card (Pad C × Pad C))
  have hP : (0 : ℝ) < Fintype.card (Pad C × Pad C) := by exact_mod_cast Fintype.card_pos
  have h2 : ∑ c : (C.F × C.F) × Pad C × Pad C,
      |(∑ P, retryProb (attempt P) m (some c.1) / Fintype.card C.Point) * (1 / Fintype.card (Pad C × Pad C))
        - 1 / Fintype.card ((C.F × C.F) × Pad C × Pad C)|
      = ∑ a, |∑ P, retryProb (attempt P) m (some a) / Fintype.card C.Point - 1 / Fintype.card (C.F × C.F)| := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.card_prod (C.F × C.F), Nat.cast_mul, ← one_div_mul_one_div]
    simp only [← sub_mul, sum_const, card_univ, nsmul_eq_mul, abs_mul, abs_of_pos (one_div_pos.2 hP)]
    field_simp
  have h4 := tv_encode_le (C := C)
  rw [h2] at h1
  unfold retryLaw
  linarith

namespace Consts
variable (k : Consts C)

/-- One try of the simulator: the sampler, which fails at the point at infinity. -/
noncomputable def simTry (P : C.Point) (c : Bool × C.F) : Option (C.F × C.F) :=
  if P = 0 then none else k.sampleMixed P c

/-- The law of the simulator's bytes. -/
noncomputable def simLaw [C.Layout] (m : ℕ) (b : Bytes C × Bytes C) : ℝ := retryLaw k.simTry m b

/-- The probability that all m tries fail, for a uniform point. -/
noncomputable def simFail (m : ℕ) : ℝ := ∑ P, retryProb (k.simTry P) m none / Fintype.card C.Point

theorem simTry_sound (P : C.Point) (c ab) (e : k.simTry P c = some ab) : k.mapMixed ab = P := by
  unfold simTry at e
  split_ifs at e with h
  exact k.sampleMixed_sound h e

/-- Every output of the simulator maps back to the point. -/
theorem sim_roundTrip [C.Layout] {P : C.Point} {m : ℕ} {c : Fin m → Bool × C.F} {ab}
    (e : retry (k.simTry P) m c = some ab) (pad : Pad C × Pad C) : fromBytes k.mapMixed (encode (ab, pad)) = P := by
  obtain ⟨ω, e⟩ := retry_some e
  rw [fromBytes_encode]; exact k.simTry_sound P ω ab e

/-- The law of the pair of field elements after at most m tries, failure counted. -/
theorem fieldMixed_le (m : ℕ) :
    (1 / 2) * (∑ a, |∑ P, retryProb (k.simTry P) m (some a) / Fintype.card C.Point
        - 1 / Fintype.card (C.F × C.F)| + ∑ P, retryProb (k.simTry P) m none / Fintype.card C.Point)
      ≤ tv k.mapMixed + (((C.p : ℝ) + 1 - 2 * (min (trace C) 0 : ℤ)) / (2 * C.p)) ^ m + 5 / C.n := by
  have hp : (3 : ℝ) < C.p := by exact_mod_cast C.three_lt_p
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_pos
  have ex (P : C.Point) (h : P ∉ insert (0 : C.Point) (univ.filter fun P : C.Point => P ≠ 0 ∧ xOf P = k.x0)) :
      P ≠ 0 ∧ ExactOn k.mapMixed Set.univ P (k.simTry P) := by
    simp only [mem_insert, mem_filter, mem_univ, true_and, not_or, not_and] at h
    have : k.simTry P = k.sampleMixed P := by funext c; simp [simTry, h.1]
    rw [this]
    exact ⟨h.1, k.sampleMixed_exact h.1 fun hB => h.2 h.1 hB.1⟩
  have h0 := sim_dist_le k.mapMixed k.simTry
    (insert (0 : C.Point) (univ.filter fun P : C.Point => P ≠ 0 ∧ xOf P = k.x0)) m
    ((((C.p : ℝ) + 1 - 2 * (min (trace C) 0 : ℤ)) / (2 * C.p)) ^ m) (by
      have : ((min (trace C) 0 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast min_le_right _ _
      exact pow_nonneg (div_nonneg (by linarith) (by positivity)) m) k.simTry_sound (fun P h => (ex P h).2)
    (fun P h => by
      have hle : fibre k.mapMixed P ≤ Fintype.card (Bool × C.F) := by
        rw [← (ex P h).2.card_isSome]; exact card_le_univ _
      have hge : (C.p : ℝ) - 1 + 2 * (min (trace C) 0 : ℤ) ≤ fibre k.mapMixed P := by
        rw [fibre_mapMixed]; exact_mod_cast k.fibre_mapCore_ge (ex P h).1
      have hc : (Fintype.card (Bool × C.F) : ℝ) = 2 * C.p := by
        rw [Fintype.card_prod, card_F, Fintype.card_bool]; push_cast; rfl
      have hle' : (fibre k.mapMixed P : ℝ) ≤ 2 * C.p := by rw [← hc]; exact_mod_cast hle
      rw [(ex P h).2.retry_fail, hc]
      refine pow_le_pow_left₀ (sub_nonneg.2 ((div_le_one (by positivity)).2 hle')) ?_ m
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
      linarith)
  have hb : (#(insert (0 : C.Point) (univ.filter fun P : C.Point => P ≠ 0 ∧ xOf P = k.x0)) : ℝ) ≤ 3 := by
    have := (card_insert_le (0 : C.Point) _).trans (Nat.succ_le_succ k.card_above_x0)
    exact_mod_cast this
  have hb' : 3 / 2 * (#(insert (0 : C.Point) (univ.filter fun P : C.Point => P ≠ 0 ∧ xOf P = k.x0)) : ℝ)
      / Fintype.card C.Point ≤ 5 / C.n := by
    rw [card_point]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- Samplable: the simulator's bytes are close to uniform, failure counted as an outcome. -/
theorem simLaw_dist_le [C.Layout] (m : ℕ) :
    (1 / 2) * (∑ b, |k.simLaw m b - 1 / Fintype.card (Bytes C × Bytes C)| + k.simFail m)
      ≤ tv k.mapMixed + 2 * (((2 : ℝ) ^ C.bits - C.p) / 2 ^ C.bits)
        + (((C.p : ℝ) + 1 - 2 * (min (trace C) 0 : ℤ)) / (2 * C.p)) ^ m + 5 / C.n := by
  have h0 := k.fieldMixed_le m
  have h1 := retryLaw_dist_le k.simTry m
  unfold simLaw simFail
  linarith

end Consts

theorem tail_le (C : Curve) (m e : ℕ) (hT : 0 ≤ trace C)
    (h : ((C.p + 1) ^ m * C.n + 5 * (2 * C.p) ^ m) * 2 ^ e ≤ (2 * C.p) ^ m * C.n) :
    (((C.p : ℝ) + 1 - 2 * (min (trace C) 0 : ℤ)) / (2 * C.p)) ^ m + 5 / C.n ≤ 1 / 2 ^ e := by
  have hp : (0 : ℝ) < C.p := by exact_mod_cast C.p_prime.pos
  have hn : (0 : ℝ) < C.n := by exact_mod_cast C.n_pos
  have h' : (((C.p : ℝ) + 1) ^ m * C.n + 5 * (2 * C.p) ^ m) * 2 ^ e ≤ (2 * C.p) ^ m * C.n := by exact_mod_cast h
  rw [min_eq_right hT, Int.cast_zero, mul_zero, sub_zero, div_pow, div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- P-384, regular and samplable: the output on uniform bytes is within 2^-195 of uniform, and 256 tries
turn a uniform point into bytes within 2^-195 + 2^-255 of uniform. -/
theorem simulator_384 : tv (fromBytes k384.toConsts.mapMixed) ≤ 1 / 2 ^ 195 ∧
    (1 / 2) * (∑ b, |k384.toConsts.simLaw 256 b - 1 / Fintype.card (Bytes P384 × Bytes P384)|
      + k384.toConsts.simFail 256) ≤ 1 / 2 ^ 195 + 1 / 2 ^ 255 := by
  refine ⟨tv_bytesMixed_384, (Consts.simLaw_dist_le _ _).trans ?_⟩
  rw [add_assoc]
  exact add_le_add (boundMixed k384.toConsts 195 (by decide +kernel)) (tail_le P384 256 255 (by decide +kernel) (by decide +kernel))

/-- P-521, regular and samplable: the output on uniform bytes is within 2^-263 of uniform, and 320 tries
turn a uniform point into bytes within 2^-263 + 2^-319 of uniform. -/
theorem simulator_521 : tv (fromBytes k521.toConsts.mapMixed) ≤ 1 / 2 ^ 263 ∧
    (1 / 2) * (∑ b, |k521.toConsts.simLaw 320 b - 1 / Fintype.card (Bytes P521 × Bytes P521)|
      + k521.toConsts.simFail 320) ≤ 1 / 2 ^ 263 + 1 / 2 ^ 319 := by
  refine ⟨tv_bytesMixed_521, (Consts.simLaw_dist_le _ _).trans ?_⟩
  rw [add_assoc]
  exact add_le_add (boundMixed k521.toConsts 263 (by decide +kernel)) (tail_le P521 320 319 (by decide +kernel) (by decide +kernel))

end HashToGroup.Proof
