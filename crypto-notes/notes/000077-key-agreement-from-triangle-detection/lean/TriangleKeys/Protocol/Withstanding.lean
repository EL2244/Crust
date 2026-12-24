import TriangleKeys.Cost.Solving
import TriangleKeys.Protocol.Field

/-!
# Carrying security from one setting to another

Security against a cost implies security against every smaller cost. At an arbitrarily small loss in the exponent, it
survives a negligible error in the eavesdropper, another way of writing the tables, and another choice of the size parameter.
-/

namespace TriangleKeys
open Filter
set_option synthInstance.maxSize 1024

variable {Message Secret Answer Tables Tables' : ℕ → Type} [∀ n, Written (Message n)] [∀ n, Written (Answer n)]
  [∀ n, Written (Tables n)] [∀ n, Finite (Tables n)] [∀ n, Nonempty (Tables n)]
  [∀ n, Written (Tables' n)] [∀ n, Finite (Tables' n)] [∀ n, Nonempty (Tables' n)]
  {m : Model} {sizes : Sizes} {P : ∀ n, Protocol (Message n) (Secret n) (Answer n)} {σ σ' β a b c : ℝ} {ℓ : ℕ → ℕ}
  {sum : ∀ n, Tables n → Str (ℓ n) → 𝕂 (ℓ n)} {sum' : ∀ n, Tables' n → Str (ℓ n) → 𝕂 (ℓ n)}

/-! ## Cheaper attackers -/

private theorem powers_le (le : σ ≤ σ') : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ σ ≤ (n : ℝ) ^ σ' :=
  (eventually_ge_atTop 1).mono fun _ one => Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one) le

theorem Withstands.mono (h : Withstands m sizes P σ') (le : σ ≤ σ') : Withstands m sizes P σ :=
  let ⟨ξ, pos, secure⟩ := h
  ⟨ξ, pos, fun eve cost => secure eve (cost.mono (powers_le le))⟩

/-! ## Eavesdroppers with a negligible error -/

theorem Protocol.abs_advantage_le {Message Secret Answer : Type} (P : Protocol Message Secret Answer) {δ : ℝ}
    {eve eve' : Message × Answer → Law F2} (close : ∀ x, Close δ (eve' x) (eve x)) :
    |P.advantage eve| ≤ |P.advantage eve'| + δ := by
  have near : |P.advantage eve - P.advantage eve'| ≤ δ := by
    rw [advantage, advantage, sub_sub_sub_cancel_right]
    exact P.session.abs_ex_sub_le_const fun (transcript, _) => (close transcript).symm _
  linarith [abs_sub_abs_le_abs_sub (P.advantage eve) (P.advantage eve')]

/-- The bound on the advantage extends to eavesdroppers that the model only approximates. -/
theorem Withstands.implemented (h : Withstands m sizes P σ') (lt : σ < σ') :
    ∃ ξ > (0 : ℝ), ∀ eve : ∀ n, Message n × Answer n → Law F2, Implemented m σ eve →
      sizes.Satisfy fun n => |(P n).advantage (eve n)| < (n : ℝ) ^ (-ξ) := by
  obtain ⟨ξ, pos, secure⟩ := h
  obtain ⟨c, above⟩ := exists_nat_gt ξ
  have room : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-ξ) + 1 / (n : ℝ) ^ c ≤ (n : ℝ) ^ (-(ξ / 2)) := by growth
  refine ⟨ξ / 2, half_pos pos, fun eve ⟨eve', δ, cost, small, close⟩ => (secure eve' (cost.hasCost lt)).mp ?_⟩
  filter_upwards [close, small.abs_le_inv_pow c, room] with n close small room bound
  linarith [(P n).abs_advantage_le close, le_abs_self (δ n)]

/-! ## Writing the tables in another way -/

/-- An eavesdropper can rewrite Alice's tables, and they remain uniform. -/
theorem Withstands.of_equiv [Sized Tables a] [Sized Tables' b] [Width ℓ c]
    (h : Withstands m sizes (fun n => merkle (sum n)) σ') (e : ∀ n, Tables n ≃ Tables' n)
    (isLocal : Local 0 fun n T => e n T) (same : ∀ n T i, sum' n (e n T) i = sum n T i) (lt : σ < σ')
    (messages : max a (max b c) ≤ σ := by exponents) : Withstands m sizes (fun n => merkle (sum' n)) σ := by
  obtain rfl : (fun n T i => sum' n (e n T) i) = sum := funext₃ same
  obtain ⟨ξ, pos, secure⟩ := h.implemented lt
  refine ⟨ξ, pos, fun eve cost => ?_⟩
  simp only [max_le_iff] at messages
  have direct : Samples m σ eve := cost.hasExponent.implemented.samples
  have rewriting := direct.call (a := σ) fun n (x : Transcript (Tables n) (ℓ n)) => (((e n x.1.1.1, x.1.1.2), x.1.2), x.2)
  refine (secure _ rewriting.implemented).mp (.of_forall fun n => lt_of_eq_of_lt (congrArg (|· - 1 / 2|) ?_))
  simp only [Protocol.session, merkle, Law.ex_bind, Law.ex_map, Law.ex_prod]
  rw [← ex_unif_equiv ((e n).prodCongr (.refl _))]
  rfl

/-! ## Another size parameter -/

/-- For `α ≤ 1`, the size `⌈n ^ α⌉` skips no value. -/
private theorem exists_ceil_rpow_eq {α : ℝ} (pos : 0 < α) (le : α ≤ 1) (s : ℕ) : ∃ n : ℕ, ⌈(n : ℝ) ^ α⌉₊ = s := by
  obtain ⟨x, nonneg, root⟩ : ∃ x : ℝ, 0 ≤ x ∧ x ^ α = s := ⟨s ^ α⁻¹, by positivity, Real.rpow_inv_rpow s.cast_nonneg pos.ne'⟩
  have below : (⌊x⌋₊ : ℝ) ^ α ≤ s := root ▸ Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le nonneg) pos.le
  have above : s < (⌈(⌊x⌋₊ : ℝ) ^ α⌉₊ + 1 : ℝ) := calc
    (s : ℝ) < (⌊x⌋₊ + 1) ^ α := root ▸ Real.rpow_lt_rpow nonneg (Nat.lt_floor_add_one x) pos
    _ ≤ ⌊x⌋₊ ^ α + 1 ^ α := Real.rpow_add_le_add_rpow (Nat.cast_nonneg _) zero_le_one pos.le le
    _ ≤ _ := add_le_add (Nat.le_ceil _) (Real.one_rpow α).le
  exact ⟨⌊x⌋₊, le_antisymm (Nat.ceil_le.2 below) (Nat.le_of_lt_succ (by exact_mod_cast above))⟩

/-- Security in terms of the size `n` of the graph gives security in terms of the side `s = ⌈n ^ α⌉` of the matrices,
since every `s` occurs, and does so for only finitely many `n` (proof of Theorem 9.3). -/
theorem Withstands.of_resized [Sized Message a] [Sized Answer b] {α : ℚ}
    (h : Withstands m sizes (fun n : ℕ => P ⌈(n : ℝ) ^ (α : ℝ)⌉₊) σ') (pos : 0 < α) (le : α ≤ 1) (lt : α * β < σ')
    (messages : max a b ≤ β := by exponents) : Withstands m sizes P β := by
  have side := (Param.size.ceil_rpow pos.le).mono (one_mul _).le
  replace pos : (0 : ℝ) < α := by exact_mod_cast pos
  replace le : α ≤ (1 : ℝ) := by exact_mod_cast le
  have grows := Large.tendsto (N := fun n => ⌈(n : ℝ) ^ (α : ℝ)⌉₊) ⟨α, pos, .of_forall fun _ => Nat.le_ceil _⟩
  have smaller (n : ℕ) : ⌈(n : ℝ) ^ (α : ℝ)⌉₊ ≤ n := by
    rcases n.eq_zero_or_pos with rfl | one
    · simp [Real.zero_rpow pos.ne']
    · exact Nat.ceil_le.2 ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one) le).trans_eq (Real.rpow_one _))
  obtain ⟨ξ, positive, secure⟩ := h
  refine ⟨ξ, positive, fun eve cost => ?_⟩
  let Secure (s : ℕ) := |(P s).advantage (eve s)| < (s : ℝ) ^ (-ξ)
  have transcripts : Sized (fun s => Message s × Answer s) β := Sized.pair.mono messages
  have resized := cost.hasExponent.resize transcripts ((Sized.const F2).mono transcripts.nonneg) side grows
  have often : sizes.Satisfy fun n => Secure ⌈(n : ℝ) ^ (α : ℝ)⌉₊ :=
    (secure _ (resized.hasCost lt)).mp <| (grows.eventually (eventually_gt_atTop 0)).mono fun n one bound =>
      bound.trans_le (Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.2 one) (Nat.cast_le.2 (smaller n)) (by linarith))
  cases sizes with
  | infinitelyMany => exact grows.frequently often
  | allLarge =>
    obtain ⟨start, beyond⟩ := eventually_atTop.1 often
    refine eventually_atTop.2 ⟨start, fun s large => ?_⟩
    obtain ⟨n, rfl⟩ := exists_ceil_rpow_eq pos le s
    exact beyond n (large.trans (smaller n))

end TriangleKeys
