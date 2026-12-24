import OTThreshold.Statements
import OTThreshold.Background.Rates
import OTThreshold.Background.Sources
import OTThreshold.Interaction.Generated

/-! # Weak OT by plain communication (Section 6.2)

With probability `p` the receiver asks for his chosen bit, with probability `q` he asks for both bits, and otherwise he asks
for none and guesses. This has `p + q + 2ε = 1`. The probabilities are rounded, since the coins are fair. -/

noncomputable section
namespace OTThreshold.ForFree
open Complexity Cryptography

variable {k : ℕ} {p q ε : ℝ}

def pick (m : F2 × F2) (c : F2) : F2 := if c = 0 then m.1 else m.2

/-- The receiver marks the bits that he wants. His coins decide whether he wants the `chosen` bit and the `other`. -/
def request (chosen other : Str k → F2) : Str k × F2 × F2 → F2 × F2 :=
  fun (r, c, _) => if c = 0 then (chosen r, other r) else (other r, chosen r)

/-- The sender answers with those bits. -/
def answer : (Str k × F2 × F2) × F2 × F2 → F2 × F2 := fun ((_, m), wanted) => (wanted.1 * m.1, wanted.2 * m.2)

abbrev onRequest (chosen other : Str k → F2) : Source Sent Received :=
  Source.coins (Str k × F2 × F2)
    |>.talk (fun _ y => request chosen other y)
    |>.talk (fun x _ => answer x)
    |>.map (fun (((_, m), _), _) => pick m) fun (((_, c, _), _), bits) => (c, pick bits c)

theorem onRequest_isWeakOT {chosen other : Str k → F2} (some : HasRate chosen (p + q)) (both : HasRate other q)
    (nested : ∀ r, chosen r = 0 → other r = 0) : (onRequest chosen other).IsWeakOT p q ((1 - p - q) / 2) := by
  -- Fix the coins that decide the request.
  have by_request {φ : Str k × F2 × F2 → Str k × F2 × F2 → ℝ} (bound : Str k → ℝ)
      (le : ∀ r s, ((unif (F2 × F2)).ex fun m => (unif (F2 × F2)).ex fun c => φ (s, m) (r, c)) ≤ bound r) :
      ((unif _).ex fun x => (unif _).ex (φ x)) ≤ (unif _).ex bound := by
    refine (ex_unif_pair _).trans_le (Law.ex_le_const _ fun s => ?_)
    rw [Law.ex_congr _ fun m => ex_unif_pair (φ (s, m)), Law.ex_comm]
    exact Law.ex_mono _ fun r => le r s
  have requests (r : Str k) : chosen r = 0 ∧ other r = 0 ∨ chosen r = 1 ∧ other r = 0 ∨ chosen r = 1 ∧ other r = 1 := by
    have := nested r
    generalize chosen r = a, other r = b at this
    clear * - this
    decide +revert
  have le_one {x : ℝ} (y : F2) (h : |x| ≤ 1) : bitSign y * x ≤ 1 := (le_abs_self _).trans (by simpa [abs_mul] using h)
  let asks (b : F2) : ℝ := if b = 0 then 0 else 1
  refine ⟨adv_le fun f hf => ?_, adv_le fun f hf => ?_, ?_⟩
  · simp only [Source.forSender, Law.ex_map, Law.ex_prod]
    refine (by_request (fun r => asks (chosen r) - asks (other r)) fun r s => ?_).trans_eq
      (by rw [Law.ex_sub, some, both]; simp [asks])
    rcases requests r with h | h | h
    · simp [h, asks, request, ex_unif_pair, ex_unif_F2]
    · exact Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => (le_one _ (hf _)).trans (by simp [h, asks])
    · simp [h, asks, request, ex_unif_pair, ex_unif_F2]
  · simp only [Source.forReceiver, Law.ex_map, Law.ex_prod]
    refine (by_request (fun r => asks (other r)) fun r s => ?_).trans_eq (by rw [both]; simp [asks])
    rcases requests r with h | h | h
    · simp [h, asks, request, answer, pick, ex_unif_pair, ex_unif_F2]
      linarith
    · simp [h, asks, request, answer, pick, ex_unif_pair, ex_unif_F2]
      linarith
    · exact Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => (le_one _ (hf _)).trans (by simp [h, asks])
  · simp only [Source.error, Source.outputs, Law.pr_eq, Law.ex_map, Law.ex_prod]
    refine (by_request (fun r => (1 - asks (chosen r)) / 2) fun r s => ?_).trans_eq
      (by rw [some fun b => (1 - asks b) / 2]; simp [asks]; ring)
    rcases requests r with h | h | h <;> norm_num [h, asks, request, answer, pick, ex_unif_pair, ex_unif_F2]

/-- Dyadic probabilities, not above `p` and `q`, whose sum is `1` or nearly `p + q`. -/
theorem exists_onRequest (hp : 0 ≤ p) (hq : 0 ≤ q) (hε : 0 ≤ ε) (sum : 1 < p + q + 2 * ε) :
    ∃ (k : ℕ) (chosen other : Str k → F2), (onRequest chosen other).IsWeakOT p q ε := by
  obtain ⟨k, fine⟩ := pow_unbounded_of_one_lt (2 / (p + q + 2 * ε - 1)) one_lt_two
  rw [div_lt_iff₀ (sub_pos.2 sum)] at fine
  have pos : (0 : ℝ) < 2 ^ k := by positivity
  obtain ⟨i, j, hi, hj, fits, full⟩ : ∃ i j : ℕ, i ≤ ⌊p * 2 ^ k⌋₊ ∧ j ≤ ⌊q * 2 ^ k⌋₊ ∧ i + j ≤ 2 ^ k ∧
      (i + j = 2 ^ k ∨ i = ⌊p * 2 ^ k⌋₊ ∧ j = ⌊q * 2 ^ k⌋₊) :=
    ⟨min ⌊p * 2 ^ k⌋₊ (2 ^ k), min ⌊q * 2 ^ k⌋₊ (2 ^ k - ⌊p * 2 ^ k⌋₊), by omega⟩
  have some := hasRate_num_lt fits
  rw [Nat.cast_add, add_div] at some
  refine ⟨k, _, _, (onRequest_isWeakOT some (hasRate_num_lt (by omega)) fun r => by simp; omega).mono
    ((div_le_iff₀ pos).2 ((Nat.le_floor_iff (by positivity)).1 hi))
    ((div_le_iff₀ pos).2 ((Nat.le_floor_iff (by positivity)).1 hj)) ?_⟩
  suffices 1 - 2 * ε ≤ (i + j : ℝ) / 2 ^ k by rw [add_div] at this; linarith
  rw [le_div_iff₀ pos]
  rcases full with full | ⟨rfl, rfl⟩
  · have full : (i + j : ℝ) = 2 ^ k := mod_cast full
    linarith [mul_nonneg hε pos.le]
  · linarith [Nat.lt_floor_add_one (p * 2 ^ k), Nat.lt_floor_add_one (q * 2 ^ k)]

end ForFree

open Complexity Cryptography

theorem IsPPT.const {X Y : Type} [Coded X] [Coded Y] {π : ℕ → Protocol X Y} (h : IsPPT π) (n : ℕ) : IsPPT fun _ => π n where
  coins := by efficient
  rounds := by efficient
  sayA := efficient_iff.2 (h.sayA.call (.const n) .var)
  sayB := efficient_iff.2 (h.sayB.call (.const n) .var)
  outA := efficient_iff.2 (h.outA.call (.const n) .var)
  outB := efficient_iff.2 (h.outB.call (.const n) .var)
  short := h.short.elim fun c short => ⟨n ^ c + c, fun _ =>
    ⟨fun v => ((short n).1 v).trans (Nat.le_add_left ..), fun v => ((short n).2 v).trans (Nat.le_add_left ..)⟩⟩

/-- What is secure against unlimited parties is secure against efficient ones. -/
theorem IsWeakOTOn.of_isWeakOT {π : ℕ → Protocol Sent Received} {p q ε : ℝ} (h : ∀ κ, (π κ).source.IsWeakOT p q ε)
    (I : Set ℕ) : IsWeakOTOn I π p q ε where
  sender f := .of_eventually <| .of_forall fun κ => (f.ex_mul κ _).trans_le ((le_adv _ (f.abs_mean_le κ)).trans (h κ).sender)
  receiver f := .of_eventually <| .of_forall fun κ =>
    (f.ex_mul κ _).trans_le ((le_adv _ (f.abs_mean_le κ)).trans (h κ).receiver)
  error := .of_eventually (.of_forall fun κ => (h κ).error)

open ForFree in
theorem weak_ot_for_free : WeakOTForFree := fun p q ε hp hq hε sum => by
  obtain ⟨k, chosen, other, weak⟩ := exists_onRequest hp hq hε sum
  have generated : Generated fun _ => (onRequest chosen other).views :=
    generated_coins (fun _ => Str k × F2 × F2)
      |>.bobSends (efficient_table (request chosen other))
      |>.aliceSends (efficient_table answer)
  obtain ⟨π, φ, ψ, hπ, -, -, runs⟩ :=
    generated.exists_protocol (efficient_table (onRequest chosen other).outA) (efficient_table (onRequest chosen other).outB)
  have covers : (onRequest chosen other).Covers (π 0).source := ⟨φ 0, ψ 0, runs 0⟩
  have secure : (π 0).source.IsWeakOT p q ε :=
    ⟨covers.sender_le.trans weak.sender, covers.receiver_le.trans weak.receiver, covers.error_eq.trans_le weak.error⟩
  exact ⟨π 0, hπ.const 0, .of_isWeakOT (fun _ => secure) _, secure⟩

end OTThreshold
