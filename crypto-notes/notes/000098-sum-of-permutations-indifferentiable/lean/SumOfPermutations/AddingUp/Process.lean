import SumOfPermutations.Game
import SumOfPermutations.Divergence.Timed

/-!
# The real world, one query at a time

The real interaction is a Markov chain. Its state is the rest of the distinguisher, with a timed view for each key, and a
query moves only the view of its own key. To bound a quantity at whichever key the distinguisher may choose, we bound a
sum over all the keys of a potential that is zero at an unused key. Such a sum grows no faster than it would for a single
key.
-/

noncomputable section
namespace SumOfPermutations
open Finset Cryptography
variable {Γ : Graph} {K : Type} {P : Params Γ} {i j : ℕ}

namespace Timed
variable {s s' : Timed Γ} {c : Query Γ}

/-- The law of the timed view after the query `c`, in the real world. -/
def next (s : Timed Γ) (c : Query Γ) : Law (Timed Γ) := s.view.posterior.bind fun π => Γ.clock.map (s.after c π)

/-- What holds after at most `j` queries. -/
structure Reached (s : Timed Γ) (j : ℕ) : Prop where
  valid : s.view.Valid
  size_le : s.view.size ≤ j
  time_nonneg : 0 ≤ s.time
  exposure_nonneg : ∀ z, 0 ≤ s.exposure z
  exposure_le : ∀ z, s.exposure z ≤ 1.07 * s.time / Γ.L

theorem Reached.early (hs : s.Reached j) (hj : j < P.q) : s.Early P :=
  ⟨⟨hs.valid, hs.size_le.trans_lt hj⟩, hs.exposure_nonneg, hs.exposure_le⟩

theorem Reached.of_mem_next (hs : s.Reached j) (h : s' ∈ (s.next c).support) :
    ∃ π τ, s.view.Fits π ∧ 0 ≤ τ ∧ s.after c π τ = s' := by
  obtain ⟨π, hπ, h⟩ := Law.mem_support_bind.1 h
  obtain ⟨τ, hτ, h⟩ := Law.mem_support_map.1 h
  exact ⟨π, τ, hs.valid.mem_support.1 hπ, Γ.isClock.nonneg τ hτ, h⟩

theorem Reached.next (hs : s.Reached j) (hj : j < P.q) (h : s' ∈ (s.next c).support) : s'.Reached (j + 1) := by
  obtain ⟨π, τ, fits, hτ, rfl⟩ := hs.of_mem_next h
  have early := (hs.early hj).view
  exact ⟨hs.valid.after fits c, (s.view.size_after_le π c).trans (Nat.succ_le_succ hs.size_le), add_nonneg hs.time_nonneg hτ,
    fun z => add_nonneg (hs.exposure_nonneg z) (mul_nonneg hτ (early.rate_nonneg c z)),
    fun z => (add_le_add (hs.exposure_le z) (mul_le_mul_of_nonneg_left (early.rate_le c z) hτ)).trans_eq
      (by simp only [after]; ring)⟩

/-- Every prefix of a good transcript is good. -/
theorem Reached.good_of_next (hs : s.Reached j) (h : s' ∈ (s.next c).support) (good : s'.Good P) : s.Good P := by
  obtain ⟨π, τ, fits, hτ, rfl⟩ := hs.of_mem_next h
  exact ⟨fun z => (Nat.le.intro (hs.valid.count_after fits c z).symm).trans_lt (good.1 z),
    (le_add_of_nonneg_right hτ).trans good.2⟩

end Timed

/-- The query `c` under the key `k`. -/
def Query.under (c : Query Γ) (k : K) : (K × Γ.X) ⊕ (K × Ask Γ) := Sum.map (k, ·) (k, ·) c

theorem Distinguisher.cases (D : Distinguisher Γ K) : (∃ b, D = .ret b) ∨ ∃ k c next, D = .ask (Query.under c k) next := by
  obtain b | ⟨⟨k, x⟩ | ⟨k, a⟩, next⟩ := D
  exacts [.inl ⟨b, rfl⟩, .inr ⟨k, .inl x, next, rfl⟩, .inr ⟨k, .inr a, next, rfl⟩]

/-- A moment of the interaction. -/
structure Position (Γ : Graph) (K : Type) where
  rest : Distinguisher Γ K
  state : K → Timed Γ

namespace Position

/-- The sum of a potential over the keys. -/
def total [Fintype K] (C : Position Γ K) (φ : Timed Γ → ℝ) : ℝ := ∑ k, φ (C.state k)

theorem le_total [Fintype K] (C : Position Γ K) {φ : Timed Γ → ℝ} (nonneg : ∀ s, 0 ≤ φ s) (k : K) :
    φ (C.state k) ≤ C.total φ :=
  single_le_sum (f := fun k => φ (C.state k)) (fun _ _ => nonneg _) (mem_univ k)

theorem total_nonneg [Fintype K] (C : Position Γ K) {φ : Timed Γ → ℝ} (nonneg : ∀ s, 0 ≤ φ s) : 0 ≤ C.total φ :=
  sum_nonneg fun _ _ => nonneg _

variable [DecidableEq K]

/-- The real world answers the query `c` under the key `k`. -/
def move (S : K → Timed Γ) (k : K) (c : Query Γ) (next : Answer Γ → Distinguisher Γ K) : Law (Position Γ K) :=
  (S k).view.posterior.bind fun π => Γ.clock.map fun τ => ⟨next (π.reply c), Function.update S k ((S k).after c π τ)⟩

def step : Position Γ K → Law (Position Γ K)
  | ⟨.ret b, S⟩ => .pure ⟨.ret b, S⟩
  | ⟨.ask (.inl (k, x)) next, S⟩ => move S k (.inl x) next
  | ⟨.ask (.inr (k, a)) next, S⟩ => move S k (.inr a) next

theorem step_ask (S : K → Timed Γ) (k : K) (c : Query Γ) (next : Answer Γ → Distinguisher Γ K) :
    step ⟨.ask (c.under k) next, S⟩ = move S k c next := by
  cases c <;> rfl

/-- If no query raises the potential of its key by more than `B` on average, then the same holds for the total. -/
theorem ex_step_total_le [Fintype K] (C : Position Γ K) {φ : Timed Γ → ℝ} {B : ℝ} (nonneg : 0 ≤ B)
    (h : ∀ k c, ((C.state k).next c).ex φ ≤ φ (C.state k) + B) : C.step.ex (·.total φ) ≤ C.total φ + B := by
  obtain ⟨D, S⟩ := C
  obtain ⟨b, rfl⟩ | ⟨k, c, next, rfl⟩ := D.cases
  · exact le_add_of_nonneg_right nonneg
  have change (s : Timed Γ) : ∑ k', φ (Function.update S k s k') = φ s + (∑ k', φ (S k') - φ (S k)) := by
    rw [← sum_erase_eq_sub (f := fun k => φ (S k)) (mem_univ k), ← add_sum_erase _ _ (mem_univ k), Function.update_self]
    exact congrArg _ (sum_congr rfl fun k' hk' => by rw [Function.update_of_ne (ne_of_mem_erase hk')])
  have h := h k c
  simp only [Timed.next, Law.ex_bind, Law.ex_map] at h
  simp only [step_ask, move, Law.ex_bind, Law.ex_map, total, change, Law.ex_add, Law.ex_const]
  linarith

end Position

namespace Distinguisher
variable [DecidableEq K] (D : Distinguisher Γ K)

/-- The law of the position after `j` queries. A distinguisher that has finished stays where it is. -/
def stage : ℕ → Law (Position Γ K)
  | 0 => .pure ⟨D, fun _ => .empty⟩
  | j + 1 => (stage j).bind Position.step

variable {D} {C : Position Γ K}

theorem reached (hC : C ∈ (D.stage j).support) (hj : j ≤ P.q) (k : K) : (C.state k).Reached j := by
  induction j generalizing C with
  | zero =>
    obtain rfl : C = ⟨D, fun _ => .empty⟩ := by simpa [stage] using hC
    exact ⟨View.valid_empty, le_rfl, le_rfl, fun _ => le_rfl, fun _ => by simp [Timed.empty]⟩
  | succ j ih =>
    obtain ⟨⟨D', S⟩, before, hC⟩ := Law.mem_support_bind.1 hC
    have old := ih before (by omega)
    have idle : (S k).Reached (j + 1) := { old with size_le := Nat.le_succ_of_le old.size_le }
    obtain ⟨b, rfl⟩ | ⟨k', c, next, rfl⟩ := D'.cases
    · obtain rfl : C = ⟨.ret b, S⟩ := by simpa [Position.step] using hC
      exact idle
    simp only [Position.step_ask, Position.move, Law.mem_support_bind, Law.mem_support_map] at hC
    obtain ⟨π, hπ, τ, hτ, rfl⟩ := hC
    obtain rfl | ne := eq_or_ne k k'
    · exact old.next (c := c) hj (Law.mem_support_bind.2 ⟨π, hπ, Law.mem_support_map.2 ⟨τ, hτ, by simp⟩⟩)
    · simpa [ne] using idle

theorem atMost_rest (hC : C ∈ (D.stage j).support) (hD : D.AtMost (j + i)) : C.rest.AtMost i := by
  induction j generalizing C i with
  | zero =>
    obtain rfl : C = ⟨D, fun _ => .empty⟩ := by simpa [stage] using hC
    simpa using hD
  | succ j ih =>
    obtain ⟨⟨D', S⟩, before, hC⟩ := Law.mem_support_bind.1 hC
    have old := ih (i := i + 1) before (hD.mono (by omega))
    obtain ⟨b, rfl⟩ | ⟨k, c, next, rfl⟩ := D'.cases
    · obtain rfl : C = ⟨.ret b, S⟩ := by simpa [Position.step] using hC
      exact QueryAlg.atMost_ret b
    simp only [Position.step_ask, Position.move, Law.mem_support_bind, Law.mem_support_map] at hC
    obtain ⟨π, -, τ, -, rfl⟩ := hC
    exact old _

variable (D) [Fintype K] {φ : Timed Γ → ℝ}

theorem ex_total_zero (start : φ .empty = 0) : (D.stage 0).ex (·.total φ) = 0 := by simp [stage, Position.total, start]

/-- If a query multiplies `φ + a` by at most `r` on average, then it does the same to `∑ₖ φ + a`, where `a` is counted
only once. -/
theorem ex_total_le_pow {a r : ℝ} (hj : j ≤ P.q) (ha : 0 ≤ a) (hr : 1 ≤ r) (nonneg : ∀ s, 0 ≤ φ s) (start : φ .empty = 0)
    (h : ∀ i < j, ∀ s : Timed Γ, s.Reached i → ∀ c, (s.next c).ex φ + a ≤ r * (φ s + a)) :
    (D.stage j).ex (·.total φ) + a ≤ r ^ j * a := by
  induction j with
  | zero => rw [D.ex_total_zero start, zero_add, pow_zero, one_mul]
  | succ j ih =>
    have step : (D.stage (j + 1)).ex (·.total φ) ≤ (D.stage j).ex fun C => C.total φ + (r - 1) * (C.total φ + a) :=
      Law.ex_mono_support (D.stage j) fun C hC =>
        C.ex_step_total_le (mul_nonneg (sub_nonneg.2 hr) (add_nonneg (C.total_nonneg nonneg) ha)) fun k c => by
          linarith [h j j.lt_succ_self _ (reached (P := P) hC (by omega) k) c,
            mul_le_mul_of_nonneg_left (C.le_total nonneg k) (sub_nonneg.2 hr)]
    simp only [Law.ex_add, Law.ex_const_mul, Law.ex_const] at step
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left (ih (by omega) fun i hi => h i (by omega)) (zero_le_one.trans hr)]

end Distinguisher
end SumOfPermutations
