import QuantumIdealCipher.Programs.Rules
import QuantumIdealCipher.Chains.Network

/-! # Costs up to a constant

The costs of a program are polynomials in the size `s` of its tables, with some square roots. The tactic `degree`
reads off their order of growth. -/

noncomputable section
namespace QuantumIdealCipher

/-- `f` is `O(s ^ k)`, with one constant for all networks of `r` rounds. -/
def Degree (r k : ℕ) (f : Network → ℕ → ℕ) : Prop := ∃ C, ∀ (net : Network) s, net.r = r → 1 ≤ s → f net s ≤ C * s ^ k

namespace Degree
variable {r a b : ℕ} {f g : Network → ℕ → ℕ}

theorem mono (h : Degree r a f) (le : a ≤ b) : Degree r b f :=
  h.imp fun _ h net s hr hs => (h net s hr hs).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs le))

theorem of_le (h : Degree r a g) (le : ∀ net s, f net s ≤ g net s) : Degree r a f :=
  h.imp fun _ h net s hr hs => (le net s).trans (h net s hr hs)

theorem const (c : ℕ) : Degree r 0 fun _ _ => c := ⟨c, by simp⟩

theorem rounds : Degree r 0 fun net _ => net.r := ⟨r, fun _ _ h _ => by simp [h]⟩

theorem words : Degree r 0 fun net _ => net.d := (const 2).of_le fun net _ => net.bounds.2.1

theorem size : Degree r 1 fun _ s => s := ⟨1, by simp⟩

theorem add (hf : Degree r a f) (hg : Degree r b g) : Degree r (max a b) fun net s => f net s + g net s := by
  obtain ⟨C, hf⟩ := hf.mono (le_max_left a b)
  obtain ⟨D, hg⟩ := hg.mono (le_max_right a b)
  exact ⟨C + D, fun net s hr hs => (Nat.add_le_add (hf net s hr hs) (hg net s hr hs)).trans_eq (Nat.add_mul _ _ _).symm⟩

theorem sub (hf : Degree r a f) : Degree r a fun net s => f net s - g net s := hf.of_le fun _ _ => Nat.sub_le _ _

theorem mul (hf : Degree r a f) (hg : Degree r b g) : Degree r (a + b) fun net s => f net s * g net s := by
  obtain ⟨C, hf⟩ := hf
  obtain ⟨D, hg⟩ := hg
  exact ⟨C * D, fun net s hr hs => (Nat.mul_le_mul (hf net s hr hs) (hg net s hr hs)).trans_eq (by ring)⟩

theorem sqrt (hf : Degree r a f) : Degree r ((a + 1) / 2) fun net s => Nat.sqrt (f net s) := by
  obtain ⟨C, hf⟩ := hf.mono (show a ≤ (a + 1) / 2 + (a + 1) / 2 by omega)
  refine ⟨C, fun net s hr hs => Nat.mul_self_le_mul_self_iff.1 ((Nat.sqrt_le _).trans ((hf net s hr hs).trans ?_))⟩
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_self C)).trans_eq (by ring)

/-- A window has at most four entries. -/
theorem pow_window (hf : Degree r a f) : Degree r (a * 4) fun net s => f net s ^ (net.d + 2) := by
  obtain ⟨C, hf⟩ := hf
  refine ⟨(C + 1) ^ 4, fun net s hr hs => ?_⟩
  have := net.bounds
  rw [pow_mul, ← mul_pow]
  exact (Nat.pow_le_pow_left ((hf net s hr hs).trans (Nat.mul_le_mul_right _ C.le_succ)) _).trans
    (Nat.pow_le_pow_right (Nat.mul_pos C.succ_pos (Nat.pow_pos hs)) (by omega))

/-- A bounded power of a bounded number. -/
theorem pow (hf : Degree r a f) (hg : Degree r b g) (constant : a + b = 0) :
    Degree r 0 fun net s => f net s ^ g net s := by
  obtain ⟨C, hf⟩ := hf.mono (show a ≤ 0 by omega)
  obtain ⟨D, hg⟩ := hg.mono (show b ≤ 0 by omega)
  simp only [Degree, pow_zero, mul_one] at hf hg ⊢
  exact ⟨(C + 1) ^ D, fun net s hr hs =>
    (Nat.pow_le_pow_left ((hf net s hr hs).trans C.le_succ) _).trans (Nat.pow_le_pow_right C.succ_pos (hg net s hr hs))⟩

end Degree

/-- Proves `Degree r k f` for an explicit expression `f`. -/
macro "degree" : tactic => `(tactic| (
  apply Degree.mono
  repeat first
    | with_reducible first
      | exact Degree.size | exact Degree.rounds | exact Degree.words | exact Degree.const _ | assumption
      | apply Degree.add | apply Degree.mul | apply Degree.sub | apply Degree.sqrt
      | apply Degree.pow_window | apply Degree.pow
    | decide))

namespace Program
variable {σ : Shape} {C W E : Type}

/-- All the costs in one number: a query, a draw and a unit of uniformity cost each weigh `s`, and a unit of equality
cost weighs 1. -/
def weight (s : ℕ) (p : Program σ C W E) : ℕ :=
  p.price s s fun kind d => (if kind = .equality then 1 else s) * (2 * (d.sqrt + 1))

/-- A relation between two lists of prices passes to whole programs, if it is kept by sums. -/
theorem price_rel {M N : Type} [AddCommMonoid M] [AddCommMonoid N] (R : M → N → Prop) (zero : R 0 0)
    (add : ∀ {a b a' b'}, R a a' → R b b' → R (a + b) (a' + b')) {a b : M} {a' b' : N} {c : TestKind → ℕ → M}
    {c' : TestKind → ℕ → N} (perQuery : R a a') (perDraw : R b b') (perBatch : ∀ kind d, R (c kind d) (c' kind d))
    (p : Program σ C W E) : R (p.price a b c) (p.price a' b' c') := by
  induction p with
  | seq _ _ first second => exact add first second
  | inv _ h | call _ _ h | «when» _ _ h => exact h
  | observe _ _ _ _ _ h => exact add (perBatch _ _) h
  | query => exact perQuery
  | draw => exact perDraw
  | _ => exact zero

theorem mul_price_le_weight {s a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (p : Program σ C W E) :
    s * p.price a b (fun _ _ => 0) ≤ p.weight s :=
  price_rel (s * · ≤ ·) le_rfl (fun h h' => (mul_add ..).trans_le (add_le_add h h'))
    (by simpa using Nat.mul_le_mul_left s ha) (by simpa using Nat.mul_le_mul_left s hb) (fun _ _ => Nat.zero_le _) p

theorem mul_cost_le_weight (s : ℕ) (p : Program σ C W E) (kind : TestKind) :
    (if kind = .equality then 1 else s : ℕ) * p.cost kind ≤ p.weight s := by
  refine price_rel (fun (x : ℝ) (y : ℕ) => (if kind = .equality then 1 else s : ℕ) * x ≤ y) (by simp)
    (fun h h' => by simpa only [mul_add, Nat.cast_add] using add_le_add h h') (by simp) (by simp) (fun k d => ?_) p
  obtain rfl | other := eq_or_ne k kind
  · rw [ite_eq_left rfl, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_succ]
    gcongr
    exact Real.real_sqrt_le_nat_sqrt_succ
  · rw [ite_eq_right other, mul_zero]
    exact Nat.cast_nonneg _

/-- So a bound on the weight bounds all four costs. -/
theorem le_weight (s : ℕ) (p : Program σ C W E) : s * p.queries ≤ p.weight s ∧ s * p.draws ≤ p.weight s ∧
    p.cost .equality ≤ p.weight s ∧ s * p.cost .uniformity ≤ p.weight s :=
  ⟨mul_price_le_weight le_rfl zero_le_one p, mul_price_le_weight zero_le_one le_rfl p,
    by simpa using mul_cost_le_weight s p .equality, by simpa using mul_cost_le_weight s p .uniformity⟩

end Program
end QuantumIdealCipher
