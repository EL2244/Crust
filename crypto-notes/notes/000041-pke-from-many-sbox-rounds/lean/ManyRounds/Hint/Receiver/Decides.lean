import ManyRounds.Hint.Dialogue
import ManyRounds.Hint.Receiver.Small

/-! # What an observer can decide

We never write down the circuits of the two parties. We show instead that what they must compute can be expressed in what
they see, with connectives and with quantifiers over small types. The rules keep track of a bound B^c on the size. We
round the exponents up freely, since it only matters that they are constants. -/

noncomputable section
namespace ManyRounds
open Pke Finset Function Classical

variable {B c c' c'' e : ℕ} {Ω α β γ ι : Type} [Bits α] [Bits β] [Bits γ] [IsBase B]

theorem bitOf_bit_eq_one (b : F2) : bitOf (b = 1) = b := by
  rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [bitOf]

theorem not_iff_eq_one (a b : F2) : ¬(a = 1 ↔ b = 1) ↔ a + b = 1 := by
  rcases F2.eq_zero_or_one a with rfl | rfl <;> rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [F2.add_eq_one_iff]

/-- Someone who sees a string, and whose conclusions must be right on all good outcomes. -/
structure Observer (B : ℕ) (Ω α : Type) where
  good : Ω → Prop
  sees : Ω → α

namespace Observer

/-- A circuit of size B^c computes Y from what the observer sees. -/
structure Writes (O : Observer B Ω α) (c : ℕ) (Y : Ω → β) : Prop where
  computes : Computes O.good (B ^ c) O.sees Y

/-- A circuit of size B^c tells from what the observer sees whether p holds. -/
structure Decides (O : Observer B Ω α) (c : ℕ) (p : Ω → Prop) : Prop where
  writes : O.Writes c fun ω => bitOf (p ω)

variable {O : Observer B Ω α} {p q : Ω → Prop}

namespace Writes

theorem of_eq {Y Y' : Ω → β} (h : O.Writes c Y) (same : ∀ ω, O.good ω → Y ω = Y' ω) (le : c ≤ c' := by omega) :
    O.Writes c' Y' :=
  let ⟨f, size, right⟩ := h.computes
  ⟨f, size.mono (IsBase.pow_le le), fun ω good => (right ω good).trans (same ω good)⟩

theorem mono {Y : Ω → β} (h : O.Writes c Y) (le : c ≤ c' := by omega) : O.Writes c' Y := h.of_eq (fun _ _ => rfl) le

theorem within {Y : Ω → β} {T : ℕ} (h : O.Writes c Y) (le : B ^ c ≤ T) : Computes O.good T O.sees Y :=
  let ⟨f, size, right⟩ := h.computes
  ⟨f, size.mono le, right⟩

theorem pair {Y : Ω → β} {Y' : Ω → γ} (h : O.Writes c Y) (h' : O.Writes c' Y') :
    O.Writes (max c c' + 1) fun ω => (Y ω, Y' ω) :=
  let ⟨f, size, right⟩ := h.computes
  let ⟨f', size', right'⟩ := h'.computes
  ⟨fun x => (f x, f' x), (size.prodMk size').mono (IsBase.add_le le_rfl le_rfl),
    fun ω good => Prod.ext (right ω good) (right' ω good)⟩

theorem table [Finite ι] [IsSmall B ι e] {Y : ι → Ω → β} (h : ∀ i, O.Writes c (Y i)) :
    O.Writes (e + c) fun ω i => Y i ω := by
  let := Fintype.ofFinite ι
  choose f size right using fun i => (h i).computes
  refine ⟨fun x i => f i x, (HasCirc.pi_const (δ := fun _ => β) size).mono ?_,
    fun ω good => funext fun i => right i ω good⟩
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_right _ (IsSmall.card_le B ι)

end Writes

namespace Decides

theorem of_iff (h : O.Decides c p) (same : ∀ ω, O.good ω → (p ω ↔ q ω)) (le : c ≤ c' := by omega) : O.Decides c' q :=
  ⟨h.writes.of_eq (fun ω good => congrArg bitOf (propext (same ω good))) le⟩

theorem mono (h : O.Decides c p) (le : c ≤ c' := by omega) : O.Decides c' p := ⟨h.writes.mono le⟩

theorem writes_bit {b : Ω → F2} (h : O.Decides c fun ω => b ω = 1) : O.Writes c b :=
  h.writes.of_eq fun _ _ => bitOf_bit_eq_one _

/-- The circuits are not uniform, so whatever does not depend on the outcome is free. -/
theorem const (O : Observer B Ω α) (a : Prop) : O.Decides 0 fun _ => a :=
  ⟨⟨fun _ => bitOf a, (IsProj.const _).hasCirc, fun _ _ => rfl⟩⟩

/-- The observer sees a bit that says whether p holds. -/
theorem seen (f : α → F2) (shows : ∀ ω, f (O.sees ω) = bitOf (p ω)) (wire : IsProj f := by fun_prop) : O.Decides 0 p :=
  ⟨⟨f, wire.hasCirc, fun ω _ => shows ω⟩⟩

theorem connective (op : Prop → Prop → Prop) (h : O.Decides c p) (h' : O.Decides c' q) :
    O.Decides (max c c' + 2) fun ω => op (p ω) (q ω) := by
  obtain ⟨f, size, right⟩ := h.writes.computes
  obtain ⟨f', size', right'⟩ := h'.writes.computes
  refine ⟨⟨_, (HasCirc.op (fun a b => bitOf (op (a = 1) (b = 1))) size size').mono ?_, fun ω good => ?_⟩⟩
  · exact (IsBase.add_le (IsBase.add_le le_rfl le_rfl) (IsBase.one_le (B := B) (e := 0))).trans (IsBase.pow_le (by omega))
  · simp only [right ω good, right' ω good, bitOf_eq_one]

theorem and (h : O.Decides c p) (h' : O.Decides c' q) : O.Decides (max c c' + 2) fun ω => p ω ∧ q ω := connective And h h'

theorem or (h : O.Decides c p) (h' : O.Decides c' q) : O.Decides (max c c' + 2) fun ω => p ω ∨ q ω := connective Or h h'

theorem iff (h : O.Decides c p) (h' : O.Decides c' q) : O.Decides (max c c' + 2) fun ω => p ω ↔ q ω := connective Iff h h'

theorem not (h : O.Decides c p) : O.Decides (c + 2) fun ω => ¬p ω := (connective (fun a _ => ¬a) h h).mono

/-- p need only be decided if a condition holds that does not depend on the outcome. -/
theorem provided (a : Prop) (h : a → O.Decides c p) : O.Decides c fun ω => a ∧ p ω := by
  by_cases holds : a
  · exact (h holds).of_iff fun _ _ => (and_iff_right holds).symm
  · exact (const O False).of_iff fun _ _ => ⟨False.elim, fun both => holds both.1⟩

private theorem fan_in_le (B : ℕ) [IsBase B] (ι : Type) [Fintype ι] [IsSmall B ι e] :
    #(univ : Finset ι) * (B ^ c + 1) ≤ B ^ (c + e + 1) := by
  refine (Nat.mul_le_mul (IsSmall.card_le B ι) (IsBase.add_le le_rfl (IsBase.one_le (B := B) (e := 0)))).trans ?_
  rw [← Nat.pow_add]
  exact IsBase.pow_le (by omega)

theorem all {p : ι → Ω → Prop} (h : ∀ i, O.Decides c (p i)) [small : IsSmall B ι e] :
    O.Decides (c + e + 1) fun ω => ∀ i, p i ω := by
  let := @Fintype.ofFinite ι small.finite
  choose f size right using fun i => (h i).writes.computes
  refine ⟨⟨_, (HasCirc.prod univ fun i _ => size i).mono (fan_in_le B ι), fun ω good => ?_⟩⟩
  refine (@F2.prod_eq_ite _ univ _ _ (Classical.propDecidable _) ?_).symm
  simp only [right _ ω good, bitOf_eq_one, mem_univ, forall_const]

theorem any {p : ι → Ω → Prop} (h : ∀ i, O.Decides c (p i)) [IsSmall B ι e] : O.Decides (c + e + 5) fun ω => ∃ i, p i ω :=
  (all fun i => (h i).not).not.of_iff fun _ _ => by simp

theorem parity {p : ι → Ω → Prop} (h : ∀ i, O.Decides c (p i)) [Fintype ι] [IsSmall B ι e] :
    O.Writes (c + e + 1) fun ω => ∑ i, bitOf (p i ω) := by
  choose f size right using fun i => (h i).writes.computes
  refine ⟨_, (HasCirc.sum univ fun i _ => size i).mono ?_, fun ω good => sum_congr rfl fun i _ => right i ω good⟩
  rw [len_F2]
  exact fan_in_le B ι

/-- A value of a small type is known if it can be recognized. Then we may distinguish cases on it. -/
theorem cases {f : Ω → ι} {p : ι → Ω → Prop} (known : ∀ i, O.Decides c fun ω => f ω = i) (h : ∀ i, O.Decides c' (p i))
    [IsSmall B ι e] : O.Decides (max c c' + e + 7) fun ω => p (f ω) ω :=
  (any fun i => (known i).and (h i)).of_iff fun ω _ => ⟨fun ⟨_, same, holds⟩ => same ▸ holds, fun holds => ⟨_, rfl, holds⟩⟩

/-- Any property of a known value. -/
theorem property {f : Ω → ι} (known : ∀ i, O.Decides c fun ω => f ω = i) (φ : ι → Prop) [IsSmall B ι e] :
    O.Decides (c + e + 7) fun ω => φ (f ω) :=
  (cases known fun i => const O (φ i)).mono

end Decides
end Observer

end ManyRounds
