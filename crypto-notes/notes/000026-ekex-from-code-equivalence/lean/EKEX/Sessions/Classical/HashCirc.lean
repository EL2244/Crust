import EKEX.Definitions.Session
import Shared.Complexity.Circuit.Bool

/-! # Boolean circuits that query the hash function, and counting with five gates a bit -/

noncomputable section
namespace EKEX
open Complexity

/-- One Boolean circuit with `s` gates computes `f H` for every hash function `H`. A query counts as 2¹⁰ gates, and 544 more
for putting its input on distinct wires. -/
inductive HashCirc : ∀ {α β : Type} [Bits α] [Bits β], (Hash → α → β) → ℕ → Prop
  | gates {α β : Type} [Bits α] [Bits β] {f : α → β} {s : ℕ} : HasCirc f s → HashCirc (fun _ => f) s
  | query : HashCirc (fun H (p : Block) => H p) 1568
  | share {α β γ : Type} [Bits α] [Bits β] [Bits γ] {f : Hash → α → β} {g : Hash → α × β → γ} {s t : ℕ} :
      HashCirc f s → HashCirc g t → HashCirc (fun H x => g H (x, f H x)) (s + t)
  | andThen {α β γ : Type} [Bits α] [Bits β] [Bits γ] {f : Hash → α → β} {g : Hash → β → γ} {s t : ℕ} :
      HashCirc f s → HashCirc g t → HashCirc (fun H x => g H (f H x)) (s + t)

namespace Tally
variable {α : Type} [Bits α]

theorem full_adder {a b c : α → Bool} (ha : IsProj a) (hb : IsProj b) (hc : IsProj c) :
    ∃ F : α → Bool × Bool, HasCirc F 5 ∧ ∀ x, (a x).toNat + (b x).toNat + (c x).toNat = (F x).1.toNat + 2 * (F x).2.toNat := by
  have old {f : α → Bool} (h : IsProj f) : HasCirc (fun y : α × Bool => f y.1) 0 := (h.comp IsProj.id.fst).hasCirc
  have differ : HasCirc (fun y : α × Bool => y.2) 0 := IsProj.id.snd.hasCirc
  refine ⟨_, (HasCirc.boolOp xor (ha.hasCirc (s := 0)) (hb.hasCirc (s := 0))).share ((HasCirc.boolOp xor differ (old hc)).prodMk
    (HasCirc.boolOp or (HasCirc.boolOp and (old ha) (old hb)) (HasCirc.boolOp and differ (old hc)))), fun x => ?_⟩
  dsimp only
  cases a x <;> cases b x <;> cases c x <;> rfl

/-- A chain of `m` full adders turns `2 m + 1` bits into their parity and `m` carries. -/
theorem carries {b : ℕ → α → Bool} (hb : ∀ i, IsProj (b i)) (m : ℕ) : ∃ F : α → Bool × (Fin m → Bool), HasCirc F (5 * m) ∧
    ∀ x, ∑ i ∈ Finset.range (2 * m + 1), (b i x).toNat = (F x).1.toNat + 2 * ∑ k, ((F x).2 k).toNat := by
  induction m with
  | zero => exact ⟨fun x => (b 0 x, fun _ => false), ((hb 0).prodMk (.const _)).hasCirc, by simp⟩
  | succ m ih =>
    obtain ⟨F, hF, sum⟩ := ih
    have all := IsProj.id (α := α × Bool × (Fin m → Bool))
    obtain ⟨A, hA, added⟩ := full_adder all.snd.fst ((hb (2 * m + 1)).comp all.fst) ((hb (2 * m + 2)).comp all.fst)
    have last := IsProj.id (α := (α × Bool × (Fin m → Bool)) × Bool × Bool)
    refine ⟨_, (hF.share (hA.share ((last.snd.fst.prodMk (last.snd.snd.cons last.fst.snd.snd)).hasCirc (s := 0)))).mono
      (by omega), fun x => ?_⟩
    have := added (x, F x)
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, sum, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ] at this ⊢
    omega

/-- The first `K` binary digits of the number of ones among `N` bits. -/
theorem digits (K N : ℕ) : HasCirc (fun (b : Fin N → Bool) (k : Fin K) => (∑ i, (b i).toNat).testBit k) (5 * N) := by
  induction K generalizing N with
  | zero => exact (IsProj.pi fun k : Fin 0 => k.elim0).hasCirc
  | succ K ih =>
    let b (i : ℕ) (x : Fin N → Bool) : Bool := if h : i < N then x ⟨i, h⟩ else false
    have hb (i : ℕ) : IsProj (b i) := by
      by_cases h : i < N
      · simp only [b, dite_eq_left h]; exact .apply _
      · simp only [b, dite_eq_right h]; exact .const _
    obtain ⟨F, hF, sum⟩ := carries hb (N / 2)
    have all := IsProj.id (α := Bool × (Fin (N / 2) → Bool))
    have last := IsProj.id (α := (Bool × (Fin (N / 2) → Bool)) × (Fin K → Bool))
    refine (((((ih (N / 2)).comp_proj all.snd).share ((last.fst.fst.cons last.snd).hasCirc (s := 0))).comp hF).mono
      (by omega)).congr fun x => funext fun k => ?_
    have total : ∑ i, (x i).toNat = ∑ i ∈ Finset.range (2 * (N / 2) + 1), (b i x).toNat := by
      rw [← Finset.sum_subset (s₁ := Finset.range N) (s₂ := Finset.range (2 * (N / 2) + 1))
        (fun i hi => by rw [Finset.mem_range] at hi ⊢; omega)
        (fun i _ hi => by rw [Finset.mem_range] at hi; simp only [b, dite_eq_right hi, Bool.toNat_false]), Finset.sum_range]
      simp [b]
    rw [total, sum]
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.cons_zero, Fin.val_zero, Nat.testBit_zero]
      cases (F x).1 <;> simp
    · simp only [Fin.cons_succ, Fin.val_succ, Nat.testBit_add_one]
      have := (F x).1.toNat_le
      exact congrArg (Nat.testBit · k) (by omega)

theorem countP_ofFn {β : Type} (p : β → Bool) {N : ℕ} (f : Fin N → β) : (List.ofFn f).countP p = ∑ i, (p (f i)).toNat := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, ih]; cases p (f 0) <;> simp [add_comm]

/-- Count the strings of a list that agree with `x` on `J`, by their bit at the position `o`. -/
theorem matches_on {W : ℕ} (J : Finset (Fin W)) (o : Fin W) (K N : ℕ) :
    HasCirc (fun (d : (Fin N → Fin W → Bool) × (Fin W → Bool)) (v : Bool) (k : Fin K) =>
      ((List.ofFn d.1).countP fun y => (∀ i ∈ J, y i = d.2 i) ∧ y o = v).testBit k) (N * (2 * J.card + 12)) := by
  have all := IsProj.id (α := (Fin N → Fin W → Bool) × (Fin W → Bool))
  have agree := HasCirc.pi_const (f := fun (d : (Fin N → Fin W → Bool) × (Fin W → Bool)) (t : Fin N) =>
      decide ((fun i : J => d.1 t i) = fun i : J => d.2 i)) fun t =>
    HasCirc.decideEq ((IsProj.pi fun i : J => (IsProj.apply i.1).comp ((IsProj.apply t).comp all.fst)).hasCirc (s := 0))
      ((IsProj.pi fun i : J => (IsProj.apply i.1).comp all.snd).hasCirc (s := 0))
  have more := IsProj.id (α := ((Fin N → Fin W → Bool) × (Fin W → Bool)) × (Fin N → Bool))
  have count := HasCirc.pi_const (f := fun (d : ((Fin N → Fin W → Bool) × (Fin W → Bool)) × (Fin N → Bool)) (v : Bool) (k : Fin K) =>
      (∑ t, (d.2 t && decide (d.1.1 t o = v)).toNat).testBit k) fun v =>
    (digits K N).comp (HasCirc.pi_const
      (f := fun (d : ((Fin N → Fin W → Bool) × (Fin W → Bool)) × (Fin N → Bool)) (t : Fin N) => d.2 t && decide (d.1.1 t o = v)) fun t =>
      HasCirc.boolOp (fun m y => m && decide (y = v)) (((IsProj.apply t).comp more.snd).hasCirc (s := 0))
        (((IsProj.apply o).comp ((IsProj.apply t).comp more.fst.fst)).hasCirc (s := 0)))
  refine ((agree.share count).mono (le_of_eq ?_)).congr fun d => ?_
  · simp only [len_fun, len_bool, Fintype.card_fin, Fintype.card_coe, Fintype.card_bool]
    ring
  · funext v k
    rw [countP_ofFn]
    refine congrArg (Nat.testBit · k) (Finset.sum_congr rfl fun t _ => congrArg Bool.toNat ?_)
    simp [funext_iff]

end Tally
end EKEX
