import KRW.Certificates.Certifiable
import Shared.Complexity.Boolean.Counting
import Shared.Complexity.Circuit.Bridge

/-! # A formula of cost `k` is a circuit of size `2ᵏ`

So there are few such formulas, and a nondeterministic one has a short witness. -/

noncomputable section

namespace KRW

open Complexity Finset

variable {α β ι : Type} [Bits α] [Bits β] {M : Measure} {k : ℕ} {p : α → Prop}

theorem inSize_eval {F : DeMorganFormula ι} (h : M.cost F ≤ k) : InSize .binary F.eval (2 ^ k) := by
  obtain ⟨C, gates, size, -, eval⟩ :=
    InFormula.inSizeDepth ⟨F, lg_le_natCast_iff.1 ((Measure.lg_size_le_cost F).trans h), le_rfl, rfl⟩
  exact ⟨C, gates, size, eval⟩

theorem Measure.Decides.exists_circuit (h : M.Decides k p) : ∃ V : α → Bool, HasCirc V (2 ^ k) ∧ ∀ x, V x = true ↔ p x := by
  obtain ⟨F, cost, hF⟩ := h
  exact ⟨fun x => F.eval (input x), (inSize_eval cost).hasCirc.comp_proj (.pi fun i => isProj_decide (IsProj.id.bit i)), hF⟩

theorem exists_finset_decides (M : Measure) (hα : len α ≤ 2 ^ k) :
    ∃ G : Finset (α → Prop), #G ≤ 2 ^ 2 ^ (2 * k + 6) ∧ ∀ p, M.Decides k p → p ∈ G := by
  classical
  obtain ⟨A, few, all⟩ := exists_finset_inSize (Idx α) (2 ^ k)
  refine ⟨A.image fun f x => f (input x) = true, card_image_le.trans (few.trans ?_), fun p ⟨F, cost, hF⟩ =>
    mem_image.2 ⟨_, all _ (inSize_eval cost), funext fun x => propext (hF x)⟩⟩
  have pos := Nat.two_pow_pos k
  have base : 4 * (Fintype.card (Idx α) + 2 + 2 ^ k) ≤ 2 ^ (16 * 2 ^ k) :=
    le_trans (by rw [card_idx]; omega) Nat.lt_two_pow_self.le
  calc _ ≤ (2 ^ (16 * 2 ^ k)) ^ (4 * 2 ^ k) :=
        (Nat.pow_le_pow_left base _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega))
    _ = _ := by rw [← pow_mul]; exact congrArg _ (by ring)

theorem exists_variables (F : DeMorganFormula ι) : ∃ s : Finset ι, #s ≤ F.size ∧ DependsOn F.eval s := by
  classical
  induction F with
  | const b => exact ⟨∅, le_rfl, fun _ _ _ => rfl⟩
  | lit i b => exact ⟨{i}, le_rfl, fun x y h => congrArg (· == b) (h i (mem_singleton_self i))⟩
  | and F G hF hG | or F G hF hG =>
    obtain ⟨s, cs, hs⟩ := hF
    obtain ⟨t, ct, ht⟩ := hG
    refine ⟨s ∪ t, (card_union_le s t).trans (Nat.add_le_add cs ct), fun x y h => ?_⟩
    simp only [DeMorganFormula.eval, hs (forall_mem_union.1 h).1, ht (forall_mem_union.1 h).2]

namespace Certifiable

theorem comp {d d' : ℝ} {p : β → Prop} {φ : α → β} (hp : Certifiable d p) (hφ : Measure.depth.Computes d' φ) :
    Certifiable (d + d') fun x => p (φ x) := by
  obtain ⟨n, V, hV, e⟩ := hp
  exact ⟨n, _, hV.comp ((hφ.comp_proj fun x : α × (Fin n → Bool) => x.1).prod
    ((Measure.Computes.proj IsProj.id.snd).mono hφ.nonneg)), fun _ => e _⟩

/-- Only the bits of the witness that the formula reads need to be kept. -/
theorem exists_short (h : Certifiable k p) :
    ∃ n ≤ 2 ^ k, ∃ V : α × (Fin n → Bool) → Prop, Measure.depth.Decides k V ∧ ∀ x, p x ↔ ∃ w, V (x, w) := by
  classical
  obtain ⟨n, V, hV, e⟩ := h
  obtain ⟨F, cost, hF⟩ := id hV
  obtain ⟨s, few, agree⟩ := exists_variables F
  let place (j : Fin n) : Idx (α × (Fin n → Bool)) := .inr ⟨j, ()⟩
  have input_place (x : α) (w : Fin n → Bool) (j : Fin n) : input (x, w) (place j) = w j :=
    show decide (toF2 (w j) = 1) = w j by simp
  let spread (w : Fin #s → Bool) (j : Fin n) : Bool := if h : place j ∈ s then w (s.equivFin ⟨_, h⟩) else false
  have proj : IsProj spread := .pi fun j => by
    by_cases h : place j ∈ s
    · simpa only [spread, dite_eq_left h] using IsProj.apply _
    · simpa only [spread, dite_eq_right h] using IsProj.const _
  refine ⟨#s, few.trans (lg_le_natCast_iff.1 ((Measure.lg_size_le_cost F).trans cost)), _,
    hV.comp_proj (fun x => (x.1, spread x.2)) (IsProj.id.fst.prodMk (proj.comp IsProj.id.snd)),
    fun x => (e x).trans ⟨fun ⟨w, hw⟩ => ⟨fun i => input (x, w) (s.equivFin.symm i), ?_⟩, fun ⟨_, hw⟩ => ⟨_, hw⟩⟩⟩
  refine (hF _).1 ((agree ?_).trans ((hF _).2 hw))
  rintro (i | ⟨j, ⟨⟩⟩) mem
  · rfl
  · exact (input_place _ _ j).trans ((dite_eq_left mem).trans (congrArg (fun v : s => input (x, w) v.1) (Equiv.symm_apply_apply _ _)))

theorem exists_circuit (h : Certifiable k p) :
    ∃ n ≤ 2 ^ k, ∃ V : α × (Fin n → Bool) → Bool, HasCirc V (2 ^ k) ∧ ∀ x, p x ↔ ∃ w, V (x, w) = true := by
  obtain ⟨n, short, V, hV, e⟩ := h.exists_short
  obtain ⟨W, circuit, hW⟩ := hV.exists_circuit
  exact ⟨n, short, W, circuit, by simpa only [hW] using e⟩

end Certifiable

end KRW
