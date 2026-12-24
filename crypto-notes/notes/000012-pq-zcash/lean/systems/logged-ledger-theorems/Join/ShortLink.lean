import Join.DecoderCoins
/-! The link c = P k + M Y (the event Short), a commitment of Naor's kind: binding is by counting, so it reads only the sizes of the maps P, F (AES-256 on fixed blocks in the design). -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof.Link
open ClaimLayer

section tools
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]
theorem union (E : ι → α → Prop) {p : ℝ} (h : ∀ i, Pr (E i) ≤ p) : Pr (fun a => ∃ i, E i a) ≤ Fintype.card ι * p :=
  (union_le univ E (c := fun _ => p) (fun i _ => h i) fun _ ⟨i, e⟩ => ⟨i, mem_univ _, e⟩).trans_eq
    (by rw [sum_const, card_univ, nsmul_eq_mul])
theorem guard {E : α → Prop} {c : Prop} {p : ℝ} (p0 : 0 ≤ p) (h : c → Pr E ≤ p) : Pr (fun a => c ∧ E a) ≤ p := by
  by_cases e : c
  · exact (Pr_mono fun _ a => a.2).trans (h e)
  · exact (Pr_false fun _ a => e a.1).trans_le p0
theorem split {E : α × β → Prop} {Bad : α → Prop} {p q : ℝ} (q0 : 0 ≤ q) (h1 : Pr Bad ≤ p)
    (h2 : ∀ a, ¬ Bad a → Pr (fun b => E (a, b)) ≤ q) : Pr E ≤ p + q :=
  (Pr_prod_le zero_le_one q0 (fun _ _ => Pr_le_one _) h2).trans (by rw [mul_one]; linarith)
/-- One coordinate of a product, given the others. -/
theorem coord (i : ι) (E : (ι → α) → Prop) {p : ℝ} (p0 : 0 ≤ p) (h : ∀ g, Pr (fun a => E (Function.update g i a)) ≤ p) :
    Pr E ≤ p := by
  rw [← Pr_equiv ((Equiv.prodComm _ _).trans (Equiv.funSplitAt i α).symm)]
  refine Pr_prod_le' p0 fun r => ?_
  rcases isEmpty_or_nonempty α with e | ⟨⟨a0⟩⟩
  · exact (Pr_false fun a => e.elim a).trans_le p0
  refine (Pr_congr fun a => iff_of_eq (congrArg E (funext fun j => ?_))).trans_le (h ((Equiv.funSplitAt i α).symm (a0, r)))
  by_cases e : j = i <;> simp [e]
theorem atom_inj (Y : α → β) (h : Function.Injective Y) (y) : Pr (fun a => Y a = y) ≤ 1 / Fintype.card α := by
  simpa using Pr_le_of_card (E := fun a => Y a = y) (n := 1) (card_le_one.2 fun a ha b hb =>
    h ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm))
end tools

variable {L H W G Key Key' Ω Acc : Type} [Field L] [Fintype L] [Fintype H] [Fintype W] [Fintype G] [Fintype Key]
  [Fintype Key'] [Fintype Ω] [Fintype Acc] {Γ : G → (W → L) →ₗ[L] (H → L)} (P : Key → H → L) (F : Key' → W → L)
/-- Y lies in the image of F. -/
theorem image_small (Y : Ω → W → L) {p : ℝ} (atoms : ∀ y, Pr (fun ω => Y ω = y) ≤ p) :
    Pr (fun ω => ∃ z, F z = Y ω) ≤ Fintype.card Key' * p :=
  union (fun z ω => F z = Y ω) fun z => (Pr_mono fun _ e => e.symm).trans (atoms (F z))
/-- One c for two different words. -/
theorem pair (hΓ : Univ Γ) {Y Y' : W → L} (h : Y ≠ Y') : Pr (fun g => ∃ k k', P k + Γ g Y = P k' + Γ g Y') ≤
    (Fintype.card Key : ℝ) ^ 2 / (Fintype.card L : ℝ) ^ Fintype.card H :=
  (union _ fun k => union _ fun k' => (Pr_mono fun g e => by rw [map_sub]; linear_combination e).trans
    (hΓ (Y - Y') (sub_ne_zero.2 h) (P k' - P k))).trans_eq (by ring)
/-- For Y free of M, P k + M Y = P k' + M (F z') forces F z' = Y. -/
theorem link_binding (hΓ : Univ Γ) (Y : W → L) : Pr (fun g => ∃ z', F z' ≠ Y ∧ ∃ k k', P k + Γ g Y = P k' + Γ g (F z')) ≤
    (Fintype.card Key : ℝ) ^ 2 * Fintype.card Key' / (Fintype.card L : ℝ) ^ Fintype.card H :=
  (union _ fun _ => guard (by positivity) fun h => pair P hΓ h.symm).trans_eq (by ring)
/-- Some account's c opens on a key of F, or on another account's word. -/
def Short (Ys : Acc → W → L) (M : (W → L) →ₗ[L] (H → L)) : Prop :=
  (∃ u z' k k', P k + M (Ys u) = P k' + M (F z')) ∨ ∃ u u', u ≠ u' ∧ ∃ k k', P k + M (Ys u) = P k' + M (Ys u')
/-- Jointly over the words of all accounts and an independent M. -/
theorem short_le (hΓ : Univ Γ) (Ys : Ω → Acc → W → L) {p p' : ℝ} (p0 : 0 ≤ p') (atoms : ∀ u y, Pr (fun ω => Ys ω u = y) ≤ p)
    (meet : ∀ u u', u ≠ u' → Pr (fun ω => Ys ω u = Ys ω u') ≤ p') : Pr (fun z : Ω × G => Short P F (Ys z.1) (Γ z.2)) ≤
    Fintype.card Acc * (Fintype.card Key' * p +
      (Fintype.card Key : ℝ) ^ 2 * Fintype.card Key' / (Fintype.card L : ℝ) ^ Fintype.card H) +
    (Fintype.card Acc : ℝ) ^ 2 * (p' + (Fintype.card Key : ℝ) ^ 2 / (Fintype.card L : ℝ) ^ Fintype.card H) := by
  generalize e1 : (Fintype.card Key : ℝ) ^ 2 * Fintype.card Key' / (Fintype.card L : ℝ) ^ Fintype.card H = q1
  generalize e2 : (Fintype.card Key : ℝ) ^ 2 / (Fintype.card L : ℝ) ^ Fintype.card H = q2
  have z1 : 0 ≤ q1 := by rw [← e1]; positivity
  have z2 : 0 ≤ q2 := by rw [← e2]; positivity
  let E1 : Acc → Ω × G → Prop := fun u z => ∃ z' k k', P k + Γ z.2 (Ys z.1 u) = P k' + Γ z.2 (F z')
  let E2 : Acc → Acc → Ω × G → Prop := fun u u' z => ∃ k k', P k + Γ z.2 (Ys z.1 u) = P k' + Γ z.2 (Ys z.1 u')
  have a : ∀ u, Pr (E1 u) ≤ Fintype.card Key' * p + q1 := fun u => by
    refine split (Bad := fun ω => ∃ z, F z = Ys ω u) z1 (image_small F (fun ω => Ys ω u) (atoms u)) fun ω n => ?_
    refine le_trans (Pr_mono fun g h => ?_) ((link_binding P F hΓ (Ys ω u)).trans_eq e1)
    exact h.imp fun z' e => ⟨fun a => n ⟨z', a⟩, e⟩
  have b : ∀ u u', Pr (fun z => u ≠ u' ∧ E2 u u' z) ≤ p' + q2 := fun u u' => by
    refine guard (add_nonneg p0 z2) fun n => split (Bad := fun ω => Ys ω u = Ys ω u') z2 (meet u u' n) fun ω e => ?_
    exact (pair P hΓ e).trans_eq e2
  have c := union (fun u z => ∃ u', u ≠ u' ∧ E2 u u' z) fun u => union (fun u' z => u ≠ u' ∧ E2 u u' z) (b u)
  rw [← mul_assoc, ← sq] at c
  exact (Pr_or_le (fun z => ∃ u, E1 u z) fun z => ∃ u u', u ≠ u' ∧ E2 u u' z).trans (add_le_add (union E1 a) c)
/-- Independent accounts. -/
theorem short_indep (hΓ : Univ Γ) (Y : Ω → W → L) {p : ℝ} (p0 : 0 ≤ p) (atoms : ∀ y, Pr (fun ω => Y ω = y) ≤ p) :
    Pr (fun z : (Acc → Ω) × G => Short P F (fun u => Y (z.1 u)) (Γ z.2)) ≤
    Fintype.card Acc * (Fintype.card Key' * p +
      (Fintype.card Key : ℝ) ^ 2 * Fintype.card Key' / (Fintype.card L : ℝ) ^ Fintype.card H) +
    (Fintype.card Acc : ℝ) ^ 2 * (p + (Fintype.card Key : ℝ) ^ 2 / (Fintype.card L : ℝ) ^ Fintype.card H) :=
  short_le P F hΓ (fun (ω : Acc → Ω) u => Y (ω u)) p0 (fun u y => coord u _ p0 fun g => by simpa using atoms y)
    fun u u' n => coord u _ p0 fun g => by simpa [Function.update_of_ne n.symm] using atoms (Y (g u'))

variable (hL : Fintype.card L = 2 ^ 128) (hK : Fintype.card Key = 2 ^ 256) (hK' : Fintype.card Key' = 2 ^ 256)
include hL hK hK'
/-- The same when the words are cut by a map with fibres of at most 256 points (a byte set to 0): U 2^-119. -/
theorem short_cut (P : Key → Fin 7 → L) (F : Key' → Fin 3 → L) (hU : Fintype.card Acc ≤ 2 ^ 254)
    (cut : (Fin 3 → L) → Fin 3 → L) (fib : ∀ y, #{x | cut x = y} ≤ 256) :
    Pr (fun z : (Acc → (Fin 3 ↪ L)) × (Fin (7 + 3 - 1) → L) =>
      Short P F (fun u => cut (z.1 u)) (hankel (.refl _) (.refl _) z.2)) ≤ Fintype.card Acc / 2 ^ 119 := by
  have a : ∀ y, Pr (fun Y : Fin 3 ↪ L => cut Y = y) ≤ 257 / ((2 : ℝ) ^ 128) ^ 3 := fun y =>
    (Pr_le_of_card (n := 256) (le_trans (card_le_card_of_injOn (fun Y : Fin 3 ↪ L => ⇑Y) (fun Y hY => by simpa using hY)
      DFunLike.coe_injective.injOn) (fib y))).trans (by
      rw [Fintype.card_embedding_eq, hL, Fintype.card_fin]; norm_num [Nat.descFactorial])
  refine (short_indep P F (hankel_univ _ _) _ (by positivity) a).trans ?_
  have u : (Fintype.card Acc : ℝ) ≤ 2 ^ 254 := by exact_mod_cast hU
  have u0 : (0 : ℝ) ≤ Fintype.card Acc := by positivity
  rw [hL, hK, hK', Fintype.card_fin, sq (Fintype.card Acc : ℝ), mul_assoc, ← mul_add, div_eq_mul_one_div _ (2 ^ 119 : ℝ)]
  refine mul_le_mul_of_nonneg_left ((add_le_add le_rfl (mul_le_mul_of_nonneg_right u (by positivity))).trans ?_) u0
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  norm_num
end LoggedLedger.ApprovalProof.Link
