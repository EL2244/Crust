import Shared.Algebra.Graphs.Expanders
import Shared.Complexity.LinearSize.FewEdges
import Shared.Complexity.PolyTime.Search.Numbering

/-!
# Expanders in polynomial time

The powers of the Margulis graph are given by formulas, so they can be written down in polynomial time, on any type of
vertices that can be listed. By the mixing lemma, their small sets span few edges.
-/

noncomputable section
namespace Complexity
open Finset Margulis

section Formulas
variable {α : Type} {e : α → Tree} {n : α → ℕ} [∀ a, NeZero (n a)]

theorem ptime_margulis (hn : PTime e n) (i : Fin 4 ⊕ Fin 4) : PTime e fun a v => family (n a) i v := by
  have two : PTime e fun a => (2 : ZMod (n a)) :=
    PTime.congr (f := fun a => (1 + 1 : ZMod (n a))) (by ptime) fun _ => one_add_one_eq_two.symm
  have shears {c : ∀ a, ZMod (n a)} (hc : PTime e c) :
      ((PTime e fun a v => shear (c a) v) ∧ PTime e fun a v => shear' (c a) v) := by
    simp only [shear_apply, shear'_apply]
    constructor <;> ptime
  have forward : ∀ i, PTime e fun a v => generators (n a) i v
    | 0 => (shears (c := fun _ => 0) (by ptime)).1
    | 1 => (shears (c := fun _ => 1) (by ptime)).1
    | 2 => (shears (c := fun _ => 0) (by ptime)).2
    | 3 => (shears (c := fun _ => 1) (by ptime)).2
  cases i with
  | inl i => exact forward i
  | inr i => exact (forward i).equiv_symm (by ptime)

theorem ptime_cyclicFamily (hn : PTime e n) (i : (Fin 4 ⊕ Fin 4) ⊕ Fin 3) :
    PTime e fun a v => cyclicFamily (n a) i v := by
  cases i with
  | inl i =>
    have numbering : PTime e fun a u => square (n a) u := by
      change PTime e fun a (u : ZMod (n a).sqrt × ZMod (n a).sqrt) => ((u.1.val + (n a).sqrt * u.2.val : ℕ) : ZMod (n a))
      ptime
    have onSquare : PTime e fun a u => square (n a) (family (n a).sqrt i u) :=
      .lam (by ptime) (.app _ _ numbering.weaken (ptime_margulis hn.sqrt i).unlam)
    refine (numbering.extend (g := fun _ v => v) (fun a => (square (n a)).injective) onSquare (by ptime)).congr
      fun a => funext fun v => ?_
    by_cases inside : ∃ u, square (n a) u = v
    · obtain ⟨u, rfl⟩ := inside
      exact (Equiv.Perm.viaFintypeEmbedding_apply_image ..).trans
        ((square (n a)).injective.extend_apply (fun u => square (n a) (family (n a).sqrt i u)) id u).symm
    · exact (Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ inside).trans (Function.extend_apply' _ id v inside).symm
  | inr j =>
    change PTime e fun a (v : ZMod (n a)) => v + ((n a).sqrt * (n a).sqrt * j.val : ℕ)
    ptime

theorem ptime_powerFamily (hn : PTime e n) : ∀ k w, PTime e fun a v => powerFamily (n a) k w v
  | 0, _ => PTime.congr (f := fun a (v : ZMod (n a)) => v) (by ptime) fun _ => by simp [powerFamily]
  | k + 1, w =>
    PTime.congr (f := fun a v => cyclicFamily (n a) (w 0) (powerFamily (n a) k (fun j => w j.succ) v))
      (.lam (by ptime) (.app _ _ (ptime_cyclicFamily hn _).weaken (ptime_powerFamily hn k _).unlam))
      fun _ => by simp [powerFamily, List.ofFn_succ]

end Formulas

/-- For every `ε > 0` there is a degree at which expanders with the bound `ε` are written in polynomial time. -/
theorem exists_ptime_isExpandingFamily {ε : ℝ} (hε : 0 < ε) : ∃ d > 0, ∀ ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃V : α → Type⦄
    [∀ a, Coded (V a)] [∀ a, Fintype (V a)], Listed e V →
    ∃ π : ∀ a, Fin d → Equiv.Perm (V a), (PTime e fun a i v => π a i v) ∧ ∀ a, IsExpandingFamily (π a) ε := by
  obtain ⟨k, expanding⟩ := exists_isExpandingFamily_powerFamily hε
  let word := (Fintype.equivFin (Fin k → (Fin 4 ⊕ Fin 4) ⊕ Fin 3)).symm
  refine ⟨Fintype.card (Fin k → (Fin 4 ⊕ Fin 4) ⊕ Fin 3), Fintype.card_pos_iff.2 ⟨fun _ => .inr 0⟩, fun α e V _ _ hV => ?_⟩
  -- Where there are vertices at all, number them by residues.
  let A := {a // Fintype.card (V a) ≠ 0}
  have (a : A) : NeZero (Fintype.card (V a.1)) := ⟨a.2⟩
  have listed : Listed (fun a : A => e a.1) fun a => V a.1 := hV.pull _ .self
  have size := PTime.fintypeCard listed
  obtain ⟨φ, hφ⟩ := (Listed.zmod size).exists_equiv listed fun a => by simp [Nat.card_eq_fintype_card]
  let π (a : A) (i) : Equiv.Perm (V a.1) := ((φ a).symm.trans (powerFamily _ k (word i))).trans (φ a)
  have written (i) : PTime (fun a : A => e a.1) fun a v => π a i v :=
    .lam listed (.app _ _ hφ.weaken (.app _ _ (ptime_powerFamily size k _).weaken (hφ.equiv_symm listed).unlam))
  have nonempty (p : Σ a, V a) : Fintype.card (V p.1) ≠ 0 := (Fintype.card_pos_iff.2 ⟨p.2⟩).ne'
  refine ⟨fun a i => if h : Fintype.card (V a) ≠ 0 then π ⟨a, h⟩ i else 1, .pi_const fun i => .lam hV ?_, fun a => ?_⟩
  · exact (PTime.app _ _ ((written i).pull (fun p : Σ a, V a => ⟨p.1, nonempty p⟩) ptree_ext) .var).congr
      fun p => by simp only [dite_eq_left (nonempty p)]
  · by_cases h : Fintype.card (V a) ≠ 0
    · simp only [dite_eq_left h]
      exact (expanding (Fintype.card (V (⟨a, h⟩ : A).1))).congr word (φ ⟨a, h⟩)
    · have := Fintype.card_eq_zero_iff.1 (not_not.1 h)
      exact fun x _ => by simp

section
variable {ι κ V : Type} [Fintype ι] [Fintype κ] [Fintype V] [DecidableEq V] {π : ι → Equiv.Perm V} {K : ℕ}

/-- The expander mixing lemma, for a small set. -/
theorem _root_.IsExpandingFamily.spansFewEdges (h : IsExpandingFamily π (1 / (K + 1))) : SpansFewEdges π K := by
  intro S T small
  have count : (#{x : ι × V | x.2 ∈ S ∧ π x.1 x.2 ∈ T} : ℝ) =
      ∑ i, ∑ v, (if v ∈ S then 1 else 0) * if π i v ∈ T then (1 : ℝ) else 0 := by
    rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by by_cases v ∈ S <;> by_cases π i v ∈ T <;> simp [*]
  have total (U : Finset V) : ∑ v, (if v ∈ U then (1 : ℝ) else 0) = #U := by simp
  have squares (U : Finset V) : ∑ v, (if v ∈ U then (1 : ℝ) else 0) ^ 2 = #U := by simp
  have mixing :=
    (abs_le.1 (h.abs_sub_le (by positivity) (fun v => if v ∈ S then 1 else 0) fun v => if v ∈ T then 1 else 0)).2
  rw [← count, total, total, squares, squares, sub_le_iff_le_add] at mixing
  have error : (K : ℝ) / (K + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have density : (2 * K * #S : ℝ) / Fintype.card V ≤ 1 :=
    div_le_of_le_mul₀ (by positivity) zero_le_one (by rw [one_mul]; exact_mod_cast small)
  suffices (K * #{x : ι × V | x.2 ∈ S ∧ π x.1 x.2 ∈ T} : ℝ) ≤ Fintype.card ι * (#S + #T) by exact_mod_cast this
  calc (K * #{x : ι × V | x.2 ∈ S ∧ π x.1 x.2 ∈ T} : ℝ)
      ≤ Fintype.card ι / 2 * (K / (K + 1) * (#S + #T) + 2 * K * #S / Fintype.card V * (0 + #T)) :=
        (mul_le_mul_of_nonneg_left mixing K.cast_nonneg).trans_eq (by ring)
    _ ≤ Fintype.card ι / 2 * (1 * (#S + #T) + 1 * (#S + #T)) := by gcongr; positivity
    _ = Fintype.card ι * (#S + #T) := by ring

/-- Repeating every edge the same number of times changes nothing. -/
theorem SpansFewEdges.repeat {r : ℕ} (h : SpansFewEdges π K) (φ : Fin r × ι ≃ κ) :
    SpansFewEdges (fun i => π (φ.symm i).2) K := fun S T small => by
  have count : #{x : κ × V | x.2 ∈ S ∧ π (φ.symm x.1).2 x.2 ∈ T} = r * #{x : ι × V | x.2 ∈ S ∧ π x.1 x.2 ∈ T} := by
    rw [card_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, ← φ.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [count, ← Fintype.card_congr φ, Fintype.card_prod, Fintype.card_fin, mul_left_comm, mul_assoc]
  exact Nat.mul_le_mul_left r (h S T small)

end

/-- For every `K`, graphs in which small sets span a fraction `1 / K` of their edges are written in polynomial time. The degree
can be any multiple of a constant. -/
theorem exists_ptime_expander (K : ℕ) : ∃ d > 0, ∀ (r : ℕ) ⦃α : Type⦄ ⦃e : α → Tree⦄ ⦃V : α → Type⦄ [∀ a, Coded (V a)]
    [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)], Listed e V → ∃ π : ∀ a, Fin (r * d) → Equiv.Perm (V a),
    (PTime e fun a i v => π a i v) ∧ (PTime e fun a i v => (π a i).symm v) ∧ ∀ a, SpansFewEdges (π a) K := by
  obtain ⟨d, pos, expanders⟩ := exists_ptime_isExpandingFamily (ε := 1 / (K + 1)) (by positivity)
  refine ⟨d, pos, fun r α e V _ _ _ hV => ?_⟩
  obtain ⟨π, written, expanding⟩ := expanders hV
  have each (i) : PTime e fun a v => π a i v := .app _ _ written (.const i)
  exact ⟨fun a i => π a (finProdFinEquiv.symm i).2, .pi_const fun _ => each _, .pi_const fun _ => (each _).equiv_symm hV,
    fun a => (expanding a).spansFewEdges.repeat finProdFinEquiv⟩

end Complexity
