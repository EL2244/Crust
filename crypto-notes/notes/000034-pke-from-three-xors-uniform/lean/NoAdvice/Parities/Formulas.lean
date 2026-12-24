import NoAdvice.Method.Fair
import NoAdvice.Objects.Notions

/-! # Shallow formulas

The weak pseudorandom function is a formula of constant depth, with wide sums and products of two factors. An algorithm
can write such a formula both as a quadratic circuit and as a branching program. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 1024
namespace NoAdvice
open Pke Unif Finset

variable {α : Type} {e : α → Unif.Tree} {X ι : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Coded (ι a)]
  [∀ a, Fintype (ι a)] {Z S : α → ℕ} {D D' : ℕ} {f g : ∀ a, X a → F2}

open Classical in
/-- The coefficients of a quadratic polynomial after its variables have been renamed. -/
def renamed {I W : Type} [Fintype I] (name : I → W) (c : Option I → Option I → F2) (u v : Option W) : F2 :=
  ∑ q : Option I × Option I, if (q.1.map name, q.2.map name) = (u, v) then c q.1 q.2 else 0

theorem sum_renamed {I W : Type} [Fintype I] [Fintype W] (name : I → W) (c : Option I → Option I → F2) (x : W → F2) :
    ∑ u, ∑ v, renamed name c u v * (u.elim 1 x * v.elim 1 x) =
      ∑ i, ∑ j, c i j * ((i.elim 1 fun i => x (name i)) * j.elim 1 fun j => x (name j)) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  simp only [renamed, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ⟨i, j⟩ _ => (sum_eq_single_of_mem (i.map name, j.map name) (mem_univ _)
    fun _ _ ne => by rw [ite_eq_right ne.symm, zero_mul]).trans ?_
  rw [ite_eq_left rfl]
  cases i <;> cases j <;> rfl

theorem ptime_renamed {W : α → Type} [∀ a, Coded (W a)] [∀ a, Finite (W a)] {name : ∀ a, ι a → W a}
    {c : ∀ a, Option (ι a) → Option (ι a) → F2} (hW : Listed e W) (hname : PTime e name) (hc : PTime e c) :
    PTime e fun a => renamed (name a) (c a) := by
  have := hname.listed
  unfold renamed
  ptime

/-- Circuits are put side by side, with one quadratic gate on top. -/
theorem UTower.gate {f : ∀ a, ι a → X a → F2} (h : UTower (ext e ι) (fun p => f p.1 p.2) (fun _ => D) fun p => S p.1)
    (c : ∀ a, Option (ι a) → Option (ι a) → F2) (hc : PTime e c) (hι : Listed e ι) (hX : Listed e fun a => Idx (X a)) :
    UTower e (fun a x => ∑ i, ∑ j, c a i j * (i.elim 1 (f a · x) * j.elim 1 (f a · x))) (fun _ => D + 1)
      fun a => Fintype.card (ι a) * S a + 1 := by
  obtain ⟨W, _, _, base, gates, out, hW, hbase, hgates, hout, computes⟩ := h
  have wires : Listed e fun a => Σ i, W ⟨a, i⟩ := hι.sigma hW
  let base' (a x) (w : Option (Σ i, W ⟨a, i⟩)) : F2 := w.elim 0 fun w => base ⟨a, w.1⟩ x w.2
  let gates' (a d) (w : Option (Σ i, W ⟨a, i⟩)) :=
    w.elim (renamed (fun i => some (⟨i, out ⟨a, i⟩⟩ : Σ i, W ⟨a, i⟩)) (c a))
      fun w => renamed (fun v => some ⟨w.1, v⟩) (gates ⟨a, w.1⟩ d w.2)
  have hbase' : UAffine e base' := by
    have old := (UAffine.app _ _ (hbase.pull (e' := ext (ext e ι) W) _ ptree_ext) PTime.var).pull
      (e' := ext (ext e fun a => Option (Σ i, W ⟨a, i⟩)) fun p => Σ i, W ⟨p.1, i⟩) (fun q => ⟨⟨q.1.1, q.2.1⟩, q.2.2⟩)
      ((PTree.self.fst.fst.node PTree.self.snd.fst).node PTree.self.snd.snd)
    exact .lam (UAffine.optionElim (e := ext e fun a => Option (Σ i, W ⟨a, i⟩)) (X := fun p => X p.1)
      (f := fun _ _ => 0) (g := fun p (w : Σ i, W ⟨p.1, i⟩) x => base ⟨p.1, w.1⟩ x w.2)
      (PTime.var (e := e) (ι := fun a => Option (Σ i, W ⟨a, i⟩))) (by ptime) old)
  have hgates' : PTime (ext e fun _ => ℕ) fun p => gates' p.1 p.2 := by
    have outs : PTime e fun a i => some (⟨i, out ⟨a, i⟩⟩ : Σ i, W ⟨a, i⟩) := .lam hι
      (PTime.some (show PTime (ext e ι) fun p => (⟨p.2, out p⟩ : Σ i, W ⟨p.1, i⟩) from PTree.self.snd.node hout))
    have names : PTime (ext e ι) fun p v => some (⟨p.2, v⟩ : Σ i, W ⟨p.1, i⟩) :=
      .lam hW (PTime.some (show PTime (ext (ext e ι) W) fun q => (⟨q.1.2, q.2⟩ : Σ i, W ⟨q.1.1, i⟩) from
        PTree.self.fst.snd.node PTree.self.snd))
    have old := (ptime_renamed (e := ext (ext (ext e ι) fun _ => ℕ) fun q => W q.1) wires.option.weaken.weaken.weaken
      names.weaken.weaken hgates.unlam).pull
      (e' := ext (ext (ext e fun _ => ℕ) fun p => Option (Σ i, W ⟨p.1, i⟩)) fun q => Σ i, W ⟨q.1.1, i⟩)
      (fun s => ⟨⟨⟨s.1.1.1, s.2.1⟩, s.1.1.2⟩, s.2.2⟩)
      (((PTree.self.fst.fst.fst.node PTree.self.snd.fst).node PTree.self.fst.fst.snd).node PTree.self.snd.snd)
    exact .lam wires.option.weaken (PTime.optionElim (o := fun q : Σ p : Σ _ : α, ℕ, Option (Σ i, W ⟨p.1, i⟩) => q.2)
      PTime.var (ptime_renamed wires.option outs hc).weaken.weaken (by exact old))
  refine ⟨fun a => Option (Σ i, W ⟨a, i⟩), inferInstance, inferInstance, base', gates', fun _ => none, wires.option,
    hbase', hgates', .none, fun a => ⟨?_, fun x => ?_⟩⟩
  · rw [Fintype.card_option, Fintype.card_sigma]
    exact Nat.succ_le_succ ((sum_le_sum fun i _ => (computes ⟨a, i⟩).1).trans (by simp))
  have inner (d i w) :
      towerWires (gates' a) (base' a x) d (some ⟨i, w⟩) = towerWires (gates ⟨a, i⟩) (base ⟨a, i⟩ x) d w := by
    induction d generalizing w with
    | zero => rfl
    | succ d ih => exact (sum_renamed ..).trans (by simp only [ih]; rfl)
  exact (sum_renamed ..).trans (by simp only [inner, fun i => (computes ⟨a, i⟩).2 x])

/-- A formula for f, of depth D and with fewer than Z terms in a sum, is written in both forms. -/
def Formula (e : α → Unif.Tree) (Z : α → ℕ) (D : ℕ) (f : ∀ a, X a → F2) : Prop :=
  UTower e f (fun _ => D) (fun a => Z a ^ D) ∧ UProg e f fun a => Z a ^ D

namespace Formula

theorem of_le (tower : UTower e g (fun _ => D) S) (le : ∀ a, S a ≤ Z a ^ D) (eq : ∀ a x, g a x = f a x)
    (program : UProg e f S) : Formula e Z D f :=
  let ⟨W, i, j, base, c, out, hW, hbase, hc, hout, computes⟩ := tower
  ⟨⟨W, i, j, base, c, out, hW, hbase, hc, hout,
    fun a => ⟨(computes a).1.trans (le a), fun x => ((computes a).2 x).trans (eq a x)⟩⟩, program.mono le⟩

theorem congr (h : Formula e Z D f) (eq : ∀ a x, g a x = f a x) : Formula e Z D g := (funext₂ eq : g = f) ▸ h

theorem affine (h : UAffine e f) : Formula e Z 0 f :=
  have := h.uProg.listed
  ⟨⟨fun _ => Unit, inferInstance, inferInstance, fun a x _ => f a x, fun _ _ _ _ _ => 0, fun _ => (), .const _,
    by ptime, by ptime, .const (), fun _ => ⟨by simp, fun _ => rfl⟩⟩, h.uProg⟩

theorem size_le {k Z : ℕ} (lt : k < Z) (D : ℕ) : k * Z ^ D + 1 ≤ Z ^ (D + 1) :=
  (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (by omega))).trans_eq (pow_succ' ..).symm

theorem sum {f : ∀ a, ι a → X a → F2} (h : Formula (ext e ι) (fun p => Z p.1) D fun p => f p.1 p.2) (hι : Listed e ι)
    (hX : Listed e fun a => Idx (X a)) (few : ∀ a, Fintype.card (ι a) < Z a) :
    Formula e Z (D + 1) fun a x => ∑ i, f a i x := by
  classical
  exact of_le
    (UTower.gate (S := fun a => Z a ^ D) h.1 (fun _ i j => if i ≠ none ∧ j = none then 1 else 0) (by ptime) hι hX)
    (fun a => size_le (few a) D) (by simp [Fintype.sum_option]) (UProg.sum_univ (S := fun a => Z a ^ D) hX hι h.2)

theorem pull {α' : Type} {e' : α' → Unif.Tree} (h : Formula e Z D f) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Formula e' (fun a => Z (φ a)) D fun a => f (φ a) :=
  let ⟨W, _, _, base, c, out, hW, hbase, hc, hout, computes⟩ := h.1
  ⟨⟨fun a => W (φ a), inferInstance, inferInstance, fun a => base (φ a), fun a => c (φ a), fun a => out (φ a),
    hW.pull φ hφ, hbase.pull φ hφ, hc.pull (fun p : Σ _ : α', ℕ => ⟨φ p.1, p.2⟩) (hφ.ext_map fun _ => ℕ),
    hout.pull φ hφ, fun _ => computes _⟩, h.2.pull φ hφ⟩

theorem mono (h : Formula e Z D f) (wide : ∀ a, 1 < Z a) (le : D ≤ D') : Formula e Z D' f := by
  induction le with
  | refl => exact h
  | step _ ih =>
    exact (sum (f := fun a (_ : Unit) => f a) (ih.pull _ ptree_ext) (.const _) h.2.listed (by simpa using wide)).congr
      (by simp)

theorem prod_two {f : ∀ a, Fin 2 → X a → F2} (h : Formula (ext e fun _ => Fin 2) (fun p => Z p.1) D fun p => f p.1 p.2)
    (hX : Listed e fun a => Idx (X a)) (wide : ∀ a, 2 < Z a) : Formula e Z (D + 1) fun a x => ∏ i, f a i x :=
  of_le (UTower.gate (S := fun a => Z a ^ D) h.1 (fun _ i j => if i = some 0 ∧ j = some 1 then 1 else 0) (.const _)
    (.const _) hX)
    (fun a => size_le (by simpa using wide a) D) (by simp [Fintype.sum_option, Fin.sum_univ_two, Fin.prod_univ_two])
    ((UProg.prod_univ (S := fun a => Z a ^ D) hX (.const _) h.2).mono fun _ => Nat.le_succ _)

/-- Repeating a factor does not change a product of bits. -/
theorem prod_of_surjective {I K : Type} [Fintype I] [Fintype K] (π : I → K) (onto : Function.Surjective π)
    (x : K → F2) : ∏ k, x k = ∏ i, x (π i) := by
  by_cases all : ∀ k, x k = 1
  · simp [all]
  obtain ⟨k, ne⟩ := not_forall.1 all
  obtain ⟨i, rfl⟩ := onto k
  have zero := (F2.eq_zero_or_one _).resolve_right ne
  rw [prod_eq_zero (mem_univ (π i)) zero, prod_eq_zero (f := fun i => x (π i)) (mem_univ i) zero]

/-- A product of at most 2^κ bits takes κ levels. -/
theorem prod {K : Type} [Coded K] [Fintype K] [Nonempty K] {f : ∀ a, K → X a → F2} (κ : ℕ)
    (few : Fintype.card K ≤ 2 ^ κ) (h : Formula (ext e fun _ => K) (fun p => Z p.1) D fun p => f p.1 p.2)
    (hX : Listed e fun a => Idx (X a)) (wide : ∀ a, 2 < Z a) : Formula e Z (D + κ) fun a x => ∏ i, f a i x := by
  have tree (κ : ℕ) :
      Formula (ext e fun _ => (Fin κ → Fin 2) → K) (fun p => Z p.1) (D + κ) fun p x => ∏ w, f p.1 (p.2 w) x := by
    induction κ with
    | zero =>
      exact (h.pull (fun p : Σ _ : α, (Fin 0 → Fin 2) → K => ⟨p.1, p.2 fun _ => 0⟩) (by ptree)).congr fun _ _ =>
        prod_eq_single_of_mem _ (mem_univ _) fun _ _ ne => (ne (funext nofun)).elim
    | succ κ ih =>
      refine (prod_two (f := fun (p : Σ _ : α, (Fin (κ + 1) → Fin 2) → K) i x => ∏ w, f p.1 (p.2 (Fin.cons i w)) x)
        (ih.pull (fun q : Σ _ : Σ _ : α, (Fin (κ + 1) → Fin 2) → K, Fin 2 => ⟨q.1.1, fun w => q.1.2 (Fin.cons q.2 w)⟩)
          (by ptree)) hX.weaken fun p => wide p.1).congr fun p x => ?_
      rw [← Fintype.prod_prod_type']
      exact prod_of_surjective (fun q : Fin 2 × (Fin κ → Fin 2) => (Fin.cons q.1 q.2 : Fin (κ + 1) → Fin 2))
        (fun w => ⟨(w 0, Fin.tail w), Fin.cons_self_tail w⟩) fun w => f p.1 (p.2 w) x
  obtain ⟨leaf⟩ : Nonempty (K ↪ (Fin κ → Fin 2)) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  exact ((tree κ).pull (fun a => ⟨a, Function.invFun leaf⟩) (PTree.self.node (PTime.const _))).congr fun a x =>
    prod_of_surjective _ (Function.leftInverse_invFun leaf.injective).surjective _

end Formula
end NoAdvice
