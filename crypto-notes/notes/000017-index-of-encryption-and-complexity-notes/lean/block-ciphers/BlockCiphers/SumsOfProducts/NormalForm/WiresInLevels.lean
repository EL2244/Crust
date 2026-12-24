import BlockCiphers.SumsOfProducts.NormalForm.LayeredWires
import BlockCiphers.SumsOfProducts.NormalForm.WindowsAsLinearMaps
import Foundations.PolyTime.Circuit.ClassW

/-! The wires of a circuit of class W that is computable in polynomial time are arranged in levels (`exists_wires`).
Level zero carries the constant one and the inputs, each gate lies on the level following its layer, and the output
is a sum of wires. -/

open scoped Classical

noncomputable section

namespace Pke.UNormalForm

open Pke.Unif Pke.NormalForm

universe u

variable {α : Type u} {e : α → Unif.Tree} {X₀ X Y C : α → Type} [∀ a, Coded (X₀ a)] [∀ a, Fintype (X₀ a)]
  [∀ a, DecidableEq (X₀ a)] [∀ a, Coded (X a)] [∀ a, Fintype (X a)]
  [∀ a, Coded (Y a)] [∀ a, Fintype (Y a)] {r : ℕ} {n m : α → ℕ}

/-- Level zero consists of the wires carrying the constant 1 and the inputs; the level of a gate is the one
following its layer; the output is a sum of wires. Each letter `x` sits at place `pr x` of some cell. -/
theorem exists_wires {f : ∀ a, (X a ⊕ Y a → F2) → F2} (hf : UW e f r n m) (hm : PTime e m)
    {ρ : ∀ a, C a → X₀ a → X a} {pr : ∀ a, X a → X₀ a} (hpr : PTime e pr) (cover : ∀ a x, ∃ c, ρ a c (pr a x) = x) :
    ∃ (Wi : α → Type) (_ : ∀ a, Coded (Wi a)) (_ : ∀ a, Fintype (Wi a)) (val : ∀ a, Wi a → (X a ⊕ Y a → F2) → F2)
      (lev : ∀ a, Wi a → ℕ) (T : ∀ a, Finset (Wi a)),
      UWires e m (fun a => cellLift (ρ a) (Y a)) val lev ∧ PTime e T ∧
      ∀ a, Fintype.card (Wi a) ≤ Fintype.card (X a) + Fintype.card (Y a) + 1 + r * n a ∧ (∀ i, lev a i ≤ r) ∧
        f a = ∑ i ∈ T a, val a i := by
  obtain ⟨G, _, _, lay, ins, φ, out, val, hI, hlay, hins, hφ, hout, h⟩ := hf
  have hG := hlay.listed
  have hout' : PTime e fun a => out a () := hout.pull (fun a => ⟨a, ()⟩) (PTime.const ()).ptree_ext
  let In (a) := Option (Idx (X a ⊕ Y a → F2))
  let lev (a) : In a ⊕ G a → ℕ := Sum.elim (fun _ => 0) fun g => (lay a g).val + 1
  refine ⟨fun a => In a ⊕ G a, inferInstance, inferInstance, fun a w x => wireVal (val a) x w, lev,
    fun a => Finset.univ.filter fun w => out a () w = 1,
    ⟨fun a => Sum.elim (fun o => o.bind fun i => i.1.getLeft?.map (pr a)) fun _ => none,
      fun a => Sum.elim (fun _ _ _ => 0) fun g k => (ins a g).getD k fun _ => 0,
      by unfold lev In; ptime, by unfold In; ptime, by unfold In; ptime, ?_, ?_, ?_,
      fun p y => p.1.2.elim (fun _ => 0) fun g => φ p.1.1 g ((List.ofFn y).take (ins p.1.1 g).length), ?_, ?_⟩,
    by unfold In; ptime, fun a => ⟨?_, ?_, funext fun x => ?_⟩⟩
  · have : PTime (ext (ext e fun a => In a ⊕ G a) fun p => X p.1 ⊕ Y p.1 → F2) fun p =>
        p.1.2.elim (fun o => o.elim 1 fun i => p.2 i.1) fun _ => (0 : F2) := by unfold In; ptime
    refine (this.pull (fun p : Σ p : {p : Σ a, In a ⊕ G a // lev p.1 p.2 = 0}, X p.1.1 ⊕ Y p.1.1 → F2 =>
      ⟨p.1.1, p.2⟩) .self).congr ?_
    rintro ⟨⟨⟨a, o | g⟩, zero⟩, x⟩
    exacts [rfl, nomatch zero]
  · rintro a ((_ | ⟨x | y, _⟩) | g) zero
    · exact further_le_cellLift (Submodule.subset_span ⟨none, rfl⟩)
    · obtain ⟨c, hc⟩ := cover a x
      have eq : letters (ρ a c) (Y a) (Pi.single (pr a x) 1) = fun z => z (.inl x) :=
        funext fun z => (single_one_dotProduct ..).trans (congrArg (z <| .inl ·) hc)
      have mem := letters_mem_cellLift (Y := Y a) (ρ := ρ a) c
        (Submodule.mem_span_singleton_self (Pi.single (pr a x) 1))
      rwa [eq] at mem
    · exact further_le_cellLift (Submodule.subset_span ⟨some ⟨y, ()⟩, rfl⟩)
    · exact nomatch zero
  · rintro a (o | g) k (o' | g') ne
    · exact absurd rfl ne
    · exact absurd rfl ne
    · exact Nat.succ_pos _
    · refine Nat.succ_lt_succ ((h a).2.2.1 g _ ?_ g' ne)
      by_contra notMem
      rcases lt_or_ge k.1 (ins a g).length with lt | ge
      · exact notMem (by simp [lt])
      · exact ne (by simp [ge])
  · unfold PEval In
    ptime
  · rintro ⟨⟨a, o | g⟩, ne⟩ x
    · exact absurd rfl ne
    · have fan := (h a).2.1 g
      refine ((h a).2.2.2.1 g x).trans (congrArg _ (List.ext_getElem (by simpa using fan) fun k hk _ => ?_))
      rw [List.length_map] at hk
      simp [xorVal_eq_sum, hk, In]
  · have : Fintype.card (G a) ≤ r * n a := by
      simpa [mul_comm] using Finset.card_le_mul_card_image_of_maps_to (f := lay a) (s := .univ) (t := .univ)
        (by simp) (n a) fun l _ => (h a).1 l
    simp only [In, Fintype.card_sum, Fintype.card_option, card_idx, len_fun, len_F2]
    omega
  · rintro (o | g)
    exacts [Nat.zero_le r, (lay a g).2]
  · refine ((h a).2.2.2.2 x ()).trans ?_
    rw [xorVal_eq_sum, Finset.sum_apply, Finset.sum_filter]
    exact Finset.sum_congr rfl fun w _ => by rcases F2.eq_zero_or_one (out a () w) with h | h <;> simp [h]

end Pke.UNormalForm
