import ThreeXors.Background.Garbling.DescriptionWithHiddenInputs
import ThreeXors.Background.Garbling.PolynomialTimeGarbling
import Foundations.Notions.Obfuscation
import Foundations.PolyTime.Bits.Renaming
import Foundations.PolyTime.Bits.Resize
import Foundations.PolyTime.Bridge.Regime

/-! # From polynomial-time maps to descriptions and programmable circuits

A polynomial-time map has circuits that can be written in polynomial time (Lemma 12.51). So its first argument can be
written by a projection into a description, as in Lemma 12.11(b) (`exists_hardwiring`), or into the truth tables of a
programmable circuit, as in Lemma 12.38 (`exists_uNet`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.Garble

open Unif

variable {α : Type} {e : α → Unif.Tree} {D P Y X : α → Type}
  [∀ a, Bits (D a)] [∀ a, Coded (D a)] [∀ a, Coded (Idx (D a))] [∀ a, AddCommGroup (D a)] [∀ a, LinearBits (D a)]
  [∀ a, Bits (P a)] [∀ a, Coded (P a)] [∀ a, Coded (Idx (P a))] [∀ a, AddCommGroup (P a)] [∀ a, LinearBits (P a)]
  [∀ a, Bits (Y a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))] [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)]
  [∀ a, Coded (X a)] {l a b g w : α → ℕ}

/-- Let f be a polynomial-time map of two arguments. For every size s above a polynomial bound c, a computable
projection `code` turns x into a description of f(x, ·). The outputs are padded to s bits by `pad`, and `cut` undoes the
padding. -/
theorem exists_hardwiring {f : ∀ a, D a → V (l a) → Y a} (hD : PSpace e D) (hY : PSpace e Y) (hl : PTime e l)
    (hf : PTime (ext e fun a => D a × V (l a)) fun p => f p.1 p.2.1 p.2.2) :
    ∃ c, PBound e c ∧ ∀ {α' : Type} {e' : α' → Unif.Tree} (φ : α' → α) (_ : PTree e' fun a => e (φ a)) {s : α' → ℕ}
      (_ : PTime e' s), ∃ (code : ∀ a, D (φ a) → V (4 * (l (φ a) + s a + s a) ^ 2)) (pad : ∀ a, Y (φ a) → V (s a))
        (cut : ∀ a, V (s a) → Y (φ a)), UProj e' code ∧ (PTime (ext e' fun a => V (s a)) fun p => cut p.1 p.2) ∧
        ∀ a, 1 ≤ l (φ a) → c (φ a) ≤ s a → (∀ y, cut a (pad a y) = y) ∧
          ∀ x z, Notions.Description.run (n := l (φ a)) (s := s a) (m := s a) (code a x) z = pad a (f (φ a) x z) := by
  -- Number the bits of the two spaces. The resulting map on strings has a computable list of gates.
  obtain ⟨δ, hδ, hδ', -⟩ := hD.idx.exists_isRenaming
  obtain ⟨η, hη⟩ := hY.exists_uRenaming fun _ => rfl
  have hN := PTime.len hD.idx
  have hm := PTime.len hY.idx
  have hidden : PTime (ext e fun a => Fin (len (D a)) ⊕ Fin (l a) → F2) fun p => (δ p.1).symm fun r => p.2 (.inl r) :=
    (hδ'.pull _ ptree_ext).eval (by ptime) (hD.pull _ ptree_ext) (by ptime)
  obtain ⟨t, C, hC, run⟩ := PTime.exists_uGates
    (f := fun a (v : Fin (len (D a)) ⊕ Fin (l a) → F2) =>
      η a (f a ((δ a).symm fun r => v (.inl r)) fun i => v (.inr i)))
    (hη.ptime (PTime.substAlong (f := fun a (p : D a × V (l a)) => f a p.1 p.2) hf _ ptree_ext
      (hidden.pair (by ptime)))) (by ptime) (by ptime)
  refine ⟨fun a => len (D a) + t a + len (Y a), (hN.pbound.add hC.size.pbound).add hm.pbound,
    fun {α' e'} φ hφ s hs => ?_⟩
  -- Place the gates on the universal topology, and pad the output with zeros.
  obtain ⟨π, hπ, describe⟩ := (hC.pull φ hφ).exists_description (hN.pull φ hφ) (hl.pull φ hφ) (hm.pull φ hφ) hs hs
  have write : UProj e' fun a (v : V (len (D (φ a)))) r => (π a r).elim id v :=
    ⟨fun a j => (π a j.1).elim .inr fun r => .inl ⟨r, ()⟩, by ptime, fun a v j => by
      change (π a j.1).elim id v = _
      dsimp only
      cases π a j.1 <;> rfl⟩
  refine ⟨fun a x r => (π a r).elim id (δ _ x), fun a y => resize _ _ (η _ y), fun a v => (η _).symm (resize _ _ v),
    write.comp (hδ.pull φ hφ), (hη.pull φ hφ).symm.ptime (.resize_apply (hm.pull φ hφ).weaken .var),
    fun a one (le : len (D (φ a)) + t (φ a) + len (Y (φ a)) ≤ s a) =>
      ⟨fun y => by simp [resize_resize (show len (Y (φ a)) ≤ s a by omega)], fun x z => ?_⟩⟩
  simpa [run] using describe a one (by omega) (δ _ x) z

omit [∀ a, AddCommGroup (Y a)] [∀ a, LinearBits (Y a)] in
/-- A polynomial-time map of a hidden and a public argument is computed by a programmable circuit that is computable in
polynomial time. The public argument must have two different bits i₀ and i₁. -/
theorem exists_uNet {f : ∀ a, D a → P a → Y a} (hD : PSpace e D) (hP : PSpace e P) (hY : PSpace e Y)
    (hf : PTime (ext e fun a => D a × P a) fun p => f p.1 p.2.1 p.2.2) {i₀ i₁ : ∀ a, Idx (P a)} (h₀ : PTime e i₀)
    (h₁ : PTime e i₁) (ne : ∀ a, i₀ a ≠ i₁ a) :
    ∃ (Γ : α → Type) (_ : ∀ a, Coded (Γ a)) (_ : ∀ a, Fintype (Γ a))
      (N : ∀ a, Net (Idx (D a)) (Idx (P a)) (Γ a) (Idx (Y a))), Listed e Γ ∧ UNet e N ∧
      ∀ a, ∃ F, (N a).Computes F ∧ ∀ x p, F (bits x) (bits p) = bits (f a x p) := by
  classical
  have idxD := hD.idx
  have idxP := hP.idx
  have idxY := hY.idx
  have args : PTime (ext e fun a => Idx (D a) ⊕ Idx (P a) → F2) fun p =>
      ((bitsEquiv (D p.1)).symm fun r => p.2 (.inl r), (bitsEquiv (P p.1)).symm fun i => p.2 (.inr i)) :=
    .pair (.bitsEquiv_symm (hD.pull _ ptree_ext) (by ptime)) (.bitsEquiv_symm (hP.pull _ ptree_ext) (by ptime))
  -- Write a circuit for the map on bits, and turn it into a programmable circuit.
  obtain ⟨s, C, hC, run⟩ := PTime.exists_uGates
    (f := fun a (v : Idx (D a) ⊕ Idx (P a) → F2) =>
      bits (f a ((bitsEquiv (D a)).symm fun r => v (.inl r)) ((bitsEquiv (P a)).symm fun i => v (.inr i))))
    (.bits (hY.read.pull _ ptree_ext) (idxY.pull _ ptree_ext)
      (PTime.substAlong (f := fun a (p : D a × P a) => f a p.1 p.2) hf _ ptree_ext args)) (idxD.sum idxP) idxY
  refine ⟨fun a => Idx (D a) ⊕ Fin (s a) ⊕ Idx (Y a), inferInstance, inferInstance, fun a => (C a).net (i₀ a) (i₁ a),
    idxD.sum ((Listed.fin hC.size).sum idxY), uNet_net hC h₀ h₁,
    fun a => ⟨_, (C a).computes_net _ _ (ne a), fun x p => ?_⟩⟩
  rw [run]
  exact congrArg bits (congrArg₂ (f a) ((bitsEquiv _).symm_apply_apply x) ((bitsEquiv _).symm_apply_apply p))

/-- A circuit whose inputs are a projection π of a hidden string is computed by a programmable circuit whose gates are
all the strings of w bits, if there are enough of these. Its two public inputs are ignored. -/
theorem exists_uNet_binary {C : ∀ x, Gates (Fin (a x)) (Fin (b x)) (g x)} (hC : UGates e C) (ha : PTime e a)
    (hb : PTime e b) (hw : PTime e w) (few : PBound e fun x => 2 ^ w x) {π : ∀ x, Fin (a x) → F2 ⊕ X x}
    (hπ : PTime (ext e fun x => Fin (a x)) fun p => π p.1 p.2) :
    ∃ N : ∀ x, Net (X x) F2 (V (w x)) (Fin (b x)), UNet e N ∧
      ∀ x, a x + g x + b x ≤ 2 ^ w x → (N x).Computes fun z _ => (C x).run fun r => (π x r).elim id z := by
  have hg := hC.size
  let number (x) (j : Fin (a x) ⊕ Fin (g x) ⊕ Fin (b x)) : Fin (a x + (g x + b x)) :=
    finSumFinEquiv (j.map id finSumFinEquiv)
  let node (x) (n : Fin (a x + (g x + b x))) : Fin (a x) ⊕ Fin (g x) ⊕ Fin (b x) :=
    (finSumFinEquiv.symm n).map id finSumFinEquiv.symm
  refine ⟨fun x => ((((C x).rename .inl id).net 0 1).comap (π x)).rename (fun j => bin (w x) (number x j))
    (fun v => if h : num v < a x + (g x + b x) then some (node x ⟨_, h⟩) else none) 0 1, ?_, fun x le => ?_⟩
  · refine ((uNet_net (hC.rename (by ptime)) (.const 0) (.const 1)).comap hπ).rename ?_ ?_ (.const 0) (.const 1) <;>
      simp only [number, node, Sum.map, Function.comp_def, id] <;> ptime
  · have computes := (((C x).rename .inl id).computes_net (0 : F2) 1 zero_ne_one).comap (π x)
    simp only [Gates.run_rename, Sum.elim_inl, id] at computes
    refine computes.rename (fun j v => ⟨fun h => ?_, ?_⟩) zero_ne_one
    · split_ifs at h with lt
      cases h
      simp [number, node, Sum.map_map]
    · rintro rfl
      have value : num (bin (w x) (number x j)) = number x j := num_bin (by omega)
      simp [value, number, node, Sum.map_map]

end Pke.Garble
