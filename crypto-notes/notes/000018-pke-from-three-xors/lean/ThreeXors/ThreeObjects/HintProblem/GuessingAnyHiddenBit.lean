import Mathlib
import ThreeXors.Background.Circuits.PlacementOnUniversalTopology
import Foundations.Bridge.Circuit
import Foundations.Prob.Predict

/-! # The hint problem is complete

Lemma 12.43(d). A solver for the hint problem guesses the first of n hidden bits, when the labels are computed by a
circuit whose description it is given. It can then guess any one of at most n hidden bits, for labels of n bits that any
small circuit computes from a parameter and the hidden bits. Neither size nor advantage is lost
(`Coord.Finds.of_hintSolved`). -/

open scoped Classical

noncomputable section

namespace Pke.Kdm
open Function

/-! ## Index sets -/

namespace Coord

/-- The index set ι, where every hidden bit has a label for both of its values. -/
abbrev two (ι : Type) [Fintype ι] : Coord := ⟨ι, fun _ => False⟩

/-- The disjoint union of two index sets. The main theorem does not need it. -/
abbrev sum (c c' : Coord) : Coord := ⟨c.X ⊕ c'.X, Sum.elim c.one c'.one⟩

/-- When no index is one-sided, `Coord.plant` is the planting of Definition 12.41. -/
theorem plant_two {ι P : Type} [Fintype ι] (G : ι → P) (x : ι → F2) (Z : ι → F2 → P) :
    (two ι).plant G x Z = plant₂ G x Z := by
  funext a b
  simp [plant, plant₂]

/-- The size and the error probability can be increased. -/
theorem Finds.mono {c : Coord} {O : Type} [Bits O] {D P : Type} [Bits D] [Bits P] [Finite P] [Nonempty P]
    {g : D → (c.X → F2) → c.X → P} {τ : (c.X → F2) → O} {S S' : ℕ} {η η' : ℝ}
    (h : c.Finds g τ S η) (hS : S ≤ S') (hη : η ≤ η') : c.Finds g τ S' η' :=
  let ⟨Ω, _, _, A, hA, errs⟩ := h
  ⟨Ω, inferInstance, inferInstance, A, fun ω => (hA ω).mono hS, fun d x => (errs d x).trans hη⟩

end Coord

/-! ## The reduction

The given hidden bits are placed among the n hidden bits of the hint problem by an injective map e. The function
`extend e x y` has the values of x at these places and those of y elsewhere. -/

/-- The labels g, with the label 0 for every added bit, are the output blocks of a description whose bits are constants
and bits of the parameter. -/
theorem exists_description_of_labels {n s T : ℕ} {I D : Type} [Fintype I] [Bits D] {g : D → (I → F2) → I → V n}
    (hg : HasCirc (fun p : D × _ => g p.1 p.2) T) (hs : T + len D ≤ s) (pos : 0 < n) {e : I → Fin n}
    (he : Injective e) :
    ∃ code : D → Notions.Description n s (n * n), IsProj code ∧
      ∀ d x (a l : Fin n), ((code d).run (extend e x 0)).nth (a * n + l) = extend e (g d x) 0 a l := by
  have input : IsProj fun p : D × V n => (p.1, fun a => p.2 (e a)) := by fun_prop
  have output : IsProj fun (G : I → V n) (o : Fin (n * n)) =>
      extend e G 0 (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o).2 :=
    .pi fun o => (IsProj.apply _).comp <| (IsProj.apply _).comp <| .extend e .id (.const _)
  obtain ⟨code, hcode, runs⟩ := placementStatement _ (output.comp_circ (hg.comp_proj input)) hs pos
  refine ⟨code, hcode, fun d x a l => ?_⟩
  rw [nth_finProd, runs]
  simp only [he.extend_apply, Equiv.symm_apply_apply]

/-- Two planted matrices, one for the given bits and one for the added bits, together make a planted matrix. -/
theorem extend_planted_matrices {I J P : Type} {e : I → J} (he : Injective e) (G : I → P) (G' : J → P) (x : I → F2)
    (x' : J → F2) (Y : I → F2 → P) (Y' : J → F2 → P) :
    extend e (plant₂ G x Y) (plant₂ G' x' Y') = plant₂ (extend e G G') (extend e x x') (extend e Y Y') := by
  funext a b
  by_cases given : ∃ i, e i = a
  · obtain ⟨i, rfl⟩ := given
    simp only [he.extend_apply, plant₂]
  · simp only [extend_apply' _ _ _ given, plant₂]

/-- **Lemma 12.43(d),** for labels of exactly n bits. Number the hidden bits so that the wanted bit j comes first, and
fill them up to n with bits whose value and selected label are 0. The description of the circuit for the labels consists
of constants and bits of the parameter, so the reduction needs no gates. -/
theorem Coord.Finds.of_hintSolved {n s Z T : ℕ} (h : Notions.HintSolved n s Z) {I D : Type} [Fintype I] [Bits D]
    {g : D → (I → F2) → I → Fin n → F2} (hg : HasCirc (fun p : D × _ => g p.1 p.2) T) (hI : Fintype.card I ≤ n)
    (hs : T + len D ≤ s) (j : I) : (Coord.two I).Finds g (· j) Z (1 / 2 - 1 / Z) := by
  obtain ⟨r, S, hS, solves⟩ := h
  have pos : 0 < n := (Fintype.card_pos_iff.2 ⟨j⟩).trans_le hI
  obtain ⟨e, he, front⟩ : ∃ e : I → Fin n, Injective e ∧ e j = ⟨0, pos⟩ := by
    obtain ⟨e⟩ : Nonempty (I ↪ Fin n) := Embedding.nonempty_of_card_le (by simpa using hI)
    exact ⟨_, (e.setValue j ⟨0, pos⟩).injective, e.setValue_eq ..⟩
  obtain ⟨code, hcode, blocks⟩ := exists_description_of_labels hg hs pos he
  let flat (Y : Fin n → F2 → V n) (q : Fin n × F2 × Fin n) : F2 := Y q.1 q.2.1 q.2.2
  have bijective : Bijective flat :=
    bijective_iff_has_inverse.2 ⟨fun z a b l => z (a, b, l), fun _ => rfl, fun _ => rfl⟩
  -- The coins are those of the solver and the unselected labels of the added bits.
  refine ⟨Fin (r + 1) × (Fin n → F2 → V n), inferInstance, inferInstance,
    fun ω p => S ω.1 (Sum.elim (code p.1) (flat (extend e p.2 (plant₂ 0 0 ω.2)))) (), fun ω => ?_, fun d x => ?_⟩
  · refine (IsProj.apply ()).comp_circ ((hasCircuit_iff.1 (hS ω.1)).comp_proj (.sumElim (hcode.comp IsProj.id.fst) ?_))
    exact .pi fun q => (IsProj.apply _).comp <| (IsProj.apply _).comp <| (IsProj.apply _).comp <|
      .extend e IsProj.id.snd (.const _)
  -- The solver is given the instance for the description `code d`, whose first hidden bit is x j.
  have uniform : (law fun p : (Fin (r + 1) × (Fin n → F2 → V n)) × (I → F2 → V n) =>
      (p.1.1, flat (extend e p.2 p.1.2))) = unif _ := by
    rw [← law_equiv (Equiv.prodAssoc ..).symm]
    exact law_pair_unif law_id fun _ => (law_comp (law_extend he) flat).trans (law_bijective bijective)
  have planted (Y U) : flat (extend e ((Coord.two I).plant (g d x) x Y) (plant₂ 0 0 U)) =
      Notions.planted ((code d).run (extend e x 0)) (extend e x 0) (flat (extend e Y U)) := by
    funext ⟨a, b, l⟩
    simp only [Notions.planted, blocks, Coord.plant_two, extend_planted_matrices he]
    exact apply_ite (fun y : V n => y l) ..
  have first : Notions.Bits.nth (extend e x 0) 0 = x j := by
    rw [nth_eq _ ⟨0, pos⟩ rfl, ← front, he.extend_apply]
  have succeeds := (Rat.cast_le (K := ℝ)).2 (solves (code d) (extend e x 0))
  rw [prob_eq, ← uniform, pr_law, first] at succeeds
  push_cast at succeeds
  simp only [ne_eq, Law.pr_not, planted]
  linarith

end Pke.Kdm
