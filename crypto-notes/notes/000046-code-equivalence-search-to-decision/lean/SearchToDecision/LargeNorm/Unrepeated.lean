import SearchToDecision.LargeNorm.Chain
import SearchToDecision.LargeNorm.PowerSaving

/-!
# The moments with an unrepeated column are negligible

A chain of cutoffs improves the small saving in these moments to any power of `N`. Up to monomial maps there are only a constant
number of lists, so one chain serves for all of them. This completes part (d) of the proof of Lemma 11.12.
-/

noncomputable section
namespace SearchToDecision
open Complexity Filter Matrix MonomialMap
open Fintype (card)

section
variable {F E ρ ι : Type} [Field F] [Fintype E] [Fintype ι] [DecidableEq ι] {B : Finset ι} {n : ℕ}

/-- A monomial map takes the list to one on the given columns `C`. -/
theorem IsUnrepeated.exists_move {π : Fin n → Index F E ι} (unrepeated : IsUnrepeated B π) {C : Finset ι} (outside : C ⊆ Bᶜ)
    (size : n * card E ≤ C.card) : ∃ g ∈ fixing F B, IsUnrepeated B (g • π) ∧ ∀ j i, (g • π j i).1 ∈ C := by
  obtain ⟨valid, j, i, alone⟩ := unrepeated
  obtain ⟨into⟩ : Nonempty (listColumns π ↪ C) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (card_listColumns_le π).trans size)
  have unmarked (c : listColumns π) : c.1 ∉ B := by
    obtain ⟨j, used⟩ := mem_listColumns.1 c.2
    obtain ⟨i, -, same⟩ := Finset.mem_image.1 used
    exact same ▸ (valid j).unmarked i
  obtain ⟨g, hg, moves⟩ := Index.exists_smul_eq (F := F) (B := B)
    (ν := fun c : listColumns π => (c.1, 1)) (ν' := fun c => ((into c).1, 1))
    ⟨Subtype.val_injective, unmarked⟩
    ⟨Subtype.val_injective.comp into.injective, fun c => Finset.mem_compl.1 (outside (into c).2)⟩
  refine ⟨g, hg, ⟨fun j => (valid j).smul hg, j, i, fun j' ne mem => ?_⟩, fun j i => ?_⟩
  · obtain ⟨i', -, same⟩ := Finset.mem_image.1 mem
    exact alone j' ne (g.perm.injective same ▸ (π j').mem_columns i')
  · have same := congrArg Prod.fst (congrFun moves ⟨_, mem_listColumns.2 ⟨j, (π j).mem_columns i⟩⟩)
    exact (congrArg (· ∈ C) same).mpr (Subtype.prop _)

variable [Fintype F] [Bits F] [Fintype ρ] [DecidableEq ρ] {M : Machine F} {s : ℝ}

/-- The mean `Ψ` of the squared moments of these lists, on the columns `C`, bounds each of them, and is bounded by the largest. -/
theorem Machine.Family.exists_majorant [Nonempty E] {Θ : Index F E ι → AuxFn F E ρ ι} (hΘ : M.Family Θ B s) {C : Finset ι}
    (outside : C ⊆ Bᶜ) (size : C.card = 4 * card E) :
    ∃ Ψ : Matrix ρ ι F → ℝ, M.Invariant Ψ (B ∪ C) (8 * s + 10) ∧ (∀ Y, 0 ≤ Ψ Y) ∧
      (∀ Y z, 0 ≤ z → z < sym B Ψ Y → ∃ π : Fin 4 → _, IsUnrepeated B π ∧ z < sym B (fun Z => jointMoment Θ π Z ^ 2) Y) ∧
      ∀ π : Fin 4 → _, IsUnrepeated B π →
        ∃ g ∈ fixing F B, ∀ Y, jointMoment Θ π (Y * g.matrix) ^ 2 ≤ (((4 * card E * Nat.card Fˣ) ^ card E) ^ 4 : ℕ) * Ψ Y := by
  classical
  have : Nonempty C := (Finset.card_pos.1 (size ▸ Nat.mul_pos four_pos Fintype.card_pos)).to_subtype
  let list (p : Fin 4 → E → C × Fˣ) : Fin 4 → Index F E ι := fun j i => ((p j i).1.1, (p j i).2)
  let term (p) (Y : Matrix ρ ι F) : ℝ := (if IsUnrepeated B (list p) then 1 else 0) * jointMoment Θ (list p) Y ^ 2
  have term0 (p Y) : 0 ≤ term p Y := mul_nonneg (by split <;> simp) (sq_nonneg _)
  refine ⟨fun Y => 𝔼 p, term p Y, .ex _ fun p => ?_, fun Y => Law.ex_nonneg _ _ (term0 · Y),
    fun Y z z0 large => ?_, fun π unrepeated => ?_⟩
  · have moment := (hΘ.invariant (list p)).mark (B := B ∪ C) (Finset.union_subset_union_right fun c hc => by
      obtain ⟨j, used⟩ := mem_listColumns.1 hc
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 used
      exact (p j i).1.2)
    exact (((moment.mul moment).congr fun _ => sq _).const_mul (by split <;> simp)).mono (by push_cast; linarith)
  · rw [sym, Law.ex_comm] at large
    obtain ⟨p, hp⟩ := Law.exists_ex_le (unif _) fun p => 𝔼 g : fixing F B, term p (Y * g.1.matrix)
    replace large := large.trans_le hp
    by_cases unrepeated : IsUnrepeated B (list p)
    · exact ⟨_, unrepeated, by simpa only [term, unrepeated, ite_true, one_mul, sym] using large⟩
    · simp only [term, unrepeated, ite_false, zero_mul, Law.ex_const] at large
      exact absurd z0 (not_le.2 large)
  · obtain ⟨g, hg, moved, within⟩ := unrepeated.exists_move outside size.ge
    refine ⟨g, hg, fun Y => ?_⟩
    let p : Fin 4 → E → C × Fˣ := fun j i => (⟨_, within j i⟩, (g • π j i).2)
    calc jointMoment Θ π (Y * g.matrix) ^ 2 = term p Y := by
          rw [hΘ.jointMoment_monomial hg]
          exact ((congrArg (· * _) (ite_eq_left moved)).trans (one_mul _)).symm
      _ ≤ ∑ p, term p Y := Finset.single_le_sum (f := (term · Y)) (fun p _ => term0 p Y) (Finset.mem_univ p)
      _ = _ := by rw [sum_eq_card_mul_ex_unif]; simp [size]

end

variable (F : Type) [Field F] [Fintype F] [Bits F] (A : ℕ) (E : Type) [Fintype E]

/-- **Lemma 11.12(d).** After a chain of cutoffs, a fixed power of each of these moments is below any given inverse power of
`N`. -/
theorem unrepeated_negligible [Nonempty E] (hq : 4 ≤ card F) (α : Fˣ) (x : ℕ) : ∃ j, ∃ β > 0, ∀ (h : ℕ) (γ : ℝ), 0 < γ → ∃ c : ℕ,
    ∀ᶠ X in hard F A, ∀ (u : X.Mat → ℝ) (B : Finset X.Col), X.Invariant u B (X.s + 1) → B.card ≤ h →
      ∃ ζs : List (X.Mat → ℝ), ζs.length = j ∧ (∀ ζ ∈ ζs, X.IsCutoff ζ B (X.N ^ c * X.s) (2 * γ)) ∧
        ∀ π : Fin 4 → Index F E X.Col, IsUnrepeated B π →
          𝔼 Y, cutOff 4 (jointMoment (signedTerm α (T 1 u)) π) ζs Y ^ (2 * β) ≤ 1 / X.N ^ x := by
  obtain ⟨b, small⟩ := unrepeated_small F A E hq α (a := 101) (by omega)
  obtain ⟨β, pos, chain⟩ := cutoff_chain F A hq (b * (x + 1))
  refine ⟨b * (x + 1), β, pos, fun h γ hγ => ?_⟩
  obtain ⟨c, V₀, chain⟩ := chain (h + 4 * card E) 1 γ hγ
  let lists : ℕ := ((4 * card E * Nat.card Fˣ) ^ card E) ^ 4
  refine ⟨c, ?_⟩
  filter_upwards [chain, small h V₀ γ hγ, of_large (large_one_le_s F A), of_large (large_fits F A (card E)),
    of_large (large_le_length F A 100), of_large (large_le_length F A ((lists : ℝ) ^ β)),
    of_large (large_length F A (eventually_ge_atTop (h + 4 * card E)))]
    with X chain ⟨V, hV, lower, upper, small⟩ s1 fits N100 long room u B hu few
  have := fits E (by omega)
  obtain ⟨C, outside, size⟩ := Finset.exists_subset_card_eq (s := Bᶜ) (n := 4 * card E)
    (by rw [Finset.card_compl]; show _ ≤ X.N - _; omega)
  obtain ⟨Ψ, hΨ, Ψ0, largest, majorant⟩ := ((hu.T 1).family (E := E) α).exists_majorant outside size
  obtain ⟨ζs, a, length, cutoffs, below, mean, -⟩ := chain V Ψ B (B ∪ C) hV lower Finset.subset_union_left
    ((Finset.card_union_le _ _).trans (by omega)) (hΨ.mono (by grw [← N100]; linarith)) Ψ0
    ((Law.pr_mono _ fun Y => largest Y _ (by positivity)).trans (small u B hu few))
  refine ⟨ζs, length, cutoffs, fun π unrepeated => ?_⟩
  obtain ⟨g, hg, le⟩ := majorant π unrepeated
  calc _ ≤ (lists : ℝ) ^ β * 𝔼 Y, a Y := by
        rw [← mean_mul_unit g.isUnit_matrix, ← Law.ex_const_mul]
        refine Law.ex_mono _ fun Y => ?_
        grw [← cutOff_monomial cutoffs 4 hg, pow_mul, sq_cutOff_le cutoffs four_ne_zero le Y, mul_pow (lists : ℝ), below Y]
    _ ≤ X.N * (1 / (X.N : ℝ) ^ (x + 1)) := by grw [mean, long, pow_mul, ← show (X.N : ℝ) ≤ V ^ b from mod_cast upper]
    _ = _ := by field

end SearchToDecision
