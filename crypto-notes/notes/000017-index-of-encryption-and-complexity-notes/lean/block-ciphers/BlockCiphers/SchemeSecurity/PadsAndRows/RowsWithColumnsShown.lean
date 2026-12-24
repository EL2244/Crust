import ThreeXors.IndependentFactors.Rows.DistributionOfForms
import ThreeXors.IndependentFactors.Rows.HidingByRandomCombinations
import ThreeXors.IndependentFactors.ShallowCircuit.MonotonicityOfCarrying
import ThreeXors.ThreeObjects.HintProblem.GeneralizedHintProblem
import Foundations.Math.Sizes

/-! The rows built on the wires of a program are pseudorandom even when their columns are shown (`shown_wireRows`).
The proof uses pads and the hardness of the hint problem to hide a sample of the rows by random combinations of
uniform columns. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.IndependentFactors

open Pke.Keys

variable {X V R P I : Type} [Fintype X] [DecidableEq X] [Fintype V] [Bits R] [Bits P] [Finite P]
  [Nonempty P] [Fintype I] {T : PadTree X} {φ : R × (V → F2) → V → P} {v₀ : V} {w : Wiring (Item T V)}
  {D : Finset X} {S : w.Wire V → T.Node → Finset X} {idx Z s s' : ℕ} {ε : ℝ}

variable (I D S v₀) in
/-- Every column ranges over the space of the rows, and the coefficients lie on the windows of the wires. -/
private def columns : Columns (Table X) (I → Table X) (w.Wire V) where
  space := .pi Set.univ fun _ => Bl D
  coeff u := Bl ((wireRows T w D S).common (.inr u))
  range _ := .pi Set.univ fun _ => Bl D
  main := .inl (v₀, v₀)
  smul_mem _ _ ha _ hv i _ := Bl.mul (Bl.mono ha (subset_itemWin _)) (hv i trivial)
  range_main := rfl

/-- A sample of the rows is hidden by random combinations of uniform columns. -/
private theorem comb_columns (p : Pads T (fun _ : w.Wire V => D) S Unit I Z s ε)
    (carries : Carries φ (itemWin T D fun p => S (.inl p)) (·.1) w Z s ε) (hard : ¬Solved φ v₀ s ε)
    (two : 2 ≤ Z) (points : 2 ^ Fintype.card X ≤ Z) (rows : Fintype.card I ≤ Z)
    (wires : Fintype.card (w.Wire V) + 1 ≤ Z) (items : Fintype.card (Item T V) ≤ Z) (hs : s' + Z ^ 72 ≤ s) :
    (columns I v₀ D S).Comb (law (Print.sample p)) (Seed.none X).ind s'
      (2 * ε + 2 * (ε + Fintype.card (w.Wire V) * ε)) := by
  have table : len (Table X) ≤ Z := by simpa [len_fun] using points
  have wires' : Fintype.card (Option (w.Wire V)) ≤ Z := by rwa [Fintype.card_option]
  have wires'' : Fintype.card (w.Wire V) ≤ Z := by omega
  have gates : Fintype.card w.Gate ≤ Z := by rw [Fintype.card_sum] at wires''; omega
  have row : len (I → Table X) ≤ Z ^ 2 := by
    rw [len_fun]
    monomial_bound two
  have cols : len (w.Wire V → I → Table X) ≤ Z ^ 3 := by
    rw [len_fun]
    monomial_bound two
  have form : len (Form X (w.Wire V)) ≤ Z ^ 2 := by
    rw [len_fun]
    monomial_bound two
  have data : len ((w.Wire V → Table X) × w.Coef X V × (Item T V → F2 × F2 → Table X)) + 1 ≤ Z ^ 10 := by
    simp only [len_prod, len_fun (ι := w.Wire V), len_fun (ι := w.Gate), len_fun (ι := Item T V),
      len_fun (ι := Fin 2), len_fun (ι := F2 × F2), Fintype.card_fin, Fintype.card_prod F2, ZMod.card]
    monomial_bound two
  have forms : len (I → Form X (w.Wire V)) ≤ Z ^ 10 := by
    rw [len_fun]
    monomial_bound two
  have width : Width (Table X) (I → Table X) (w.Wire V) (Z ^ 5) :=
    (Nat.mul_le_mul_right _ wires).trans (by monomial_bound two)
  have room : 4 * Z ^ 5 + Z ^ 3 * (Z ^ 3 + 1) + (Z ^ 10) ^ 7 ≤ Z ^ 72 :=
    (Nat.add_le_add_right (by monomial_bound two : _ ≤ Z ^ 10) _).trans (by monomial_bound two)
  obtain ⟨Θ, _, _, ⟨E⟩⟩ := Carries.embedding (n := Z ^ 10) (s' := s' + 4 * Z ^ 5) (A := (Seed.none X).ind)
    (carries.mono (Nat.le_self_pow (by omega) Z) le_rfl le_rfl) v₀ (columns I v₀ D S) (Print.coinForms p)
    (fun _ => Print.degLE_forms p _ _ _ _ _) (·.1)
    (degLE_pi.2 fun u => (IsAffine.degLE_pi (by fun_prop)).mono (by omega))
    (fun κ c val out runs => ⟨runs.val_mem,
      (runs.input _).trans (funext fun _ => by rcases F2.eq_zero_or_one (c v₀) with h | h <;> simp [h])⟩)
    (fun κ c val out runs => indist_onSet (Print.ideal p runs cols (by omega)) _)
    data forms (le_trans (by norm_num) (Nat.pow_le_pow_left two 10)) (by omega)
  refine E.comb (Z := s) width (IsProj.const _).hasCirc ?_ (fun ⟨Ω, _, _, A, circ, h⟩ =>
    hard ⟨Ω, ‹_›, ‹_›, A, circ, fun ρ c => h (ρ, c)⟩) le_rfl (by omega)
  have mem (x) : Print.sample p x ∈ (columns I v₀ D S).space := fun i _ => Print.sample_mem p x i
  rw [pr_law]
  simp [mem, Law.pr]

theorem shown_wireRows (pads : T.Holds idx Z s ε)
    (carries : Carries φ (itemWin T D fun p => S (.inl p)) (·.1) w Z s ε) (hard : ¬Solved φ v₀ s ε)
    (rows : Fintype.card I ≤ 2 ^ idx) (two : 2 ≤ Z) (points : 2 ^ Fintype.card X ≤ Z) (width : 2 ^ idx ≤ Z)
    (wires : Fintype.card (w.Wire V) + 1 ≤ Z) (items : Fintype.card (Item T V) ≤ Z) (hs : s' + Z ^ 72 ≤ s) :
    (wireRows T w D S).Shown I s' (Z ^ 3 * ε) := by
  obtain ⟨p⟩ := pads.pads (A := Unit) (fun _ : w.Wire V => D) S (Fintype.card_unit_le Nat.one_le_two_pow) rows
  have seeded := (comb_columns p carries hard two points (rows.trans width) wires items hs).map_proj
    (f := Prod.snd) (by fun_prop)
  simp only [onSet, Seed.none, Law.bind_map, Law.map_map, Law.bind_const, one_smul, Law.map_id] at seeded
  have cols : (law fun (t : w.Wire V → I → Bl D) u i => (t u i : Table X)) = unifOn (columns I v₀ D S).ranges :=
    (law_pi_congr fun _ => unifOn_pi fun _ : I => Bl D).trans (unifOn_pi _)
  have loss : 4 + 2 * Fintype.card (w.Wire V) ≤ Z ^ 3 := by
    have : 3 * Z ≤ Z ^ 3 := by monomial_bound two
    omega
  refine ⟨(V × V → T.Key) × Print.Common D S, inferInstance, inferInstance,
    fun ω => Print.common p ω.1 fun y => ω.2 y, fun ω => Print.common_mem p ω.1 ω.2, ?_⟩
  convert seeded.mono le_rfl (δ := Z ^ 3 * ε) ?_ using 1
  · rw [← cols, ← unifOn_pi, law_prod, law_bind]
    refine Law.bind_congr _ fun t => ?_
    rw [law_right_comm, law_prod, law_bind]
    refine Law.bind_congr _ fun x => law_congr fun γ => Prod.ext rfl (funext fun i => ?_)
    simp only [comb, Print.sample, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · rw [← cols, columns, ← unifOn_pi, ← law_pair]
    rfl
  · have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 loss) (p.hides (.inl (v₀, v₀))).nonneg
    push_cast at this
    linarith

end Pke.IndependentFactors
