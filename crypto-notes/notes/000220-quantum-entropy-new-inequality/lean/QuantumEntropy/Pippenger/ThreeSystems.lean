import QuantumEntropy.Cones
import QuantumEntropy.Pippenger.ConvexCone

/-!
# The basic inequalities suffice for three systems (Pippenger)

Think of a fourth system that purifies the three. A table that obeys the basic inequalities is a nonnegative combination of the
entropy vectors of eight pure states of the four: six Bell pairs, the GHZ state, and a state of four qutrits in which every pair is
maximally mixed. Each of the eight is the uniform superposition of the words of a code.
-/

noncomputable section
namespace QuantumEntropy
open Shared.Quantum Matrix Finset
open scoped ComplexOrder
variable {α : Type} [Fintype α] [DecidableEq α]

/-! ## Superpositions of the words of a code -/

/-- A set of systems has the Shannon entropy of its letters, provided that the other letters determine the word. -/
theorem exists_codeState {K T : Type} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype T] [DecidableEq T] (word : K → α → T)
    (inj : word.Injective) : ∃ ρ : State α, (∀ X, ρ.entropy Xᶜ = ρ.entropy X) ∧
      ∀ X, (∀ k l, (∀ a ∉ X, word k a = word l a) → k = l) →
        ρ.entropy X = ((unif K).map fun k => X.restrict (word k)).entropy := by
  let σ := reduce word (fun _ => ()) (ketbra (uniformKet K) (uniformKet K))
  obtain ⟨ψ, pure⟩ : ∃ ψ, σ = ketbra ψ ψ := ⟨_, (reduce_eq_sum _ _ _).trans ((Fintype.sum_unique _).trans (conj_ketbra _ _ _))⟩
  obtain ⟨ρ, hρ⟩ := exists_state_of_density (ρ := σ) (isState_uniformKet.isDensity.reduce fun _ _ same _ => inj same)
  refine ⟨ρ, fun X => ?_, fun X determines => ?_⟩
  · rw [hρ, hρ, pure]
    exact vonNeumannEntropy_marginal_compl (d := fun _ => T) ψ X
  -- The other systems record the word, so the marginal is that of a classical mixture of the words.
  rw [hρ, marginal_eq_reduce, reduce_reduce, ← vonNeumannEntropy_diagonal_mass, ← classicalState,
    ← reduce_classicalState _ fun k => (fun a : {a // a ∉ X} => word k a, ())]
  refine congrArg vonNeumannEntropy (Matrix.ext fun u v => ?_)
  rw [reduce_apply, reduce_apply]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => if_ctx_congr Iff.rfl (fun same => ?_) fun _ => rfl
  obtain rfl := determines k l fun a ha => congrFun (congrArg Prod.fst same.2.2) ⟨a, ha⟩
  rw [classicalState, diagonal_apply_eq, mass_unif, ketbra_apply, uniformKet, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), one_div]

/-- The entropies of |0…0⟩ + |1…1⟩ on the systems `W`: one bit across every cut that divides `W`. -/
def ghz (W X : Finset α) : ℝ := if W ⊆ X ∨ Disjoint W X then 0 else 1

theorem exists_ghzState {W : Finset α} (some : W.Nonempty) : ∃ ρ : State α, ρ.entropy = ghz W := by
  obtain ⟨w, hw⟩ := some
  obtain ⟨ρ, pure, shannon⟩ := exists_codeState (fun (k : Bool) (a : α) => a ∈ W && k)
    fun k l same => by simpa [hw] using congrFun same w
  have proper (X : Finset α) (out : ¬ W ⊆ X) : ρ.entropy X = if Disjoint W X then 0 else 1 := by
    obtain ⟨a, inW, notX⟩ := not_subset.1 out
    rw [shannon X fun k l same => by simpa [inW] using same a notX]
    split_ifs with apart
    · rw [← Law.entropy_pure (), ← Law.map_const (unif Bool)]
      exact Law.entropy_map_congr _ _ _ fun k _ l _ => iff_of_true (funext fun b => by simp [disjoint_right.1 apart b.2]) rfl
    · obtain ⟨b, inW, inX⟩ := not_disjoint_iff.1 apart
      rw [Law.entropy_map_of_injective _ fun k l same => by simpa [inW] using congrFun same ⟨b, inX⟩]
      simp [Law.entropy_unif]
  refine ⟨ρ, funext fun X => ?_⟩
  by_cases sub : W ⊆ X
  · rw [← pure, proper Xᶜ (by sets), ite_eq_left (by sets), ghz, ite_eq_left (.inl sub)]
  · simp [proper X sub, ghz, sub]

/-- The tetracode. Any two of its four letters determine the word. -/
def tetracode (k : Fin 3 × Fin 3) : Fin 4 → Fin 3 := ![k.1, k.2, k.1 + k.2, k.1 - k.2]

/-- In the state of the tetracode, the smaller side of every cut is maximally mixed. -/
theorem exists_tetracodeState : ∃ ρ : State (Fin 4), ∀ X, ρ.entropy X = Real.logb 2 3 * (min #X #Xᶜ : ℕ) := by
  have determines : ∀ X : Finset (Fin 4), #X ≤ #Xᶜ → ∀ k l, (∀ a ∉ X, tetracode k a = tetracode l a) → k = l := by decide +kernel
  have fibres : ∀ X : Finset (Fin 4), #X ≤ #Xᶜ → ∀ k,
      #{l | X.restrict (tetracode l) = X.restrict (tetracode k)} * 3 ^ #X = 9 := by decide +kernel
  obtain ⟨ρ, pure, shannon⟩ := exists_codeState tetracode fun k l same => determines ∅ (by simp) k l fun a _ => congrFun same a
  have small (X : Finset (Fin 4)) (le : #X ≤ #Xᶜ) : ρ.entropy X = Real.logb 2 3 * #X := by
    have mass (k) : ((unif _).map fun l => X.restrict (tetracode l)).mass (X.restrict (tetracode k)) = (3 ^ #X)⁻¹ := by
      rw [Law.mass_map, pr_unif]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq (by simp)]
      exact_mod_cast fibres X le k
    simp only [shannon X (determines X le), Law.entropy, Law.ex_map, mass, Law.ex_const, Real.logb_inv, neg_neg, Real.logb_pow,
      mul_comm]
  refine ⟨ρ, fun X => ?_⟩
  rcases le_total #X #Xᶜ with le | le
  · rw [small X le, min_eq_left le]
  · rw [← pure, small Xᶜ (by rwa [compl_compl]), min_eq_right le]

/-! ## Three systems -/

/-- Systems can be discarded. -/
theorem restrict_mem_quantumCone {m n : ℕ} {S : Finset (Fin n) → ℝ} (mem : S ∈ quantumCone n) (name : Fin m ↪ Fin n) :
    (fun X => S (X.map name)) ∈ quantumCone m := by
  refine map_mem_closure (f := fun (S : Finset (Fin n) → ℝ) (X : Finset (Fin m)) => S (X.map name)) (by fun_prop) mem ?_
  rintro _ ⟨ρ, rfl⟩
  simpa only [map_eq_image, Set.mem_range, funext_iff] using ρ.exists_restriction name.injective

/-- The entropies of the first three systems in a Bell pair or GHZ state of `W`. -/
def ghz₃ (W : Finset (Fin 4)) (X : Finset (Fin 3)) : ℝ := ghz W (X.map Fin.castSuccEmb)

/-- The entropies of the first three systems in the state of the tetracode, in trits. -/
def tetracode₃ (X : Finset (Fin 3)) : ℝ := (min #X (4 - #X) : ℕ)

theorem ghz₃_mem {W : Finset (Fin 4)} (some : W.Nonempty) : ghz₃ W ∈ quantumCone 3 :=
  restrict_mem_quantumCone (subset_closure (exists_ghzState some)) _

theorem tetracode₃_mem : tetracode₃ ∈ quantumCone 3 := by
  unfold tetracode₃
  obtain ⟨ρ, hρ⟩ := exists_tetracodeState
  have pos : 0 < Real.logb 2 3 := Real.logb_pos one_lt_two (by norm_num)
  simpa only [Pi.smul_apply, smul_eq_mul, hρ, inv_mul_cancel_left₀ pos.ne', card_compl, card_map, Fintype.card_fin] using
    restrict_mem_quantumCone (ρ.smul_entropy_mem (inv_pos.2 pos).le) Fin.castSuccEmb

/-- Let t = I(0;1) − I(0;1|2). The GHZ state has t = 1, the tetracode has t = −2, and Bell pairs have t = 0. So one of the first two
supplies t, and Bell pairs supply the mutual information that is left. -/
theorem basicCone_three_subset : basicCone 3 ⊆ quantumCone 3 := by
  intro S (basic : Basic S)
  let t := ∑ i, (S {i} - S {i}ᶜ) + S univ
  -- The mutual information of the two systems other than `i`, and that of `i` with the fourth system.
  let others (i : Fin 3) := S {i + 1} + S {i + 2} - S {i}ᶜ
  let fourth (i : Fin 3) := S {i} + S univ - S {i}ᶜ
  have enough (i : Fin 3) : t⁺ ≤ others i ∧ t⁺ ≤ fourth i := by
    have rotate : t = ∑ j, (S {i + j} - S {i + j}ᶜ) + S univ :=
      congrArg (· + _) (Equiv.sum_comp (.addLeft i) fun j => S {j} - S {j}ᶜ).symm
    have unions : {i + 1} ∪ {i + 2} = ({i}ᶜ : Finset _) ∧ {i} ∪ {i + 1} = ({i + 2}ᶜ : Finset _) ∧
        {i} ∪ {i + 2} = ({i + 1}ᶜ : Finset _) := by fin_cases i <;> decide
    have subadditive := basic.strong_subadditivity {i + 1} {i + 2} ∅ (by simp) (by simp) (by simp)
    have strong := basic.strong_subadditivity {i + 1} {i + 2} {i} (by simp) (by simp) (by simp)
    have triangle := basic.weak_monotonicity {i} {i}ᶜ ∅ (by simp) (by simp) (by simp)
    have weak := basic.weak_monotonicity {i} {i + 1} {i + 2} (by simp) (by simp) (by simp)
    simp only [condInfo, condEntropy, ← union_assoc] at subadditive strong triangle weak
    simp only [union_comm _ {i}, unions, union_empty, union_compl, basic.empty] at subadditive strong triangle weak
    simp only [Fin.sum_univ_three, add_zero] at rotate
    constructor <;> apply sup_le <;> linarith
  have combination : S = t⁺ • ghz₃ univ + (t⁻ / 2) • tetracode₃ + ∑ i : Fin 3,
      (((others i - t⁺) / 2) • ghz₃ {(i + 1).castSucc, (i + 2).castSucc} + ((fourth i - t⁺) / 2) • ghz₃ {i.castSucc, 3}) := by
    have parts : t⁺ - t⁻ = ∑ i, (S {i} - S {i}ᶜ) + S univ := posPart_sub_negPart t
    rw [Fin.sum_univ_three] at parts
    ext X
    have subsets : X ∈ [∅, {0}, {1}, {2}, {0}ᶜ, {1}ᶜ, {2}ᶜ, univ] := by decide +revert
    fin_cases subsets <;> simp +decide [Fin.sum_univ_three, ghz₃, ghz, tetracode₃, card_compl, others, fourth] <;>
      linarith [basic.empty]
  rw [combination]
  refine add_mem_quantumCone (add_mem_quantumCone ?_ ?_)
    (sum_induction_nonempty _ (· ∈ _) (fun _ _ => add_mem_quantumCone) univ_nonempty fun i _ => add_mem_quantumCone ?_ ?_)
  · exact smul_mem_quantumCone (by positivity) (ghz₃_mem univ_nonempty)
  · exact smul_mem_quantumCone (by positivity) tetracode₃_mem
  · exact smul_mem_quantumCone (by linarith [(enough i).1]) (ghz₃_mem (insert_nonempty _ _))
  · exact smul_mem_quantumCone (by linarith [(enough i).2]) (ghz₃_mem (insert_nonempty _ _))

/-- With fewer than three systems, add trivial ones and then discard them. -/
theorem cones_agree : ConesAgree := fun n few => (quantumCone_subset_basicCone n).antisymm fun S (basic : Basic S) => by
  let name := Fin.castLEEmb few
  let old (X : Finset (Fin 3)) : Finset (Fin n) := X.preimage name name.injective.injOn
  have union (X Y) : old (X ∪ Y) = old X ∪ old Y := preimage_union _
  have apart {X Y} (h : Disjoint X Y) : Disjoint (old X) (old Y) := disjoint_preimage h
  have extended : Basic fun X => S (old X) := by
    refine ⟨by simpa [old] using basic.empty, fun X Y Z xy xz yz => ?_, fun X Y Z xy xz yz => ?_⟩
    · simpa only [condInfo, condEntropy, union] using basic.strong_subadditivity _ _ _ (apart xy) (apart xz) (apart yz)
    · simpa only [condEntropy, union] using basic.weak_monotonicity _ _ _ (apart xy) (apart xz) (apart yz)
  simpa only [old, preimage_map] using restrict_mem_quantumCone (basicCone_three_subset extended) name

end QuantumEntropy
