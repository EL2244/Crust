import AnyHardCode.Calculus.Literals

/-! # Whoever reads a line can read one of its alphabets

Take a gate on literals, and a sharing of 1 that lies on the inputs `K`. At these inputs, replace the second letter of the
alphabet by the first, one input after the other. At the end, the line hides its secret perfectly. So a test that could
read the secret at the start notices one of the replacements. -/

noncomputable section
namespace AnyHardCode
open Complexity Finset

variable {ι : Type} [Fintype ι] [Coded ι] [DecidableEq ι]

/-- The members of `K` that come before `i`. -/
@[efficient] def before (K : Finset ι) (i : ι) : Finset ι := K.filter fun j => (allOf ι).idxOf j < (allOf ι).idxOf i

/-- The hybrid argument. -/
theorem abs_sub_le_of_steps (φ : Finset ι → ℝ) (K : Finset ι) {ε : ℝ}
    (step : ∀ i ∈ K, |φ (before K i) - φ (insert i (before K i))| ≤ ε) : |φ ∅ - φ K| ≤ #K * ε := by
  induction K using induction_on_max_value (allOf ι).idxOf with
  | empty => simp
  | insert i K new last ih =>
    have earlier (j) (mem : j ∈ K) : before (insert i K) j = before K j := by grind [before]
    have all : before (insert i K) i = K := by grind [before, List.idxOf_inj, mem_allOf]
    have final := step i (mem_insert_self i K)
    rw [all] at final
    grw [abs_sub_le _ (φ K), final, ih fun j mem => earlier j mem ▸ step j (mem_insert_of_mem mem)]
    simp [new, add_mul]

variable {F G X : Type} [Field F] [Fintype F] [Coded F] [Group G] [Finite G] [Coded G] [MulAction G X] [Finite X] [Coded X]

/-- A writing of `v` for a gate on literals: a field element in the clear, and a table of letters for each input. -/
@[efficient] def writeWith (H : ι → Masking G) (Ξ : Gate F ι) (first second : ι → X) (v : F) :
    Law (F × Tuple fun _ : ι => Tuple fun _ : F => X) :=
  (gate Ξ fun i => literal F (H i) (first i) (second i)).write v

/-- The inputs in `K` before `i` have had their replacement, and `y` is planted as the second letter at `i`. -/
@[efficient] def hybrid (H : ι → Masking G) (Ξ : Gate F ι) (first second : ι → X) (K : Finset ι) (i : ι) (y : X) (v : F) :
    Law (gate Ξ fun i => literal F (H i) (first i) (second i)).Data :=
  writeWith H Ξ first (fun k => if k = i then y else if k ∈ before K i then first k else second k) v

variable {H : ι → Masking G} {Ξ : Gate F ι} {first second : ι → X} {K : Finset ι}

omit [DecidableEq ι] in
/-- The letters are masked afresh, so only their orbits matter. -/
theorem writeWith_congr {other : ι → X} (same : ∀ i, masked (H i) (other i) = masked (H i) (second i)) (v : F) :
    writeWith H Ξ first other v = writeWith H Ξ first second v := by
  simp only [writeWith, gate, literal, apply_ite (masked (H _)), same]

theorem hybrid_copy {i : ι} {y y' : X} (copy : y' ∈ MulAction.orbit (H i) y) (v : F) :
    hybrid H Ξ first second K i y' v = hybrid H Ξ first second K i y v :=
  writeWith_congr (fun k => by by_cases same : k = i <;> simp [same, masked_eq copy]) v

omit [DecidableEq ι] in
/-- The secret is hidden if a sharing of 1 lies on inputs whose two letters are equal. -/
theorem writeWith_hides {c : ι → F} (witness : Ξ.Shares 1 c) (same : ∀ i, c i ≠ 0 → first i = second i) :
    writeWith H Ξ first second 1 = writeWith H Ξ first second 0 :=
  gate_write_eq (A := fun i => literal F (H i) (first i) (second i)) witness
    (fun i used => literal_write_eq ⟨1, (one_smul _ _).trans (same i used)⟩) 1

/-- If `φ` tells the writings of 1 from those of 0, then it tells the two letters of an input in `K` apart. -/
theorem exists_noticed {c : ι → F} (witness : Ξ.Shares 1 c) (support : ∀ i, c i ≠ 0 → i ∈ K) {ε : ℝ} (nonneg : 0 ≤ ε)
    (φ : Law (gate Ξ fun i => literal F (H i) (first i) (second i)).Data → ℝ)
    (reads : 2 * Fintype.card ι * ε < φ (Line.write _ 1) - φ (Line.write _ 0)) :
    ∃ i ∈ K, ∃ v, ε ≤ |φ (hybrid H Ξ first second K i (second i) v) - φ (hybrid H Ξ first second K i (first i) v)| := by
  by_contra! unnoticed
  let replaced (J : Finset ι) (k : ι) := if k ∈ J then first k else second k
  let ψ (v : F) (letters : ι → X) := φ (writeWith H Ξ first letters v)
  have close (v : F) : |ψ v (replaced ∅) - ψ v (replaced K)| ≤ Fintype.card ι * ε := by
    grw [← K.card_le_univ]
    refine abs_sub_le_of_steps (fun J => ψ v (replaced J)) K fun i mem => ?_
    have new : i ∉ before K i := by simp [before]
    refine le_trans (le_of_eq (congrArg₂ (fun l l' => |ψ v l - ψ v l'|) ?_ ?_)) (unnoticed i mem v).le <;> grind
  have hidden : ψ 1 (replaced K) = ψ 0 (replaced K) :=
    congrArg φ (writeWith_hides witness fun i used => (ite_eq_left (support i used)).symm)
  replace reads : 2 * Fintype.card ι * ε < ψ 1 second - ψ 0 second := reads
  rw [show replaced ∅ = second by simp [replaced]] at close
  linarith [(abs_le.1 (close 1)).2, (abs_le.1 (close 0)).1]

end AnyHardCode
