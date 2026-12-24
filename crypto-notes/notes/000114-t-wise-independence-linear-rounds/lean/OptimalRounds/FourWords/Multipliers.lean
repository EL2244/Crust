import OptimalRounds.FourWords.Shears

/-!
# A product turns keys into multipliers (Section 3.1 and Lemma 9.3(d))

If the key adds `c` to `x₂` and `c'` to `x₃`, then the gate adds to `x₁`

    (x₂ + c) (x₃ + c') = x₂ x₃ + (c' x₂ + c x₃) + c c'.

So a round makes its fixed change, and also takes two random steps, which add uniform multiples of `x₂` and `x₃` to
`x₁`.
-/

noncomputable section
namespace OptimalRounds.FourWords
open AESIndependence Equiv
open scoped RealInnerProductSpace

variable (F : Type) [Field F]

/-- The Toffoli gate `σⱼ`, which adds the product of the next two words to the word `j`. -/
abbrev gate (j : Fin 4) : Perm (Block F) := shear j (fun x => x (j + 1) * x (j + 2)) 1

/-- The two random steps that come with the gate `σⱼ`. -/
abbrev U (j : Fin 4) : Subgroup (Perm (Block F)) := adding F {j} {j + 1, j + 2}

variable {F}

theorem U_eq (j : Fin 4) : U F j = root F j (j + 1) ⊔ root F j (j + 2) :=
  eq_of_forall_ge_iff fun H => by simp [adding_le_iff]

variable [CharP F 2]

@[simp] theorem gate_inv (j : Fin 4) : (gate F j)⁻¹ = gate F j := by rw [← shear_neg, CharTwo.neg_eq]

/-- Seen through the gate, a key is another key followed by two multipliers. -/
theorem gate_key_gate (j : Fin 4) (u : Block F) :
    gate F j * addKey u * gate F j =
      shear j (· (j + 1)) (u (j + 2)) * shear j (· (j + 2)) (u (j + 1)) * addKey (gate F j u) := by
  obtain ⟨next, next_but_one⟩ : j + 1 ≠ j ∧ j + 2 ≠ j := by revert j; decide
  ext x k
  simp only [Perm.mul_apply, shear_apply, addKey_apply, Pi.add_apply, next, next_but_one, ite_true, ite_false]
  grind

variable [Fintype F] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ : OrthRep (Perm (Block F)) E} {f : E}

omit [CharP F 2] in
theorem inner_avg_Tv {i : Fin 4} {φ : Block F → F} {v : E} {value : ℝ} (h : ∀ c, ⟪ρ (shear i φ c) f, v⟫ = value) :
    ⟪ρ.avg (Tv i φ) f, v⟫ = value := by
  let _ := Fintype.ofFinite (Tv i φ)
  have each (g : Tv i φ) : ⟪ρ g f, v⟫ = value := by obtain ⟨_, c, rfl⟩ := g; exact h c
  simp [ρ.avg_apply, real_inner_smul_left, sum_inner, each]

/-- **Lemma 9.3(d).** `P σⱼ P = σⱼ P_U P`: the key after a gate can be traded for the two random steps before it. -/
theorem key_after_gate (j : Fin 4) (keyed : ρ.Fixed (translations _) f) :
    ρ.avg (translations _) (ρ (gate F j) f) = ρ (gate F j) (ρ.avg (U F j) f) := by
  refine ρ.avg_eq ?_ fun v hv => ?_
  · have fixed : ρ.Fixed (U F j ⊔ translations _) (ρ.avg (U F j) f) :=
      OrthRep.fixed_sup.2 ⟨ρ.fixed_avg _ f, fixed_avg_of_normalizes keyed adding_normalizes_translations⟩
    refine fixed.map ?_
    rintro _ ⟨u, rfl⟩
    rw [gate_inv, gate_key_gate, U_eq]
    exact Subgroup.mul_mem_sup (Subgroup.mul_mem_sup (shear_mem _) (shear_mem _)) (addKey_mem _)
  · rw [U_eq, ρ.avg_sup commuting_same_target.normalizes, ρ.inner_map_left]
    refine inner_avg_Tv fun c' => ?_
    rw [ρ.inner_map_left]
    refine inner_avg_Tv fun c => ?_
    -- Every pair of multipliers comes from some key.
    have apart : j + 2 ≠ j + 1 := by simp
    obtain ⟨u, rfl, rfl⟩ : ∃ u : Block F, u (j + 1) = c ∧ u (j + 2) = c' :=
      ⟨fun k => if k = j + 1 then c else c', ite_eq_left rfl, ite_eq_right apart⟩
    conv_lhs => rw [← keyed _ (addKey_mem (gate F j u)), ← ρ.inner_map_left, ← ρ.mul_apply, ← ρ.mul_apply,
      ← gate_key_gate, gate_inv, ρ.mul_apply, ρ.mul_apply, ρ.inner_map_map, hv.inner_map (addKey_mem u)]

end OptimalRounds.FourWords
