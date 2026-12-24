import EkexMemory.Fingerprint.List
import Shared.Probability.Uniform

/-! # From an inverter for a subgroup to one for the whole group

Guessing the coset of the secret would run the inverter about `√I` times, where `I` is the index of the subgroup. The collision search
runs it about `L` times to make the list and `√(I / L)` times to search, so `I^(1/3)` times in all. -/

noncomputable section
namespace EkexMemory
open Matrix Complexity Shared.Quantum Assertion
open Equiv (Perm)
variable {Γ G Q X : Type} [Group Γ] [Group G] [Group Q] [Register Γ] [Register G] [Register Q] [Register X]
  {k r L : ℕ} {P R C ε ε' η A I : ℝ}

/-- There are `L` elements in different cosets. -/
theorem exists_representatives (f : G →* Γ) (room : L * Fintype.card G ≤ Fintype.card Γ) :
    ∃ T : Finset Γ, T.card = L ∧ ∀ d ∈ T, ∀ d' ∈ T, ∀ h, f h * d = d' → d' = d := by
  classical
  obtain ⟨S, transversal, -⟩ := f.range.exists_isComplement_right 1
  obtain ⟨T, inside, card⟩ := S.toFinset.exists_subset_card_eq (n := L) <| by
    have split := transversal.card_mul_card
    have image := Nat.card_le_card_of_surjective _ f.rangeRestrict_surjective
    simp only [Set.toFinset_card, ← Nat.card_eq_fintype_card] at room ⊢
    exact Nat.le_of_mul_le_mul_right (room.trans (by rw [← split, mul_comm]; exact Nat.mul_le_mul_left _ image)) Nat.card_pos
  refine ⟨T, card, fun d hd d' hd' h e => ?_⟩
  exact congrArg (·.2.1) (transversal.1 (a₁ := (⟨1, one_mem _⟩, ⟨d', Set.mem_toFinset.1 (inside hd')⟩))
    (a₂ := (⟨f h, h, rfl⟩, ⟨d, Set.mem_toFinset.1 (inside hd)⟩)) (by simp [e]))

variable [Model] {ρ : Γ →* Perm X} {f : G × Q →* Γ} {good : Oracle → X → Prop}

/-- `G × Q` is a subgroup of index `I` in a group that acts freely, and the classical computations that we need take `A` gates each. -/
structure Extension (A I : ℝ) (ρ : Γ →* Perm X) (f : G × Q →* Γ) : Prop where
  injective : Function.Injective f
  index : Fintype.card Γ = I * Fintype.card (G × Q)
  outer : FreeAction A ρ
  inner : FreeAction A (firstFactor (ρ.comp f))
  shift : Computes A fun x : Γ × X => ρ x.1⁻¹ x.2
  recover : Computes A fun x : (Γ × Q) × X => ρ (f (1, x.1.2)) (ρ x.1.1 x.2)
  propose : Computes A fun y : Γ × Γ × G × Q => y.1 * (f y.2.2 * y.2.1)

theorem Extension.free (h : Extension A I ρ f) (Y : X) : Function.Injective (ρ.comp f · Y) := (h.outer.free Y).comp h.injective

/-- **Search with a stored list.** It fails about as often as a uniform image of `Y` is a code at which the given inverter fails. -/
theorem HasInverter.collision (inverter : HasInverter (firstFactor (ρ.comp f)) P R (errorOn good ε))
    (comparison : HasComparison (secondFactor (ρ.comp f)) k r C ε' η) (invariant : ∀ H Y h, good H Y → good H (ρ (f h) Y))
    (ext : Extension A I ρ f) (pos : 0 < L) (short : L ≤ I) :
    HasInverter ρ (L * (P + r * (2 * R + 5 * A) + A) + 4 * A)
      (trials (I / L) * (P + k * (2 * R + 5 * A) + R + 71 * A + L * (2 * C + 2 ^ 10 * (len Γ + len Q + 1))) + 3 * A)
      fun H Y => √(((unif Γ).pr fun x => ¬good H (ρ x Y)) + trialError k r L ε ε' η ^ 2 + 4 * L / I) := by
  classical
  have L0 : (0 : ℝ) < L := by exact_mod_cast pos
  obtain ⟨T, card, apart⟩ := exists_representatives f (L := L) (by
    rw [← Nat.cast_le (α := ℝ), ext.index, Nat.cast_mul]; gcongr)
  have d : Fin L ≃ T := (T.equivFinOfCardEq card).symm
  letI : Bits T := .comap Subtype.val
  have : Nonempty T := ⟨d ⟨0, pos⟩⟩
  have : Faithful T := ⟨(Faithful.inj (α := Γ)).comp Subtype.val_injective⟩
  letI : Register T := {}
  have val : IsProj (Subtype.val : T → Γ) := IsProj.id (α := T)
  obtain ⟨S, _, pre, run, hP, hR, lookUp⟩ := look_up inverter comparison invariant ext.free ext.inner d (entry := fun d Y => ρ d Y)
    (by obtain ⟨s, circuit, cost⟩ := ext.outer.act
        refine ⟨_, .pi_const fun j => circuit.comp_proj ((IsProj.const (d j).1).prodMk .id), ?_⟩
        have : (1 : ℝ) ≤ L := by exact_mod_cast pos
        simp only [len_prod, len_fun, Fintype.card_fin] at cost ⊢; push_cast at cost ⊢
        linarith [mul_le_mul_of_nonneg_left cost L0.le, mul_nonneg L0.le (Nat.cast_nonneg (len Γ)),
          mul_le_mul_of_nonneg_right this (Nat.cast_nonneg (len X))])
    (ext.recover.imp fun s h => ⟨h.1.comp_proj (((val.comp IsProj.id.fst.fst).prodMk IsProj.id.fst.snd).prodMk IsProj.id.snd), h.2⟩)
  obtain ⟨trial, trialCost, tries⟩ : ∃ p : Program (Γ × S × X) (T × G × Q), p.cost ≤ A + run.cost ∧ ∀ {H δ ψ c Y' o},
      run.Sends H δ (state ψ ⊠ value (ρ c⁻¹ Y')) (value o) → p.Sends H δ (value c ⊠ state ψ ⊠ value Y') (value o) := by
    apply Program.exists_of
    · intro H δ ψ c Y' o finds
      steps [ext.shift.sends₂ (f := fun c Y => ρ c⁻¹ Y) c Y', finds]
      simp
    · count_gates; linarith
  obtain ⟨find, findCost, finds⟩ := search ext.outer.toGroupOps (element := fun o : T × G × Q => f o.2 * o.1) (I := I / L)
    (ext.propose.imp fun s h => ⟨h.1.comp_proj (IsProj.id.fst.prodMk ((val.comp IsProj.id.snd.fst).prodMk IsProj.id.snd.snd)), h.2⟩)
    (by rw [ext.index, Fintype.card_prod T, Fintype.card_coe, card, Nat.cast_mul]; field_simp) ((one_le_div L0).2 short)
    trial ((Program.of ext.outer.test.runs).andThen (.keep .second))
  have fixedList : HasInverter ρ (L * (P + r * (2 * R + 5 * A) + A) + A)
      (trials (I / L) * (P + k * (2 * R + 5 * A) + R + 71 * A + L * (2 * C + 2 ^ 10 * (len Γ + len Q + 1))) + A) fun H Y =>
      √((∑ o : T × G × Q, errorOn good (trialError k r L ε ε' η) H (ρ o.1 Y) ^ 2) / Fintype.card (T × G × Q) + 4 / (I / L)) := by
    refine ⟨S × X, inferInstance, ?_⟩
    apply exists_stages
    · intro H Y
      obtain ⟨ψ, unit, stores, looks⟩ := lookUp H Y
      refine ⟨_, unit.tensor (isState_ket Y), ?_, fun g => ?_⟩ <;> rw [state_tensor, state_ket]
      · steps [Program.sends_copy Y, stores]
        simp
      have found := finds H g _ _ (fun o => errorOn good (trialError k r L ε ε' η) H (ρ o.1 Y)) 0 (unit.tensor (isState_ket (ρ g Y)))
        ((isState_ket Y).tensor (isState_ket (ρ g Y)))
      simp only [state_tensor, state_ket] at found
      have found := found (fun (t, h) => tries (by
        obtain ⟨j, rfl⟩ := d.surjective t
        unfold errorOn
        split_ifs with hY
        · simpa only [MonoidHom.comp_apply, act_act, mul_inv_rev g, inv_inv, inv_mul_cancel_right] using looks j h hY fun i h e =>
            d.injective (Subtype.ext (apart _ (d j).2 _ (d i).2 h (ext.outer.free Y ((act_act ρ _ _ _).symm.trans e))))
        · exact run.sends_one)) fun g' => by
          simpa only [value_pair, add_zero, (ext.outer.free Y).eq_iff] using
            (ext.outer.test.sends (H := H) (g', Y, ρ g Y)).andThen (.keep Split.takes_second)
      steps [Program.sends_copy (ρ g Y), found]
      simp only [zero_add, mul_zero, add_zero, le_rfl]
    · count_gates
      have copy := ext.shift.len_value_le
      rw [show len T = len Γ from rfl] at hR
      simp only [Program.cost_andThen, Program.cost_of, Program.cost_keep] at findCost
      refine ⟨by linarith, ?_⟩
      rw [add_zero, add_comm]
      exact add_le_add (findCost.trans (mul_le_mul_of_nonneg_left (by linarith) (trials_nonneg _))) copy
  refine (fixedList.randomize ext.outer).mono (by linarith) (by linarith) fun H Y => (min_le_left _ _).trans (Real.sqrt_le_sqrt ?_)
  have I0 := L0.trans_le short
  simp only [← ex_unif]
  rw [Law.ex_congr _ fun x => Real.sq_sqrt (add_nonneg (Law.ex_nonneg _ _ fun _ => sq_nonneg _) (by positivity)), Law.ex_add, Law.ex_const,
    Law.ex_comm, div_div_eq_mul_div]
  refine add_le_add (Law.ex_le_const _ fun o => ?_) le_rfl
  -- Each entry is a uniform image of `Y`.
  rw [← pr_unif_comp (law_mul_left o.1.1), Law.pr_eq, ← Law.ex_const (unif Γ) (trialError k r L ε ε' η ^ 2), ← Law.ex_add]
  refine Law.ex_mono _ fun x => ?_
  by_cases h : good H (ρ (o.1.1 * x) Y) <;> simp [errorOn, act_act, -map_mul, h, sq_nonneg]

end EkexMemory
