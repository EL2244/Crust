import Shared.Probability.Divergence.Information
import Shared.Probability.Entropy.Fano
import RandomShortening.Tower.Sizes
import RandomShortening.Tower.TopRow

/-!
# Stable random maps (Definition 9.2)

These are the properties of one small image `Z = A ψ` of the random map `ψ` between two layers that make it worthwhile to
subtract two copies of `Z`.
-/

noncomputable section

namespace RandomShortening

open Module Submodule

variable {F V W T Ω β γ : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- `H(Z v | p)`: the entropy of a value of the random map `Z`, given the top row. The paper calls it `B`. -/
abbrev valueEntropy (ζ : Law (V →ₗ[F] W)) (π : Law (V × T)) : ℝ := topEntropy (carry ζ π) id

/-- A stable random map of small rank, on a layer whose rows have the distribution `π`. -/
structure Stable (p : Params F) (ζ : Law (V →ₗ[F] W)) (π : Law (V × T)) : Prop where
  flat : Flat F p.β (π.map Prod.fst)
  large : p.D ^ 100 ≤ finrank F V
  small : finrank F W ≤ p.D ^ 5
  /-- The map is not nearly constant. -/
  moves : 1 / 5 ≤ valueEntropy ζ π
  /-- **(S1)** The map has nearly the largest entropy that its values allow. -/
  crowded : finrank F V * (999 / 1000 * valueEntropy ζ π) ≤ ζ.entropy
  /-- **(S2)** A short message about the map does not help to predict its value at a random row. -/
  insensitive : ∀ {β : Type} (message : Law β) (given : β → Law (V →ₗ[F] W)), message.bind given = ζ →
    message.entropy ≤ (p.D : ℝ) ^ 11 → valueEntropy ζ π ≤ message.ex (fun b => valueEntropy (given b) π) + 8 * p.ξ

/-- No subspace holds more than `ϑ` bits of the entropy per dimension. -/
def Diffuse (F : Type) [Field F] [Module F W] (ϑ : ℝ) (π : Law (W × T)) : Prop :=
  ∀ N : Submodule F W, entropyInside π N ≤ ϑ * finrank F N

variable {p : Params F} {ζ : Law (V →ₗ[F] W)} {π : Law (V × T)}

/-- By (S2) and Pinsker's inequality, a short message is nearly independent of the value and the top row. -/
theorem Stable.close_prod (stable : Stable p ζ π) (ρ : Law Ω) {Z : Ω → V →ₗ[F] W} (hZ : ρ.map Z = ζ) (Q : Ω → β)
    (short : (ρ.map Q).entropy ≤ (p.D : ℝ) ^ 11) :
    Close (2 * (p.D : ℝ)⁻¹ ^ 8) ((ρ.prod π).map fun w => (Q w.1, Z w.1 w.2.1, w.2.2)) ((ρ.map Q).prod (carry ζ π)) := by
  let given (b : β) := (ρ.cond (Q · = b)).map Z
  have mix : (ρ.map Q).bind given = ζ := by rw [← hZ, ← Law.bind_map, Law.map_bind_cond]
  have joint : ((ρ.map Q).bind fun b => (carry (given b) π).map (b, ·)) =
      (ρ.prod π).map fun w => (Q w.1, Z w.1 w.2.1, w.2.2) :=
    Law.ext' fun φ => ρ.ex_ex_cond Q fun b ω => π.ex fun w => φ (b, Z ω w.1, w.2)
  have split (μ : Law (V →ₗ[F] W)) : valueEntropy μ π = (carry μ π).entropy - (π.map Prod.snd).entropy := by
    rw [← carry_map_snd μ π]
    rfl
  have info := (ρ.map Q).mutualInfo_bind_pair fun b => carry (given b) π
  have little := stable.insensitive _ given mix short
  simp only [split, Law.ex_sub, Law.ex_const] at little
  rw [bind_carry_left, mix, joint, Law.mutualInfo_map] at info
  have pinsker := statDist_le_sqrt_mutualInfo (ρ.prod π) (fun w => Q w.1) fun w => (Z w.1 w.2.1, w.2.2)
  rw [show (ρ.prod π).map (fun w => Q w.1) = ρ.map Q from congrArg (Law.map · Q) (ρ.prod_map_fst π),
    show (ρ.prod π).map (fun w => (Z w.1 w.2.1, w.2.2)) = carry ζ π from hZ ▸ rfl] at pinsker
  refine (close_statDist _ _).mono (pinsker.trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩))
  rw [Params.ξ] at little
  linarith

variable [Finite W]

/-- So the value is as hard to predict from a view that the message chooses as from a view chosen independently. -/
theorem Stable.decouple (stable : Stable p ζ π) (ρ : Law Ω) {Z : Ω → V →ₗ[F] W} (hZ : ρ.map Z = ζ) (Q : Ω → β)
    (short : (ρ.map Q).entropy ≤ (p.D : ℝ) ^ 11) (view : β → W → γ) :
    (π.map Prod.fst).ex (fun v => ρ.condEntropy (Z · v) fun ω => (view (Q ω) (Z ω v), Q ω)) ≤
      ρ.ex (fun ω => (carry ζ π).condEntropy Prod.fst fun w => (view (Q ω) w.1, w.2)) + 1 / 10 ^ 4 := by
  let _ := Fintype.ofFinite W
  have nonneg : 0 ≤ (p.D : ℝ)⁻¹ ^ 8 := by positivity
  have tiny {x : ℝ} (hx : x ≤ (p.D : ℝ) ^ 6) : 2 * x * (p.D : ℝ)⁻¹ ^ 8 ≤ 1 / 10 ^ 10 :=
    (p.mul_le_inv_pow (j := 1) 6 (by linarith [pow_pos p.D_pos_real 6]) nonneg le_rfl).trans
      ((pow_one _).trans_le p.inv_D_le)
  have dist := tiny (one_le_pow₀ (by linarith [p.D_large_real]))
  have continuous := (le_abs_self _).trans <| (stable.close_prod ρ hZ Q short).abs_condEntropy_sub_le (by linarith)
    (fun w => w.2.1) fun w => ((view w.1 w.2.1, w.2.2), w.1)
  rw [Law.condEntropy_prod_pair_fst, Law.condEntropy_map, Law.ex_map] at continuous
  have root : √(2 * (p.D : ℝ)⁻¹ ^ 8) ≤ 1 / 10 ^ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  calc _ ≤ _ := ex_condEntropy_le_given_top π ρ (fun ω v => Z ω v) fun ω v => (view (Q ω) (Z ω v), Q ω)
    _ ≤ (ρ.prod π).condEntropy (fun w => Z w.1 w.2.1) fun w => ((view (Q w.1) (Z w.1 w.2.1), w.2.2), Q w.1) :=
        Law.condEntropy_mono _ _ _ _ _
    _ ≤ _ := by
        linarith [tiny (p.logb_card_small_le stable.small),
          binaryEntropy_le_three_mul_sqrt (p := 2 * (p.D : ℝ)⁻¹ ^ 8) (by linarith) (by linarith)]

/-- Buckets of any desired entropy, to within one field element. Two values share a bucket if they agree modulo `N`. -/
theorem exists_buckets [Finite F] (p : Params F) (π : Law (W × T)) {r : ℝ} (pos : 0 < r) (le : r ≤ topEntropy π id) :
    ∃ N : Submodule F W, r ≤ entropyInside π N ∧ entropyInside π N ≤ r + p.a := by
  have all : topEntropy π (⊤ : Submodule F W).mkQ = 0 :=
    Law.condEntropy_eq_zero_iff.2 fun _ _ _ _ _ => (Submodule.Quotient.eq _).2 mem_top
  -- Take the smallest subspace that holds `r` bits. One linear form more brings the entropy below `r`.
  obtain ⟨N, holds, least⟩ := Set.exists_min_image {N : Submodule F W | r ≤ entropyInside π N} (finrank F ·)
    (Set.toFinite _) ⟨⊤, by rwa [Set.mem_ofPred_eq, entropyInside_eq, all, sub_zero]⟩
  refine ⟨N, holds, ?_⟩
  simp only [Set.mem_ofPred_eq, entropyInside_eq] at holds least ⊢
  obtain ⟨v, inside, nonzero⟩ := exists_mem_ne_zero_of_ne_bot (p := N) (by
    rintro rfl
    linarith [topEntropy_mono π (f := id) (f' := (⊥ : Submodule F W).mkQ) fun x y e =>
      sub_eq_zero.1 ((Submodule.Quotient.eq _).1 e)])
  obtain ⟨c, one, -⟩ := exists_dual_eq_one_of_notMem (S := (⊥ : Submodule F W)) nonzero
  have smaller : N ⊓ LinearMap.ker c < N :=
    lt_of_le_of_ne inf_le_left fun e => one_ne_zero (one.symm.trans (e.ge inside).2)
  have below := mt (least (N ⊓ LinearMap.ker c)) (finrank_lt_finrank_of_lt smaller).not_ge
  have form : topEntropy π (N ⊓ LinearMap.ker c).mkQ ≤ topEntropy π fun y => (N.mkQ y, c y) :=
    topEntropy_mono π fun x y e => (Submodule.Quotient.eq _).2
      ⟨(Submodule.Quotient.eq _).1 (Prod.mk.inj e).1, by simp [(Prod.mk.inj e).2]⟩
  rw [topEntropy_pair] at form
  let _ := Fintype.ofFinite F
  linarith [π.condEntropy_le_logb_card (fun w => c w.1) fun w => (N.mkQ w.1, w.2),
    logb_le_of_le_two_pow (Nat.card_eq_fintype_card (α := F) ▸ p.card_le)]

end RandomShortening
