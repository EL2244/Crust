import EKEX.Masks.Walk.Steps
import EKEX.Geometry.Planes

/-! # The walk soon forgets its first step

Seen from a self-dual starting point, all that matters of a few steps is the span of their directions. After `t` more steps this
span holds `p ^ t` pairwise independent vectors, any of which might have been the first direction. -/

noncomputable section
namespace EKEX.Masks
open Geometry LinearCode Matrix
variable {p : ℕ} [Modulus p] {I : Type} [Coordinates I] {U Z : Code p I} {h t : ℕ} {ψ Ψ : Code p I → ℝ}

/-- The mean of `Ψ` after `t` uniform vectors are added to the space `S`. -/
def grown (Ψ : Code p I → ℝ) (t : ℕ) (S : Code p I) : ℝ :=
  (unif (Fin t → I → ZMod p)).ex fun X => Ψ (S ⊔ .span (ZMod p) (Set.range X))

theorem grown_zero (S : Code p I) : grown Ψ 0 S = Ψ S := by simp [grown, Set.range_eq_empty]

theorem grown_succ (S : Code p I) : grown Ψ (t + 1) S = (unif (I → ZMod p)).ex fun x => grown Ψ t (S ⊔ line x) := by
  have := congrArg (·.ex id) (law_finCons fun X : Fin (t + 1) → I → ZMod p => Ψ (S ⊔ .span (ZMod p) (Set.range X)))
  simpa only [grown, ex_law, Law.ex_bind, id, Fin.range_cons, Submodule.span_insert, line, sup_assoc] using this

/-- After `t` more steps, the first direction accounts for a variance of at most `p ^ (-t)`. -/
theorem variance_grown (bounded : InUnit Ψ) (S : Code p I) (t : ℕ) :
    ((unif (I → ZMod p)).variance fun x => grown Ψ t (S ⊔ line x)) ≤ 1 / p ^ t := by
  classical
  set m := (unif (I → ZMod p)).ex fun x => grown Ψ t (S ⊔ line x) with hm
  let G (x : I → ZMod p) : ℝ := grown Ψ t (S ⊔ line x) - m
  let mix (c : Fin t → ZMod p) : (Fin t → I → ZMod p) →+ I → ZMod p :=
    .mk' (fun X => ∑ i, c i • X i) fun X Y => by simp [Finset.sum_add_distrib]
  have shift (v : I → ZMod p) (φ : (I → ZMod p) → ℝ) : ((unif _).ex fun x => φ (x + v)) = (unif _).ex φ :=
    ex_unif_comp (law_add_right v) φ
  have centred : (unif _).ex G = 0 := by simp only [G, Law.ex_sub, Law.ex_const, hm, sub_self]
  have bound := bessel (μ := unif ((Fin t → I → ZMod p) × (I → ZMod p))) (T := Finset.univ (α := Fin t → ZMod p))
    (F := fun ω => Ψ (S ⊔ line ω.2 ⊔ .span (ZMod p) (Set.range ω.1)) - m) (u := fun c ω => G (ω.2 + mix c ω.1))
    (V := (unif _).ex fun x => G x ^ 2) (c := (unif _).ex fun x => G x ^ 2) Finset.univ_nonempty (fun c _ => by
      have same (X : Fin t → I → ZMod p) (x) :
          S ⊔ line (x + mix c X) ⊔ .span (ZMod p) (Set.range X) = S ⊔ line x ⊔ .span (ZMod p) (Set.range X) := by
        have mem : mix c X ∈ Submodule.span (ZMod p) (Set.range X) :=
          Submodule.sum_mem _ (t := Finset.univ) fun i _ => Submodule.smul_mem _ (c i) (Submodule.subset_span (Set.mem_range_self (f := X) i))
        refine eq_of_forall_ge_iff fun V => ?_
        simp only [sup_le_iff, line_le]
        exact and_congr_left fun le => and_congr_right' (V.add_mem_iff_left (le mem))
      calc _ = (unif (Fin t → I → ZMod p)).ex fun X => (unif _).ex fun x =>
            (Ψ (S ⊔ line x ⊔ .span (ZMod p) (Set.range X)) - m) * G x := by
            rw [ex_unif_pair]
            exact Law.ex_congr _ fun X => Eq.trans (by simp only [same]) (shift (mix c X) _)
        _ = _ := by
            rw [Law.ex_comm]
            exact Law.ex_congr _ fun x => by rw [Law.ex_mul_const, Law.ex_sub, Law.ex_const, sq]; rfl)
    fun c _ => by
      rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _) fun c' _ ne => ?_, ex_unif_pair]
      · exact Law.ex_le_const _ fun X => by simp only [← sq]; exact (shift _ fun x => G x ^ 2).le
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
      have onto : Function.Surjective (mix (c' - c)) := fun v => ⟨Pi.single i ((c' i - c i)⁻¹ • v), by
        show ∑ j, (c' - c) j • (Pi.single i ((c' i - c i)⁻¹ • v) : Fin t → I → ZMod p) j = v
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ ne => by simp [ne]]
        simp [smul_smul, sub_ne_zero.2 hi]⟩
      have split (X) : mix c' X = mix c X + mix (c' - c) X := by simp [mix, sub_smul]
      calc _ = (unif (Fin t → I → ZMod p)).ex fun X => (unif _).ex fun x => G x * G (x + mix (c' - c) X) := by
            rw [ex_unif_pair]
            exact Law.ex_congr _ fun X => Eq.trans (by simp only [split, add_assoc]) (shift (mix c X) _)
        _ = 0 := by
            rw [Law.ex_comm]
            refine (Law.ex_congr _ fun x => ?_).trans (Law.ex_const _ 0)
            rw [Law.ex_const_mul, ex_unif_comp (law_of_surjective _ onto) fun v => G (x + v), ex_unif_comp (law_add_left x) G,
              centred, mul_zero]
  have small : ((unif ((Fin t → I → ZMod p) × (I → ZMod p))).ex fun ω =>
      (Ψ (S ⊔ line ω.2 ⊔ .span (ZMod p) (Set.range ω.1)) - m) ^ 2) ≤ 1 :=
    Law.ex_le_const _ fun ω => (sq_le_one_iff_abs_le_one _).2 (abs_sub_le_one (bounded _)
      (InUnit.ex (fun _ => InUnit.ex (fun _ => bounded _) _) _))
  show ((unif _).ex fun x => G x ^ 2) ≤ _
  have nonneg := (unif _).ex_nonneg (fun x => G x ^ 2) fun _ => sq_nonneg _
  replace bound := bound.trans (mul_le_of_le_one_right nonneg small)
  generalize ((unif _).ex fun x => G x ^ 2) = V at nonneg bound
  rw [le_div_iff₀ (pow_pos p_pos _)]
  rcases nonneg.eq_or_lt with rfl | pos
  · simp
  · rw [show ((Finset.univ (α := Fin t → ZMod p)).card : ℝ) = p ^ t by simp] at bound
    exact le_of_mul_le_mul_left (by linarith) pos

theorem walk_near_grown (bounded : InUnit ψ) (bounded' : InUnit Ψ) (self : Z.dual = Z)
    (same : ∀ U : Code p I, U.dual = U → ψ U = Ψ (Z ⊔ U)) (t : ℕ) (a : U.dual = U) (room : dim (Z ⊔ U) + t + 60 ≤ Fintype.card I) :
    |walk^[t] ψ U - grown Ψ t (Z ⊔ U)| ≤ t * tiny := by
  induction t generalizing U with
  | zero => simp [grown_zero, same U a]
  | succ t ih =>
    rw [Function.iterate_succ_apply', grown_succ, walk, ← Law.ex_sub, Nat.cast_succ, add_one_mul]
    refine (Law.abs_ex_le _ _).trans (ex_abs_sub_le _ (fun _ => bounded.walk t _) (fun _ => InUnit.ex (fun _ => bounded' _) _)
      (mul_nonneg t.cast_nonneg tiny_pos.le) (pr_mem_code_le (W := Z ⊔ U) (by omega)) fun x new => ?_)
    rw [← sup_step self a new]
    exact ih (dual_step a) (by rw [sup_step self a new, dim_sup_line new]; omega)

theorem variance_le_of_near {α : Type} (μ : Law α) {φ ψ : α → ℝ} (a : InUnit φ) (b : InUnit ψ) :
    μ.variance φ ≤ μ.variance ψ + 2 * μ.ex fun x => |φ x - ψ x| := by
  rw [Law.variance.eq_1 μ ψ, ← Law.ex_const_mul, ← Law.ex_add]
  refine (μ.variance_le_ex_sub_sq φ (μ.ex ψ)).trans (μ.ex_mono fun x => ?_)
  have sum : |φ x - μ.ex ψ + (ψ x - μ.ex ψ)| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [abs_sub_le_one (a x) (b.ex μ), abs_sub_le_one (b x) (b.ex μ)])
  have := (le_abs_self _).trans ((abs_mul _ (φ x - ψ x)).trans_le (mul_le_mul_of_nonneg_right sum (abs_nonneg _)))
  linarith

/-- **Smoothing.** -/
theorem variance_first_step (s : SelfOrthogonal h U) (large : 100 ≤ h) (bounded : InUnit ψ) (t : ℕ) :
    ((unif (I → ZMod p)).variance fun x => walk^[t] ψ (step x U)) ≤ 1 / 36 ^ t + 1 / 2 ^ 100 := by
  suffices short : ∀ t ≤ 20, ∀ ψ : Code p I → ℝ, InUnit ψ →
      ((unif (I → ZMod p)).variance fun x => walk^[t] ψ (step x U)) ≤ 1 / 36 ^ t + 1 / 2 ^ 101 by
    rcases le_total t 20 with le | le
    · linarith [short t le ψ bounded]
    · obtain ⟨n, rfl⟩ := Nat.le.dest le
      simp only [Function.iterate_add_apply]
      linarith [short 20 le_rfl _ (bounded.walk n), show (0 : ℝ) ≤ 1 / 36 ^ (20 + n) by positivity]
  intro t few ψ bounded
  obtain ⟨e, size⟩ := Nat.le.dest s.two_mul_le
  obtain ⟨Z, self, onto, rfl⟩ := exists_selfDual s (by omega) size
  have long : Fintype.card (Fin e) + 120 ≤ Fintype.card I := by simp; omega
  have half := dim_add_dim_dual Z
  rw [self] at half
  have card : Fintype.card (Fin e ⊕ I) = e + Fintype.card I := by simp
  have t0 := mul_nonneg (t.cast_nonneg (α := ℝ)) tiny_pos.le
  let up (V : Code p (Fin e ⊕ I)) : ℝ := ψ (shortened V)
  have unit : InUnit up := fun _ => bounded _
  let Ψ (S : Code p (Fin e ⊕ I)) : ℝ := average Z up (Classical.epsilon fun V : Code p _ => V.dual = V ∧ Z ⊔ V = S)
  have unit' : InUnit Ψ := fun _ => average_mem unit _
  have first := variance_le_of_near (unif (I → ZMod p)) (φ := fun x => walk^[t] ψ (step x (shortened Z)))
    (ψ := fun x => walk^[t] up (step (Sum.elim 0 x) Z)) (fun _ => bounded.walk t _) fun _ => unit.walk t _
  have first' := ex_abs_sub_le (unif (I → ZMod p)) (φ := fun x => walk^[t] ψ (step x (shortened Z)))
    (ψ := fun x => walk^[t] up (step (Sum.elim 0 x) Z)) (fun _ => bounded.walk t _) (fun _ => unit.walk t _) t0
    (pr_dual_shortened self onto long) fun x new => by
      rw [← shortened_step]; exact walk_shortened bounded long t (dual_step self) (projects_step onto new)
  have middle : ((unif (I → ZMod p)).variance fun x => walk^[t] up (step (Sum.elim 0 x) Z)) =
      (unif _).variance fun x => walk^[t] up (step x Z) := by
    rw [Law.variance_eq, Law.variance_eq, ex_step_elim self.ge onto (walk^[t] up), ex_step_elim self.ge onto fun V => walk^[t] up V ^ 2]
    rfl
  have second := variance_le_of_near (unif _) (φ := fun x => walk^[t] up (step x Z)) (ψ := fun x => grown Ψ t (Z ⊔ line x))
    (fun _ => unit.walk t _) fun _ => InUnit.ex (fun _ => unit' _) _
  have second' := ex_abs_sub_le (unif _) (φ := fun x => walk^[t] up (step x Z)) (ψ := fun x => grown Ψ t (Z ⊔ line x))
    (fun _ => unit.walk t _) (fun _ => InUnit.ex (fun _ => unit' _) _) t0 (pr_mem_code_le (W := Z) (by omega)) fun x new => by
      have span : Z ⊔ step x Z = Z ⊔ line x := by rw [sup_step self self (by rwa [sup_idem]), sup_idem]
      rw [← span, ← walk_average (W := Z) fun g a => by
        rw [← step_smul, a.smul_of_le le_rfl, ← step_add (x := x) self.ge (self.le (a.sub_mem x)), add_sub_cancel]]
      refine walk_near_grown (average_mem unit) unit' self (fun V a => ?_) t (dual_step self) (by rw [span, dim_sup_line new]; omega)
      have spec := Classical.epsilon_spec (p := fun V' : Code p _ => V'.dual = V' ∧ Z ⊔ V' = Z ⊔ V) ⟨V, a, rfl⟩
      exact eq_of_sup_eq (invariant_average _ _) self spec.1 a spec.2
  have field : (1 : ℝ) / p ^ t ≤ 1 / 36 ^ t := by gcongr; linarith [p_large (p := p)]
  have little : tiny ≤ 1 / 2 ^ 200 := by norm_num [tiny, negligible]
  have small : t * tiny ≤ 20 * (1 / 2 ^ 200) := mul_le_mul (by exact_mod_cast few) little tiny_pos.le (by norm_num)
  linarith only [little, first, first', middle, second, second', field, small, variance_grown unit' Z t]

end EKEX.Masks
