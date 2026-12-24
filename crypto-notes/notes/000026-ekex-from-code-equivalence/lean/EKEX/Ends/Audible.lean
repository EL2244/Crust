import EKEX.Ends.Attempt

/-! # Nearly every eligible parity check can be heard

The listener is good only on average, and the solver has only one code. But given that `z` is a parity check, the shortened code
is uniform among the codes that `z` checks, and the random steps then make its choice all but irrelevant. -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset LinearCode Classical
variable {p : ℕ} [Modulus p] {I J K U : Type} [Coordinates I] [Coordinates J] [Coordinates K] [Coordinates U] {a b h : ℕ}

/-- Given a parity check, the shortened code is uniform among those that the rest of the check still checks. -/
theorem ex_shortened_le (size : h = a + Fintype.card J) (even : 2 * h ≤ Fintype.card (J ⊕ I)) (u : J → ZMod p) (z : I → ZMod p)
    {F : Code p I → ℝ} (F0 : ∀ X, 0 ≤ F X) :
    ((randomCode p (J ⊕ I) h).ex fun Y =>
        if Sum.elim u z ∈ Y.dual ∧ Sum.elim u z ∉ Y ∧ Independent (Fintype.card J) Y then F (shortened Y) else 0) ≤
      ((randomCode p (J ⊕ I) h).pr fun Y => Sum.elim u z ∈ Y.dual) * (uniformOn (Checked z a)).ex F := by
  let E (Y : Code p (J ⊕ I)) : Prop := Sum.elim u z ∈ Y.dual ∧ Checked z a (shortened Y)
  have nonneg (P : Prop) [Decidable P] (X) : 0 ≤ if P then F X else 0 := ite_nonneg (F0 X) le_rfl
  calc _ ≤ (randomCode p (J ⊕ I) h).ex fun Y => if E Y then F (shortened Y) else 0 := by
        refine Law.ex_mono_support _ fun Y m => ?_
        split
        case isFalse => exact nonneg ..
        next k =>
        have s := (mem_support_randomCode even).1 m
        have d := k.2.2 (univ.disjSum ∅) (by simp)
        refine (ite_eq_left ⟨k.1, ⟨orth_minor s.1 bot_le, ?_⟩, fun c l => ?_, fun l => k.2.1 ?_⟩).ge
        · have := d.projects.dim_minor s.1 ⊥; rw [dim_bot, s.2, ← shortened] at this; omega
        · simpa [sumElim_dotProduct_sumElim] using k.1 _ (mem_shortened.1 l)
        · rw [mem_shortened] at l
          rwa [sub_eq_zero.1 (detects_iff.1 d _ (mem_space.2 <| by rintro (j | i) n; exacts [by simp at n, sub_self _]) (sub_mem k.1 (s.1 l)))]
    _ ≤ (fixing (line z)).ex fun g => (randomCode p (J ⊕ I) h).ex fun Y => if E Y then F (g • shortened Y) else 0 := by
        refine Law.const_le_ex_support _ fun g m => ?_
        have fix := (mem_support_fixing.1 m).inv
        refine le_of_le_of_eq (Law.ex_mono _ fun Y => ?_) (ex_randomCode_smul ((1 : Isom p J).sum g⁻¹) _)
        have moved : shortened ((1 : Isom p J).sum g⁻¹ • Y) = g⁻¹ • shortened Y := minor_smul ..
        by_cases k : E Y
        case neg => rw [ite_eq_right k]; exact nonneg ..
        have check := (smul_mem_smul (g := (1 : Isom p J).sum g⁻¹)).2 k.1
        rw [Isom.sum_smul, fix z (self_mem_line z), one_smul, smul_dual] at check
        have still : E ((1 : Isom p J).sum g⁻¹ • Y) := ⟨check, (isOrbit_checked z a _ k.2 _).2 ⟨_, fix, moved.symm⟩⟩
        rw [ite_eq_left k, ite_eq_left still, moved, smul_inv_smul]
    _ ≤ _ := by
        rw [Law.ex_comm, Law.pr_eq, ← Law.ex_mul_const]
        refine Law.ex_mono _ fun Y => ?_
        by_cases k : E Y
        · simp only [ite_eq_left k, ite_eq_left k.1, one_mul, ← fixing_orbit (isOrbit_checked z a _ k.2), Law.ex_map, le_refl]
        · simp only [ite_eq_right k, Law.ex_const]; exact mul_nonneg (by split <;> norm_num) (Law.ex_nonneg _ _ F0)

namespace Search
variable {S : Search p J K U} {Λ : Commitment p (K ⊕ U) → Law (K ⊕ U → ZMod p)} {ν : Law (K ⊕ U → ZMod p)} {κ q u θ : ℝ}
  {z : J ⊕ (K ⊕ U) → ZMod p}

/-- A check is hit if it is rightly posed and the listener outputs any of its `p - 1` multiples. -/
theorem Fits.le_pr_hits (F : S.Fits ν κ) (placed : S.InPlace z) {g : Code p (K ⊕ U) → ℝ} (g0 : ∀ C, 0 ≤ g C)
    (heard : ∀ C (c : ZMod p), c ≠ 0 → g C ≤ (Λ (commit C (unmarked (z ∘ Sum.inr)))).mass (c • unmarked (z ∘ Sum.inr)))
    (n : unmarked (z ∘ Sum.inr) ≠ 0) (X : Code p (K ⊕ U)) :
    κ * (p - 1) * ((pose S.d S.t X).ex fun x => if Posed (z ∘ Sum.inr) x then g x.1 else 0) ≤ (S.ask Λ X).pr (Hits (z ∘ Sum.inr)) := by
  have guessed := F.guessed z placed
  generalize z ∘ Sum.inr = y at *
  rw [ask, Law.pr_bind, Law.ex_prod, ← Law.ex_const_mul]
  refine Law.ex_mono _ fun x => ?_
  split
  case isFalse => rw [mul_zero]; exact Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..
  next posed =>
  refine le_trans ?_ (S.marks.mass_mul_le_ex (fun _ => Law.pr_nonneg ..) (y ∘ Sum.inl))
  rw [mul_assoc]
  refine mul_le_mul guessed ?_ (mul_nonneg (by linarith [p_large (p := p)]) (g0 _)) (Law.mass_nonneg ..)
  rw [Law.pr_map, (same_commitment (z := unmarked y)).2 (by
    convert posed.1 using 1; ext (k | i) <;> simp [unmarked])]
  refine le_trans ?_ (Law.pr_mono _ (E := (· ∈ (univ.erase (0 : ZMod p)).image (· • unmarked y))) fun w m =>
    let ⟨c, k, e⟩ := mem_image.1 m; ⟨posed, rfl, c, ne_of_mem_erase k, e.symm⟩)
  rw [Law.pr_mem, sum_image fun a _ b _ e => smul_left_injective _ n e]
  refine le_of_eq_of_le ?_ (sum_le_sum fun c m => heard x.1 c (ne_of_mem_erase m))
  rw [sum_erase_eq_sub (mem_univ _), sum_const, card_univ, ZMod.card, nsmul_eq_mul, sub_one_mul]

/-- **Few parity checks are faint.** The chance of a given one rarely falls below `θ` times its mean. -/
theorem Fits.pr_faint (F : S.Fits ν κ) (hears : Hears ν (b + S.t + 1) Λ q u) (size : h = b + S.d + Fintype.card J) (large : 65 ≤ b)
    (long : 2 * (h + S.t) + 140 ≤ Fintype.card (K ⊕ U)) (q0 : 1 / 2 ^ 100 ≤ q) (u0 : 0 < u) (θ1 : θ < 1) (z : J ⊕ (K ⊕ U) → ZMod p)
    (eligible : 0 < S.share z) :
    ((randomCode p _ h).pr fun X => (z ∈ X.dual ∧ z ∉ X ∧ Independent (Fintype.card J) X) ∧
        S.chance Λ X z < θ * (κ * (p - 1) * (luck p S.d S.t * u))) ≤
      ((randomCode p _ h).pr fun X => z ∈ X.dual) * (1.002 * forgetting p 10 1 ^ (S.d + S.t) / q / (1 - θ) ^ 2) := by
  have p0 := p_pos (p := p)
  have scale : 0 < κ * (p - 1) := mul_pos F.pos (by linarith [p_large (p := p)])
  have mean0 : 0 < κ * (p - 1) * (luck p S.d S.t * u) := mul_pos scale (by unfold luck; positivity)
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos (sub_pos.2 θ1) 2)]
  calc _ ≤ (randomCode p _ h).ex fun X => ((unif (Equiv.Perm _)).cond fun π => S.InPlace (z ∘ π)).ex fun π =>
        if z ∘ π ∈ (X.restrict π).dual ∧ z ∘ π ∉ X.restrict π ∧ Independent (Fintype.card J) (X.restrict π) then
          shortfall (κ * (p - 1) * (luck p S.d S.t * u)) ((S.ask Λ (shortened (X.restrict π))).pr (Hits ((z ∘ π) ∘ Sum.inr))) else 0 := by
        rw [Law.pr_eq, ← Law.ex_mul_const]
        refine Law.ex_mono _ fun X => ?_
        split
        case isFalse => rw [zero_mul]; exact Law.ex_nonneg _ _ fun π => ite_nonneg (sq_nonneg _) le_rfl
        next k =>
        rw [one_mul]
        refine (pow_le_pow_left₀ (sub_pos.2 θ1).le (le_max_of_le_left (sub_le_sub_left ((div_le_iff₀ mean0).2 k.2.le) 1)) 2).trans
          ((shortfall_ex_le ..).trans (Law.ex_mono _ fun π => (ite_eq_left ?_).ge))
        exact ⟨(comp_mem_dual π).2 k.1.1, mt (smul_mem_smul (g := .ofPerm π)).1 k.1.2.1, k.1.2.2.restrict π⟩
    _ ≤ _ := by
        rw [Law.ex_comm]
        refine Law.ex_le_const_support _ fun π m => ?_
        have placed := ((Law.mem_support_cond eligible).1 m).2
        rw [← Law.pr_congr _ fun X => comp_mem_dual (X := X) (z := z) π]
        generalize z ∘ π = y at *
        obtain ⟨g, top, bound, common, good, heard⟩ := hears _ (F.opens y placed)
        have n : unmarked (y ∘ Sum.inr) ≠ 0 := fun e => by
          simpa using F.rigid _ (F.opens y placed) 0 (by rw [zero_smul, ← e]; exact F.opens y placed)
        have a := ex_shortened_le size (by rw [Fintype.card_sum]; omega) (y ∘ Sum.inl) (y ∘ Sum.inr)
          (F := fun X => shortfall (κ * (p - 1) * (luck p S.d S.t * u)) ((S.ask Λ X).pr (Hits (y ∘ Sum.inr)))) fun _ => sq_nonneg _
        have b := ex_shortfall_le (z := y ∘ Sum.inr) (d := S.d) (fun e => n (by rw [e]; ext (k | i) <;> rfl)) large (by omega) q0 u0 bound common good
          fun X => (le_div_iff₀' scale).2 (F.le_pr_hits placed (fun C => (bound C).1) heard n X)
        simp only [shortfall, div_div] at b
        replace a := a.trans (mul_le_mul_of_nonneg_left b (Law.pr_nonneg ..))
        rw [Sum.elim_comp_inl_inr, ← randomCode_restrict π] at a
        exact a

end Search

end EKEX.Ends
