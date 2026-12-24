import EKEX.Ends.Families
import EKEX.Ends.Matching

/-! # A few eligible checks tell most coordinates apart

Write `s` eligible vectors under each other. A column repeats an earlier one with a small probability, so that many repeats are
exponentially unlikely. This outweighs the choice of the `s` vectors among the checks of a random code. -/

noncomputable section
namespace EKEX.Ends
open Geometry Finset LinearCode
variable {p : ℕ} [Modulus p] {I α : Type} [Coordinates I] {h s w : ℕ} {𝓔 : Finset (I → ZMod p)} {μ : Law (ZMod p)} {ω q N : ℝ}

theorem ex_two_pow_repeats [DecidableEq α] (ρ : Law α) (rare : ∀ T : Finset α, #T ≤ Fintype.card I → ρ.pr (· ∈ T) ≤ q) (S : Finset I) :
    ((ρ.iid I).ex fun x => (2 : ℝ) ^ #S / 2 ^ #(S.image x)) ≤ (1 + q) ^ #S := by
  have q0 := (Law.pr_nonneg ..).trans (rare ∅ (Nat.zero_le _))
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S n ih =>
    rw [Law.ex_pi_update _ i, card_insert_of_notMem n, pow_succ (1 + q)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [← Law.ex_mul_const]
    refine Law.ex_mono _ fun x => ?_
    rw [ρ.ex_congr (ψ := fun a => (2 : ℝ) ^ #S / 2 ^ #(S.image x) * if a ∈ S.image x then 2 else 1) fun a => ?_, Law.ex_const_mul, Law.ex_ite]
    · exact mul_le_mul_of_nonneg_left (by linarith [rare (S.image x) (card_image_le.trans (card_le_univ S))]) (by positivity)
    rw [image_insert, Function.update_self, image_congr (g := x) fun j m => Function.update_of_ne (by rintro rfl; exact n m) a x]
    split <;> rename_i m
    · rw [insert_eq_of_mem m]; ring
    · rw [card_insert_of_notMem m, pow_succ, pow_succ]; field_simp

theorem tellApart_of_image (x : I → Fin s → ZMod p) (many : Fintype.card I ≤ #(univ.image x) + w) : TellApart (2 * w) fun t i => x i t := by
  classical
  refine ⟨({i | ∃ j, j ≠ i ∧ x j = x i} : Finset I), ?_, fun i n j e => not_not.1 fun ne => n (mem_filter.2 ⟨mem_univ i, j, ne, funext e⟩)⟩
  generalize hB : ({i | ∃ j, j ≠ i ∧ x j = x i} : Finset I) = B
  have : ∑ y ∈ univ.image x, (#{i ∈ B | x i = y} + 2) ≤ ∑ y ∈ univ.image x, 2 * #{i | x i = y} := sum_le_sum fun y m => by
    have : 0 < #{i | x i = y} := card_pos.2 ((mem_image.1 m).imp fun _ => mem_filter.2)
    have := card_le_card (filter_subset_filter (x · = y) (subset_univ B))
    rcases ({i ∈ B | x i = y} : Finset I).eq_empty_or_nonempty with e | ⟨i, k⟩
    · rw [e, card_empty]; omega
    simp only [← hB, mem_filter, mem_univ, true_and] at k
    obtain ⟨⟨j, ne, e⟩, k⟩ := k
    have : 1 < #{i | x i = y} := one_lt_card.2 ⟨j, by simp [e, k], i, by simp [k], ne⟩
    omega
  rw [sum_add_distrib, ← mul_sum, ← card_eq_sum_card_fiberwise fun i _ => mem_image_of_mem x (mem_univ i),
    ← card_eq_sum_card_fiberwise fun i _ => mem_image_of_mem x (mem_univ i), sum_const, smul_eq_mul, card_univ] at this
  omega

/-- Some `s` independent eligible checks have more than `w` repeated columns. -/
def Crowded (𝓔 : Finset (I → ZMod p)) (s w : ℕ) (X : Code p I) : Prop := ∃ x : I → Fin s → ZMod p,
  ((∀ t, (x · t) ∈ 𝓔) ∧ #(univ.image x) + w < Fintype.card I ∧ dim (Submodule.span (ZMod p) (Set.range fun t => (x · t))) = s) ∧
    Submodule.span (ZMod p) (Set.range fun t => (x · t)) ≤ X.dual

theorem Family.pr_crowded (F : Family 𝓔 μ ω) (q0 : 0 ≤ q) (spread : Fintype.card I * μ.collision ^ s ≤ q ^ 2)
    (long : 2 * (s + h) + 130 ≤ Fintype.card I) (small : s ≤ 1000) :
    (randomCode p I h).pr (Crowded 𝓔 s w) ≤ (1 + q) ^ Fintype.card I / 2 ^ w / ω ^ s * (2 / ((p : ℝ) ^ h) ^ s) := by
  have p0 := p_pos (p := p)
  refine pr_exists_le_num _ ?_ (by positivity) fun x k =>
    (pr_le_dual k.2.2 long (by omega)).2.trans (div_le_div_of_nonneg_right (by unfold negligible; norm_num) (by positivity))
  rw [le_div_iff₀ (pow_pos F.pos s)]
  refine (num_mul_le_pr ((μ.iid (Fin s)).iid I) fun x k => ⟨?_, ?_⟩).trans ((Law.pr_ge_le _ (c := 2 ^ w) (fun _ => by positivity)
    (by positivity)).trans (div_le_div_of_nonneg_right (ex_two_pow_repeats (q := q) _ (fun T few => ?_) univ) (by positivity)))
  · simp only [Law.mass_pi]; rw [prod_comm]
    exact le_of_eq_of_le (by simp) (prod_le_prod₀ (fun _ _ => F.pos.le) fun t _ => F.likely _ (k.1 t))
  · rw [le_div_iff₀ (by positivity), ← pow_add, card_univ]; exact pow_le_pow_right₀ one_le_two (by have := k.2.1; omega)
  have collide : ∑ y, (μ.iid (Fin s)).mass y ^ 2 = μ.collision ^ s := by
    simp only [sq]; rw [← Law.ex_eq_sum_mass, funext (Law.mass_pi _), Law.ex_pi_prod _ fun _ => μ.mass]; simp [Law.collision]
  rw [Law.pr_mem]
  exact le_of_abs_le (abs_le_of_sq_le_sq (sq_sum_le_card_mul_sum_sq.trans ((mul_le_mul (Nat.cast_le.2 few)
    ((sum_le_sum_of_subset_of_nonneg (subset_univ T) fun _ _ _ => sq_nonneg _).trans collide.le)
    (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)).trans spread)) q0)

theorem Family.rich (F : Family 𝓔 μ ω) {X : Code p I} (unrelated : ∀ j < s, ¬Related 𝓔 j X) (roomy : ¬Crowded 𝓔 s w X) :
    Rich s (2 * w) (checks 𝓔 X) := fun C sub many => by
  obtain ⟨S, inside, rfl, free, -⟩ := F.exists_independent unrelated sub many
  obtain ⟨z, inj, range⟩ : ∃ z : Fin #S → I → ZMod p, z.Injective ∧ Set.range z = S :=
    ⟨fun t => S.equivFin.symm t, Subtype.val_injective.comp S.equivFin.symm.injective,
      Set.ext fun y => ⟨fun ⟨t, e⟩ => e ▸ (S.equivFin.symm t).2, fun m => ⟨S.equivFin ⟨y, m⟩, by simp⟩⟩⟩
  have mem (t) : z t ∈ S := mem_coe.1 (range ▸ Set.mem_range_self t)
  refine ⟨z, fun t => inside (mem t), fun t t' c e => not_not.1 fun ne => (independent_erase free (mem t)).2 ?_,
    tellApart_of_image (fun i t => z t i) (not_lt.1 fun few => roomy ⟨_, ⟨fun t => (mem_checks.1 (sub (inside (mem t)))).1, few, ?_⟩, ?_⟩)⟩
  · exact Set.mem_of_eq_of_mem e (Submodule.smul_mem _ c (Submodule.subset_span (by simp [mem t', inj.ne (Ne.symm ne)])))
  · exact (congrArg (fun T => dim (Submodule.span (ZMod p) T)) range).trans free
  · exact Submodule.span_le.2 (Set.forall_mem_range.2 fun t => (mem_checks.1 (sub (inside (mem t)))).2)

theorem pr_not_heavy (even : 2 * h ≤ Fintype.card I) (light : w + h + Fintype.card I / 5 + 130 ≤ Fintype.card I) :
    ((randomCode p I h).pr fun X => ¬Heavy w X) ≤ 1 / 2 ^ 20 := by
  have q := p_large (p := p)
  refine (Law.pr_mono _ (E' := fun X => ∃ B : Finset I, #B ≤ w ∧ ∃ c, (c ∈ space p B ∧ c ≠ 0) ∧ c ∈ X) fun X n => ?_).trans
    ((pr_exists_le_num _ (n := p ^ (Fintype.card I / 5 + 1)) ?_ (by positivity) fun B le =>
      pr_exists_le_num _ (n := p ^ w) ((num_mono fun _ k => k.1).trans (by rw [num_mem, dim_space]; exact p_pow_le le)) (by positivity)
        fun c k => pr_mem_randomCode even (by omega) k.2).trans ?_)
  · simp only [Heavy, not_forall] at n
    obtain ⟨B, le, c, m, on, ne⟩ := n
    exact ⟨B, le, c, ⟨on, ne⟩, m⟩
  · refine (num_le_card fun B _ => mem_univ B).trans (le_trans ?_ (pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ^ 5 ≤ p by linarith) _))
    rw [card_univ, Fintype.card_finset, ← pow_mul]; push_cast; exact pow_le_pow_right₀ one_le_two (by omega)
  · refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (p_pow_div_le (p := p) (a := Fintype.card I / 5 + 1 + w + (h + 1))
      (b := Fintype.card I) (k := 5) (by omega)) (show (0 : ℝ) ≤ 1.01 by norm_num)).trans (by norm_num))
    simp only [pow_add]; ring

end EKEX.Ends
