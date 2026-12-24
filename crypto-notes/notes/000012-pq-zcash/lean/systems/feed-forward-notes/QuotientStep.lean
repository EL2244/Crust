import Mathlib
open Finset Polynomial
namespace TileQuotient
variable {K : Type*} [Field K]

theorem deg_mod (l : ℕ) (hl : 0 < l) (z : K) : (X ^ l - C z : K[X]).degree = l := degree_X_pow_sub_C hl z

/-- g = W + (X^l - z) q differs from f if W is not the residue E of f (any q) -/
theorem g_ne (l : ℕ) (hl : 0 < l) (z : K) (f E W q : K[X]) (hE : E.degree < l) (hW : W.degree < l)
    (hf : X ^ l - C z ∣ f - E) (h : W ≠ E) : W + (X ^ l - C z) * q ≠ f := by
  intro e
  have : X ^ l - C z ∣ W - E := by
    have h2 : W - E = (f - E) - (X ^ l - C z) * q := by rw [← e]; ring
    rw [h2]; exact dvd_sub hf (dvd_mul_right _ _)
  exact h (sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt this
    (by rw [deg_mod l hl]; exact (degree_sub_le _ _).trans_lt (max_lt hW hE))))

theorem g_deg (l n : ℕ) (hl : 0 < l) (z : K) (W q : K[X]) (hW : W.degree < l) (hq : q.degree < (l * n : ℕ)) :
    (W + (X ^ l - C z) * q : K[X]).degree < ((l * (n + 1) : ℕ) : WithBot ℕ) := by
  refine (degree_add_le _ _).trans_lt (max_lt (hW.trans_le (by exact_mod_cast by nlinarith)) ?_)
  rw [degree_mul, deg_mod l hl, show l * (n + 1) = l + l * n by ring, Nat.cast_add]
  exact WithBot.add_lt_add_left (by simp) hq

/-- The combined evaluations of W + (X^l - z) q, expanded as in the last step of Section G. There z is zeta, and
the minus sign is a plus because the field has characteristic 2. -/
theorem a0_eq {P : Type*} (S : Finset P) (pt c : P → K) (l : ℕ) (z : K) (W q : K[X]) :
    ∑ p ∈ S, c p * (W + (X ^ l - C z) * q).eval (pt p) =
      ∑ p ∈ S, c p * W.eval (pt p) + ∑ p ∈ S, c p * pt p ^ l * q.eval (pt p) - z * ∑ p ∈ S, c p * q.eval (pt p) := by
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by simp; ring

theorem copr (l : ℕ) (z z' : K) (h : z ≠ z') : IsCoprime (X ^ l - C z : K[X]) (X ^ l - C z') := by
  refine ⟨C (z' - z)⁻¹, -C (z' - z)⁻¹, ?_⟩
  have : (C (z' - z)⁻¹ * C (z' - z) : K[X]) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr h.symm), C_1]
  rw [← this, C_sub]; ring

theorem deg_prod (l : ℕ) (hl : 0 < l) (H : Finset K) :
    (∏ z ∈ H, (X ^ l - C z) : K[X]).degree = (l * H.card : ℕ) := by
  rw [degree_prod, sum_congr rfl fun z _ => deg_mod l hl z]; simp [mul_comm]

/-- the tile polynomial exists and is unique -/
theorem tile_crt (l : ℕ) (hl : 0 < l) (H : Finset K) (E : K → K[X]) :
    ∃! f : K[X], f.degree < (l * H.card : ℕ) ∧ ∀ z ∈ H, X ^ l - C z ∣ f - E z := by
  classical
  have hm : (∏ z ∈ H, (X ^ l - C z) : K[X]).Monic :=
    monic_prod_of_monic _ _ fun z _ => monic_X_pow_sub_C z hl.ne'
  let f0 : K[X] := ∑ y ∈ H, E y * (Lagrange.basis H id y).comp (X ^ l)
  have h0 : ∀ z ∈ H, X ^ l - C z ∣ f0 - E z := by
    intro z hz
    have e : E z = ∑ y ∈ H, E y * C ((Lagrange.basis H id y).eval z) := by
      rw [sum_eq_single z]
      · have := Lagrange.eval_basis_self (v := id) (Set.injOn_id _) hz
        rw [id] at this; simp [this]
      · intro y _ hy
        have := Lagrange.eval_basis_of_ne (v := id) hy hz
        rw [id] at this; simp [this]
      · intro h; exact absurd hz h
    rw [e, ← sum_sub_distrib]
    apply dvd_sum
    intro y _
    rw [← mul_sub]
    apply Dvd.dvd.mul_left
    obtain ⟨c, hc⟩ := X_sub_C_dvd_sub_C_eval (a := z) (p := Lagrange.basis H id y)
    have := congrArg (fun p => p.comp (X ^ l)) hc
    simp only [sub_comp, mul_comp, C_comp, X_comp] at this
    exact ⟨_, this⟩
  refine existsUnique_of_exists_of_unique ⟨f0 %ₘ (∏ z ∈ H, (X ^ l - C z)), ?_, fun z hz => ?_⟩ ?_
  · rw [← deg_prod l hl]; exact degree_modByMonic_lt _ hm
  · rw [modByMonic_eq_sub_mul_div, sub_right_comm]
    exact dvd_sub (h0 z hz) ((dvd_prod_of_mem _ hz).mul_right _)
  · rintro f g ⟨a, b⟩ ⟨a', b'⟩
    have : (∏ z ∈ H, (X ^ l - C z) : K[X]) ∣ f - g := by
      apply Finset.prod_dvd_of_coprime
      · intro z _ z' _ h; exact copr l z z' h
      · intro z hz
        have := dvd_sub (b z hz) (b' z hz)
        rwa [sub_sub_sub_cancel_right] at this
    exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt this
      (by rw [deg_prod l hl]; exact (degree_sub_le _ _).trans_lt (max_lt a a')))

/-- completeness: the honest quotient exists with degree < l n -/
theorem quot_exists (l n : ℕ) (hl : 0 < l) (z : K) (f E : K[X]) (hE : E.degree < l)
    (hd : f.degree < (l * (n + 1) : ℕ)) (hf : X ^ l - C z ∣ f - E) :
    ∃ q : K[X], q.degree < (l * n : ℕ) ∧ E + (X ^ l - C z) * q = f := by
  obtain ⟨q, hq⟩ := hf
  refine ⟨q, ?_, by rw [← hq]; ring⟩
  have : (f - E).degree < (l * (n + 1) : ℕ) :=
    (degree_sub_le _ _).trans_lt (max_lt hd (hE.trans_le (by exact_mod_cast by nlinarith)))
  rw [hq, degree_mul, deg_mod l hl, show l * (n + 1) = l + l * n by ring, Nat.cast_add] at this
  exact (WithBot.add_lt_add_iff_left (by simp)).mp this

variable [Fintype K] [DecidableEq K] {P : Type*} [Fintype P] [DecidableEq P]

theorem lin_form (S : Finset P) (v : P → K) (p : P) (hp : p ∈ S) (hv : v p ≠ 0) (c : K) :
    (univ.filter fun g : P → K => ∑ x ∈ S, g x * v x = c).card * Fintype.card K ≤ Fintype.card (P → K) := by
  rw [← card_univ (α := K), ← card_product, ← card_univ]
  apply card_le_card_of_injOn (fun a => Function.update a.1 p a.2) (fun _ _ => mem_coe.mpr (mem_univ _))
  rintro ⟨g, a⟩ h ⟨g', a'⟩ h' e
  have h1 := (mem_filter.mp (mem_product.mp (mem_coe.mp h)).1).2
  have h2 := (mem_filter.mp (mem_product.mp (mem_coe.mp h')).1).2
  have o : ∀ x, x ≠ p → g x = g' x := fun x hx => by simpa [Function.update_of_ne hx] using congrFun e x
  have ea : a = a' := by simpa using congrFun e p
  rw [← add_sum_erase _ _ hp] at h1 h2
  have s : ∑ x ∈ S.erase p, g x * v x = ∑ x ∈ S.erase p, g' x * v x :=
    sum_congr rfl fun x hx => by rw [o x (ne_of_mem_erase hx)]
  have : g p = g' p := mul_right_cancel₀ hv (by linear_combination h1 - h2 - s)
  refine Prod.ext (funext fun x => ?_) ea
  by_cases hx : x = p
  · rw [hx]; exact this
  · exact o x hx

omit [Fintype K] [DecidableEq P] in
theorem agree (pt : P → K) (hpt : Function.Injective pt) (g f : K[X]) (n : ℕ) (hg : g.degree < n)
    (hf : f.degree < n) (h : g ≠ f) : (univ.filter fun p => g.eval (pt p) = f.eval (pt p)).card ≤ n - 1 := by
  by_contra c
  have hc : (n : WithBot ℕ) ≤ (univ.filter fun p => g.eval (pt p) = f.eval (pt p)).card := by
    exact_mod_cast (by omega)
  exact h (eq_of_degrees_lt_of_eval_index_eq _ hpt.injOn (hg.trans_le hc) (hf.trans_le hc)
    fun p hp => (mem_filter.mp hp).2)

/-- Soundness of the quotient step (one committed vector): over a uniform t-set S of the N = |P| files and uniform gamma,
Pr[the combined evaluations of W + (X^l - z) q and f agree] <= C(kk-1,t)/C(N,t) + 1/|K|, kk = l (n+1). -/
theorem qc_sample_sound (pt : P → K) (hpt : Function.Injective pt) (l n t : ℕ) (hl : 0 < l) (z : K) (f E W q : K[X])
    (hE : E.degree < l) (hW : W.degree < l) (hq : q.degree < (l * n : ℕ)) (hd : f.degree < (l * (n + 1) : ℕ))
    (hf : X ^ l - C z ∣ f - E) (h : W ≠ E) :
    ((powersetCard t (univ : Finset P) ×ˢ (univ : Finset (P → K))).filter fun a =>
      ∑ p ∈ a.1, a.2 p * (W + (X ^ l - C z) * q).eval (pt p) = ∑ p ∈ a.1, a.2 p * f.eval (pt p)).card * Fintype.card K
      ≤ ((l * (n + 1) - 1).choose t * Fintype.card K + (Fintype.card P).choose t) * Fintype.card (P → K) := by
  have hA := agree pt hpt _ f _ (g_deg l n hl z W q hW hq) hd (g_ne l hl z f E W q hE hW hf h)
  generalize W + (X ^ l - C z) * q = g at hA ⊢
  set A := univ.filter fun p => g.eval (pt p) = f.eval (pt p) with hAd
  rw [card_filter, sum_product, sum_mul]
  calc _ ≤ ∑ S ∈ powersetCard t (univ : Finset P),
        ((if S ⊆ A then Fintype.card K * Fintype.card (P → K) else 0) + Fintype.card (P → K)) := by
        apply sum_le_sum
        intro S _
        rw [← card_filter]
        split_ifs with c
        · rw [mul_comm]; exact (Nat.mul_le_mul_left _ (card_le_univ _)).trans (Nat.le_add_right _ _)
        · obtain ⟨p, hp, hn⟩ := not_subset.mp c
          rw [zero_add]
          convert lin_form S (fun p => g.eval (pt p) - f.eval (pt p)) p hp
            (sub_ne_zero.mpr fun e => hn (mem_filter.mpr ⟨mem_univ _, e⟩)) 0 using 4
          simp only [mul_sub, sum_sub_distrib, sub_eq_zero]
    _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, card_powersetCard,
          card_univ, add_mul, mul_assoc]
        refine Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _
        refine le_trans (card_le_card (t := powersetCard t A) fun S hS => ?_) ?_
        · exact mem_powersetCard.mpr ⟨(mem_filter.mp hS).2, (mem_powersetCard.mp (mem_filter.mp hS).1).2⟩
        · rw [card_powersetCard]; exact Nat.choose_le_choose t hA

omit [Fintype K] [DecidableEq K] in
/-- the degree bound on q is needed: without it any W agrees with f on all files p with p^l != z -/
theorem need_degree (pt : P → K) (hpt : Function.Injective pt) (l : ℕ) (z : K) (f W : K[X]) :
    ∃ q : K[X], ∀ p, pt p ^ l ≠ z → (W + (X ^ l - C z) * q).eval (pt p) = f.eval (pt p) := by
  refine ⟨Lagrange.interpolate univ pt fun p => (f - W).eval (pt p) / (pt p ^ l - z), fun p hp => ?_⟩
  have := sub_ne_zero.mpr hp
  rw [eval_add, eval_mul, Lagrange.eval_interpolate_at_node _ hpt.injOn (mem_univ p)]
  simp only [eval_sub, eval_pow, eval_X, eval_C]
  field_simp
  ring
end TileQuotient
#print axioms TileQuotient.need_degree
#print axioms TileQuotient.g_ne
#print axioms TileQuotient.g_deg
#print axioms TileQuotient.a0_eq
#print axioms TileQuotient.tile_crt
#print axioms TileQuotient.quot_exists
#print axioms TileQuotient.lin_form
#print axioms TileQuotient.agree
#print axioms TileQuotient.qc_sample_sound
