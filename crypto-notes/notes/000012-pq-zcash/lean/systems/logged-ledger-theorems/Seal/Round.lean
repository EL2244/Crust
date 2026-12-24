import PolyMultipliers.CompilerLastRound
import PolyMultipliers.LevelDefinitions
/-! Quadratic rounds (eq, sum, cross) and closings as reductions of claims. Signs for any characteristic. -/
open Finset Module AffineMap
open scoped Classical NNReal
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace Seal
open PolyMultLevels
variable {F O O' : Type}
/-- π turns the claim "v = t" into "v' = t' o": a false claim stays false off the bad sets (their densities are the labels),
a true claim stays true at all coins. -/
def Red (π : F → Proto (O × F)) (t : F) (t' : O → F) : Prop :=
  (∀ v, v ≠ t → (π v).RBR fun o => o.2 ≠ t' o.1) ∧ (π t).Complete fun o => o.2 = t' o.1
def seq (π : F → Proto (O × F)) (f : O → F → Proto (O' × F)) (v : F) : Proto (O' × F) := (π v).bind fun o => f o.1 o.2
theorem Red.seq {π : F → Proto (O × F)} {t t'} {f : O → F → Proto (O' × F)} {t''} (h : Red π t t')
    (k : ∀ o, Red (f o) (t' o) t'') : Red (seq π f) t t'' :=
  ⟨fun v n => (Proto.rbr_bind _ _).2 ((h.1 v n).mono fun o x => (k o.1).1 _ x),
    (Proto.complete_bind _ _).2 (h.2.mono fun o x => x ▸ (k o.1).2)⟩
/-- No round: the verifier computes o and g v. -/
def ret (o : O) (g : F → F) (v : F) : Proto (O × F) := .done (o, g v)
theorem red_ret {o : O} {g : F → F} (hg : Function.Injective g) {t} {t' : O → F} (e : g t = t' o) : Red (ret o g) t t' :=
  ⟨fun _ n x => n (hg (x.trans e.symm)), e⟩
theorem Red.congr {π : F → Proto (O × F)} {t s t' s'} (h : Red π t t') (e : s = t) (e' : ∀ o, s' o = t' o) : Red π s s' := by
  rw [e, funext e']; exact h

variable [Field F] [Fintype F] {M : Type} [AddCommGroup M] [Module F M]
def ev (c : F × F × F) (z : F) : F := c.1 + c.2.1 * z + c.2.2 * z ^ 2
theorem roots2 {c c' : F × F × F} (n : c ≠ c') : #{z | ev c z = ev c' z} ≤ 2 := by
  let p : Polynomial F := .C (c.1 - c'.1) + .C (c.2.1 - c'.2.1) * .X + .C (c.2.2 - c'.2.2) * .X ^ 2
  have p0 : p ≠ 0 := fun z => n (by
    have a := congrArg (·.coeff 0) z; have b := congrArg (·.coeff 1) z; have d := congrArg (·.coeff 2) z
    simp [p, Polynomial.coeff_X, Polynomial.coeff_C, -map_sub, sub_eq_zero] at a b d
    exact Prod.ext a (Prod.ext b d))
  refine (Polynomial.card_le_degree_of_subset_roots (p := p) fun z h => (Polynomial.mem_roots p0).2 ?_).trans (by
    simp only [p]; compute_degree)
  have := (mem_filter.1 h).2
  simp only [p, ev, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at this ⊢
  linear_combination this
/-- Two coefficients are sent, v fixes the third; the coin is read through κ. -/
noncomputable def quad (d : ℕ) (mk : F → F × F → F × F × F) (κ : F → F) (v : F) : Proto (F × F) :=
  .send (F × F) fun m => .coin (d / Fintype.card F) F fun y => .done (κ y, ev (mk v m) (κ y))
theorem red_quad {d mk κ} {ℓ : F × F × F → F} (h1 : ∀ v m, ℓ (mk v m) = v) (h2 : ∀ c, ∃ m, mk (ℓ c) m = c)
    (hκ : ∀ S : Finset F, #S ≤ 2 → #{y | κ y ∈ S} ≤ d) (c) : Red (quad d mk κ) (ℓ c) (ev c) :=
  ⟨fun v n m => ⟨fun y => ev (mk v m) (κ y) = ev c (κ y), (Pr_le_of_card (le_trans (by simp)
    (hκ _ (roots2 fun e => n ((h1 v m).symm.trans (congrArg ℓ e)))))).trans_eq (by simp), fun _ x => x⟩,
    (h2 c).imp fun _ e _ => congrArg (ev · _) e⟩
noncomputable def eq1 (r : F) := quad 2 (fun v m => (v - r * (m.1 + m.2), m)) id
noncomputable def sum1 := quad 2 (fun (v : F) m => (m.1, v - 2 * m.1 - m.2, m.2)) id
noncomputable def cross1 := quad 3 (fun (v : F) m => (m.1, v, m.2)) fun y => if y = 0 then 1 else y
theorem red_eq1 (r : F) (c) : Red (eq1 r) ((1 - r) * ev c 0 + r * ev c 1) (ev c) :=
  red_quad (ℓ := fun c => (1 - r) * ev c 0 + r * ev c 1) (fun _ _ => by simp only [ev]; ring)
    (fun c => ⟨c.2, Prod.ext (by simp only [ev]; ring) rfl⟩) (by simp) c
theorem red_sum1 (c : F × F × F) : Red sum1 (ev c 0 + ev c 1) (ev c) :=
  red_quad (ℓ := fun c => ev c 0 + ev c 1) (fun _ _ => by simp only [ev]; ring)
    (fun c => ⟨(c.1, c.2.2), Prod.ext rfl (Prod.ext (by simp only [ev]; ring) rfl)⟩) (by simp) c
theorem red_cross1 (c : F × F × F) : Red cross1 c.2.1 (ev c) :=
  red_quad (ℓ := (·.2.1)) (fun _ _ => rfl) (fun c => ⟨(c.1, c.2.2), rfl⟩) (fun S h => (card_le_card (t := insert 0 S) fun y a => by
    by_cases z : y = 0 <;> simp_all).trans ((card_insert_le _ _).trans (by omega))) c

abbrev Cube (n : ℕ) := Fin n → Bool
noncomputable def mle {n : ℕ} (t : Cube n → M) (r : Fin n → F) : M := ∑ c, eqw r c • t c
theorem sum_cons {n : ℕ} (f : Cube (n + 1) → M) : ∑ c, f c = ∑ c : Cube n, (f (Fin.cons false c) + f (Fin.cons true c)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib, add_comm]; rfl
noncomputable def half {n : ℕ} (t : Cube (n + 1) → M) (y : F) (c : Cube n) : M := lineMap (t (Fin.cons false c)) (t (Fin.cons true c)) y
theorem mle_succ {n : ℕ} (t : Cube (n + 1) → M) (r : Fin (n + 1) → F) : mle t r = mle (half t (r 0)) (Fin.tail r) := by
  rw [mle, sum_cons]
  exact sum_congr rfl fun c _ => by simp [eqw, half, Fin.prod_univ_succ, lineMap_apply_module, smul_smul, mul_comm, Fin.tail]
theorem mle_zero (t : Cube 0 → M) (r : Fin 0 → F) : mle t r = ∑ c, t c := by simp [mle, eqw]
theorem map_mle {M' : Type} [AddCommGroup M'] [Module F M'] (φ : M →ᵃ[F] M') : ∀ {n} (t : Cube n → M) (r : Fin n → F),
    φ (mle t r) = mle (fun c => φ (t c)) r
  | 0, _, _ => by simp only [mle_zero, Fintype.sum_unique]
  | _ + 1, t, r => by rw [mle_succ, mle_succ, map_mle φ]; simp only [half, apply_lineMap]; rfl
/-- Q is quadratic on lines. -/
def Quad (Q : M → F) : Prop := ∀ x y, ∃ c, ∀ z, Q (lineMap x y z) = ev c z
theorem Quad.add {Q R : M → F} (a : Quad Q) (b : Quad R) : Quad fun x => Q x + R x := fun x y =>
  let ⟨c, p⟩ := a x y; let ⟨d, q⟩ := b x y; ⟨c + d, fun z => by simp only [p, q, ev, Prod.fst_add, Prod.snd_add]; ring⟩
theorem quad_mul (a b : M →ᵃ[F] F) : Quad fun x => a x * b x := fun x y =>
  ⟨(a x * b x, a x * (b y - b x) + (a y - a x) * b x, (a y - a x) * (b y - b x)), fun z => by
    simp only [apply_lineMap, lineMap_apply_ring, ev]; ring⟩
theorem quad_aff (a : M →ᵃ[F] F) : Quad a := by simpa using quad_mul a (const F M 1)
theorem quad_sum {ι : Type} (s : Finset ι) {Q : ι → M → F} (h : ∀ i, Quad (Q i)) : Quad fun x => ∑ i ∈ s, Q i x := by
  induction s using Finset.induction_on with
  | empty => exact quad_aff (const F M 0)
  | insert i s n ih => simpa [sum_insert n] using (h i).add ih
theorem Quad.half {Q : M → F} (h : Quad Q) {n} (S : Cube (n + 1) → M) (w : Cube n → F) :
    ∃ c, ∀ z : F, ∑ i, w i * Q (half S z i) = ev c z := by
  choose c e using fun i : Cube n => h (S (Fin.cons false i)) (S (Fin.cons true i))
  exact ⟨∑ i, w i • c i, fun z => by simp only [Seal.half, e, ev, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, sum_mul, mul_add, mul_assoc, sum_add_distrib]⟩
/-- Rounds on the bits of a cube, low bit first. -/
noncomputable def rounds : (n : ℕ) → (Fin n → F → Proto (F × F)) → F → Proto ((Fin n → F) × F)
  | 0, _ => ret 0 id
  | n+1, π => seq (π 0) fun y => seq (rounds n (Fin.tail π)) fun r => ret (Fin.cons y r) id
theorem red_eq {Q : M → F} (h : Quad Q) : ∀ {n} (S : Cube n → M) (r : Fin n → F),
    Red (rounds n fun i => eq1 (r i)) (mle (fun c => Q (S c)) r) fun r' => Q (mle S r')
  | 0, _, _ => red_ret Function.injective_id (by simp [mle_zero])
  | n + 1, S, r => by
    obtain ⟨c, e⟩ := h.half S (eqw (Fin.tail r))
    refine ((red_eq1 (r 0) c).congr ?_ e).seq fun y => (red_eq h (half S y) (Fin.tail r)).seq fun r' =>
      red_ret Function.injective_id (by simp [mle_succ])
    simp only [mle_succ, ← e, half, lineMap_apply_zero, lineMap_apply_one]
    simp only [mle, half, lineMap_apply_ring, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
theorem red_sum {Q : M → F} (h : Quad Q) : ∀ {n} (S : Cube n → M),
    Red (rounds n fun _ => sum1) (∑ c, Q (S c)) fun r' => Q (mle S r')
  | 0, _ => red_ret Function.injective_id (by simp [mle_zero])
  | n + 1, S => by
    obtain ⟨c, e⟩ := h.half S 1
    simp only [Pi.one_apply, one_mul] at e
    refine ((red_sum1 c).congr ?_ e).seq fun y => (red_sum h (half S y)).seq fun r' =>
      red_ret Function.injective_id (by simp [mle_succ])
    simp only [sum_cons, ← e, half, lineMap_apply_zero, lineMap_apply_one, sum_add_distrib]
/-- Send α, draw γ. -/
noncomputable def closing (e : ℕ) (v : F) : Proto (((Fin e → F) × (Fin e → F)) × F) :=
  .send (Fin e → F) fun α => .coin (1 / Fintype.card F) (Fin e → F) fun γ => .done ((α, γ), v + ∑ k, γ k * α k)
theorem red_closing {e : ℕ} (a b : Fin e → F) (Λ : F) :
    Red (closing e) (∑ k, a k * b k + Λ) fun o => ∑ k, (o.1 k * b k + o.2 k * a k) + Λ := by
  refine ⟨fun v n α => ⟨_, ?_, fun _ x => x⟩, a, fun γ => by simp only [Proto.Complete, sum_add_distrib]; ring⟩
  by_cases z : α = a
  · exact (Pr_false fun γ x => n (by simp only [z, sum_add_distrib] at x; linear_combination x)).trans_le (by positivity)
  obtain ⟨k, hk⟩ := Function.ne_iff.1 z
  rw [← Pr_equiv ((Equiv.funSplitAt k F).trans (Equiv.prodComm _ _)).symm]
  refine Pr_prod_le' (by positivity) fun g => (Pr_le_of_card (n := 1) (card_le_one.2 fun x hx y hy => ?_)).trans_eq (by simp)
  have e : ∀ (z : F) (i : {j // j ≠ k}), (if h : i.1 = k then z else g ⟨i, h⟩) = g i := fun _ i => dif_neg i.2
  have p := (mem_filter.1 hx).2; have q := (mem_filter.1 hy).2
  simp only [Fintype.sum_eq_add_sum_subtype_ne _ k, Equiv.symm_trans_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.swap, Equiv.funSplitAt_symm_apply, dif_pos, e] at p q
  exact mul_right_cancel₀ (sub_ne_zero.2 hk) (by linear_combination p - q)
/-- Halving a vector of length n to length ⌈n/2⌉ with weights x, y. -/
noncomputable def halve (n : ℕ) (x y : F) : (ℕ → F) →ₗ[F] ℕ → F :=
  LinearMap.pi fun i => x • .proj i + if (n + 1) / 2 + i < n then y • .proj ((n + 1) / 2 + i) else 0
/-- k cross rounds on length n, the closing, the division by the product p of the coins; the new weights on A and B. -/
noncomputable def cross : (k n : ℕ) → (p : F) → F → Proto ((Dual F (ℕ → F) × Dual F (ℕ → F)) × F)
  | 0, n, p => seq (closing n) fun o => ret (∑ k : Fin n, (o.2 k / p) • .proj (k : ℕ), ∑ k : Fin n, (o.1 k / p) • .proj (k : ℕ)) (· / p)
  | k+1, n, p => seq cross1 fun y => seq (cross k ((n + 1) / 2) (p * y)) fun w => ret (w.1 ∘ₗ halve n 1 y, w.2 ∘ₗ halve n y 1) id
theorem Red.seq_cross {t t'} {f : F → F → Proto (O × F)} {t''} (h : Red cross1 t t') (k : ∀ y ≠ 0, Red (f y) (t' y) t'') :
    Red (Seal.seq cross1 f) t t'' :=
  have z : ∀ y : F, (if y = 0 then 1 else y) ≠ 0 := fun y => by split_ifs <;> simp [*]
  ⟨fun v n m => (h.1 v n m).imp fun _ x => ⟨x.1, fun y b => (k _ (z y)).1 _ (x.2 y b)⟩,
    h.2.imp fun _ x y => by have := (k _ (z y)).2; rw [← show _ = t' _ from x y] at this; exact this⟩
theorem red_cross (Λ : F) : ∀ (k n : ℕ) (p : F) (A B : ℕ → F), p ≠ 0 →
    Red (cross k n p) (∑ i ∈ range n, A i * B i + p * Λ) fun w => w.1 A + w.2 B + Λ
  | 0, n, p, A, B, h => ((red_closing (fun k : Fin n => A k) (fun k => B k) (p * Λ)).congr (by rw [sum_range]) fun _ => rfl).seq
      fun o => red_ret (fun _ _ => (div_left_inj' h).1) (by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, div_mul_eq_mul_div, ← sum_div,
          sum_add_distrib]
        field_simp; ring)
  | k + 1, n, p, A, B, h => by
    let u : (ℕ → F) → ℕ → F := fun A i => if (n + 1) / 2 + i < n then A ((n + 1) / 2 + i) else 0
    have hv : ∀ x y A i, halve n x y A i = x * A i + y * u A i := fun x y A i => by
      simp only [halve, u, LinearMap.pi_apply]; split_ifs <;> simp
    refine ((red_cross1 (∑ i ∈ range ((n + 1) / 2), A i * u B i, ∑ i ∈ range ((n + 1) / 2), (A i * B i + u A i * u B i) + p * Λ,
      ∑ i ∈ range ((n + 1) / 2), u A i * B i)).congr ?_ fun y => ?_).seq_cross fun y z =>
      (red_cross Λ k _ (p * y) (halve n 1 y A) (halve n y 1 B) (mul_ne_zero h z)).seq fun w => red_ret Function.injective_id rfl
    · have : ∑ i ∈ range ((n + 1) / 2), u A i * u B i = ∑ i ∈ range (n - (n + 1) / 2), A ((n + 1) / 2 + i) * B ((n + 1) / 2 + i) :=
        ((sum_subset (range_mono (by omega)) fun i _ x => by
          simp only [u]; rw [if_neg (by simp at x; omega), zero_mul]).symm.trans (sum_congr rfl fun i x => by
          simp only [u]; rw [if_pos (by simp at x; omega), if_pos (by simp at x; omega)]))
      rw [sum_add_distrib, this, ← sum_range_add (fun i => A i * B i), Nat.add_sub_cancel' (by omega)]
    · simp only [hv, ev, add_mul, sum_mul]
      rw [← add_assoc, add_right_comm, ← sum_add_distrib, ← sum_add_distrib, mul_right_comm p]
      exact congrArg (· + _) (sum_congr rfl fun _ _ => by ring)
end Seal
