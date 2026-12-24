import Reproof.AttemptsFixedKey
import Reproof.CircuitModel
/-! Padded accumulation: completeness, round errors and the nearly uniform point (Lemma 9), and from them the bound for re-proofs (Theorem 10). -/
open Finset Classical Polynomial
noncomputable section
namespace Reproofs
open Law
section
variable {F : Type} [Field F] {n : ℕ}

theorem cube_zero (f : (Fin 0 → F) → F) (ρ) : cube f = f ρ := by
  simp only [cube, univ_unique, sum_singleton]; congr 1; exact Subsingleton.elim _ _
theorem cube_succ (f : (Fin (n + 1) → F) → F) : cube f = cube (fix f 0) + cube (fix f 1) := by
  have e : ∀ (b : Bool) (z : Fin n → Bool), (bits (Fin.cons b z : Fin (n + 1) → Bool) : _ → F)
      = Fin.cons (if b then 1 else 0) (bits z) := fun b z => by
    funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [bits]
  simp only [cube, fix]
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  simp [Fin.consEquiv, e]
theorem MultiAffine.fix {f : (Fin (n + 1) → F) → F} (h : MultiAffine f) (t : F) :
    MultiAffine (fix f t) := fun ρ i s => by
  simp only [Reproofs.fix, Fin.cons_update]; exact h _ _ _
theorem MultiAffine.head {f : (Fin (n + 1) → F) → F} (h : MultiAffine f) (t : F) (z) :
    Reproofs.fix f t z = (1 - t) * Reproofs.fix f 0 z + t * Reproofs.fix f 1 z := by
  simpa [Reproofs.fix, Fin.update_cons_zero] using h (Fin.cons 0 z) 0 t
theorem mle_aff (μ : (Fin n → Bool) → F) : MultiAffine (mle μ) := by
  intro ρ i t
  simp only [mle, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  have e : ∀ s : F, (∏ j, if z j then Function.update ρ i s j else 1 - Function.update ρ i s j)
      = (if z i then s else 1 - s) * ∏ j ∈ univ.erase i, if z j then ρ j else 1 - ρ j := fun s => by
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  simp only [e]; split_ifs <;> ring
theorem mle_bits (μ : (Fin n → Bool) → F) (z) : mle μ (bits z) = μ z := by
  rw [mle, sum_eq_single z]
  · rw [prod_eq_one, mul_one]; intro i _; cases h : z i <;> simp [bits, h]
  · intro z' _ hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    rw [prod_eq_zero (mem_univ i), mul_zero]
    cases h : z i <;> cases h' : z' i <;> simp_all [bits]
  · simp

/-- the honest round polynomial -/
theorem gpoly_honest {U M : (Fin (n + 1) → F) → F} (hU : MultiAffine U) (hM : MultiAffine M) (t) :
    gpoly (cube (U * M)) (cube (fix U 0 * fix M 0), cube ((fix U 1 - fix U 0) * (fix M 1 - fix M 0))) t
      = cube (fix U t * fix M t) := by
  rw [cube_succ (U * M)]
  simp only [gpoly, cube, mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  have a : ∀ s, fix (U * M) s (bits z) = fix U s (bits z) * fix M s (bits z) := fun _ => rfl
  simp only [Pi.mul_apply, Pi.sub_apply, a, hU.head t, hM.head t]; ring

theorem acc_complete (G : List (F × F) → F) : ∀ (n : ℕ) (U M : (Fin n → F) → F) (η hist),
    MultiAffine U → MultiAffine M → accV G (M (accP G n U M η hist).1) n U η (accP G n U M η hist).1
      (accP G n U M η hist).2 hist (cube (U * M))
  | 0, U, M, η, hist, _, _ => by
    simp only [accV]; rw [cube_zero _ (accP G 0 U M η hist).1, Pi.mul_apply, mul_comm]
  | n + 1, U, M, η, hist, hU, hM => by
    simp only [accV, accP, Fin.cons_zero, Fin.tail_cons, true_and, gpoly_honest hU hM]
    exact acc_complete G n _ _ _ _ (hU.fix _) (hM.fix _)

theorem acc_inj (G : List (F × F) → F) : ∀ (n : ℕ) (U M : (Fin n → F) → F) (hist),
    Function.Injective fun η => (accP G n U M η hist).1
  | 0, _, _, _ => fun _ _ _ => Subsingleton.elim _ _
  | n + 1, U, M, hist => fun η η' h => by
    simp only [accP] at h
    obtain ⟨h1, h2⟩ := Fin.cons_injective2.eq_iff.mp h
    have e : η 0 = η' 0 := add_left_cancel h1
    rw [e] at h2
    rw [← Fin.cons_self_tail η, ← Fin.cons_self_tail η', e, acc_inj G n _ _ _ h2]

theorem roots_le [Finite F] (p : F[X]) (hp : p ≠ 0) {d : ℕ} (hd : p.natDegree ≤ d) :
    ((unif F).Pr fun t => p.eval t = 0) ≤ d / Nat.card F := by
  have := Fintype.ofFinite F
  rw [Pr, E_unif, Nat.card_eq_fintype_card, sum_boole]
  gcongr
  refine le_trans (card_le_degree_of_subset_roots fun t ht => ?_) hd
  simpa [hp] using ht

theorem sound_round [Finite F] {U M : (Fin (n + 1) → F) → F} (hU : MultiAffine U)
    (hM : MultiAffine M) {Γ : F} (hΓ : Γ ≠ cube (U * M)) (m : F × F) (η : F) :
    ((unif F).Pr fun g => gpoly Γ m (g + η) = cube (fix U (g + η) * fix M (g + η)))
      ≤ 2 / Nat.card F := by
  simp only [fun g => (gpoly_honest hU hM (g + η)).symm]
  generalize (cube (fix U 0 * fix M 0), cube ((fix U 1 - fix U 0) * (fix M 1 - fix M 0))) = m'
  generalize cube (U * M) = Γ' at *
  let p : F[X] := C (m.2 - m'.2) * X ^ 2 + C ((Γ - 2 * m.1 - m.2) - (Γ' - 2 * m'.1 - m'.2)) * X
    + C (m.1 - m'.1)
  have ev : ∀ t, p.eval t = gpoly Γ m t - gpoly Γ' m' t := fun t => by simp [p, gpoly]; ring
  have hp : p ≠ 0 := fun e => hΓ (by
    have a := ev 0; have b := ev 1
    simp only [e, eval_zero, gpoly] at a b
    linear_combination -a - b)
  have := roots_le p hp (natDegree_quadratic_le)
  simp only [ev, sub_eq_zero] at this
  rw [Pr, E_unif_add' η fun t => if gpoly Γ m t = gpoly Γ' m' t then 1 else 0]
  rw [Nat.cast_ofNat] at this; exact this
end

namespace Circuit
variable {F X P Dt CW D A' V' Z Sl Cl : Type} [Field F] [AddCommGroup A'] [AddCommGroup V']
  {n n'' : ℕ} (c : Circuit F X P Dt CW D A' V' Z Sl Cl n n'')

theorem U_aff (hE : ∀ d, MultiAffine (c.E d)) (ch γ) : MultiAffine (c.U ch γ) := fun ρ i t => by
  simp only [U, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun ι _ => by rw [hE]; ring
theorem cube_U (ch γ) : cube (c.U ch γ * mle c.μ)
    = ∑ ι : Fin n'', γ ^ (ι : ℕ) * ∑ z, c.E (c.cl ch ι).1 (bits z) * c.μ z := by
  simp only [cube, Pi.mul_apply, mle_bits, U, sum_mul, mul_sum, mul_assoc]; exact sum_comm

theorem acc_holds (hE : ∀ d, MultiAffine (c.E d)) {x inp} (h : c.Valid x inp) (η k s T) :
    c.Holds (x, (c.acc x inp η k s T).1, mle c.μ (c.acc x inp η k s T).1) (c.acc x inp η k s T).2 := by
  refine ⟨fun l => (h.1 l).1, h.2, ?_⟩
  have e : ∀ γ, c.Γ₀ (fun l => (inp.1 l, c.child (inp.1 l))) γ
      = cube (c.U (fun l => (inp.1 l, c.child (inp.1 l))) γ * mle c.μ) := fun γ => by
    rw [cube_U]; exact sum_congr rfl fun ι _ => congrArg _ ((h.1 _).2 _)
  simp only [acc, e]
  exact acc_complete _ n _ _ _ _ (c.U_aff hE _ _) (mle_aff _)

theorem false_claim_caught [Finite F] (ch) (h : ∃ ι, ¬ c.TrueClaim (c.cl ch ι)) :
    ((unif F).Pr fun γ => c.Γ₀ ch γ = cube (c.U ch γ * mle c.μ)) ≤ (n'' - 1 : ℕ) / Nat.card F := by
  obtain ⟨ι, hι⟩ := h
  let p : F[X] := ∑ ι : Fin n'', monomial ι ((c.cl ch ι).2 - ∑ z, c.E (c.cl ch ι).1 (bits z) * c.μ z)
  have ev : ∀ γ, p.eval γ = c.Γ₀ ch γ - cube (c.U ch γ * mle c.μ) := fun γ => by
    simp only [p, cube_U, Γ₀, eval_finsetSum, eval_monomial, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hp : p ≠ 0 := fun e => hι (by
    have := congrArg (fun q => coeff q ι) e
    simp only [p, finsetSum_coeff, coeff_monomial, Fin.val_inj, sum_ite_eq', mem_univ, ite_true,
      coeff_zero] at this
    exact sub_eq_zero.mp this)
  have := roots_le p hp (d := n'' - 1) (natDegree_sum_le_of_forall_le _ _ fun ι _ =>
    (natDegree_monomial_le _).trans (by omega))
  simpa only [ev, sub_eq_zero] using this

variable [Finite F] [Finite V'] [Finite Z] [Finite A']
theorem acc_near_uniform (hτ : c.PadDraws) (x inp) :
    DV ((c.accLaw x inp).map Prod.fst) (unif (Fin n → F)) (Nat.card Z / Nat.card V') := by
  let g := fun T k η d => (accP (c.G x (fun l => (inp.1 l, c.child (inp.1 l))) T k d) n
    (c.U (fun l => (inp.1 l, c.child (inp.1 l)))
      (c.G x (fun l => (inp.1 l, c.child (inp.1 l))) T k d [])) (mle c.μ) η []).1
  have u : ∀ f : A' → ℝ, ((unif (Fin n → F)).E fun η => c.shift.E fun k => f (c.h₀ η + k))
      = (unif A').E f := fun f => by
    rcases hτ.2 with e | e
    · simp only [e, E_unif_add, E_const]
    · rw [E_comm, ← c.shift.E_const ((unif A').E f)]
      exact E_congr _ fun k => by rw [← E_unif_add' k f, ← e, E_map]
  have a := (DV.bindR c.key fun T _ => DV.bindR (unif (Fin n → F)) fun η _ => DV.bindR c.shift
    fun k _ => (DV.of_chi2 (leaf_ac (unif V') c.h' T (c.h₀ η + k))).map (g T k η)).mono
    (le_trans (E_congr _ fun T => u fun v => chi2 (leafLaw (unif V') c.h' T v) (meanLaw _ _)).le
      (leaf_hiding_chi2 hτ.1 (unif V') c.h' (m := (Nat.card V' : ℝ)⁻¹) fun s => by simp))
  rw [div_eq_mul_inv]
  convert a using 1
  · exact ext_E fun f => by simp only [accLaw, bind_eq, pure_eq, E_map, E_bind, E_ret, leafLaw]; rfl
  · refine ext_E fun f => ?_
    simp only [E_bind, E_map]
    have e : ∀ T k d, ((unif (Fin n → F)).E fun η => f (g T k η d)) = (unif (Fin n → F)).E f :=
      fun T k d => E_unif_inj (acc_inj _ n _ _ _) f
    simp only [E_comm (unif (Fin n → F)) c.shift,
      E_comm (unif (Fin n → F)) (meanLaw (unif V') c.h'), e, E_const]

variable {W Ω Msg C J A V Z' : Type} [AddCommGroup A] [AddCommGroup V] [Fintype J]
  (I : IOP (X × (Fin n → F) × F) W Ω Msg C J A)
  (K : Compiler (X × (Fin n → F) × F) Msg C J A V Z' P)
  (wires : X × (Fin n → F) × F → Advice F X P Dt CW A' V' Sl n → W)

theorem circuit_wi_bound (hE : ∀ d, MultiAffine (c.E d))
    (hS : ∀ st a, c.Drawable a → c.Holds st a → I.R st (wires st a)) (hτ : c.PadDraws) {ε : ℝ}
    (h3 : ∃ D : _ → Law _, ∀ st w, I.R st w → DV (proveAll I (c.checked K) st w) (D st) ε) :
    ∃ Ds : X → Law _, ∀ x inp, c.Valid x inp →
      DV (c.derive I K wires x inp) (Ds x) (Nat.card Z / Nat.card V' + ε) := by
  obtain ⟨D, hD⟩ := h3
  refine ⟨fun x => (unif (Fin n → F)).bind fun ρ =>
    ((D (x, ρ, mle c.μ ρ)).map Prod.snd).bind fun π => ret (π, ρ, mle c.μ ρ), fun x inp h => ?_⟩
  simp only [derive, bind_eq, pure_eq]
  refine ((c.acc_near_uniform hτ x inp).chain (e := fun _ => ε) fun o ho => ?_).mono (by simp)
  simp only [accLaw, bind_eq, pure_eq] at ho
  obtain ⟨T, hT, ho⟩ := supp_bind ho
  obtain ⟨η, -, ho⟩ := supp_bind ho
  obtain ⟨k, hk, ho⟩ := supp_bind ho
  obtain ⟨s, -, ho⟩ := supp_bind ho
  rw [← supp_ret ho]
  exact ((hD _ _ (hS _ _ ⟨hT, hk⟩ (c.acc_holds hE h η k s T))).map Prod.snd).bindL _

omit [Finite Z] [Finite A'] in
theorem derive_check (x inp π ρ y) (h : (c.derive I K wires x inp).w (some π, ρ, y) ≠ 0) :
    c.Check (true, x, π, ρ, y) := by
  simp only [derive, bind_eq, pure_eq] at h
  obtain ⟨o, -, h⟩ := supp_bind h
  obtain ⟨p, h1, h⟩ := supp_bind h
  obtain ⟨rfl, rfl, rfl⟩ := supp_ret h
  obtain ⟨q, h2, h3⟩ := supp_map h1
  rcases retry_res _ _ _ q h2 with e | ⟨rc, -, e⟩
  · simp [e] at h3
  · rw [h3, Compiler.result] at e
    split_ifs at e
    simpa using (Option.filter_eq_some_iff.mp e).2
end Circuit
end Reproofs
