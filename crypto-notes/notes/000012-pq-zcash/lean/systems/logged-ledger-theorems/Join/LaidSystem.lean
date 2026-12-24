import Join.LayoutPadGates
/-! The laid system: affine parts, trace classes, the basis of Q, bytes and linear forms. -/
open Finset Polynomial Classical Module
set_option linter.unusedSectionVars false
namespace LoggedLedger.ApprovalProof

section basis
variable {B : Type} [Field B]
/-- The family spans the polynomials of degree below n and lies in them. -/
def Spans {ι : Type} [Fintype ι] (b : ι → B[X]) (n : ℕ) : Prop :=
  (∀ i, (b i).degree < n) ∧ ∀ q : B[X], q.degree < n → q ∈ Submodule.span B (Set.range b)
theorem spans_graded {k : ℕ} (N : Fin k → B[X]) (h : ∀ g, (N g).degree = (g : ℕ)) : Spans N k := by
  refine ⟨fun g => h g ▸ Nat.cast_lt.2 g.2, ?_⟩
  suffices ∀ n ≤ k, ∀ q : B[X], q.degree < n → q ∈ Submodule.span B (Set.range N) from this k le_rfl
  intro n
  induction n with
  | zero => exact fun _ q hq => by rw [degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 hq)]; exact zero_mem _
  | succ n ih =>
    intro hn q hq
    have c0 : (N ⟨n, hn⟩).coeff n ≠ 0 := coeff_ne_zero_of_eq_degree (h ⟨n, hn⟩)
    rw [← sub_add_cancel q ((q.coeff n / (N ⟨n, hn⟩).coeff n) • N ⟨n, hn⟩)]
    refine add_mem (ih (by omega) _ ((degree_lt_iff_coeff_zero _ _).2 fun i hi => ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    rw [coeff_sub, coeff_smul, smul_eq_mul]
    rcases hi.eq_or_lt with rfl | lt
    · rw [div_mul_cancel₀ _ c0, sub_self]
    · rw [(degree_lt_iff_coeff_zero _ _).1 hq i lt, coeff_eq_zero_of_degree_lt ((h ⟨n, hn⟩).trans_lt (Nat.cast_lt.2 lt))]; simp
theorem spans_lagrange {ι : Type} [Fintype ι] (v : ι ↪ B) : Spans (Lagrange.basis univ v) (Fintype.card ι) := by
  refine ⟨fun i => ?_, fun q hq => ?_⟩
  · rw [Lagrange.degree_basis v.injective.injOn (mem_univ i), card_univ]
    exact Nat.cast_lt.2 (Nat.sub_one_lt (Fintype.card_pos_iff.2 ⟨i⟩).ne')
  · rw [Lagrange.eq_interpolate (s := univ) v.injective.injOn hq, Lagrange.interpolate_apply]
    exact sum_mem fun i _ => C_mul' (q.eval (v i)) _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
/-- The products N_g(Y) U_b(W(Y)). -/
theorem spans_prod {ι κ : Type} [Fintype ι] [Fintype κ] {N : ι → B[X]} {U : κ → B[X]} {k nb : ℕ} (hN : Spans N k)
    (hU : Spans U nb) {W : B[X]} (mo : W.Monic) (dW : W.natDegree = k) :
    Spans (fun z : κ × ι => N z.2 * (U z.1).comp W) (k * nb) := by
  let V := Submodule.span B (Set.range fun z : κ × ι => N z.2 * (U z.1).comp W)
  have key : ∀ c u : B[X], c.degree < k → u.degree < nb → c * u.comp W ∈ V := fun c u hc hu => by
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 (hN.2 c hc)
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 (hU.2 u hu)
    rw [Polynomial.sum_comp, sum_mul_sum]
    refine sum_mem fun i _ => sum_mem fun j _ => ?_
    rw [smul_comp, smul_mul_smul_comm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, i), rfl⟩)
  refine ⟨fun z => ?_, fun q hq => ?_⟩
  · rcases (ClaimLayer.deg_lt_iff _ _).1 (hU.1 z.1) with e | e
    · simp only [e, zero_comp, mul_zero]; exact WithBot.bot_lt_coe _
    refine (congrArg degree (mul_comm _ _)).trans_lt (ClaimLayer.deg_mul_lt natDegree_comp_le (hN.1 z.2) ?_)
    rw [dW]; nlinarith
  suffices ∀ j i, i + j ≤ nb → ∀ q : B[X], q.degree < (k * j : ℕ) → q * W ^ i ∈ V by simpa using this nb 0 (by omega) q hq
  intro j
  induction j with
  | zero => exact fun i _ q hq => by rw [degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 hq), zero_mul]; exact zero_mem _
  | succ j ih =>
    intro i hi q hq
    rw [← modByMonic_add_div q W, add_mul, mul_comm W, mul_assoc, ← pow_succ']
    refine add_mem ?_ (ih _ (by omega) _ ((ClaimLayer.deg_lt_iff _ _).2 ?_))
    · have := key (q %ₘ W) (X ^ i) (dW ▸ degree_eq_natDegree mo.ne_zero ▸ degree_modByMonic_lt q mo)
        (by rw [degree_X_pow]; exact Nat.cast_lt.2 (by omega))
      rwa [X_pow_comp] at this
    · refine or_iff_not_imp_left.2 fun n0 => ?_
      have q0 : q ≠ 0 := fun e => n0 (by rw [e, zero_divByMonic])
      have a := (natDegree_lt_iff_degree_lt q0).2 hq
      have b : ¬ q.natDegree < k := fun l => n0 ((divByMonic_eq_zero_iff mo).2 (degree_lt_degree (dW ▸ l)))
      rw [natDegree_divByMonic q mo, dW, Nat.mul_succ] at *
      omega
end basis

section byte
variable {E B : Type} [Field E] [Field B] [Algebra E B]
/-- Bytes of any symbol: with φ θ = θ + a, φ fixing E, c a = 1: c (t + φ t) is b1, and b0 on (θ + a) t. -/
theorem byte_lift [CharP B 2] (φ : B ≃+* B) (fix : ∀ e, φ (algebraMap E B e) = algebraMap E B e) {θ : B} {a c : E}
    (cj : φ θ = θ + algebraMap E B a) (ca : c * a = 1) (b0 b1 : E) :
    let t := algebraMap E B b0 + algebraMap E B b1 * θ
    algebraMap E B c * (t + φ t) = algebraMap E B b1 ∧
    algebraMap E B c * ((θ + algebraMap E B a) * t + φ ((θ + algebraMap E B a) * t)) = algebraMap E B b0 := by
  have two : (2 : B) = 0 := CharTwo.two_eq_zero
  have ca' : algebraMap E B c * algebraMap E B a = 1 := by rw [← map_mul, ca, map_one]
  simp only [map_add, map_mul, fix, cj]
  generalize algebraMap E B a = a, algebraMap E B c = c, algebraMap E B b0 = b0, algebraMap E B b1 = b1 at *
  exact ⟨by linear_combination b1 * ca' + c * (b0 + b1 * θ) * two,
    by linear_combination b0 * ca' + c * (θ * b0 + a * b0 + b1 * θ ^ 2 + 2 * a * b1 * θ + a ^ 2 * b1) * two⟩
end byte

namespace Lay
variable {B L D I S J Je G0 Gp Wc Qc : Type} {m : ℕ} [Field B] [Field L] [Algebra B L] [Fintype B] [Fintype L] [Fintype D]
  [Fintype I] [Fintype S] [Fintype J] [Fintype Je] [Fintype G0] [Fintype Gp] [Fintype Wc] [Fintype Qc]
  (Y : Lay B L D I S J Je G0 Gp Wc Qc m)
/-- The public share of a part, for constants kq, cq split by class. -/
noncomputable def shift (kq : Cl Je J → G0 ⊕ Gp → B) (cq : Fin m → J → L) (r : ∀ σ, Y.gates.Rs σ) (z : Cl Je J × S) : L :=
  (Y.τ.ψ (Y.tw z.1)).symm (aeval (r z.2 : L) (itp Y.p (kq z.1)) +
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun j => Y.Z (r z.2) ^ 2 * ∑ i : Fin m, (r z.2 : L) ^ (i : ℕ) * cq i j) z.1)
/-- The wire's parts are y + shift: e, f are their plain sums, v the plain sum less Σ ρ_i c_i (c the ports). -/
theorem affine_parts {kq cq} {c : Fin m → L} (hx : ∀ g, Y.kx g = ∑ j, kq (.inl j) g)
    (hb : ∀ g, Y.kb g = ∑ j, kq (.inr (.inl j)) g) (hc : ∀ g, Y.kc g = ∑ j, kq (.inr (.inr j)) g)
    (h0 : ∀ i, Y.c0 i = ∑ j, cq i j - c i) (r y σ) :
    Y.gates.e r y σ = ∑ j, Y.τ.ψ (Y.je j) ((y + Y.shift kq cq r) (.inl j, σ)) ∧
    Y.gates.f r y σ = ∑ j, Y.τ.ψ j ((y + Y.shift kq cq r) (.inr (.inl j), σ)) ∧
    Y.gates.v r y σ = ∑ j, Y.τ.ψ j ((y + Y.shift kq cq r) (.inr (.inr j), σ)) -
      Y.Z (r σ) ^ 2 * ∑ i : Fin m, (r σ : L) ^ (i : ℕ) * c i := by
  have s : ∀ {K : Type} [Fintype K] (k : G0 ⊕ Gp → B) (u : K → G0 ⊕ Gp → B), (∀ g, k g = ∑ j, u j g) →
      aeval (r σ : L) (itp Y.p k) = ∑ j, aeval (r σ : L) (itp Y.p (u j)) := fun k u e => by
    simp only [itp_sum, e, map_sum, sum_mul]; exact sum_comm
  simp only [gates, shift, tw, Pi.add_apply, map_add, Sum.elim_inl, Sum.elim_inr, id, RingEquiv.apply_symm_apply,
    add_zero, sum_add_distrib, s _ _ hx, s _ _ hb, s _ _ hc, h0, mul_sub, sum_sub_distrib]
  refine ⟨add_comm _ _, add_comm _ _, ?_⟩
  rw [← mul_sum, sum_comm]
  simp only [mul_sum]
  ring
variable [Nonempty (G0 ⊕ Gp)]
/-- The fixed choices meet OK: trace classes with distinct nonzero tags, a spanning family for Q. -/
theorem ok_of [CharP B 2] {e : ℕ} (he : finrank B L = 2 ^ (e + 1)) {A : Type} [AddCommGroup A] (tag : B →+ A) {c : S → A}
    (c0 : ∀ σ, c σ ≠ 0) (ci : Function.Injective c) (hR : ∀ σ, Y.Rs σ = cls L tag (c σ))
    (hp : Fintype.card Gp = finrank B L * Fintype.card S) (hq : Spans Y.qb (Fintype.card (G0 ⊕ Gp))) : Y.OK where
  deg a := ((ClaimLayer.deg_lt_iff _ _).1 (hq.1 a)).elim (fun e => by rw [e]; exact Fintype.card_pos) id
  onto q h := by
    obtain ⟨u, e⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 (hq.2 q ((ClaimLayer.deg_lt_iff _ _).2 (.inr h)))
    exact ⟨u, by simpa only [C_mul'] using e⟩
  ext := he ▸ Nat.one_lt_two_pow (by omega)
  pads := hp
  apart r := cls_apart he tag c0 ci fun σ => ⟨r σ, hR σ ▸ (r σ).2⟩
end Lay

/-- K-linear b, c and claims have class coefficients on the Frobenius powers; x is given on its own classes. -/
theorem lay_of_linear {K B L D I S Je G0 Gp Wc Qc : Type} {m : ℕ} [Field K] [Field B] [Field L] [Algebra K B] [Algebra K L]
    [Algebra B L] [IsScalarTower K B L] [Fintype K] [Fintype B] [Fintype L] [Fintype Je] [Fintype Wc]
    (Y : Lay B L D I S (Fin (finrank K B)) Je G0 Gp Wc Qc m) (hτ : Y.τ = frob K B L)
    (b c : G0 → (Wc → B) →ₗ[K] B) (cl : Fin m → (Wc → B) →ₗ[K] L) :
    ∃ co cc, let Y' := { Y with co := co, cc := cc }
      ∀ w π, (∀ g, Y'.gx w π g = Y.gx w π g) ∧ (∀ g, Y'.gb w π (.inl g) = Y.kb (.inl g) + b g w) ∧
        (∀ g, Y'.gc w π (.inl g) = Y.kc (.inl g) + c g w) ∧ ∀ i, Y'.claim i w = Y.c0 i + cl i w := by
  choose cb hb using fun g => frob_form (b g)
  choose cv hv using fun g => frob_form (c g)
  choose cc hc using fun i => frob_form (cl i)
  refine ⟨Sum.elim (fun j => Y.co (.inl j)) (Sum.elim (fun j g => cb g j) fun j g => cv g j), cc, fun w π =>
    ⟨fun g => rfl, fun g => ?_, fun g => ?_, fun i => ?_⟩⟩
  · rw [hb]; simp only [Lay.gb, Lay.pc, Lay.tw, Sum.elim_inl, Sum.elim_inr, hτ]; rfl
  · rw [hv]; simp only [Lay.gc, Lay.pc, Lay.tw, Sum.elim_inl, Sum.elim_inr, hτ]; rfl
  · rw [hc]; simp only [Lay.claim, hτ]
end LoggedLedger.ApprovalProof
