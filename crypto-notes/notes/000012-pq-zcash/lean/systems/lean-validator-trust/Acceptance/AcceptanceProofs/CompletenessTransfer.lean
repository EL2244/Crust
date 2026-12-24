import Acceptance.AcceptanceProofs.Completeness
import Validator.ValidatorProofs.Stage
/-! The completeness theorem passes to the executable verifier. -/
open Finset Module PolyMultLevels Polynomial
open scoped Classical NNReal
set_option linter.deprecated false
namespace ByteValidator
namespace XP
open SealLevels
variable {α β O O' : Type}
def Cs (e : XP α) (n : ℕ) (π : Proto O) (R : α → O → Prop) : Prop := ∀ good, π.Complete good → Cp e n fun a => ∃ o, R a o ∧ good o
variable {R : α → O → Prop} {e : XP α} {π : Proto O} {n m : ℕ}
theorem Cs.pure {a o} (h : R a o) : Cs (.pure a) n (.done o) R := fun _ g => .pure ⟨o, h, g⟩
theorem Cs.msg {k} {M : Type} {k' : M → Proto O} (h : ∀ x, ∃ w : V, w.size = m ∧ Cs (k w) n (k' x) R) : Cs (.send m 0 k) (m + n) (.send M k') R :=
  fun g ⟨x, y⟩ => let ⟨w, s, t⟩ := h x; .send w s (t g y)
theorem Cs.onto {k} {M : Type} {k' : M → Proto O} (p : V → M) (s : ∀ x, ∃ w : V, w.size = m ∧ p w = x) (h : ∀ w : V, w.size = m → Cs (k w) n (k' (p w)) R) :
    Cs (.send m 0 k) (m + n) (.send M k') R := .msg fun x => let ⟨w, u, v⟩ := s x; ⟨w, u, v ▸ h w u⟩
theorem eq_ofFn {x : V} (s : x.size = m) : x = .ofFn fun i : Fin m => x[i.1]! := Array.ext (by simpa) fun i h _ => by simp [getElem!_pos x i h]
theorem Cs.round {b f0 f1 k ε} {C : Type} [Fintype C] {k' : C → Proto O} (p : (Fin m → F) → C) (l : b ≤ 24 ∧ m < 1022 ∧ f1 ≤ m)
    (h : ∀ c, offSub (.ofFn c) f0 f1 → Cs (k (.ofFn c)) n (k' (p c)) R) : Cs (.round b m f0 f1 k) (16 + n) (.coin ε C k') R :=
  fun g y => .round l fun c s o => by rw [eq_ofFn s] at o ⊢; exact h _ o g (y _)
theorem Cs.coin {b f0 f1 k ε} {C : Type} [Fintype C] {k' : C → Proto O} (p : V → C) (l : b ≤ 24 ∧ m < 1022 ∧ f1 ≤ m)
    (h : ∀ c : V, c.size = m → offSub c f0 f1 → Cs (k c) n (k' (p c)) R) : Cs (.round b m f0 f1 k) (16 + n) (.coin ε C k') R :=
  fun g y => .round l fun c s o => h c s o g (y _)
theorem Cs.bind {f : α → XP β} {g : O → Proto O'} {R'} (h : Cs e n π R) (t : ∀ a o, R a o → Cs (f a) m (g o) R') :
    Cs (e.bind f) (n + m) (π.bind g) R' := fun q y => (h _ ((Proto.complete_bind _ _).1 y)).bind fun a ⟨o, u, v⟩ => t a o u q v
theorem Cs.bindL {f : α → XP β} {R'} (h : Cs e n π R) (t : ∀ a o, R a o → Cs (f a) m (.done o) R') : Cs (e.bind f) (n + m) π R' :=
  fun q y => (h _ y).bind fun a ⟨o, u, v⟩ => t a o u q v
theorem Cs.le (h : Cs e n π R) (l : n ≤ m) : Cs e m π R := fun g y => (h g y).mono l fun _ => id
theorem Cs.mono {R' : α → O → Prop} (h : Cs e n π R) (t : ∀ a o, R a o → R' a o) : Cs e n π R' :=
  fun g y => (h g y).mono le_rfl fun a => .imp fun o => .imp_left (t a o)
variable {io : F → F} (i : Function.Surjective io)
include i in
theorem cs_eqr (r v : F) : Cs (eqr io r v) 18 (Seal.eq1 r v) Eq := fun _ ⟨x, y⟩ => (cp_eqr i r v x.1 x.2).mono le_rfl fun o e =>
  ⟨(o.1, Seal.ev (v - r * (x.1 + x.2), x) o.1), Prod.ext rfl (e.trans (by simp only [Seal.ev, CharTwo.sub_eq_add]; ring)), y o.1⟩
include i in
theorem cs_sumr (v : F) : Cs (sumr io v) 18 (Seal.sum1 v) Eq := fun _ ⟨x, y⟩ => (cp_sumr i v x.1 x.2).mono le_rfl fun o e =>
  ⟨(o.1, Seal.ev (x.1, v - 2 * x.1 - x.2, x.2) o.1), Prod.ext rfl (e.trans (by simp only [Seal.ev, CharTwo.sub_eq_add, CharTwo.two_eq_zero]; ring)), y o.1⟩
theorem cs_rounds {f : ℕ → F → XP (F × F)} : ∀ (n i) (π : Fin n → F → Proto (F × F)), (∀ (j : Fin n) v, Cs (f (i + j) v) 18 (π j v) Eq) →
    ∀ v, Cs (rounds f n i v) (18 * n) (Seal.rounds n π v) fun a o => a = (List.ofFn o.1, o.2)
  | 0, _, _, _, _ => .pure rfl
  | n + 1, i, π, h, v => Cs.le (n := 18 + (18 * n + 0)) ((h 0 v).bind fun a _ e => e ▸ (cs_rounds n (i + 1) _ (fun j v => by
      rw [Nat.add_right_comm]; exact h j.succ v) _).bind fun _ _ e => .pure (by simp [e])) (by omega)
end XP
namespace SealLevels
open XP _root_.Seal
variable {W : Type} [AddCommGroup W] [Module F W]
theorem cs_cube : ∀ n i (w : Cube n → Dual F W) v v', v' = v → Cs (rounds (fun _ => sumr id) n i v') (18 * n) (cubeRounds n w v)
    fun a o => a = (List.ofFn o.1, o.2.2) ∧ o.2.1 = mle w o.1
  | 0, _, w, _, _, rfl => .pure ⟨rfl, by simp [mle_zero]; exact congrArg w (Subsingleton.elim _ _)⟩
  | n + 1, i, w, _, v, rfl => fun g ⟨⟨q, d, e⟩, y⟩ => ((cp_sumr Function.surjective_id v (q.coeff 0) (q.coeff 2)).bind fun o x =>
      ((cs_cube n (i + 1) _ (q.eval o.1) o.2 (by
        simp only [x, ← e, eval_eq_sum_range' (Nat.lt_succ_of_le d), sum_range_succ, sum_range_zero]
        linear_combination o.1 * (q.coeff 0 + q.coeff 2) * CharTwo.two_eq_zero (R := F))).bind (m := 0) fun a p h => .pure ⟨by simp [h.1], by
          rw [mle_succ, h.2]
          exact congrArg₂ _ (funext fun b => (AffineMap.lineMap_apply_module _ _ _).symm) rfl⟩) g (y o.1)).mono (by omega) fun _ => id
theorem cs_sums (n) (w : Cube n → Dual F W) {v v'} (e : v' = v) :
    Cs (XL.sums n v') (18 * n) (cubeRounds n w v) fun a o => a = (.ofFn o.1, o.2.2) ∧ o.2.1 = mle w o.1 :=
  (cs_cube n 0 w v v' e).bindL (m := 0) fun _ _ h => .pure ⟨by simp [h.1], h.2⟩
theorem cs_switch : ∀ m e q (s : ℕ → Dual F W) v v', q = 2 ^ e → v' = v → Cs (switch m e v') (17 * m) (BlockRowFolds.switch m q s v)
    fun a o => a.2 = o.2 ∧ o.1 = ∑ i ∈ range (2 ^ m), a.1[i]! • s i
  | 0, _, _, _, _, _, _, rfl => .pure ⟨rfl, by simp⟩
  | m + 1, e, _, s, _, v, rfl, rfl => by
    refine Cs.le (n := 1 + (16 + (17 * m + 0))) (.onto (·[0]!) (fun x => ⟨#[x], rfl, rfl⟩) fun a _ => .coin (·[0]!) (by decide) fun x _ _ => ?_) (by omega)
    refine Cs.bindL (cs_switch m (e * 2) _ _ _ _ (pow_mul _ _ _).symm (by rw [CharTwo.sub_eq_add, frob_eq])) fun r o h => .pure ⟨h.1, ?_⟩
    rw [h.2, pow_succ' 2 m, sum_mul_range]
    refine sum_congr rfl fun i l => ?_
    have := mem_range.1 l
    rw [sum_range_succ, sum_range_one, tab_get _ (by omega), tab_get _ (by omega), if_pos (by omega), if_neg (by omega), div_of (by decide),
      div_of (by decide), frob_eq, pow_mul 2 e, smul_add, smul_smul, add_zero]
section
variable {M' M : Type} [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M'] {gate : M' → M} {k : M} {a : Io → M' → F}
  {b : Dual F M → Io → M' → F} (ha : ∀ i, Aff (a i)) (hb : ∀ φ i, Aff (b φ i)) (sp : ∀ φ x, φ (gate x) = ∑ i, a i x * b φ i x)
theorem cs_stage {l} (s : (Fin l → F) × Dual F M) (v : F) (Λ : Sg → M' → F) (h0 : ∀ g, Λ g 0 = 0) (hΛ : ∀ (g : Sg) x, g.q = g.et[0]! * g.e[30]! →
    ∑ i, g.e[slot i]! * (g.et[(zno i).1]! * b s.2 i x + g.ea[(zno i).1]! * a i x) = g.ea[0]! * g.e[30]! + Λ g x) :
    Cs (stage l (.ofFn s.1) (v + s.2 k)) (18 * l + (18 * 9 + (4 + (16 + 0)))) ((mkL k ha hb sp).stage s v) fun g o => g.v = o.2 ∧ g.r = .ofFn o.1.1 ∧ ∀ x, o.1.2 x = Λ g x := by
  have fin : ∀ (g : Sg) (ψ : M' →ᵃ[F] F) (w : F), g.q = g.et[0]! * g.e[30]! →
      (∀ x, ψ x = ∑ i, g.e[slot i]! * (g.et[(zno i).1]! * b s.2 i x + g.ea[(zno i).1]! * a i x)) → g.v = w + g.ea[0]! * g.e[30]! →
      g.v = w - ψ 0 ∧ ∀ x, ψ.linear x = Λ g x := fun g ψ w q key e =>
    ⟨by rw [key, hΛ g _ q, h0, add_zero, CharTwo.sub_eq_add, e],
      fun x => by rw [ψ.decomp', Pi.sub_apply, key, key, hΛ g _ q, hΛ g _ q, h0, add_zero, add_sub_cancel_left]⟩
  rw [← CharTwo.sub_eq_add]
  unfold Layer.stage
  rw [seq, ret, Proto.bind, seq]
  refine Cs.bind (cs_rounds (f := fun i => eqr iota (Array.ofFn s.1)[i]!) l 0 (fun i => eq1 (s.1 i))
    (fun j v => by rw [zero_add, ofFn_get _ j.2]; exact cs_eqr iota_bij.2 _ _) (v - s.2 k)) ?_
  rintro _ ρ rfl
  refine Cs.bind (cs_rounds 9 0 _ (fun _ => cs_sumr iota_bij.2) _) ?_
  rintro _ ξ rfl
  refine .onto (fun b0 t => iota b0[t.1]!) (fun x => ⟨.ofFn fun t => (iota_bij.2 (x t)).choose, by simp, funext fun t => by
    rw [ofFn_get _ t.2]; exact (iota_bij.2 _).choose_spec⟩) fun b0 s0 => .round (fun c t => iota (c t)) (by decide) fun c _ => ?_
  have al : ∀ t : Fin 4, (Array.map iota (.ofFn c))[t.1]! = iota (c t) := fun t => by rw [get_map _ (by simp), ofFn_get _ t.2]
  have be : ∀ t : Fin 4, (Array.map iota b0)[t.1]! = iota b0[t.1]! := fun t => get_map _ (by omega)
  refine .pure ((fin _ _ _ rfl (fun x => ?_) ?_).imp_right fun h => ⟨List.toArray_ofFn, h⟩)
  swap
  · dsimp only
    rw [dot_eq, sum_range]
    simp only [al, be]
  dsimp only
  rw [List.toArray_ofFn]
  simp only [aff_sum, mle, AffineMap.coe_add, AffineMap.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  refine (sum_em (fun c' t o => iota b0[t.1]! * (eqw ξ.1 c' * (o.elim 0 fun i => (hb s.2 i).choose : M' →ᵃ[F] F) x) +
    iota (c t) * (eqw ξ.1 c' * (o.elim 0 fun i => (ha i).choose : M' →ᵃ[F] F) x)) (by simp)).trans (sum_congr rfl fun i _ => ?_)
  have : slot i < 2 ^ 5 := slot_lt i
  have e : Nat.ofBits (em i).1 = 2 ^ 5 * (zno i % 16) + slot i := congrArg Fin.val ((cubeE 9).apply_symm_apply _)
  simp only [Option.elim_some, (ha _).choose_spec, (hb _ _).choose_spec]
  rw [tab_get _ (zno i).2, tab_get _ (zno i).2, eqt_N _ this, eqt_N _ (by omega), eqw_A, e, eqN_add _ 5 4, mod_of this, div_of this,
    ← al (em i).2, ← be (em i).2, show ((em i).2 : ℕ) = zno i / 16 from rfl]
  ring
end
theorem cs_tower {l} : ∀ d (a : Front) s v, Has a (s, v) → Cs (tower l d a) (d * (36 * l + 364)) (Seal.tower LA' LB' d s v) (Has (l := l))
  | 0, _, _, _, h => .pure h
  | d + 1, a, s, v, ⟨h1, h2, h3⟩ => by
    have u : wts (s.2 ∘ₗ eL) = vec a.UF := wts_of fun x => (h3 _).trans (add_eq_left.2 (ip_zero _))
    have t : wts (s.2 ∘ₗ eR ∘ₗ Li) = vec (LiTV a.UB) := wts_of fun x => (h3 _).trans ((add_eq_right.2 (ip_zero _)).trans (vec_LiTV _ _).symm)
    have k : (urc a.UF (3 + 2 * d + 2) + if d < 3 then urc a.UB (3 - 1 - d) else 0) =
        s.2 (Sum.elim (up F (kp.RC (3 + 2 * d + 2))) (up F (if d < 3 then kp.RC (3 - 1 - d) else 0))) := by
      rw [h3, Sum.elim_comp_inl, Sum.elim_comp_inr, urc_eq, urc_eq]
      split; exacts [rfl, by rw [up_zero, ip_zero]; rfl]
    rw [tower, k, h1, h2, show (d + 1) * (36 * l + 364) = (18 * l + (18 * 9 + (4 + (16 + 0)))) + ((18 * l + (18 * 9 + (4 + (16 + 0)))) + d * (36 * l + 364)) by ring]
    refine (cs_stage haA _ spA s v (fun g x => ip (vec (LTV (g.na a.UF))) (x ∘ .inl) + (ip (vec (g.ny (LiTV a.UB))) (x ∘ .inr ∘ .inl) +
      ip (vec (g.nn (LiTV a.UB))) (x ∘ .inr ∘ .inr))) (by simp) fun g x q => ?_).bind ?_
    · rw [show ip (vec (LTV _)) _ = ip _ _ from vec_LTV _ _, ip_na, ip_ny, q, u, t, Fintype.sum_option, Fintype.sum_sum_type]
      simp only [aA, bA, slot, zno, Function.comp_apply, Fin.val_zero]; ring
    rintro g ⟨s', v'⟩ ⟨k1, k2, k3⟩
    have u : wts (s'.2 ∘ₗ eL) = vec (LTV (g.na a.UF)) := wts_of fun x => (k3 _).trans (add_eq_left.2 ((congrArg₂ _ (ip_zero _) (ip_zero _)).trans (add_zero _)))
    have y : wts (s'.2 ∘ₗ eR ∘ₗ eL) = vec (g.ny (LiTV a.UB)) := wts_of fun x => (k3 _).trans ((add_eq_right.2 (ip_zero _)).trans (add_eq_left.2 (ip_zero _)))
    have t : wts (s'.2 ∘ₗ eR ∘ₗ eR) = vec (g.nn (LiTV a.UB)) := wts_of fun x => (k3 _).trans ((add_eq_right.2 (ip_zero _)).trans (add_eq_right.2 (ip_zero _)))
    have k : urc (LTV (g.na a.UF)) (3 + 2 * d + 1) = s'.2 (Sum.elim (up F (kp.RC (3 + 2 * d + 1))) 0) :=
      (urc_eq _ _).trans (u ▸ wts_ip (s'.2 ∘ₗ eL) _)
    dsimp only
    rw [k, k1, k2]
    refine (cs_stage haB _ spB s' v' (fun g' x => ip (vec (LTV (g'.na (LTV (g.na a.UF))))) (x ∘ .inl) +
      ip (vec (g'.nb (g.nn (LiTV a.UB)) (g.ny (LiTV a.UB)))) (x ∘ .inr)) (by simp) fun g' x q => ?_).bind fun g' o h =>
      cs_tower d ⟨g'.v, g'.r, g'.nb (g.nn (LiTV a.UB)) (g.ny (LiTV a.UB)), LTV (g'.na (LTV (g.na a.UF)))⟩ o.1 o.2
        ⟨h.1, h.2.1, fun x => by have := h.2.2 x; dsimp only at this ⊢; exact this⟩
    rw [show ip (vec (LTV _)) _ = ip _ _ from vec_LTV _ _, ip_na, ip_nb, q, u, t, y, Fintype.sum_option, Fintype.sum_sum_type]
    simp only [aB, bB, slot, zno, Function.comp_apply, Fin.val_zero]; ring
end SealLevels
end ByteValidator
