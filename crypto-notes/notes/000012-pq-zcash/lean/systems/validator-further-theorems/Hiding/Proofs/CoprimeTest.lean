import Hiding.Code.PlainCoins
import Validator.ValidatorProofs.LeafWords
/-! copr tests that the coordinates are coprime. -/
open Finset Polynomial ClaimLayer
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
namespace ByteValidator
attribute [local irreducible] tab ByteValidator.sum KA
def Rep (v : V) (p : F[X]) : Prop := ∀ n : ℕ, v[n]! = p.coeff n
theorem Rep.tab {N : ℕ} {f} {p : F[X]} (d : p.degree < N) (h : ∀ n, f n = p.coeff n) : Rep (tab N f) p := fun n => by
  rw [tab_get']; split; exacts [h n, (coeff_eq_zero_of_degree_lt (d.trans_le (Nat.cast_le.2 (by omega)))).symm]
theorem getDz (a : V) (i) : a.getD i 0 = a[i]! := Array.getElem!_eq_getD.symm
theorem Rep.cv {a b p q} (h : Rep a p) (k : Rep b q) (n) : cvAt a b n = (p * q).coeff n := by
  rw [cvAt, sum_eq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ fun i j => p.coeff i * q.coeff j]; exact sum_congr rfl fun i _ => by rw [getDz, getDz, h, k]
theorem sV_rep : ∀ k, Rep (sV k) (Xr F (2 ^ k))
  | 0 => fun n => by rw [Xr, Xp_two_pow, sP, map_X]; rcases n with _ | _ | n <;> simp [sV, coeff_X]
  | k + 1 => .tab ((Xp_deg _ _).trans_lt (Nat.cast_lt.2 (by omega))) fun n => by
    rw [(sV_rep k).cv (sV_rep k), getDz, sV_rep k, ← coeff_add]; simp only [Xr, Xp_two_pow, sP, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, pow_two]
theorem mono_rep (a) : ∀ k o, Rep (monoV a k o) (nvP (2 ^ k) fun i => a (o + i))
  | 0, o => fun n => by cases n <;> simp [monoV, nvP, Xr, Xp, coeff_C]
  | k + 1, o => .tab (nov_deg ..) fun n => by
    rw [getDz, mono_rep a k, (sV_rep k).cv (mono_rep a k _), ← coeff_add, nvP, nvP, nvP, pow_succ, mul_two, sum_range_add, mul_sum]
    refine congrArg (fun p => coeff (_ + p) n) (sum_congr rfl fun i m => ?_)
    have := Xp_split 1 (mem_range.1 m)
    rw [mul_one, show Xp 1 = X from Xp_two_pow 0, X_comp, ← Xp_two_pow] at this
    rw [add_assoc, Xr, Xr, Xr, this, Polynomial.map_mul]; ring
noncomputable def toB : List F → F[X]
  | [] => 0
  | x :: a => C x * X ^ a.length + toB a
theorem toB_deg : ∀ a, (toB a).degree < a.length
  | [] => WithBot.bot_lt_coe _
  | x :: a => (degree_add_le ..).trans_lt (max_lt ((degree_C_mul_X_pow_le ..).trans_lt (Nat.cast_lt.2 (by simp))) ((toB_deg a).trans (Nat.cast_lt.2 (by simp))))
theorem subL_eq (c) : ∀ a b d, b.length = a.length + d → (subL c a b).length = b.length ∧ toB (subL c a b) = toB b + C c * X ^ d * toB a
  | [], b, _, _ => by simp [subL, toB]
  | u :: a, v :: b, d, h => by
    have e : b.length = a.length + d := by simp at h; omega
    obtain ⟨p, q⟩ := subL_eq c a b d e
    exact ⟨by simp [subL, p], by rw [subL, toB, toB, toB, p, q, e, C_add, C_mul]; ring⟩
  | _ :: _, [], _, h => by simp at h; omega
theorem gcdL_ok : ∀ f a b, 2 * (a.length + b.length) + (if b.length < a.length then 1 else 0) < f + 1 →
    (gcdL f a b).length ≤ max a.length b.length ∧ ∀ q, q ∣ toB (gcdL f a b) ↔ q ∣ toB a ∧ q ∣ toB b
  | f, [], b, _ => by cases f <;> simp [gcdL, toB]
  | 0, x :: a, b, h => by simp at h
  | f + 1, x :: a, b, h => by
    rw [gcdL]; simp only [List.length_cons] at h ⊢
    split
    · subst x; exact (gcdL_ok f a b (by split_ifs at h ⊢ <;> omega)).imp (by omega) (by simp [toB])
    split
    · exact (gcdL_ok f b (x :: a) (by simp only [List.length_cons]; split_ifs at h ⊢ <;> omega)).imp (by simp only [List.length_cons]; omega) fun k q => (k q).trans and_comm
    · obtain _ | ⟨y, b⟩ := b; · simp at *
      obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (show a.length ≤ b.length by simp at *; omega)
      obtain ⟨p, r⟩ := subL_eq (y * x⁻¹) a b d e
      simp only [List.headD_cons, List.tail_cons, List.length_cons] at h ⊢
      refine (gcdL_ok f (x :: a) _ (by simp only [List.length_cons, p]; split_ifs at h ⊢ <;> omega)).imp (by simp only [List.length_cons, p]; omega)
        fun k q => (k q).trans (and_congr_right fun u => ?_)
      rw [show toB (y :: b) = toB (subL (y * x⁻¹) a b) + C (y * x⁻¹) * X ^ d * toB (x :: a) by
        rw [r, toB, toB, e, mul_add, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero, add_comm, mul_mul_mul_comm, ← C_mul, inv_mul_cancel_right₀ ‹_›]; ring,
        dvd_add_left (u.mul_left _)]
theorem unit_iff : ∀ g : List F, (g.dropWhile (· = 0)).length = 1 ↔ IsUnit (toB g)
  | [] => by simp [toB]
  | x :: a => by
    by_cases e : x = 0
    · simp [e, toB, unit_iff a]
    · rw [isUnit_iff_degree_eq_zero, toB, degree_add_eq_left_of_degree_lt (by rw [degree_C_mul_X_pow _ e]; exact toB_deg a), degree_C_mul_X_pow _ e]; simp [e]
theorem toB_range (f : ℕ → F) : ∀ n, toB ((List.range (n + 1)).map fun i => f (n - i)) = ∑ i ∈ range (n + 1), C (f i) * X ^ i
  | 0 => by simp [toB]
  | n + 1 => by rw [List.range_succ_eq_map, List.map_cons, List.map_map, toB, sum_range_succ, ← toB_range f n, add_comm]; simp [Function.comp_def]
theorem gcds_ok (P : ℕ → List F) (h : ∀ l, (P l).length = 641) : ∀ L : List ℕ, (L.foldr (fun l g => gcdL 2600 g (P l)) []).length ≤ 641 ∧
    ∀ q, q ∣ toB (L.foldr (fun l g => gcdL 2600 g (P l)) []) ↔ ∀ l ∈ L, q ∣ toB (P l)
  | [] => by simp [toB]
  | l :: L => by
    obtain ⟨a, b⟩ := gcds_ok P h L
    have := h l
    exact (gcdL_ok 2600 _ (P l) (by split <;> omega)).imp (by rw [List.foldr_cons]; omega) fun k q => (k q).trans (by rw [b, List.forall_mem_cons, and_comm])
theorem unit_map {B E ι : Type} [Field B] [Field E] [Algebra B E] [Fintype ι] (p : ι → B[X]) {g : E[X]} (h : ∀ q, q ∣ g ↔ ∀ l, q ∣ (p l).map (algebraMap B E)) :
    IsUnit g ↔ ∀ q : B[X], (∀ l, q ∣ p l) → IsUnit q := by
  refine ⟨fun u q d => (isUnit_map _).1 (isUnit_of_dvd_unit ((h _).2 fun l => Polynomial.map_dvd _ (d l)) u), fun k => isUnit_of_dvd_one ?_⟩
  obtain ⟨r, e⟩ := (IsPrincipalIdealRing.principal (Ideal.span (Set.range p))).principal
  have m : ∀ x, x ∈ Ideal.span (Set.range p) ↔ r ∣ x := fun x => e ▸ Ideal.mem_span_singleton
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((m 1).2 (k r fun l => (m _).1 (Ideal.subset_span ⟨l, rfl⟩)).dvd)
  rw [← Polynomial.map_one (algebraMap B E), ← e, Polynomial.map_sum]
  exact dvd_sum fun l _ => by rw [Polynomial.map_mul]; exact ((h g).1 dvd_rfl l).mul_left _
theorem coeff_div {E : Type} [Field E] (p : E[X]) (k n) : (p /ₘ X ^ k).coeff n = p.coeff (n + k) := by
  conv_rhs => rw [← modByMonic_add_div p (X ^ k), coeff_add, coeff_X_pow_mul, coeff_eq_zero_of_degree_lt
    ((degree_modByMonic_lt p (monic_X_pow k)).trans_le ((degree_X_pow k).trans_le (Nat.cast_le.2 (by omega)))), zero_add]
noncomputable def PiOf (M S : ℕ → F) : F[X] := let m := Xr F 640 + nvP 640 M; m + m * grad (fun j : Fin 640 => Xr B16 (384 + j)) (S ·.1) /ₘ X ^ 1024
theorem tau_eq (x : F) : sy (phiInv x).toNat = algebraMap B16 F (tau x) := by
  obtain ⟨a, rfl⟩ := phi_bij.2 x
  rw [tau, Module.Basis.coord_apply, kaB_repr, ← phiE_symm, ← phiE_apply, LinearEquiv.symm_apply_apply]; rfl
attribute [local irreducible] monoV gcdL List.range in
theorem copr_iff (M S : V) : copr M S = true ↔ ∀ q : B16[X], (∀ l : Fin 8, q ∣ piX tau (C (kaB l) * PiOf (M[·]!) (S[·]!))) → IsUnit q := by
  have m := mono_rep (fun i => if i < 640 then M[i]! else if i = 640 then 1 else 0) 10 0
  have s := mono_rep (fun i => if i < 384 then 0 else S[i - 384]!) 10 0
  have ds : (nvP (2 ^ 10) fun i => if 0 + i < 384 then 0 else S[0 + i - 384]!).degree < (1024 : ℕ) := nov_deg ..
  rw [nvP, show 2 ^ 10 = 640 + 1 + 383 from rfl, sum_range_add, sum_range_succ, sum_eq_zero (s := range 383) fun i _ => by
    rw [if_neg (by omega), if_neg (by omega), C_0, zero_mul], add_zero, if_neg (by omega), if_pos rfl, C_1, one_mul, add_comm,
    sum_congr rfl fun i u => by rw [zero_add, if_pos (mem_range.1 u)], ← nvP] at m
  rw [show (nvP (2 ^ 10) fun i => if 0 + i < 384 then 0 else S[0 + i - 384]!) = grad (fun j : Fin 640 => Xr B16 (384 + j)) (S[·.1]!) by
    rw [nvP, show 2 ^ 10 = 384 + 640 from rfl, sum_range_add, sum_eq_zero fun i u => by rw [zero_add, if_pos (mem_range.1 u), C_0, zero_mul], zero_add, sum_range]
    exact sum_congr rfl fun i _ => by rw [zero_add, if_neg (by omega), Nat.add_sub_cancel_left, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]] at s ds
  have dm : (Xr F 640 + nvP 640 (M[·]!)).degree ≤ (640 : ℕ) := (degree_add_le ..).trans (max_le (Xp_deg _ _).le (nov_deg ..).le)
  have d : (PiOf (M[·]!) (S[·]!)).degree < (641 : ℕ) := (degree_add_le ..).trans_lt (max_lt (dm.trans_lt (Nat.cast_lt.2 (by omega))) (LayerProofs.div_lt (monic_X_pow _)
    ((degree_mul_le ..).trans_lt ((add_le_add dm ds.le).trans_lt (by rw [natDegree_X_pow, ← Nat.cast_add, Nat.cast_lt]; omega)))))
  have p := Rep.tab d fun n => (congrArg₂ _ (m n) ((m.cv s (n + 1024)).trans (coeff_div ..).symm)).trans (coeff_add ..).symm
  rw [copr, decide_eq_true_iff, unit_iff]
  refine unit_map _ fun q => ((gcds_ok _ (by simp) _).2 q).trans ?_
  generalize PiOf (M[·]!) (S[·]!) = P, tab 641 _ = v at d p
  have e : ∀ l : Fin 8, toB ((List.range 641).map fun n => sy (phiInv (KA[l.1]! * v[640 - n]!)).toNat) = (piX tau (C (kaB l) * P)).map (algebraMap B16 F) := fun l => by
    rw [toB_range (fun n => sy (phiInv (KA[l.1]! * v[n]!)).toNat) 640]
    refine Polynomial.ext fun n => ?_
    simp only [finset_sum_coeff, coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range, coeff_map, LayerProofs.piX_coeff', coeff_C_mul, tau_eq, kaB_apply, p _]
    split; · rfl
    rw [coeff_eq_zero_of_degree_lt (d.trans_le (Nat.cast_le.2 (by omega))), mul_zero, map_zero, map_zero]
  exact ⟨fun h l => e l ▸ h l (List.mem_range.2 l.2), fun h l u => by have := h ⟨l, List.mem_range.1 u⟩; rwa [← e] at this⟩
end ByteValidator
