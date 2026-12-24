import Vrf.Symmetric.Keys.Proof.PlantLeaf
import Vrf.Qrom.Proof.Plant.Joins
/-! # Keyed calls: rows (c) and (d), and the hashed AES mode -/
noncomputable section
namespace Vrf.Symmetric.Keys
open Classical Common Vrf.Core Qrom Finset Function Equiv
open Vrf.Math (F2 Bits)
open scoped ENNReal
variable {Ω κ X : Type} [AddCommGroup X] [Fintype κ] [Fintype X]

namespace Calls
variable (M : Calls Ω κ X)
abbrev at' (w : Ω) (s : M.S) (k : M.K) (i : M.I) : X := M.inp k + M.b w s i
omit [Fintype κ] [Fintype X] in
theorem at_inj (w s i) : Injective (M.at' w s · i) := fun _ _ e => M.inp_inj (add_right_cancel e)
omit [Fintype κ] in
theorem weight_eq : M.weight = (Fintype.card M.K - 1 : ℕ) / ((Fintype.card X - 1) ^ Fintype.card M.I : ℕ) := by
  rw [weight, Nat.cast_pow, Nat.cast_sub Fintype.card_pos, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
/-- At `(s, k, k')`, each call of `k` gets the answer that gives the value of `k'`. -/
def simple : Simple (κ → Perm X) Ω (M.S × (M.I → X)) where
  ι := M.S × M.K × M.K
  ω := 1 / (2 * ((Fintype.card X - 1) ^ Fintype.card M.I : ℕ))
  pos := by positivity
  ok w i := (M.a w i.1).Injective ∧ i.2.1 ≠ i.2.2
  alt E w i := extend (M.a w i.1) (fun j => plantAt (E (M.a w i.1 j)) (M.at' w i.1 i.2.1 j) (M.val E w i.1 i.2.2 j - M.out i.2.1)) E
  out E w i c := c = (i.1, M.val E w i.1 i.2.2)
omit [Fintype κ] in
theorem per (n : ℝ) : M.simple.ω * (Fintype.card M.K - 1 : ℕ) * n = n / 2 * M.weight := by
  rw [weight_eq]; simp only [simple]; ring
omit [Fintype κ] in
theorem reach (E w c) (h : M.amb E w c) : M.simple.Reach E w c := by
  obtain ⟨s, y⟩ := c
  have inj : (M.a w s).Injective := h.1
  refine Simple.reach_two (S := M.simple) id injective_id (p := s) h.2 ((Fintype.card X - 1) ^ Fintype.card M.I) ?_
    fun k k' ne a a' => ?_
  · obtain ⟨k, k', ne, -⟩ := h.2
    have : 0 < (Fintype.card X - 1) ^ Fintype.card M.I :=
      Nat.pow_pos (Nat.sub_pos_of_lt (Fintype.one_lt_card_iff.2 ⟨_, _, M.inp_inj.ne ne⟩))
    simp only [simple]; field_simp; rfl
  let f (v : ∀ j, {v // v ≠ E (M.a w s j) (M.at' w s k' j)}) : κ → Perm X :=
    extend (M.a w s) (fun j => plantAt (E (M.a w s j)) (M.at' w s k j) (v j)) E
  have same (v) : M.val (f v) w s k' = y := Eq.trans (b := M.val E w s k') (funext fun j => by
    simp only [val, f, inj.extend_apply]
    rw [plantAt_other ((M.at_inj w s j).ne ne.symm) (v j).2.symm]) a'
  refine ⟨_, inferInstance, f, fun v v' e => funext fun j => Subtype.ext ?_, by simp, fun v => ⟨⟨inj, ne⟩, funext fun x => ?_, ?_⟩⟩
  · simpa [f, inj.extend_apply] using DFunLike.congr_fun (congrFun e (M.a w s j)) (M.at' w s k j)
  · simp only [simple, id, same]
    by_cases r : ∃ j, M.a w s j = x
    · obtain ⟨j, rfl⟩ := r
      simp only [f, inj.extend_apply]
      exact plantAt_back' (eq_sub_of_add_eq (congrFun a j)) _
    · simp only [f, extend_apply' _ _ _ r]
  · simp only [simple, id, same]
omit [Fintype κ] in
theorem load (E w) (x : κ × Bool × X) : ENNReal.ofReal M.simple.ω *
    {i | M.simple.ok w i ∧ cipher (M.simple.alt E w i) x ≠ cipher E x}.ncard ≤ M.crowd w * .ofReal M.weight := by
  let A (x : κ × X) := {c : M.S × M.I | M.a w c.1 c.2 = x.1 ∧ ∃ k, M.inp k + M.b w c.1 c.2 = x.2}
  obtain ⟨n, hn, top⟩ : ∃ n : ℕ, (n : ℝ≥0∞) ≤ M.crowd w ∧ ∀ v, (A (x.1, v)).ncard ≤ n := by
    obtain ⟨v, hv⟩ := Finite.exists_max fun v => (A (x.1, v)).ncard
    exact ⟨_, le_iSup (fun x => ((A x).ncard : ℝ≥0∞)) (x.1, v), hv⟩
  set x₀ := src (E x.1) x.2
  let key (v : X) (c : M.S × M.I) : M.K := invFun M.inp (v - M.b w c.1 c.2)
  have key_eq {v c k} (e : M.inp k + M.b w c.1 c.2 = v) : key v c = k := by
    simp only [key, ← e, add_sub_cancel_right]; exact leftInverse_invFun M.inp_inj k
  have : {i | M.simple.ok w i ∧ cipher (M.simple.alt E w i) x ≠ cipher E x}.ncard ≤ (Fintype.card M.K - 1) * (2 * n) := by
    refine (ncard_cover (univ.erase (0 : M.K)) (fun δ => (fun c => (c.1, key x₀ c, key x₀ c + δ)) '' A (x.1, x₀) ∪
      (fun c => let k := key ((E x.1).symm (E x.1 x₀ - M.out δ)) c; (c.1, k - δ, k)) '' A (x.1, (E x.1).symm (E x.1 x₀ - M.out δ)))
      (2 * n) (fun i hi => ?_) fun δ _ => ?_).trans_eq (by rw [card_erase_of_mem (mem_univ _), card_univ])
    · obtain ⟨s, k, k'⟩ := i
      have ch := both_ne hi.2
      have inj : (M.a w s).Injective := hi.1.1
      obtain ⟨j, hj⟩ : ∃ j, M.a w s j = x.1 := by_contra fun r => ch (by simp only [simple, extend_apply' _ _ _ r])
      simp only [simple] at ch
      rw [← hj, inj.extend_apply, hj] at ch
      refine ⟨k' - k, by simpa [sub_eq_zero] using Ne.symm hi.1.2, ?_⟩
      rcases plantAt_ne ch with e | e
      · exact .inl ⟨(s, j), ⟨hj, k, e.symm⟩, by
          simp only [show key x₀ (s, j) = k from key_eq e.symm, add_sub_cancel]⟩
      · have e' : M.inp k' + M.b w s j = (E x.1).symm (E x.1 x₀ - M.out (k' - k)) := by
          rw [eq_symm_apply, e, val, hj, map_sub]; abel
        exact .inr ⟨(s, j), ⟨hj, k', e'⟩, by simp only [key_eq (c := (s, j)) e', sub_sub_cancel]⟩
    · refine (Set.ncard_union_le _ _).trans ?_
      rw [two_mul]
      exact add_le_add ((Set.ncard_image_le (Set.toFinite _)).trans (top _)) ((Set.ncard_image_le (Set.toFinite _)).trans (top _))
  refine (ofReal_count M.simple.pos (b := n * M.weight) ?_).trans ?_
  · refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 this) M.simple.pos).trans_eq ?_
    rw [Nat.cast_mul, ← mul_assoc, per]; push_cast; ring
  · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]; exact mul_le_mul_left hn _
omit [Fintype κ] in
theorem weight_nonneg : 0 ≤ M.weight := by rw [weight_eq]; positivity
end Calls

theorem keyedCalls : KeyedCalls := fun Ω κ X _ _ _ M τ μ μ1 avg size => by
  have w0 := M.weight_nonneg
  refine M.simple.hard cipher τ (by positivity) M.reach M.load ?_ ?_
  · rw [mean_mul_const, ENNReal.ofReal_mul (by positivity)]; exact mul_le_mul_left avg _
  let Q (u : (κ → Perm X) × Ω) (c : M.S × (M.I → X)) := {k | (M.a u.2 c.1).Injective ∧ M.val u.1 u.2 c.1 k = c.2}
  set x : ℝ := Fintype.card (M.S × (M.I → X)) * ((Fintype.card M.K).choose 5 * (1 / (Fintype.card X).descFactorial 5) ^ Fintype.card M.I)
  refine heap_le _ _ (fun u c => (Q u c).ncard) (Fintype.card M.K - 1) M.simple.pos (fun u c => ncard_pairs c.1 _ fun i hi => ?_)
    (mean_keys _ Q (x := x) ?_ ?_) ?_
  · have e : c = _ := hi.2
    subst e; exact ⟨rfl, hi.1.2, hi.1.1, rfl⟩
  · rw [mass_eq, mean_pair, mean_comm]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (mean_le _ fun w _ => (ofReal_mass _ _).ge.trans (ENNReal.ofReal_le_ofReal ?_))
    refine le_trans (mass_mono _ fun E ⟨c, hc⟩ => ⟨c, mem_univ c, five_of hc⟩)
      (mass_union _ _ _ fun c _ => (mass_union _ _ _ fun A hA => ?_).trans_eq (by rw [card_powersetCard, card_univ]))
    have card := (mem_powersetCard.1 hA).2
    by_cases inj : (M.a w c.1).Injective
    · have := entries_le inj (x := fun i (k : A) => M.at' w c.1 k i) (fun i => (M.at_inj w c.1 i).comp Subtype.val_injective)
        fun i k => c.2 i - M.out k
      rw [Fintype.card_coe, card] at this
      refine le_trans ?_ this
      exact mass_mono _ fun E h i k => eq_sub_of_add_eq (congrFun (h k k.2).2 i)
    · obtain ⟨k, hk⟩ : A.Nonempty := card_pos.1 (by omega)
      refine le_trans (mass_mono _ (E' := fun _ => False) fun E h => inj (h k hk).1) ?_
      simp only [mass, Set.ofPred_false]; simp; positivity
  · have : (_ : ℝ) ≤ _ := Nat.cast_le.2 size
    simp only [x, Fintype.card_prod, Fintype.card_fun, one_div, inv_pow]
    push_cast at this ⊢
    rw [← mul_assoc, ← mul_assoc, ← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  · rw [M.per]; push_cast; nlinarith

set_option exponentiation.threshold 2000 in
theorem five_le {a b c d : ℕ} (K : ℕ) (h : a * b * K ^ 5 * c ≤ d) : a * b * K.choose 5 * c ≤ d :=
  le_trans (by gcongr; exact Nat.choose_le_pow _ _) h
theorem rowC_even (Ω : Type) (τ : PMF Ω) (b : Ω → Bits 127 → Fin 2 → Bits 128) : Even (ciphers _ _) cipher τ
    (fun E w (c : Bits 127 × (Fin 2 → Bits 128)) => modeKey E (fun i => Fin.snoc (α := fun _ => F2) c.1 (i : F2)) (b w c.1) c.2) 3
    (1 / (2 ^ 128 - 1)) := by
  have h := keyedCalls Ω _ _ (modeCalls (fun _ => tagged) b) τ 1 le_rfl (mean_le _ fun w _ => by simpa using rowC_crowd b w)
    (five_le _ (by simp only [card_bits, Fintype.card_fin]; decide +kernel))
  rw [mode_weight, one_mul] at h
  exact (h.mono (fun w => mul_le_of_le_one_left zero_le (rowC_crowd b w)) (mean_const _ _).le le_rfl).comap (fun _ => id)
    fun E w c => (rowC_amb b E w c).symm
/-- A bound for a cipher holds for any part of its points. -/
theorem Hard.points {U Z Y C A : Type} {μ : PMF U} {t : U → Table fun _ : Z => A} {τ : PMF Ω} {amb : U → Ω → C → Prop} {n s ε}
    (h : Hard μ t τ amb n s ε) (h0 : 0 ≤ ε) (e : Y → Z) : Hard (V := fun _ => A) μ (fun u y => t u (e y)) τ amb n s ε :=
  fun Z' α V' tab names m few => by
    obtain ⟨-, avg, P, cov, inn, off, hp⟩ := h Z' α V' tab names m few
    refine ⟨fun p j q d h cp => ?_, avg, P, cov, fun u y => inn u (e y), off, hp⟩
    have := (plant _ _ _ _ _ (tabs (V := fun _ => A) (fun u y => t u (e y)) tab) P _ p _ j q d h ε (n * m * ε) h0 (by positivity) cp cov
      (fun u z hz => by cases z with | inl z => simp at hz | inr z => exact off u z)
      (le_trans (mean_mono _ (g' := fun u : U × Ω => s u.2) fun u _ => iSup_le fun
        | .inl y => inn u (e y) | .inr z => (off u z).le.trans zero_le) (by rw [mean_pair]; simpa using avg)) hp).2.1 (n * m) (by simp)
    simpa using this
set_option exponentiation.threshold 400 in
theorem rowD_hard (Ω : Type) (τ : PMF Ω) :
    ∃ s, Hard (ciphers _ _) (V := fun _ => Ascon.State F2) (fun P => both (P ())) (pair (unif (Bits 128 → Ascon.State F2)) τ)
      (fun P w (c : Bits 128 × Ascon.State F2) => asconKey P (w.1 c.1) c.2) 3 s (1 / 2 ^ 190) := by
  let M := asconCalls (Ω := (Bits 128 → Ascon.State F2) × Ω) fun w (s : Bits 128) => w.1 s
  have h := keyedCalls _ _ _ M _ 4 (by norm_num) (ascon_crowd τ)
    (five_le _ (by rw [ascon_K, ascon_I, card_state, show Fintype.card M.S = _ from card_bits 128]; decide +kernel))
  have wt : 4 * M.weight ≤ 1 / 2 ^ 190 := by
    rw [Calls.weight, ascon_K, ascon_I, card_state]; norm_num
  have h := (h.points (mul_nonneg (by norm_num) M.weight_nonneg) fun y => ((), y)).comap (fun _ c => (c.1, fun _ => c.2))
    fun P w (c : Bits 128 × Ascon.State F2) => (ascon_amb _ P w c.1 c.2).symm
  exact ⟨_, h.mono (fun _ => le_rfl) ((h Empty Unit (fun _ => Unit) (fun _ _ => ()) (fun _ _ => ∅) 0 (by simp)).2.1.trans
    (ENNReal.ofReal_le_ofReal wt)) wt⟩

section Same
variable {U S A B : Type} [Fintype S] [DecidableEq S] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] {α : Type}
/-- Writes at `(s, 1)` an answer with the cipher key of `(s, 0)`. -/
def samePlant (seed : α → S) : Planting (U × (S × Fin 2 → A × B) × Ω) α :=
  ⟨S × A × B, fun u i => .ofReal (1 / Fintype.card (A × B)) * ind (i.2.1 = (u.2.1 (i.1, 0)).1),
    fun u i => (u.1, update u.2.1 (i.1, 1) i.2, u.2.2), fun _ i y => seed y = i.1⟩
theorem same_covers (seed : α → S) (μ : PMF U) (τ : PMF Ω) : (samePlant (A := A) (B := B) seed).Covers (pair μ (pair (unif _) τ))
    fun u y => (u.2.1 (seed y, 0)).1 = (u.2.1 (seed y, 1)).1 := by
  rintro ⟨u, H, w⟩ y e
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (f := fun v : A × B => ((u, update H (seed y, 1) v, w), seed y, H (seed y, 1)))
    (fun b b' e => update_injective H (seed y, 1) (congrArg (·.1.2.1) e)) _)
  have ne : (seed y, (0 : Fin 2)) ≠ (seed y, 1) := by simp
  simp only [samePlant, update_idem, update_eq_self, and_self, ind_true, update_of_ne ne, ind_pos e.symm, mul_one, pair_apply,
    PMF.uniformOfFintype_apply]
  rw [tsum_fintype, sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast (Fintype.card (A × B)), mul_left_comm (ENNReal.ofReal _),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ENNReal.ofReal_one, mul_one]
theorem same_sum (seed : α → S) (u : U × (S × Fin 2 → A × B) × Ω) (s : S) (Q : S × A × B → Prop) (h : ∀ i, Q i → i.1 = s) :
    ∑' i, (samePlant seed).weight u i * ind (Q i) ≤ .ofReal (1 / Fintype.card A) := by
  simp only [samePlant, mul_assoc, ← ind_and, tsum_ind]
  refine ofReal_count (by positivity) ?_
  have : {i : S × A × B | i.2.1 = (u.2.1 (i.1, 0)).1 ∧ Q i}.ncard ≤ Fintype.card B :=
    (Set.ncard_le_ncard_of_injOn (t := Set.univ) (·.2.2) (fun _ _ => trivial) fun i hi i' hi' e =>
      have s' := (h i hi.2).trans (h i' hi'.2).symm
      Prod.ext s' (Prod.ext (by rw [hi.1, hi'.1, s']) e)).trans (by simp)
  have A0 : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  have B0 : (0 : ℝ) < Fintype.card B := Nat.cast_pos.2 Fintype.card_pos
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 this) (by positivity)).trans_eq ?_
  rw [Fintype.card_prod]; push_cast; field_simp
/-- Seeds whose two cipher keys are equal cost one more lucky answer. -/
theorem Hard.same {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {μ : PMF U} {t : U → Qrom.Table V} {τ : PMF Ω} {amb n s ε}
    (hd : Hard μ t (pair (unif (S × Fin 2 → A × B)) τ) amb n s ε) (h0 : 0 ≤ ε) (seed : α → S) (tab : Ω → Qrom.Table V') {win}
    (hw : ∀ u y, win u y → amb u.1 u.2 y ∨ (u.2.1 (seed y, 0)).1 = (u.2.1 (seed y, 1)).1) {η : ℝ} (small : 1 / Fintype.card A ≤ η)
    {p j q d h} (cp : Counted all (Sum.elim all Sum.isLeft) j q d h p) :
    wins (pair μ (pair (unif _) τ)) (tabs t (tabs (V := fun _ => A × B) id tab)) p win ≤ work (j * q) d (h + (n + 1) : ℕ) * (ε + η) := by
  obtain ⟨-, avg, P, cov, inn, off, hp⟩ := hd _ _ _ (tabs (V := fun _ => A × B) id tab) (fun _ y => {y}) 1 (by simp)
  obtain ⟨both, sums⟩ := joins _ _ _ _ (pair μ (pair (unif _) τ)) (tabs t (tabs (V := fun _ => A × B) id tab)) P (samePlant seed) _ _
  have η0 : 0 ≤ η := le_trans (by positivity) small
  have small := ENNReal.ofReal_le_ofReal small
  refine le_trans ((plant _ _ _ _ _ _ _ win p _ j q d h (ε + η) (n * ε + η) (by positivity) (by positivity) cp
    (fun u y w => both cov (same_covers seed _ τ) u y ((hw u y w).imp_left fun a => ⟨y, mem_singleton_self _, a⟩))
    (fun u z hz => ?_) ?_ ?_).2.1 (n + 1) (by push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) η0])) (by simp)
  · rcases z with z | z | z
    · simp at hz
    · simp at hz
    · rw [(sums u).1, off]; simp [Planting.load, samePlant, tabs]
  · refine le_trans (mean_mono _ (g' := fun u => s u.2 + .ofReal η) fun u _ => iSup_le fun z => ?_) ?_
    · rw [(sums u).1]
      rcases z with z | z | z
      · exact add_le_add (inn u z) (by simp [Planting.load, samePlant, tabs])
      · refine add_le_add ((off u _).le.trans zero_le) ((same_sum _ u z.1 _ fun i hi => ?_).trans small)
        exact by_contra fun c => hi (update_of_ne (fun e => c (congrArg Prod.fst e).symm) ..)
      · exact add_le_add ((off u _).le.trans zero_le) (by simp [Planting.load, samePlant, tabs])
    · rw [mean_add_const, mean_pair, ENNReal.ofReal_add h0 η0]
      exact add_le_add (by simpa using avg) le_rfl
  · refine le_trans (mean_mono _ (g' := fun u => (⨆ y, P.heap u y) + .ofReal η) fun u _ => iSup_le fun y => ?_) ?_
    · rw [(sums u).2.1]
      exact add_le_add (le_iSup _ y) ((same_sum _ u (seed y) _ fun i hi => Eq.symm hi).trans small)
    · rw [mean_add_const, ENNReal.ofReal_add (by positivity) η0]
      exact add_le_add (by simpa using hp) le_rfl
end Same
end Vrf.Symmetric.Keys
