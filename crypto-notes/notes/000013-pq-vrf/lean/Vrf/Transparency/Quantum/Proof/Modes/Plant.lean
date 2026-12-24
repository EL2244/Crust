import Vrf.Symmetric.Keys.Proof.PlantKeyed
/-! # Keyed calls whose output map need not be one to one

The planting of `Vrf.Symmetric.Keys.keyedCalls`, whose proof does not use that premise, for the 136-bit keys. -/
noncomputable section
namespace Vrf.Transparency.Post.Plant
open Classical Common Vrf.Core Qrom Finset Function Equiv
open Vrf.Symmetric.Keys hiding Calls keyedCalls
open scoped ENNReal
structure Calls (Ω κ X : Type) [AddCommGroup X] where
  (S K I : Type) [finS : Fintype S] [finK : Fintype K] [grp : AddCommGroup K] [finI : Fintype I] [neI : Nonempty I]
  (a : Ω → S → I → κ) (b : Ω → S → I → X) (inp out : K →+ X) (inp_inj : Function.Injective inp)
attribute [instance] Calls.finS Calls.finK Calls.grp Calls.finI Calls.neI
variable {Ω κ X : Type} [AddCommGroup X] [Fintype κ] [Fintype X]
namespace Calls
variable (M : Calls Ω κ X)
def val (E : κ → Equiv.Perm X) (w : Ω) (s : M.S) (k : M.K) : M.I → X := fun i => E (M.a w s i) (M.inp k + M.b w s i) + M.out k
def amb (E : κ → Equiv.Perm X) (w : Ω) (c : M.S × (M.I → X)) : Prop :=
  (M.a w c.1).Injective ∧ Twice (M.val E w c.1 · = c.2)
def crowd (w : Ω) : ℝ≥0∞ := ⨆ x : κ × X, ({c : M.S × M.I | M.a w c.1 c.2 = x.1 ∧ ∃ k, M.inp k + M.b w c.1 c.2 = x.2}.ncard : ℝ≥0∞)
def weight : ℝ := (Fintype.card M.K - 1) / (Fintype.card X - 1) ^ Fintype.card M.I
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

theorem keyedCalls (M : Calls Ω κ X) (τ : PMF Ω) (μ : ℝ) (μ1 : 1 ≤ μ) (avg : mean τ M.crowd ≤ .ofReal μ)
    (size : Fintype.card M.K * Fintype.card M.S * (Fintype.card M.K).choose 5 * Fintype.card X ^ Fintype.card M.I ≤
      (Fintype.card X).descFactorial 5 ^ Fintype.card M.I) :
    Hard (ciphers κ X) cipher τ M.amb 3 (fun w => M.crowd w * .ofReal M.weight) (μ * M.weight) := by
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

end Vrf.Transparency.Post.Plant
