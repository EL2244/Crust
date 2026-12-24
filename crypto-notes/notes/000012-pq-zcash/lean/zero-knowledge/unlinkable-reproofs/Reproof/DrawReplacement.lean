import Reproof.AttemptDraws
import Reproof.UniversalKeys
import Reproof.TreeHedgeModel
/-! Replacing the draws in the game; q-wise independent pools; bounds for derivation and for the branch. -/
open Finset Classical Polynomial
noncomputable section
namespace Reproofs
open Law
attribute [local irreducible] Law.E Law.bind Law.map Law.pi Law.unif Law.ret

theorem Pr_eq {α : Type} (μ : Law α) (p : α → Prop) [DecidablePred p] :
    μ.Pr p = μ.E fun a => if p a then 1 else 0 := E_congr _ fun a => by congr
theorem Pr_unif {α : Type} [Fintype α] [Nonempty α] (p : α → Prop) [DecidablePred p] :
    (unif α).Pr p = (univ.filter p).card / Fintype.card α := by rw [Pr_eq, E_unif, sum_boole]

theorem retry_first {ρ P : Type} (att : Law ρ) (res : ρ → Option P) (cap : ℕ) :
    (retry att res cap).map Prod.snd = first (att.map res) cap := by
  refine ext_E fun f => ?_
  induction cap with
  | zero => simp [first, retry]
  | succ cap ih =>
    simp only [first, E_map] at ih
    simp only [first, retry, E_map, E_bind, pure_eq, id]
    refine E_congr _ fun rc => ?_
    by_cases c : res rc = none
    · simp only [c, ite_true, E_map, ih]
    · simp only [c, ite_false, E_ret]

theorem swap_pub {Pub X W P : Type} {R : X → W → Prop} (μ : Law Pub)
    (Adv : Pub → Adversary (Request R) (Option P)) {att att' : Pub → X → W → Law (Option P)}
    {ε : Pub → ℝ} {ε₀ : ℝ} (h0 : ∀ p, 0 ≤ ε p) (hε : μ.E ε ≤ ε₀)
    (h : ∀ p x w, R x w → DV (att' p x w) (att p x w) (ε p)) (cap Q : ℕ) :
    adv (μ.bind fun p => game (Adv p) (fun x w => first (att' p x w) cap) Q false)
        (μ.bind fun p => game (Adv p) (fun x w => first (att' p x w) cap) Q true)
      ≤ adv (μ.bind fun p => game (Adv p) (fun x w => first (att p x w) cap) Q false)
        (μ.bind fun p => game (Adv p) (fun x w => first (att p x w) cap) Q true)
        + √(2 * (Q * (cap * ε₀))) := by
  have a : ∀ b, DV (μ.bind fun p => game (Adv p) (fun x w => first (att' p x w) cap) Q b)
      (μ.bind fun p => game (Adv p) (fun x w => first (att p x w) cap) Q b) (Q * (cap * ε₀)) :=
    fun b => DV.mono (DV.bindR μ (e := fun p => Q * (cap * ε p)) fun p _ =>
      play_dv (Adv p) (mul_nonneg (Nat.cast_nonneg _) (h0 p)) (fun q =>
        ((retry_dv (h p _ _ (q.2 b)) id cap).mono
          (mul_le_mul_of_nonneg_right (retry_len _ _ _) (h0 p))).map _) Q [])
      (by simp only [E_mul]; gcongr)
  have a0 := (a false).adv; have a1 := (a true).adv
  rw [← two_sqrt]
  unfold adv at *
  rw [abs_le] at a0 a1 ⊢
  have := le_abs_self ((μ.bind fun p => game (Adv p) (fun x w => first (att p x w) cap) Q false).w true
    - (μ.bind fun p => game (Adv p) (fun x w => first (att p x w) cap) Q true).w true)
  have := neg_abs_le ((μ.bind fun p => game (Adv p) (fun x w => first (att p x w) cap) Q false).w true
    - (μ.bind fun p => game (Adv p) (fun x w => first (att p x w) cap) Q true).w true)
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2]

theorem ret_bind {α β : Type} (a : α) (f : α → Law β) : (ret a).bind f = f a := ext_E fun _ => by simp

theorem universal_key_draw {X W P In D V : Type} {R : X → W → Prop} [Finite In] [Finite P] [AddCommGroup D]
    [AddCommGroup V] [Finite D] (inp : X → W → In) (att : In → D → Option P) {τ : Law (V →+ D)}
    (hτ : Universal τ) (ϖ : Law V) {m : ℝ} (hm : ∀ s, ϖ.w s ≤ m)
    (Adv : (V →+ D) × D → Adversary (Request R) (Option P)) (cap Q : ℕ) :
    let pub := τ.bind fun T => (unif D).map fun k => (T, k)
    let weak := fun b => pub.bind fun p =>
      game (Adv p) (fun x w => first (ϖ.map fun s => att (inp x w) (p.2 + p.1 s)) cap) Q b
    let true' := fun b => pub.bind fun p =>
      game (Adv p) (fun x w => first ((unif D).map (att (inp x w))) cap) Q b
    adv (weak false) (weak true) ≤ adv (true' false) (true' true)
      + √(2 * (Q * (cap * (Nat.card In * (Nat.card (Option P) * m))))) := by
  have := Fintype.ofFinite In
  have d := fun (p : (V →+ D) × D) i => DV.of_chi2 (leaf_ac ϖ (fun y => att i y.1) p.1 p.2)
  refine swap_pub _ Adv (ε := fun p => ∑ i, chi2 (leafLaw ϖ (fun y => att i y.1) p.1 p.2)
    (meanLaw ϖ fun y => att i y.1)) (fun p => sum_nonneg fun i _ => (d p i).nonneg) ?_
    (fun p x w _ => ?_) cap Q
  · simp only [E_bind, E_map, E_sum]
    exact (sum_le_card_nsmul _ _ _ fun i _ => leaf_hiding_chi2 hτ ϖ _ hm).trans (by simp)
  · have e : (unif D).map (att (inp x w)) = meanLaw ϖ fun y => att (inp x w) y.1 :=
      ext_E fun f => by simp [meanLaw]
    rw [e]
    exact (d p _).mono (single_le_sum (f := fun i => chi2 (leafLaw ϖ (fun y => att i y.1) p.1 p.2)
      (meanLaw ϖ fun y => att i y.1)) (fun i _ => (d p i).nonneg) (mem_univ _))

theorem salt_uniform {In T₀ T₁ : Type} [AddGroup T₀] [AddGroup T₁] [Finite T₀] [Finite T₁]
    (F₁ : In × T₁ → T₀) (F₂ : In × T₀ → T₁) (i : In) :
    (unif (T₀ × T₁)).map (saltDraw F₁ F₂ i) = unif T₁ := by
  refine ext_E fun f => ?_
  simp only [E_map, saltDraw, E_unif_prod]
  rw [E_comm, E_congr _ fun t => E_unif_add' (F₁ (i, t)) fun a => f (t + F₂ (i, a)), E_comm]
  simp only [E_unif_add', E_const]

theorem poly_wise {α 𝕂 L : Type} [Field 𝕂] [AddCommGroup L] [Module 𝕂 L] [Finite L] (pt : α → 𝕂)
    (hp : Function.Injective pt) (q : ℕ) :
    Wise q ((unif (Fin q → L)).map fun c a => ∑ j : Fin q, pt a ^ (j : ℕ) • c j) := by
  intro S hS
  rw [map_map]
  refine map_unif_surj _ (fun c c' => by funext a; simp [sum_add_distrib]) fun y => ?_
  refine ⟨fun j => ∑ a : S, (Lagrange.basis S pt a).coeff j • y a, funext fun b => ?_⟩
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  have e : ∀ a : S, ∑ j : Fin q, pt b ^ (j : ℕ) * (Lagrange.basis S pt a).coeff j
      = (Lagrange.basis S pt a).eval (pt b) := fun a => by
    have : (Lagrange.basis S pt a).natDegree < q := by
      have := card_pos.mpr ⟨_, a.2⟩
      rw [Lagrange.natDegree_basis hp.injOn a.2]; omega
    rw [eval_eq_sum_range' this, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => mul_comm _ _
  simp only [← sum_smul, e]
  rw [sum_eq_single b]
  · rw [Lagrange.eval_basis_self hp.injOn b.2, one_smul]
  · intro a _ h; rw [Lagrange.eval_basis_of_ne (fun e => h (Subtype.ext e)) b.2, zero_smul]
  · simp

theorem SD_Pr {α : Type} {p q : Law α} {ε : ℝ} (h : SD p q ≤ ε) (A : α → Prop) :
    q.Pr A ≤ p.Pr A + ε := by
  have := (le_SD p q (fun a => if A a then 1 else 0) (fun a => by split_ifs <;> norm_num)
    (fun a => by split_ifs <;> norm_num)).trans h
  unfold Pr; linarith [(abs_le.mp this).1]

theorem accept_pair_bound {O : Type} (Acc : O → Prop) (der : O → Law (Option O)) (D : Law (Option O)) {ε : ℝ}
    (h1 : ∀ o o', Acc o → (der o).w (some o') ≠ 0 → Acc o') (h2 : ∀ o, Acc o → SD (der o) D ≤ ε)
    (h3 : ∃ o, Acc o) : 1 - 2 * D.w none - 4 * ε ≤ (D.bind fun a => D.map fun b => (a, b)).Pr
      fun p => ∃ o o', p = (some o, some o') ∧ (der o).w (some o') ≠ 0 ∧ (der o').w (some o) ≠ 0 := by
  obtain ⟨o₀, h3⟩ := h3
  have z : ∀ (μ : Law (Option O)) (A : Option O → Prop), (∀ a, μ.w a ≠ 0 → ¬ A a) → μ.Pr A = 0 :=
    fun μ A h => by rw [Pr, E_congr' _ (g := fun _ => 0) fun a ha => by simp [h a ha], E_const]
  let g : Option O → Option O → ℝ := fun a b => (if a = none then 1 else 0)
    + (if ∃ o, a = some o ∧ ¬ Acc o then 1 else 0)
    + if ∃ o, a = some o ∧ Acc o ∧ (der o).w b = 0 then 1 else 0
  have g0 : ∀ a b, 0 ≤ g a b := fun a b => by simp only [g]; split_ifs <;> norm_num
  have e0 : 0 ≤ ε := by have := SD_Pr (h2 o₀ h3) fun _ => False; simpa [Pr] using this
  have eg : (D.E fun a => D.E (g a)) ≤ D.w none + ε + ε := by
    simp only [g, E_add, E_const]
    refine add_le_add (add_le_add (by rw [w_eq]; exact le_of_eq (E_congr _ fun a => by congr)) ?_) (E_le _ fun a => ?_)
    · have := SD_Pr (h2 o₀ h3) fun a => ∃ o, a = some o ∧ ¬ Acc o
      rw [z (der o₀) _ (by rintro a ha ⟨o, rfl, n⟩; exact n (h1 _ _ h3 ha)), zero_add, Pr_eq] at this
      exact this
    · by_cases c : ∃ o, a = some o ∧ Acc o
      · obtain ⟨o, rfl, c⟩ := c
        have := SD_Pr (h2 o c) fun b => ∃ o', some o = some o' ∧ Acc o' ∧ (der o').w b = 0
        rw [z (der o) _ (by rintro a ha ⟨o, ⟨⟩, -, n⟩; exact ha n), zero_add, Pr_eq] at this
        exact this
      · have : ∀ b, ¬ ∃ o, a = some o ∧ Acc o ∧ (der o).w b = 0 := fun b ⟨o, x, y, _⟩ => c ⟨o, x, y⟩
        simpa only [this, ite_false, E_const] using e0
  have k : (D.E fun a => D.E fun b => 1 - g a b - g b a) = 1 - 2 * D.E fun a => D.E (g a) := by
    simp only [E_sub, E_const]; rw [E_comm D D fun a b => g b a]; ring
  refine le_trans (by linarith) (k.ge.trans ?_)
  simp only [Pr, E_bind, E_map]
  refine E_mono _ fun a => E_mono _ fun b => ?_
  split_ifs with c
  · linarith [g0 a b, g0 b a]
  have one : ∀ a b, (∀ o, a = some o → Acc o → (der o).w b = 0) → 1 ≤ g a b := by
    intro a b h
    cases a with
    | none => simp [g]
    | some o => by_cases q : Acc o <;> simp [g, q, h o rfl]
  by_cases p : ∀ o, a = some o → Acc o → (der o).w b = 0
  · linarith [one a b p, g0 b a]
  · push Not at p
    obtain ⟨o, rfl, -, p⟩ := p
    have := one b (some o) (by rintro o' rfl _; by_contra n; exact c ⟨o, o', rfl, p, n⟩)
    linarith [g0 (some o) b]

theorem unique_hash_rare {S Z : Type} [Finite S] [Nonempty S] [Finite Z] (h : S → Z) :
    ((unif S).Pr fun ω => ¬ ∃ ω', ω' ≠ ω ∧ h ω' = h ω) ≤ Nat.card Z / Nat.card S := by
  have := Fintype.ofFinite S; have := Fintype.ofFinite Z
  rw [Pr_unif, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  gcongr
  refine card_le_card_of_injOn h (by simp) fun a ha b _ e => ?_
  by_contra n
  exact (mem_filter.mp ha).2 ⟨b, Ne.symm n, e.symm⟩

theorem adv_le_one (p q : Law Bool) : adv p q ≤ 1 := by
  have a : ∀ p : Law Bool, p.w true ≤ 1 := fun p => by
    rw [w_eq]; exact E_le _ fun b => by split_ifs <;> norm_num
  exact abs_le.mpr ⟨by linarith [a q, p.nonneg true], by linarith [a p, q.nonneg true]⟩
theorem adv_bind {α : Type} (μ : Law α) (f g : α → Law Bool) :
    adv (μ.bind f) (μ.bind g) ≤ μ.E fun a => adv (f a) (g a) := by
  unfold adv
  rw [w_bind, w_bind, abs_le]
  have a := μ.E_mono fun a => le_abs_self ((f a).w true - (g a).w true)
  have b := μ.E_mono fun a => (le_abs_self ((g a).w true - (f a).w true)).trans_eq (abs_sub_comm _ _)
  rw [E_sub] at a b
  constructor <;> linarith

theorem adv_mix {S Z : Type} [Finite S] [Nonempty S] [Finite Z] (h : S → Z) (f g : S → Law Bool)
    {c : ℝ} (c0 : 0 ≤ c) (hc : ∀ ω, (∃ ω', ω' ≠ ω ∧ h ω' = h ω) → adv (f ω) (g ω) ≤ c) :
    adv ((unif S).bind f) ((unif S).bind g) ≤ c + Nat.card Z / Nat.card S := by
  refine (adv_bind _ _ _).trans (le_trans ?_ (add_le_add le_rfl (unique_hash_rare h)))
  rw [Pr, ← (unif S).E_const c, ← E_add]
  refine E_mono _ fun ω => ?_
  by_cases e : ∃ ω', ω' ≠ ω ∧ h ω' = h ω
  · simp only [e, not_true, ite_false, add_zero]; exact hc ω e
  · simp only [e, not_false_iff, ite_true]
    exact (adv_le_one _ _).trans (le_add_of_nonneg_left c0)

theorem sim_adv {X Inp Ans : Type} {Valid : X → Inp → Prop} {O : X → Inp → Law Ans} {ε : ℝ}
    (h0 : 0 ≤ ε) (hkl : ∃ D : X → Law Ans, ∀ x inp, Valid x inp → KLle (O x inp) (D x) ε)
    {sim : Inp} (hsim : ∀ x, Valid x sim) (Adv : Adversary {q : X × Inp // Valid q.1 q.2} Ans) (Q : ℕ) :
    adv (Adv.play (fun q => O q.1.1 q.1.2) Q []) (Adv.play (fun q => O q.1.1 sim) Q [])
      ≤ √(2 * (Q * ε)) := by
  obtain ⟨D, hD⟩ := hkl
  exact adv_two (play_dv Adv h0 (O' := fun q => D q.1.1) (fun q => (hD _ _ q.2).dv) Q [])
    (play_dv Adv h0 (fun q => (hD _ _ (hsim _)).dv) Q [])

theorem adv_three (p q p' q' : Law Bool) : adv p q ≤ adv p' q' + adv p p' + adv q q' := by
  have a := adv_tri p q' q; have b := adv_tri p p' q'
  have c : adv q' p' = adv p' q' := abs_sub_comm _ _
  linarith
end Reproofs
