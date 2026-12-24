import Reproof.SingleAttempt
/-! Attempts, requests, fixed key, no shift. -/
open Finset Classical
noncomputable section
namespace Reproofs
open Law

theorem retry_dv {ρ P : Type} {att att' : Law ρ} {ε : ℝ} (h : DV att att' ε) (res : ρ → Option P)
    (cap : ℕ) : DV (retry att res cap) (retry att' res cap)
      (((retry att res cap).E fun o => o.1.length) * ε) := by
  induction cap with
  | zero => simp only [retry, pure_eq, E_ret]; simpa using DV.refl _
  | succ cap ih =>
    simp only [retry, pure_eq]
    refine (h.bind (e := fun rc => if res rc = none then
      ((retry att res cap).E fun o => o.1.length) * ε else 0) fun rc _ => ?_).mono (le_of_eq ?_)
    · by_cases c : res rc = none
      · simp only [c, ite_true]; exact ih.map _
      · simp only [c, ite_false]; exact DV.refl _
    · rw [E_bind, ← att.E_mul', ← att.E_const ε, ← E_add, E_const]
      refine E_congr _ fun rc => ?_
      by_cases c : res rc = none
      · simp only [c, ite_true, E_map, List.length_cons, Nat.cast_add, E_add, E_const]; simp; ring
      · simp [c]

theorem retry_len {ρ P : Type} (att : Law ρ) (res : ρ → Option P) (cap : ℕ) :
    ((retry att res cap).E fun o => o.1.length) ≤ cap := by
  induction cap with
  | zero => simp [retry]
  | succ cap ih =>
    simp only [retry, pure_eq, E_bind]
    refine E_le _ fun rc => ?_
    by_cases c : res rc = none
    · simp only [c, ite_true, E_map, List.length_cons, Nat.cast_add, E_add, E_const]; linarith
    · simp [c]

theorem retry_res {ρ P : Type} (att : Law ρ) (res : ρ → Option P) (cap : ℕ) :
    ∀ o, (retry att res cap).w o ≠ 0 → o.2 = none ∨ ∃ rc, att.w rc ≠ 0 ∧ res rc = o.2 := by
  induction cap with
  | zero => intro o h; rw [← supp_ret h]; exact Or.inl rfl
  | succ cap ih =>
    intro o h
    obtain ⟨rc, h1, h2⟩ := supp_bind h
    by_cases c : res rc = none
    · simp only [c, ite_true] at h2
      obtain ⟨o', h3, rfl⟩ := supp_map h2
      exact ih o' h3
    · simp only [c, ite_false] at h2
      rw [← supp_ret h2]; exact Or.inr ⟨rc, h1, rfl⟩

theorem game_adv {X W Ans : Type} {R : X → W → Prop} (Adv : Adversary (Request R) Ans)
    {O : X → W → Law Ans} {D : X → Law Ans} {ε : ℝ} (h0 : 0 ≤ ε)
    (h : ∀ x w, R x w → DV (O x w) (D x) ε) (Q : ℕ) (b : Bool) :
    DV (game Adv O Q b) (Adv.play (fun q => D q.1.1) Q []) (Q * ε) :=
  play_dv Adv h0 (fun q => h _ _ (q.2 b)) Q []

variable {X W Ω Msg C J A V Z P : Type} [AddCommGroup A] [AddCommGroup V] [Fintype A] [Fintype J]
  (I : IOP X W Ω Msg C J A) (K : Compiler X Msg C J A V Z P)

omit [Fintype A] in
theorem attemptsLe_cap : AttemptsLe I K K.cap := fun _ _ _ => retry_len _ _ _

theorem prove_dv (pwi : I.PWI K.Good) (hU : UnifLeaf I K) {ε R : ℝ} (hR : AttemptsLe I K R)
    (hε : ∀ x, (K.key.E fun T => ∑ j, del K.salt (K.h x j) T) ≤ ε) :
    ∃ D : X → Law _, ∀ x w, I.R x w → DV (proveAll I K x w) (D x) (R * ε) := by
  refine ⟨fun x => if h : ∃ w, I.R x w then
    retry (K.key.bind fun T => idealT I K T x h.choose) (K.result x) K.cap else ret ([], none),
    fun x w hw => ?_⟩
  have h : ∃ w, I.R x w := ⟨w, hw⟩
  simp only [h, dite_true, ← ideal_free I K pwi hw h.choose_spec]
  have a := (DV.bindR K.key fun T _ => attempt_dv I K hU hw T).mono (hε x)
  exact (retry_dv a _ _).mono (mul_le_mul_of_nonneg_right (hR x w hw) a.nonneg)

variable [Finite Z]
theorem sum_del {τ : Law (V →+ A)} (hτ : Universal τ) (ϖ : Law V) (h : J → A × V → Z) {m : ℝ}
    (hm : ∀ s, ϖ.w s ≤ m) :
    (τ.E fun T => ∑ j, del ϖ (h j) T) ≤ Fintype.card J * (Nat.card Z * m) := by
  rw [E_sum]
  exact (sum_le_card_nsmul _ _ _ fun j _ => leaf_hiding_chi2 hτ ϖ (h j) hm).trans (by simp)

theorem wi_kl_bound (pwi : I.PWI K.Good) (hU : UnifLeaf I K) (hτ : Universal K.key) {m R : ℝ}
    (hm : ∀ s, K.salt.w s ≤ m) (hR : AttemptsLe I K R) :
    ∃ D : X → Law _, ∀ x w, I.R x w →
      DV (proveAll I K x w) (D x) (R * (Fintype.card J * (Nat.card Z * m))) :=
  prove_dv I K pwi hU hR fun _ => sum_del hτ _ _ hm

theorem wi_shared_key (pwi : I.PWI K.Good) (hU : ∀ T, UnifLeaf I {K with key := ret T})
    (hτ : Universal K.key) {m : ℝ} (hm : ∀ s, K.salt.w s ≤ m) (h0 : J → A × V → Z)
    (hh : ∀ x, K.h x = h0) (Adv : (V →+ A) → Adversary (Request I.R) _) (Q : ℕ) :
    adv (K.key.bind fun T => game (Adv T) (proveAll I {K with key := ret T}) Q false)
      (K.key.bind fun T => game (Adv T) (proveAll I {K with key := ret T}) Q true)
      ≤ Real.sqrt (2 * (Q * (K.cap * (Fintype.card J * (Nat.card Z * m))))) := by
  have a := fun T => prove_dv I {K with key := ret T} pwi (hU T) (attemptsLe_cap I _)
    (ε := ∑ j, del K.salt (h0 j) T) (fun x => by simp [hh])
  choose D hD using a
  have b := fun b => (DV.bindR K.key fun T _ => game_adv (Adv T) (mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun j _ => del_nonneg K.salt (h0 j) T)) (hD T) Q b).mono
    (b := Q * (K.cap * (Fintype.card J * (Nat.card Z * m)))) (by
      simp only [E_mul]; gcongr; exact sum_del hτ _ _ hm)
  exact adv_two (b false) (b true)

omit [Finite Z] in
/-- all leaves sealed in the first move, each uniform: any shift law will do -/
theorem unifLeaf_first (h0 : ∀ j, I.rnd j = 0)
    (h : ∀ x w j, I.R x w → (I.coins x w).map (fun r => I.leaf x w r [] j) = unif A) :
    UnifLeaf I K := by
  intro x w hw T j g
  simp only [h0, rounds, pure_eq, E_ret]
  rw [E_comm, ← K.shift.E_const ((unif A).E g)]
  refine E_congr _ fun k => ?_
  rw [← E_unif_add' k g, ← h x w j hw, E_map]
end Reproofs
