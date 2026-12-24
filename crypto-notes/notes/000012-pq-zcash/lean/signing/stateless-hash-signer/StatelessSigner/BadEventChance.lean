import StatelessSigner.IdealAgreement
open Finset BigOperators Classical Function
namespace HashSigs.RandomFunctionGame
variable {t : Ty} {Q : ℕ} [Nonempty t.Out] (A : Abs t.Ad t.Sec t.Val t.Out) (mk : List t.Val → t.Msg)

theorem sum_supp {ι κ W : Type} [Fintype ι] [Fintype κ] [Fintype W] (F : ι → W → Prop) (g : ι → κ)
    (b : ℝ) (P : Prop) {dP : Decidable P} (h0 : 0 ≤ b) (hP : ∀ i v, F i v → P)
    (hi : ∀ i i' v v', F i v → F i' v' → g i = g i' → i = i')
    (hb : ∀ i v, F i v → pr (F i) ≤ b) : ∑ i, pr (F i) ≤ if P then crd κ * b else 0 := by
  split_ifs with k
  · rw [← sum_filter_of_ne (p := fun i => ∃ v, F i v)
      (fun i _ h => by by_contra z; exact h (pr_false (not_exists.1 z)))]
    refine (sum_le_card_nsmul _ _ b fun i hi => ?_).trans ?_
    · obtain ⟨v, hv⟩ := (mem_filter.1 hi).2; exact hb i v hv
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ h0
      have : (univ.filter fun i => ∃ v, F i v).card ≤ (univ : Finset κ).card :=
        card_le_card_of_injOn g (fun _ _ => mem_univ _) fun a ha b hb e => by
          obtain ⟨v, hv⟩ := (mem_filter.1 ha).2
          obtain ⟨v', hv'⟩ := (mem_filter.1 hb).2
          exact hi _ _ _ _ hv hv' e
      exact_mod_cast this
  · exact le_of_eq (sum_eq_zero fun i _ => pr_false fun v h => k (hP i v h))
theorem pr_uniq {W : Type} [Fintype W] {F : W → Prop} (v : W) (h : ∀ x, F x → x = v) :
    pr F ≤ 1 / crd W := (pr_mono h).trans (pr_eq v).le

variable [Fintype t.U] [Fintype t.Seed] [Fintype t.K] [Fintype t.P] [Fintype t.O]
    [Fintype t.M] [Fintype t.R] [Fintype t.Msg] [Fintype t.Ad] [Fintype t.Sec] [Fintype t.Val]
    [Fintype t.Out] [Nonempty t.Seed] [Nonempty t.K] [Nonempty t.P] [Nonempty t.R] [Nonempty t.Val]
variable (adv : Hist t → Qry t) (j : ℕ)

theorem nask_tail {α β : Type} {e : α × β} {θ q} (h : ¬ asked (e :: θ) q) : ¬ asked θ q :=
  fun k => h ((asked_cons _ _ _).2 (Or.inr k))

def PHid (ω : Om t Q) (q : Qry t) : Prop :=
  ∃ u T M T', q = .evH (ω.p u, T, M) ∧ A.kids T = [.inl T'] ∧ A.hid (ω.V u) (.inl T')
def PSec (ω : Om t Q) (q : Qry t) : Prop :=
  ∃ u T M s, q = .evH (ω.p u, T, M) ∧ A.kids T = [.inr s] ∧ A.hid (ω.V u) (.inr s)
def MkInj : Prop := ∀ T (M M' : List t.Val), M.length = (A.kids T).length →
  M'.length = (A.kids T).length → mk M = mk M' → M = M'


end HashSigs.RandomFunctionGame
