import Shared.Probability.Basic

/-! # A likely event on tuples stays likely for most values of some coordinate

This is the heart of Yao's amplification of weak one-way functions. -/

namespace AnyHardCode.Sampled

variable {X : Type} {R : ℕ}

/-- Call `x` bad for the coordinate `k` if the event `G` has probability below `ε` once that coordinate is set to `x`. If `G`
is more likely than `R ε + (1 - β) ^ R`, then for some coordinate the bad values have probability below `β`. -/
theorem exists_coordinate (μ : Law X) (G : (Fin R → X) → Prop) {ε β : ℝ} (nonneg : 0 ≤ ε)
    (likely : R * ε + (1 - β) ^ R < (μ.iid (Fin R)).pr G) :
    ∃ k, (μ.pr fun x => ((μ.iid (Fin R)).pr fun ω => G (Function.update ω k x)) < ε) < β := by
  by_contra! none
  let Bad (k : Fin R) (x : X) : Prop := ((μ.iid (Fin R)).pr fun ω => G (Function.update ω k x)) < ε
  have some_bad (k) : ((μ.iid (Fin R)).pr fun ω => G ω ∧ Bad k (ω k)) ≤ ε := by
    refine (Law.pr_pi_update _ k _).trans_le ((Law.ex_comm ..).trans_le (μ.ex_le_const fun x => ?_))
    show ((μ.iid (Fin R)).pr fun ω => G (Function.update ω k x) ∧ Bad k (Function.update ω k x k)) ≤ ε
    simp only [Function.update_self]
    by_cases bad : Bad k x
    · exact (Law.pr_mono _ fun _ => And.left).trans (le_of_lt bad)
    · exact (Law.pr_eq_zero _ fun _ h => bad h.2).trans_le nonneg
  have no_bad : ((μ.iid (Fin R)).pr fun ω => ∀ k, ¬Bad k (ω k)) ≤ (1 - β) ^ R :=
    calc _ = ∏ k, μ.pr fun x => ¬Bad k x := Law.pr_pi_forall (fun _ => μ) fun k x => ¬Bad k x
      _ ≤ ∏ _k : Fin R, (1 - β) :=
        Finset.prod_le_prod₀ (fun _ _ => μ.pr_nonneg _) fun k _ => (μ.pr_not _).trans_le (sub_le_sub_left (none k) 1)
      _ = _ := by simp
  have union := Law.pr_exists_le_card_mul_const _ some_bad
  have cases := (μ.iid (Fin R)).pr_le_add (E := G) (F := fun ω => ∃ k, G ω ∧ Bad k (ω k)) (G := fun ω => ∀ k, ¬Bad k (ω k))
    fun ω h => or_iff_not_imp_left.2 fun no k bad => no ⟨k, h, bad⟩
  rw [Fintype.card_fin] at union
  linarith

end AnyHardCode.Sampled
