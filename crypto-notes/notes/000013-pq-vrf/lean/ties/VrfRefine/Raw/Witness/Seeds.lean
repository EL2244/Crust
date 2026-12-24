import VrfRefine.Raw.Witness.Bits
/-! # Chains of seeds, and a cut near its law -/
noncomputable section
namespace VrfRefine.Raw.Witness
open Classical Vrf.Core Vrf.Core.Proof VrfRefine.Raw.Proof
open Common hiding right
open scoped ENNReal

theorem read_chain (n β u) : ((smallChain n).bridge β).read (.inl u) =
    .ask (.inl u) fun v => .ask (.inr v) fun a => .ret (Fin.cons a Fin.elim0) := rfl
/-- A hit on d wins, and so does a second guess. -/
theorem gain (n : ℕ) [NeZero n] (d : Fin n) : (mean (unif (Fin n)) fun v => if v = d then 1 else (n : ℝ≥0∞)⁻¹).toReal - (n : ℝ)⁻¹ = (n - 1) / n ^ 2 := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [mean_unif, ENNReal.toReal_div, ENNReal.toReal_sum fun _ _ => by split <;> simp [NeZero.ne n]]
  simp only [apply_ite ENNReal.toReal, Finset.sum_ite, Finset.filter_eq', Finset.filter_ne', Finset.sum_const]
  simp [Nat.cast_sub (Nat.pos_of_neZero n)]
  field_simp; ring
theorem seeds : Seeds := fun n _ => by
  refine ⟨⟨?_, fun a => ?_⟩, fun ε h => ?_⟩
  · rintro (a | ⟨a, i⟩ | e) (c | ⟨c, j⟩ | e') h
    exacts [congrArg _ (Sum.inl.inj h), (nomatch h), e'.elim, (nomatch h), by rw [show a = c from Sum.inr.inj h, Subsingleton.elim i j],
      e'.elim, e.elim, e.elim, e.elim]
  · simp [smallChain, PMF.map_id]
  let q : Prog _ (smallChain n).Ans Prop := .ask (.inl false) fun a => .ask (.inl true) fun c => .ret (a 0 = c 0)
  have := h (right q) ⟨one_le_two, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  rw [real_right, ideal_right, Env.Pr, Env.Pr, Env.law_random, Env.law_random, ← mean_ind_true, ← mean_ind_true] at this
  refine .trans (le_of_eq ?_) ((le_abs_self _).trans this)
  rw [← gain n 0]
  congr 2
  · simp only [q, Prog.via, read_chain, Prog.bind, lazy, mean_bind, up_ne Sum.inl_ne_inr, up_ne Sum.inr_ne_inl, up_ne (show Sum.inl true ≠ .inl false by simp)]
    refine (mean_const (unif (Fin n)) _).symm.trans (mean_congr _ fun a _ => (mean_const (unif (Fin n)) _).symm.trans (mean_congr _ fun w _ => ?_))
    refine .trans (by simp [mean_unif, Finset.sum_ite, Finset.filter_eq', Finset.filter_ne']) (mean_congr _ (g := fun v => if v = a then 1 else (n : ℝ≥0∞)⁻¹) fun v _ => ?_)
    by_cases e : v = a
    · simp [e]
    · simp [e, mean_guess]
  · simp [q, lazy, Chain.laws, each, mean_guess]
theorem lanes : Lanes := fun n _ => by
  refine ⟨fun ε h => ?_, fun k l s => ?_⟩
  · let p : Prog ((Bool ⊕ Fin n) ⊕ Bool ⊕ Empty) (Two (fun _ => Fin n) (smallChain n).Ans) Prop :=
      .ask (.inl (.inr 0)) fun a => .ask (.inr (.inl false)) fun c => .ret (a = c 0)
    have := h p ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    have i : ((smallChain n).bridge (unif _)).ideal p = .draw (unif _) fun a => .ask (.inl false) fun c => .ret (a = c 0) := by
      have : ((smallChain n).bridge (unif _)).back (.inr 0) (fun _ => none) = (·, fun _ => none) <$> call (R := Two _ _) (.inr (.inr 0)) :=
        (dif_neg nofun).trans ((dif_neg nofun).trans (dif_neg nofun))
      show aside _ (_ <$> Prog.bind (((smallChain n).bridge (unif _)).back (.inr 0) fun _ => none) _) = _
      rw [this]; rfl
    rw [i, Env.Pr, Env.Pr, Env.law_random, Env.law_random, ← mean_ind_true, ← mean_ind_true] at this
    refine .trans (le_of_eq ?_) ((le_abs_self _).trans this)
    rw [← gain n 0]
    congr 2
    · simp only [p, Bridge.real, Prog.via, read_chain, call, Prog.bind, lazy, mean_bind, up_ne Sum.inl_ne_inr, up_ne Sum.inr_ne_inl]
      refine (mean_const (unif (Fin n)) _).symm.trans (mean_congr _ fun a _ => mean_congr _ fun v _ => ?_)
      by_cases e : v = 0
      · simp [e]
      · simp [e, mean_guess]
    · simp [lazy, Chain.laws, each, mean_guess]
  · obtain ⟨f, -, -, e⟩ := s (.inl false) fun _ => none
    have := e ▸ Hop.leaves_map (P := fun r : Fin n × (Fin n → Option Bool) => r.2 = fun _ => none) f fun _ => rfl
    rw [show ((smallChain n).bridge (unif _)).back (.inl false) (fun _ => none) = _ from
      (dif_neg fun h => h.choose.elim).trans (dif_pos ⟨false, rfl⟩)] at this
    simpa using congrFun (this (0 : Fin n)) ((smallChain n).seed 0)
theorem tries : Tries := by
  unfold Tries
  intro cut ν K b p
  have t : ν true = 4 / 9 := by
    rw [← mean_ind_eq, mean_map, ← mean_unif_congr (piFinTwoEquiv fun _ => Fin 3).symm, mean_unif_prod]
    simp [cut, mean_unif, Fin.sum_univ_three]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_div, ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_add]
  have f : ν false = 5 / 9 := by
    rw [← mean_ind_eq, mean_map, ← mean_unif_congr (piFinTwoEquiv fun _ => Fin 3).symm, mean_unif_prod]
    simp [cut, mean_unif, Fin.sum_univ_three]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_div, ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_add]
  have s := (singles Unit Unit (fun _ => Fin 2 → Fin 3) (fun _ => Bool) (fun _ => True) id cut (fun _ => unif _) (fun _ => ν)
    (fun _ _ _ _ _ => rfl) fun _ _ => rfl).1
  refine ⟨s, by rw [statDist_eq_half_sum]; norm_num [t, f], ?_⟩
  have v (l : PMF Bool) : (Env.random fun _ : Unit => l).Pr (b.ideal p) = (l true).toReal := by
    rw [show p = right ((· = true) <$> call ()) from rfl, ideal_right, Env.Pr, Env.law_random, ← mean_ind_true, ← mean_ind_eq]
    simp [Prog.map_eq, call, Prog.bind, lazy]
  rw [Env.Pr, (Proof.reads _ _ _ _ _ _ _ _ s).2.1 fun _ => by simp [single], ← Env.Pr, v, v, t]
  norm_num
end VrfRefine.Raw.Witness
