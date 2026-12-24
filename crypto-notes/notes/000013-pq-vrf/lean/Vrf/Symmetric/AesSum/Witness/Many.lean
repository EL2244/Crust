import Vrf.Symmetric.AesSum.Many
/-! # Many users: the premises hold, each key counts, and a cipher with no key loses -/
noncomputable section
namespace Vrf.Symmetric.AesSum.Witness
open Classical Common Vrf.Core Function Setting
open scoped ENNReal

/-- Classical programs meet the premises, requests count, and a perfect cipher has no advantage against it. -/
def CrowdMet : Prop := (∀ (C : Setting) m (A : (C.crowd m).Player Prop) h n, (∀ pk, Law.Calls C.hashes (A pk) h) →
    (∀ pk, Law.Calls C.requests (A pk) n) → C.MeetsAll m A 0 0 h n) ∧
  (∀ (C : Setting) m e q d h, ¬ C.MeetsAll m (fun _ => .ask (.inr (.output e)) fun _ => .ret True) q d h 0) ∧
  ∀ (X : Type) [Fintype X] [AddCommGroup X] xor one step m D, (perfectOn X xor one step).prps m D = 0
/-- With 16 owners some key of the simulator has two equal blocks more often than the terms for one key allow. -/
def EachKey : Prop := ∀ (X : Type) [Fintype X] [AddCommGroup X] xor one step, Fintype.card X = 2 ^ 128 →
  let C := perfectOn X xor one step; let W := work 0 0 (0 + 0 + 1)
  C.cycles W + C.trees 3 W + C.forest 3 0 < (C.sims 16).delta C.world (fun _ => unif C.X) fun pk => .ret (∃ u, (pk u).2.1 = (pk u).2.2)
/-- With no key, the value of any owner is told from a uniform one, and the cipher from independent permutations. -/
def CrowdKeyless : Prop := ∀ (X : Type) [Fintype X] [AddCommGroup X] xor one step m (u : Fin m),
  let C := fixedOn Unit X xor one step fun _ x => x
  (C.sims m).delta C.world (fun _ => unif C.X) (fun pk => .ask (.inl (.inr (pk u, ()))) fun e =>
    .ask (.inr (.output (u, ()))) fun v => .ret (v = some (e.1 + e.2))) = 1 - 1 / C.N ∧
  C.prps m ((· = 0) <$> C.boxes m u 0) = 1 - 1 / C.N

theorem crowdMet : CrowdMet := ⟨fun _ _ A h _ hh hn => ⟨fun pk =>
    ((Qrom.counting.2.1 _ _ _ (A pk) _ _).2 _ _ _ _ ((Qrom.counting.2.1 _ _ _ (A pk) _ _).1 h (hh pk))).1 _ _ _ _
      zero_le_one le_rfl le_rfl le_rfl, hn⟩,
  fun _ _ _ _ _ _ M => absurd (M.ask fun _ => (Classical.arbitrary _, 0, 0)).1 (by simp [requests]), fun _ _ _ _ _ _ _ _ => sub_self _⟩
theorem eachKey : EachKey := by
  intro X _ _ xor one step hX C W
  have N : C.N = 2 ^ 128 := by rw [Setting.N, hX]; norm_num
  have w : W = 1 := by simp [W, work]
  have miss : mean (unif C.PK) (fun pk => ind (¬ pk.2.1 = pk.2.2)) = 1 - (Fintype.card X : ℝ≥0∞)⁻¹ := by
    rw [mean_unif_prod]
    refine (mean_congr _ fun s _ => ?_).trans (mean_const _ _)
    rw [mean_unif_prod, mean_comm]
    refine (mean_congr _ fun b _ => ENNReal.eq_sub_of_add_eq (by simp) ?_).trans (mean_const _ _)
    rw [← unif_apply b, ← mean_ind_eq, add_comm]; exact mean_ind_add_not _ (· = b)
  have ideal : C.world.Pr (Not <$> ((C.sims 16).game fun _ => unif C.X).run (fun pk => .ret (∃ u, (pk u).2.1 = (pk u).2.2)) ()) = _ :=
    pr_const (c := (1 - (Fintype.card X : ℝ≥0∞)⁻¹) ^ 16) fun G => by
      rw [Hop.fixed_map, mean_map, fixed_sims, mean_bind, ← miss, ← Fin.prod_const, ← Math.Cosets.mean_unif_prod_pi]
      refine mean_congr _ fun pk _ => (mean_map _ _ _).trans ((mean_pure _ _).trans ?_)
      by_cases h : ∃ u, (pk u).2.1 = (pk u).2.2
      · rw [ind_neg (not_not.2 h), Finset.prod_eq_zero (Finset.mem_univ h.choose) (ind_neg (not_not.2 h.choose_spec))]
      · rw [ind_pos h, Finset.prod_eq_one fun u _ => ind_pos fun e => h ⟨u, e⟩]
  rw [Env.pr_not, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le (by simp [hX]) (by simp), ENNReal.toReal_inv, hX] at ideal
  rw [System.Sim.delta, System.real, pr_const (c := 0) fun G => ?_, w, cycles, trees, forest, N,
    eq_sub_of_add_eq (sub_eq_iff_eq_add'.1 ideal).symm]
  · norm_num [abs_of_neg]
  · rw [fixed_crowd, mean_bind]
    simp only [fixed_tellers (C := C), mean_bind]
    refine (mean_congr _ fun k _ => (mean_congr _ fun s _ => (mean_pure _ _).trans (ind_neg fun ⟨u, e⟩ => step ?_)).trans
      (mean_const _ _)).trans (mean_const _ _)
    simpa using (k u).injective e
theorem crowdKeyless : CrowdKeyless := by
  intro X _ _ xor one step m u C
  have c : ((Fintype.card X : ℝ≥0∞)⁻¹).toReal = 1 / C.N := by simp [C, Setting.N]
  have l : 1 / C.N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Fintype.card_pos) (Nat.cast_nonneg _)
  constructor
  · rw [System.Sim.delta, System.real, pr_const (c := 1) fun G => ?_, pr_const (c := (Fintype.card X : ℝ≥0∞)⁻¹) fun G => ?_, c,
      ENNReal.toReal_one, abs_of_nonneg (by linarith)]
    · rw [fixed_sims, mean_bind]
      refine (mean_congr _ fun pk _ => (mean_map _ _ _).trans ((mean_bind _ _ _).trans ((mean_map _ _ _).trans ?_))).trans
        (mean_const _ _)
      refine Eq.trans (mean_congr _ fun v _ => (mean_pure _ _).trans ?_)
        ((mean_ind_eq _ ((G (.inr (pk u, ()))).1 + (G (.inr (pk u, ()))).2)).trans (unif_apply _))
      exact ind_congr Option.some_inj
    · rw [fixed_crowd, mean_bind]
      simp only [fixed_tellers (C := C), mean_bind]
      exact (mean_congr _ fun k _ => (mean_congr _ fun s _ => (mean_pure _ _).trans (ind_pos rfl)).trans (mean_const _ _)).trans
        (mean_const _ _)
  · rw [prps_eq, pr_const (c := 1) fun G => ?_, pr_const (c := (Fintype.card X : ℝ≥0∞)⁻¹) fun G => ?_, c, ENNReal.toReal_one]
    · rw [fixed_idealAll, mean_bind]
      have : mean (unif (Equiv.Perm C.X)) (fun π => ind (π 0 = 0)) = (Fintype.card X : ℝ≥0∞)⁻¹ := by
        have e (y : C.X) : mean (unif (Equiv.Perm C.X)) (fun π => ind (π 0 = y)) = mean (unif (Equiv.Perm C.X)) fun π => ind (π 0 = 0) :=
          (mean_unif_equiv (Equiv.mulLeft (Equiv.addRight y)) fun π : Equiv.Perm C.X => ind (π 0 = y)).symm.trans
            (mean_congr _ fun π _ => ind_congr (by simp))
        have s : ∑ y, mean (unif (Equiv.Perm C.X)) (fun π => ind (π 0 = y)) = 1 := by
          rw [← mean_sum]
          exact (mean_congr _ fun π _ => by rw [Finset.sum_eq_single (π 0) (fun y _ h => ind_neg h.symm) (by simp), ind_pos rfl]).trans
            (mean_const _ _)
        simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at s
        exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
      rw [← this, ← mean_at u fun π : Equiv.Perm C.X => ind (π 0 = 0)]
      exact mean_congr _ fun π _ => mean_pure _ _
    · rw [fixed_realAll, mean_bind]
      exact (mean_congr _ fun k _ => (mean_pure _ _).trans (ind_pos rfl)).trans (mean_const _ _)
theorem crowd : CrowdMet ∧ EachKey ∧ CrowdKeyless := ⟨crowdMet, eachKey, crowdKeyless⟩
end Vrf.Symmetric.AesSum.Witness
