import Vrf.Qrom.Witness.SamplesPins
import Vrf.Qrom.Proof.Samples.Forms
import Vrf.Qrom.Proof.Samples.Top
import Vrf.Qrom.Proof.Samples.WitnessTop
import Quantum.Puncture.Proof.More
/-! # The listed consequences of the sample lemma -/
noncomputable section
namespace Vrf.Qrom.Samples.Witness
open Classical Common Quantum

theorem plainly : Plainly := fun X Y _ _ B q d n r ν b u l => by
  have := (simulates_of forms _ _ _ _ _ _ B _ _ _ _ _ _ _ u.1 u.2 ν r b () Env.closed l).2 (Lifting.tabled_fixed _ _) {true}
  have e : Env.closed.law (sample (iid (Fin r) ν) >>= fun s => (simulator B n ((r - n) / (2 * n)) r b).shadow ((), s)) =
      (iid (Fin r) ν).bind (best B n r b) := by
    rw [Env.closed, Lifting.law_fixed]
    exact congrArg _ (funext fun s => (Lifting.law_fixed _ _).symm)
  rw [e] at this
  exact ⟨this.2.trans_eq (by ring), this.1⟩
theorem enough : Enough := fun n hn ν ν' b => by
  have f (ν) := (plainly _ _ _ n n n (192 * n ^ 2) ν b (square n hn).1 (by nlinarith)).1
  have e : (12 * n ^ 2 / (192 * n ^ 2 : ℕ) : ℝ) = 1 / 16 := by push_cast; field_simp; norm_num
  exact max_le ((f ν).trans_eq e) ((f ν').trans_eq e)
theorem notLinear : NotLinear := fun C => by
  refine ⟨⟨_, 8 * C + 1, (8 * C + 1) ^ 2, _, _, _, (square _ (by omega)).1, by nlinarith,
    fun sim => lt_of_lt_of_le ?_ ((square _ (by omega)).2.2 _ le_rfl sim)⟩,
    900 * (20 * (1280 * C + 1)) ^ 2, 4 * (20 * (1280 * C + 1)), (1280 * C + 1) ^ 2, _, _, _,
    (four_holds _ _ (by positivity) (by positivity)).2.1, ?_, shallow _ (by omega) _ (le_of_eq (by ring))⟩
  · push_cast; rw [div_lt_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg C : (0 : ℝ) ≤ C)]
  · have := (four_holds 1 (20 * (1280 * C + 1)) one_pos (by positivity)).2.2.1
    push_cast at this ⊢
    rw [this]; field_simp; nlinarith [(Nat.cast_nonneg C : (0 : ℝ) ≤ C)]

section
variable {G X α : Type} {RG : G → Type} {S : Regs} {n m r : ℕ} [Fintype X] {k : Tree (regs S X n m r) G RG α} {o ok q d h}
theorem of_test {t p} (u : (test t p k).Caps o ok q d h) : k.Caps o ok q d h := by
  unfold test at u; split at u
  exacts [u.2 0, u]
theorem of_tests {L t} (u : (tests L t k).Caps o ok q d h) : k.Caps o ok q d h := by
  induction L generalizing t with
  | nil => exact u
  | cons p L ih => exact ih (of_test u)
theorem leaves_test {P : α → Prop} {t p ψ} (u : Leaves P ((test t p k).shadow ψ)) : ∃ φ, Leaves P (k.shadow φ) := by
  unfold test at u; split at u
  exacts [⟨_, u 0⟩, ⟨_, u⟩]
end
theorem outcome_some {Y : Type} [Fintype Y] (y : Y) : outcome (Fintype.equivFin Y y).succ = some y := by simp [outcome]
theorem exactly : Exactly := fun q d h => by
  refine ⟨fun u => ?_, fun ⟨a, b, c⟩ => ?_⟩
  · have v := (of_tests (u.2 ((), fun _ => false))).2 0
    have w := (of_test ((of_tests (v.2.2.2.2 0)).2 0)).2 (Fintype.equivFin Bool false).succ
    simp only [outcome_some, Option.elim, Set.mem_range, exists_const, if_true] at w
    exact ⟨by simpa [small] using v.2.1, v.2.2.1, (of_test w).1⟩
  · have := keeps _ _ _ _ _ _ small _ _ _ _ _ _ _ together.1 (fun _ => together.2.1) 11 49 0 (by norm_num)
    exact ⟨this.1, fun i => Tree.Caps.mono (this.2 i) (fun _ => id) a b c⟩
theorem hands : Hands := fun m r s => by
  refine ⟨fun u j => ?_, fun u => (fromPool _ _ _ _ _ _ reader 1 m r false () s (fun _ => True) (· = false) ?_ ?_ rfl).1⟩
  · simp only [simulator, reader, Attacker.shadow, pool] at u
    obtain ⟨φ, v⟩ := leaves_test u
    have w := v (Fintype.equivFin Bool (s j)).succ
    simp only [outcome_some, Option.elim, Set.mem_range, exists_apply_eq_apply, if_true] at w
    exact (leaves_test w).choose_spec
  · rintro _ ⟨j, rfl⟩; exact u j
  · exact fun _ _ => trivial
theorem moving : Moving := by
  have a : Still id counter.answer := fun x t h => ⟨t, by cases x <;> simp_all [counter]⟩
  refine ⟨a, Puncture.tabled_still a, fun h => ?_⟩
  obtain ⟨r, e⟩ := h false (0 : ℕ) rfl
  have w : (r, (0 : ℕ)) ∈ (PMF.pure ((0 : ℕ), (1 : ℕ))).support :=
    ((show PMF.pure ((0 : ℕ), (1 : ℕ)) = PMF.pure (r, (0 : ℕ)) from e) ▸ (PMF.mem_support_pure_iff _ _).2 rfl)
  simp at w
theorem pinned : Pinned := ⟨plainly, enough, notLinear, exactly, hands, moving⟩
end Vrf.Qrom.Samples.Witness
