import Vrf.Qrom.Proof.Normal.Quiz
/-! # The classical case -/
noncomputable section
namespace Vrf.Qrom.Normal
open Classical Vrf.Core Function Vrf.Math
open Quantum (Still Mixture Tabled Code)
open Common hiding right
open scoped ENNReal
variable {Q Q' Z α σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {o : Q → Bool} {o' : Q' → Bool}
theorem calls_keeps (ν : (z : Z) → PMF (V z)) {p : Prog _ (Two R V) α} {n : ℕ} (h : Law.Calls (Sum.elim o fun _ => false) p n) (t) :
    Law.Calls o (p.serve (keeps ν) t) n := by
  induction p generalizing n t with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) t
  | ask c k ih =>
    rcases c with x | z
    · exact ⟨h.1, fun v => ih v (h.2 v) t⟩
    rw [Prog.serve, keeps]
    cases t z with
    | some v => exact ih v (h.2 v) t
    | none => exact fun v _ => ih v (h.2 v) _
theorem calls_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {p : Prog Q R α} {k n : ℕ} (hp : Law.Calls o p n)
    (hh : ∀ x s, Law.Calls o' (h x s) (k * (o x).toNat)) (s) : Law.Calls o' (p.serve h s) (k * n) := by
  induction p generalizing n s with
  | ret a => trivial
  | draw p f ih => exact fun b hb => ih b (hp b hb) s
  | ask x f ih =>
    refine Hop.calls_le (p := h x s) (hh x s) (fun y => ih y.1 (hp.2 y.1) y.2) ?_
    rw [← Nat.mul_add, Nat.add_sub_cancel' hp.1]
theorem guesser_calls {J Y En : Type} {S : System Q R} (W : Valued S) (cell : En → S.Entry) (name : S.Pub → En → J) (μ : PMF Y)
    (m : Q ⊕ (probed W false).guessing.Ask → Bool) (j : ℕ) (hx : ∀ x, m (.inl x) = false) (ha : ∀ a, m (.inr (.act (.inl a))) = false)
    (hp : ∀ p, m (.inr (.peek p)) = false) (hg : ∀ u, (m (.inr (.act (.inr u)))).toNat ≤ j) (A h k) (hA : Law.Calls onHash (A k) h) :
    Law.Calls m ((guesser W cell name μ).run A k) (j * h) := by
  refine Law.calls_map.2 (calls_keeps _ (Hop.calls_add (m := 0) (calls_serve hA (fun c k => ?_) k) fun _ => by trivial) _)
  rcases c with (x | z) | e | a | p
  all_goals dsimp +instances only [guesser, toChecks, handing, guess, onHash]
  · exact ⟨(congrArg _ (hx x)).le, fun _ => trivial⟩
  · cases owner name k z.1 with
    | none => exact ⟨Nat.zero_le _, fun _ => trivial⟩
    | some e =>
      exact ⟨(hg _).trans (by simp), fun _ => ⟨(congrArg _ (hp _)).trans_le (Nat.zero_le _), fun
        | true => ⟨Nat.zero_le _, fun _ => trivial⟩ | false => ⟨Nat.zero_le _, fun _ => trivial⟩⟩⟩
  · exact ⟨(congrArg _ (hp _)).le, fun | true => ⟨Nat.zero_le _, fun _ => trivial⟩ | false => trivial⟩
  · exact ⟨(congrArg _ (ha _)).le, fun _ => trivial⟩
  · exact ⟨(congrArg _ (hp _)).le, fun _ => trivial⟩
/-- The chances of a win in the two worlds differ by at most the chance that a call names a value. -/
theorem quiz_close {J Y En : Type} {S : System Q R} (W : Valued S) (cell : En → S.Entry) (name : S.Pub → En → J) (g) (μ : PMF Y) (A y) :
    let P b := drawn μ (Won cell name <$> quizzed W cell name g μ b A y) True
    let F := drawn μ ((·.2.2.2) <$> play W cell name g False (asked A) y) True
    P true ≤ P false + F ∧ P false ≤ P true + F := by
  intro P F
  have fl : drawn μ ((·.2.1.2.2) <$> quizzed W cell name g μ true A y) True ≤ F := by
    have := mix_pr (c := 0) (p := (·.2.1.2.2) <$> quizzed W cell name g μ true A y)
      (p' := (·.2.2.2) <$> play W cell name g False (asked A) y) (p'' := pure False) (Quantum.Lifting.tabled_random (fun _ => μ) _) fun t => by
      rw [quiz_flag W cell name g μ A y t]
      simpa only [← mean_ind_true, fixed_map, mean_map, add_zero] using (flag_le W cell name g t True False (asked A) y).trans le_self_add
    rwa [Env.law_pure, PMF.pure_apply_of_ne _ _ (by simp), add_zero, add_zero] at this
  have yes := quiz_le W cell name g μ id A y
  have no := quiz_le W cell name g μ Not A y
  simp only [P, drawn, ← mean_ind_true, Env.law_map, mean_map, id] at fl yes no ⊢
  refine ⟨le_trans ?_ (add_le_add yes fl), le_trans ?_ (add_le_add le_rfl fl)⟩
  · exact (mean_ind_mono _ fun r _ h => by by_cases r.2.1.2.2 <;> simp [*]).trans (mean_ind_or_le ..)
  refine le_trans ?_ (mean_ind_or_le ..)
  simp only [← not_or] at no
  refine (ENNReal.add_le_add_iff_right (mean_ind_ne_top _ _)).1 ((add_le_add le_rfl no).trans ?_)
  rw [mean_ind_add_not, mean_ind_add_not]
theorem listed : Listed := fun Q J Y En R S W cell name μ E hE => by
  refine ⟨fun A => ?_, fun A => ?_, fun A h k hA => ⟨?_, ?_⟩⟩
  · rw [System.Sim.delta, System.real, world_pr, world_pr, abs_sub_le_iff]
    constructor <;> refine sub_le_iff_le_add'.2 (.trans (mix_three hE fun g => ?_) (add_assoc ..).le) <;>
      obtain ⟨x, e, hx⟩ := flag_told W cell name g μ A <;> rw [real_start, ideal_eq, e] <;>
      exact off_clash name g fun y i => by
        rw [real_eq W cell name g μ A y i]; exact (until_flag W cell name g μ _ _ A y).trans (add_le_add le_rfl (hx y))
  · rw [System.pseudorandom, world_pr, world_pr, abs_sub_le_iff]
    constructor <;> refine sub_le_iff_le_add'.2 (.trans (mix_three hE fun g => ?_) (add_assoc ..).le) <;>
      obtain ⟨x, e, hx⟩ := flag_told W cell name g μ (asked A) <;> obtain ⟨x₁, e₁, h₁⟩ := test_eq W cell name g μ true A <;>
      obtain ⟨x₀, e₀, h₀⟩ := test_eq W cell name g μ false A <;> rw [e, e₁, e₀] <;> refine off_clash name g fun y i => ?_ <;>
      rw [h₁ y i, h₀ y i]
    exacts [(quiz_close W cell name g μ A y).1.trans (add_le_add le_rfl (hx y)), (quiz_close W cell name g μ A y).2.trans (add_le_add le_rfl (hx y))]
  · exact one_mul h ▸ guesser_calls W cell name μ _ 1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl) A h k hA
  · exact zero_mul h ▸ guesser_calls W cell name μ _ 0 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => le_rfl) A h k hA
end Vrf.Qrom.Normal
