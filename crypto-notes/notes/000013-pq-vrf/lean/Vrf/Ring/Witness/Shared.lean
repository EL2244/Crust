import Vrf.Ring.Witness.Honest
import Vrf.Ring.Statement.Instance
/-! # Witnesses and broken schemes in the shared games -/
noncomputable section
namespace Vrf.Ring.Witness
open Common Classical Function Vrf.Ideal Vrf.Nizk Scheme
open scoped ENNReal
variable {names lax deaf : Prop} {σ : PairSt → Bool}

abbrev ring (names lax deaf : Prop) (σ : PairSt → Bool) := (every (names := names) (lax := lax) (deaf := deaf) (σ := σ)).vrf Bool
abbrev Player (α : Type) := ((ring names lax deaf σ).system 1 false).Player α
/-- Member 0 proves on the list `g` with the message `false`. -/
def request (g : List Bool) : Prog _ (Two ((pair names lax deaf σ).Hashes Bool) ((ring names lax deaf σ).system 1 false).Reply)
    (Option (Option (Option (Bool × Bool × Bool)) × Unit)) :=
  call (R := Two ((pair names lax deaf σ).Hashes Bool) ((ring names lax deaf σ).system 1 false).Reply) (.inr (.act (.prove 0 g () false ())))
def reads : Player (names := names) (lax := lax) (deaf := deaf) (σ := σ) Prop := fun pk =>
  (fun r => ∃ v m, r = some (some (some (v, pk 0, m)), ())) <$> request [false, true]
def replays (m : Bool) : Player (names := names) (lax := lax) (deaf := deaf) (σ := σ) (ring names lax deaf σ).Claim := fun pk =>
  (fun r => ([pk 0], (), m, (r.bind (·.1)).bind id)) <$> request [pk 0]
theorem story_request (H k g) : lawWith ((every (names := names) (lax := lax) (deaf := deaf) (σ := σ)).logged () H k) (request g)
    ([], fun _ => none) = if (k 0).1 ∈ g then
      .pure (some (some (some ((k 0).2, if names then (k 0).1 else false, false)), ()),
        [⟨.act (.prove 0 g () false ()), some (some (some ((k 0).2, if names then (k 0).1 else false, false)), ())⟩], fun _ => none)
      else .pure (none, [⟨.act (.prove 0 g () false ()), none⟩], fun _ => none) := by
  erw [lawWith_call]
  simp only [Listed.logged, Listed.relay, every, keys, vals, Calc.pure, Option.elim]
  split <;> rename_i h
  · simp only [lawWith_map, beside_up, lawWith_seq]
    erw [members_base, both_calc _ _ (Calc.pure _), PMF.pure_bind, members_base, both_calc _ _ (Calc.pure _), PMF.pure_bind, lawWith_call,
      members_prove, if_pos (.inr h)]
    simp [PMF.pure_map, note, vals, Calc.pure, h]
  · simp [PMF.pure_map, note, h]
/-- **Proofs that name the member** are told from the simulator's. -/
theorem naming_delta : Core.Ring.Blind.delta ((pair True lax deaf σ).hashes Bool) (every.blind Bool 1) (unif Bool) reads = 1 / 2 := by
  have real : ((ring True lax deaf σ).system 1 false).real ((pair True lax deaf σ).hashes Bool) reads = 1 := by
    rw [Listed.real_eq, Scheme.real_eq]
    show (across fun ω k => mean (lawWith ((pair True lax deaf σ).members ω k) _ _) _).toReal = 1
    have := fun H k => every.story_via () H k (reads (names := True) (lax := lax) (deaf := deaf) (σ := σ)) fun r => ind r.1
    simp only [Listed.toValues, aside_unif, this]
    simp only [Listed.story, reads, mean_lawWith_map]
    rw [across, mean_pure, mean_congr _ (g' := fun _ => 1) fun k _ => (mean_congr _ fun H _ => ?_).trans (mean_const ..)]
    · simp
    erw [story_request, if_pos (mem_both _), mean_pure]
    exact ind_pos ⟨_, _, by rw [if_pos trivial]; rfl⟩
  have game (pk : Fin 1 → Bool) (val y hash) : every.yes (reads (names := True) (lax := lax) (deaf := deaf) (σ := σ)) () pk val y hash =
      ind (σ (⟨[false, true], (), false, val (0, ())⟩, ()) = pk 0) := by
    simp only [Listed.yes, reads, mean_lawWith_map, request]
    erw [lawWith_call]
    simp [Listed.model, mem_both, every, simul, record, Calc.pure, PMF.pure_map, ← or_and_right]
  rw [Core.Ring.Blind.delta, real, Listed.game_eq]
  have h (c : Bool) : mean (unif (Fin 1 → Bool)) (fun pk => ind (c = pk 0)) = 2⁻¹ := half_at 0 (fun _ => c) fun _ _ => rfl
  simp only [game, mean_pure, mean_const, mean_comm (unif (Fin 1 → Bool)), h]
  norm_num
/-- **A verifier that ignores the message** loses `forges`. One that reads it does not, and the same statement does not count. -/
theorem replays_eq (m : Bool) : ((ring names lax deaf σ).system 1 false).chance ((pair names lax deaf σ).hashes Bool)
    (ring names lax deaf σ).forges (replays m) = if m = true ∧ (lax ∨ deaf) then 1 else 0 := by
  rw [Listed.chance_eq]
  simp only [Listed.story, replays, mean_lawWith_map, story_request, keys, vals, Calc.pure, Option.elim, List.mem_singleton, if_true,
    mean_pure, Core.Ring.forges, mean_lawWith_seq, mean_lawWith_pure]
  rw [Scheme.whole, mean_pure, mean_congr _ (g' := fun _ => if m = true ∧ (lax ∨ deaf) then 1 else 0) fun H _ =>
    (mean_congr _ fun k _ => ?_).trans (mean_const ..)]
  · split <;> simp
  erw [story_request, if_pos List.mem_cons_self, mean_pure, Listed.check_law every () H]
  cases m <;> simp [Listed.sub, every, stm, Calc.pure, Core.System.acts, ind]
/-- An honest proof verifies with the member's output, and a verifier that refuses empty rings alone has no gap. -/
theorem gaps_eq (m : Bool) : ((ring names False False σ).system 1 false).chance ((pair names False False σ).hashes Bool)
    (ring names False False σ).gaps (fun pk => pure (0, [pk 0], (), m, ())) = 0 :=
  le_antisymm ((every.gaps_le (0, [], (), (), false) (fun pk => pure (0, [pk 0], (), m, ())) fun _ => rfl).trans (by
    refine le_of_eq (Eq.trans ?_ (gap_eq (names := names) (σ := σ) m))
    rw [Scheme.real_eq, Scheme.real_eq]; congr 2)) (Env.pr_nonneg ..)
/-- **A verifier that accepts all** loses `wrong` and `exceeds` on the empty ring. One that refuses the empty ring does not. -/
theorem empty_ring :
    let A : Unit → Prog _ ((pair names lax deaf σ).Hashes Bool) (List (ring names lax deaf σ).Claim) :=
      fun _ => pure [([], (), false, some (true, false, false))]
    (ring names lax deaf σ).wrong ((pair names lax deaf σ).hashes Bool) ((pair names lax deaf σ).truth Bool fun _ _ => trivial) A =
      (if lax then 1 else 0) ∧ (ring names lax deaf σ).exceeds ((pair names lax deaf σ).hashes Bool) A = if lax then 1 else 0 := by
  intro A
  constructor
  · rw [Core.Ring.wrong, hashes_pr, mean_pure, mean_congr _ (g' := fun _ => if lax then 1 else 0) fun H _ => ?_]
    · split <;> simp
    simp only [A, pure_bind, Core.anyOf, List.foldr, mean_lawWith_seq, mean_lawWith_pure]
    erw [Listed.check_law every () H]
    by_cases h : lax <;> simp [Listed.sub, every, stm, Calc.pure, ind, *]
  · rw [Core.Ring.exceeds, hashes_pr, mean_pure, mean_congr _ (g' := fun _ => if lax then 1 else 0) fun H _ => ?_]
    · split <;> simp
    simp only [A, pure_bind, List.mapM_cons, List.mapM_nil, mean_lawWith_seq, mean_lawWith_pure]
    erw [Listed.check_law every () H]
    by_cases h : lax <;> simp [Listed.sub, every, stm, Calc.pure, ind, *]
end Vrf.Ring.Witness
