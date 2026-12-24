import Unforgeability
import Games.Layer.Tape
import Games.Layer.Rolls
import Games.N000012.Void
/-! Note 000012: schemes on fixed functions whose key is a uniform table, and the note's strategies as programs. -/
open Sylvanite ENNReal SiblingCounting Classical
namespace Games.N000012
variable {M PK T S : Type}

/-- The secret key is a uniform table `t` and the public key `pub t`. A signer that gives up returns `none`, which does not verify. -/
noncomputable def tabled [Fintype T] [Nonempty T] (pub : T → PK) (sign : T → M → Option S) (ok : PK → M → S → Prop) :
    Scheme Empty Void M PK T (Option S) where
  keygen := .sample (PMF.uniformOfFintype T) fun t => .pure (pub t, t)
  sign _ t m := .pure (sign t m)
  verify pk m s := .pure (decide (∃ σ ∈ s, ok pk m σ))

theorem tabled_rolls [Fintype T] [Nonempty T] (pub : T → PK) (sign : T → M → Option S) (ok) : (tabled pub sign ok).Rolls :=
  ⟨.sample (.unif _) fun _ => .pure _, fun _ _ _ => .pure _, fun _ _ _ => .pure _⟩

/-- A strategy as a program. -/
def program : Strat M (Option S) (M × S) → Comp (Empty ⊕ M) (SumR Void fun _ => Option S) (M × Option S)
  | .done o => .pure (o.1, some o.2)
  | .ask m k => .query (.inr m) fun s => program (k s)

/-- A program whose coins are fixed as a strategy; it outputs `s₀` in place of `none`. -/
def strategy (s₀ : S) : Dice (Empty ⊕ M) (SumR Void fun _ => Option S) (M × Option S) → Strat M (Option S) (M × S)
  | .pure o => .done (o.1, o.2.getD s₀)
  | .unif _ k => strategy s₀ (k 0)
  | .query (.inr m) k => .ask m fun s => strategy s₀ (k s)

/-- At most `q` questions on every path. -/
theorem run_length (B : Strat M (Option S) (M × S)) (f q) (h : (program B).Cost signs q) : (B.run f).1.length ≤ q := by
  induction B generalizing q with
  | done o => exact Nat.zero_le _
  | ask m k ih => have := ih _ _ ((cost_query.1 h).2 (f m)); have := (cost_query.1 h).1; simp only [Strat.run, List.length_cons, signs, Sum.elim_inr] at *; omega

theorem within {U Msg : Type} {q} {L : List (U × Msg)} (h : L.length ≤ q) : Walk.Within q L := fun u T hT =>
  (Finset.card_le_card_of_injOn (Prod.mk u) (fun m hm => List.mem_toFinset.2 (hT m hm)) fun _ _ _ _ e => (Prod.ext_iff.1 e).2).trans
    ((List.toFinset_card_le L).trans h)

theorem cost_strategy (s₀ : S) {c : Comp (Empty ⊕ M) _ _} {d} (h : Fix c d) {q} (hc : c.Cost signs q) : (program (strategy s₀ d)).Cost signs q := by
  induction h generalizing q with
  | pure a => exact .pure _ _
  | query x k k' _ ih => obtain x | m := x; exacts [x.elim, cost_query.2 ⟨(cost_query.1 hc).1, fun r => ih r ((cost_query.1 hc).2 r)⟩]
  | sample p k b d _ ih => exact ih (cost_sample.1 hc b)

variable [Fintype T] [Nonempty T] (pub : T → PK) (sign : T → M → Option S) (ok : PK → M → S → Prop)

theorem sim_program (t) (B : Strat M (Option S) (M × S)) (l) : (program B).sim ((tabled pub sign ok).signer (pub t) t) l =
    .pure (((B.run (sign t)).2.1, some (B.run (sign t)).2.2), ((B.run (sign t)).1.map fun m => (m, sign t m)).reverse ++ l) := by
  induction B generalizing l with
  | done o => rfl
  | ask m k ih => exact (ih _ _).trans (by simp [Strat.run])

/-- EUF-CMA for a strategy is the count over tables. -/
theorem euf_program (B : PK → Strat M (Option S) (M × S)) : chance ((tabled pub sign ok).euf fun pk => program (B pk)) =
    ENNReal.ofReal (Walk.pr fun t => let r := (B (pub t)).run (sign t); r.2.1 ∉ r.1 ∧ ok (pub t) r.2.1 r.2.2) := by
  have e : ((tabled pub sign ok).euf fun pk => program (B pk)) = .sample (PMF.uniformOfFintype T) fun t =>
      .pure (decide (let r := (B (pub t)).run (sign t); r.2.1 ∉ r.1 ∧ ok (pub t) r.2.1 r.2.2)) := by
    refine congrArg (Comp.sample _) (funext fun t => ?_)
    simp only [Comp.bind, sim_program]
    simp [tabled, Comp.bind, Function.comp_def]
  rw [e, Walk.pr, cnt, ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos), ofReal_natCast, ofReal_natCast, Finset.card_filter]
  simp [chance, rom, Comp.run, PMF.map_bind, PMF.pure_map, div_eq_mul_inv, ← Finset.sum_filter]

/-- Every forger is matched by a strategy that is the forger with its coins fixed. -/
theorem euf_le (s₀ : S) (A : Forger Empty Void M PK (Option S)) : ∃ d : PK → _, Fixes A d ∧
    chance ((tabled pub sign ok).euf A) ≤ chance ((tabled pub sign ok).euf fun pk => program (strategy s₀ (d pk))) := by
  obtain ⟨d, hd, le⟩ := (tabled pub sign ok).exists_fixes (unif Void) _ A
  refine ⟨d, hd, le.trans ?_⟩
  have both (t) {c d} (h : Fix c d) (l) : ∃ o L, (dice d).sim ((tabled pub sign ok).signer (pub t) t) l = .pure (o, L) ∧
      (program (strategy s₀ d)).sim ((tabled pub sign ok).signer (pub t) t) l = .pure ((o.1, some (o.2.getD s₀)), L) := by
    induction h generalizing l with
    | pure a => exact ⟨a, l, rfl, rfl⟩
    | query x k k' _ ih => obtain x | m := x; exacts [x.elim, ih _ _]
    | sample p k b d h ih => exact ih l
  simp only [chance, rom, Scheme.euf, Scheme.forge]
  change PMF.map _ (PMF.bind _ _) _ ≤ PMF.map _ (PMF.bind _ _) _
  simp only [PMF.map_bind]
  refine bind_le fun t => ?_
  obtain ⟨⟨m, s⟩, L, e, e'⟩ := both t (hd.1 (pub t)) []
  simp only [Comp.bind, e, e']
  cases s <;> simp [tabled, Comp.bind, Comp.run, PMF.pure_map]

end Games.N000012
