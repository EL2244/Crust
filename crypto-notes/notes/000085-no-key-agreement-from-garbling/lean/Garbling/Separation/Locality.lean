import Garbling.Common.Counting
import Garbling.Separation.Algorithms
import Shared.Probability.Basic

/-!
# Cheap algorithms depend on few facts

Here the *facts* about a table are its entries and the statements that a garbled pair is valid or not. A run of cost
`k` rests on facts of total length `2 k`, hidden queries included, and has the same result on every table of which they
are true.
-/

noncomputable section
namespace Garbling.Separation
open Cryptography Classical

variable {α β ι Q R : Type} (F : Format)

/-- The query cannot tell the tables apart, except perhaps through its hidden queries. -/
def Alike (H H' : Table) (q : EveQuery) : Prop :=
  eveOracle F H' q = eveOracle F H q ∨
    ∃ e, q = .ask (.eval e) ∧ H' (.eval e) = H (.eval e) ∧ ∀ z, e.ValidFor H' z ↔ e.ValidFor H z

/-- On every table, the value of `f` is settled by queries of total length `k`. -/
def Local (f : Table → α) (k : ℕ) : Prop :=
  ∀ H, ∃ D, Within EveQuery.length D k ∧ ∀ H', (∀ q, D q → Alike F H H' q) → f H' = f H

/-- The same for an algorithm with coins. -/
def RandomLocal (B : Table → Law α) (k : ℕ) : Prop :=
  ∃ (ι : Type) (μ : Law ι) (f : ι → Table → α), (∀ i ∈ μ.support, Local F (f i) k) ∧ ∀ H, B H = μ.map (f · H)

/-- A random change to the table `H`, which each query notices with probability at most `ε`. -/
def Spread (H : Table) (ν : Law ι) (H' : ι → Table) (ε : ℝ) : Prop := ∀ q, (ν.pr fun i => ¬Alike F H (H' i) q) ≤ ε

variable {F} {H H' : Table} {f : Table → α} {k m n : ℕ}

theorem alike_plain {q : Query} (plain : q.IsPlain) (h : H' q = H q) : Alike F H H' (.ask q) :=
  .inl (by simp only [eveOracle, oracle_plain plain, h])

theorem alike_eval {e : GarbledPair} (h : H' (.eval e) = H (.eval e)) (valid : ∀ z, e.ValidFor H' z ↔ e.ValidFor H z) :
    Alike F H H' (.ask (.eval e)) := .inr ⟨e, rfl, h, valid⟩

theorem alike_reveal {e e' : GarbledPair}
    (h : e ≠ e' → ∀ z, e.ValidFor H' z ∧ e'.ValidFor H' z ↔ e.ValidFor H z ∧ e'.ValidFor H z) :
    Alike F H H' (.reveal e e') :=
  .inl (by simp only [eveOracle]; rw [first_congr fun z => and_congr_right fun ne => h ne z])

/-- If no garbling changes, then a query notices only a change in its own entry. -/
theorem alike_of_garble_eq (same : ∀ z, H' (.garble z) = H (.garble z)) {q : EveQuery}
    (h : ∀ p, q = .ask p → H' p = H p) : Alike F H H' q := by
  rcases q with (_ | _ | e) | ⟨e, e'⟩
  · exact alike_plain (by simp) (h _ rfl)
  · exact alike_plain (by simp) (h _ rfl)
  · exact alike_eval (h _ rfl) fun z => by simp only [GarbledPair.ValidFor, same]
  · exact alike_reveal fun _ z => by simp only [GarbledPair.ValidFor, same]

namespace Local

theorem const (a : α) : Local F (fun _ => a) k := fun _ => ⟨fun _ => False, .empty fun _ => id, fun _ _ => rfl⟩

theorem mono (h : Local F f m) (le : m ≤ n) : Local F f n :=
  fun H => (h H).imp fun _ hD => ⟨hD.1.mono (fun _ => id) le, hD.2⟩

theorem map (h : Local F f k) (g : α → β) : Local F (fun H => g (f H)) k :=
  fun H => (h H).imp fun _ hD => ⟨hD.1, fun H' alike => congrArg g (hD.2 H' alike)⟩

theorem bind (h : Local F f m) {g : α → Table → β} (hg : ∀ a, Local F (g a) n) :
    Local F (fun H => g (f H) H) (m + n) := by
  intro H
  obtain ⟨D, few, same⟩ := h H
  obtain ⟨D', few', same'⟩ := hg (f H) H
  refine ⟨_, few.or few', fun H' alike => ?_⟩
  show g (f H') H' = _
  rw [same H' fun q hq => alike q (.inl hq), same' H' fun q hq => alike q (.inr hq)]

/-- An algorithm whose oracle is local is local. -/
theorem run {O : Table → Q → R} {cost : Q → ℕ} {A : QueryAlg Q R α} {c : ℕ}
    (cheap : ∀ O, Within cost (· ∈ A.asked O) n) (each : ∀ q, cost q ≤ n → Local F (O · q) (c * cost q)) :
    Local F (fun H => A.run (O H)) (c * n) := by
  intro H
  choose D few same using fun q le => each q le H
  refine ⟨_, (cheap (O H)).bind (E := fun q p => ∃ le, D q le p) fun q hq =>
    (few q ((cheap _).cost_le hq)).mono (fun _ h => h.2) le_rfl, fun H' alike => ?_⟩
  exact QueryAlg.run_congr fun q hq => same q ((cheap _).cost_le hq) H' fun p hp => alike p ⟨q, hq, _, hp⟩

/-- A local function depends only on the short entries of the table. -/
theorem dependsOn (h : Local F f k) : DependsOn f (queriesUpTo k) := by
  intro H' H agree
  simp only [Finset.mem_coe, mem_queriesUpTo] at agree
  obtain ⟨D, few, same⟩ := h H
  have valid (e : GarbledPair) (short : (Query.eval e).length ≤ k) (z) : e.ValidFor H' z ↔ e.ValidFor H z := by
    unfold GarbledPair.ValidFor
    constructor <;> intro m
    · rwa [← agree _ (m.length_eq ▸ short)]
    · rwa [agree _ (m.length_eq ▸ short)]
  refine same H' fun q hq => ?_
  have short := few.cost_le hq
  rcases q with (_ | _ | e) | ⟨e, e'⟩
  · exact alike_plain (by simp) (agree _ short)
  · exact alike_plain (by simp) (agree _ short)
  · exact alike_eval (agree _ short) (valid e short)
  · exact alike_reveal fun _ z =>
      and_congr (valid e ((Nat.le_add_right _ _).trans short) z) (valid e' ((Nat.le_add_left _ _).trans short) z)

/-- A local function rarely notices a change that is spread out. -/
theorem pr_ne_le (h : Local F f k) {ν : Law ι} {H' : ι → Table} {ε : ℝ} (spread : Spread F H ν H' ε) :
    (ν.pr fun i => f (H' i) ≠ f H) ≤ k * ε := by
  obtain ⟨D, ⟨l, short, mem⟩, same⟩ := h H
  have card : l.toFinset.card ≤ k := by
    refine le_trans ?_ (Within.sum_le ⟨l, short, fun _ => id⟩ (s := l.toFinset) fun q => List.mem_toFinset.1)
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun q _ => ?_
    rcases q with q | ⟨e, e'⟩
    · exact le_trans (by omega) q.four_le_length
    · exact le_trans (le_trans (by omega) (Query.eval e).four_le_length) (Nat.le_add_right _ _)
  have nonneg : 0 ≤ ε := (ν.pr_nonneg _).trans (spread (.ask (.hash [])))
  calc _ ≤ ν.pr fun i => ∃ q ∈ l.toFinset, ¬Alike F H (H' i) q := ν.pr_mono fun i ne => by
        by_contra none
        exact ne (same _ fun q hq => by_contra fun bad => none ⟨q, List.mem_toFinset.2 (mem q hq), bad⟩)
    _ ≤ l.toFinset.card * ε := ν.pr_exists_mem_le_card_mul _ fun q _ => spread q
    _ ≤ k * ε := by gcongr

end Local

/-- An answer of the oracle rests on facts of at most twice the length of the query. -/
theorem local_oracle (q : Query) : Local F (oracle F · q) (2 * q.length) := by
  induction hn : q.length using Nat.strong_induction_on generalizing q with | _ n ih => ?_
  subst hn
  intro H
  by_cases runs : ∃ e z, q = .eval e ∧ first (e.ValidFor H) = some z
  · obtain ⟨e, z, rfl, hz⟩ := runs
    have valid : e.ValidFor H z := of_first_eq_some hz
    have length : (Query.eval e).length = 4 * z.shape.u := GarbledPair.Matches.length_eq valid
    have := z.shape.four_le_u
    obtain ⟨D, few, same⟩ := Local.run (O := oracle F) (Within.asked (F.start_cost z e))
      (fun p le => ih _ (by omega) p rfl) H
    refine ⟨_, ((Within.single (.ask (.eval e))).or few).mono (fun _ => id) (by simp only [EveQuery.length]; omega),
      fun H' alike => ?_⟩
    obtain h | ⟨_, ⟨⟩, -, h⟩ := alike _ (.inl rfl)
    · exact h
    · simp only [oracle_eval, first_congr h, hz, Option.elim_some]
      exact congrArg Answer.word (same H' fun p hp => alike p (.inr hp))
  · refine ⟨_, (Within.single (.ask q)).mono (fun _ => id) (by simp only [EveQuery.length]; omega), fun H' alike => ?_⟩
    obtain h | ⟨e, ⟨⟩, entry, h⟩ := alike _ rfl
    · exact h
    · have none : first (e.ValidFor H) = none := Option.eq_none_iff_forall_ne_some.2 fun z hz => runs ⟨e, z, rfl, hz⟩
      simp only [oracle_eval, first_congr h, none, Option.elim_none, entry]

theorem local_eveOracle : ∀ q : EveQuery, Local F (eveOracle F · q) (2 * q.length)
  | .ask q => local_oracle q
  | .reveal e e' => fun _ => ⟨_, (Within.single (.reveal e e')).mono (fun _ => id) (by omega),
      fun _ alike => (alike _ rfl).resolve_right (by simp)⟩

theorem local_run {A : QueryAlg Query Answer α} (h : A.CostsAtMost Query.length n) :
    Local F (fun H => A.run (oracle F H)) (2 * n) := .run (Within.asked h) fun q _ => local_oracle q

theorem local_eve {A : QueryAlg EveQuery Answer α} (h : A.CostsAtMost EveQuery.length n) :
    Local F (fun H => A.run (eveOracle F H)) (2 * n) := .run (Within.asked h) fun q _ => local_eveOracle q

namespace RandomLocal
variable {B : Table → Law α}

theorem mono (h : RandomLocal F B m) (le : m ≤ n) : RandomLocal F B n := by
  obtain ⟨ι, μ, f, hf, eq⟩ := h
  exact ⟨ι, μ, f, fun i hi => (hf i hi).mono le, eq⟩

theorem map (h : RandomLocal F B m) {g : α → Table → β} (hg : ∀ a, Local F (g a) n) :
    RandomLocal F (fun H => (B H).map (g · H)) (m + n) := by
  obtain ⟨ι, μ, f, hf, eq⟩ := h
  exact ⟨ι, μ, _, fun i hi => (hf i hi).bind hg, fun H => by simp only [eq, Law.map_map]⟩

/-- Even a test that knows the change can hardly see it in the output. -/
theorem pr_le (h : RandomLocal F B k) {ν : Law ι} {H' : ι → Table} {ε : ℝ} (spread : Spread F H ν H' ε)
    (test : ι → α → Prop) : (ν.ex fun i => (B (H' i)).pr (test i)) ≤ (ν.ex fun i => (B H).pr (test i)) + k * ε := by
  obtain ⟨J, μ, f, hf, eq⟩ := h
  simp only [eq, Law.pr_map]
  rw [← Law.pr_prod' μ ν fun p => test p.2 (f p.1 (H' p.2)),
    ← Law.pr_prod' μ ν fun p => test p.2 (f p.1 H), Law.pr_prod, Law.pr_prod, ← μ.ex_const (k * ε), ← Law.ex_add]
  refine μ.ex_mono_support fun j hj =>
    le_trans (ν.pr_le_add fun i ok => ?_) (add_le_add le_rfl ((hf j hj).pr_ne_le spread))
  by_cases same : f j (H' i) = f j H
  · exact .inl (same ▸ ok)
  · exact .inr same

end RandomLocal
end Garbling.Separation
