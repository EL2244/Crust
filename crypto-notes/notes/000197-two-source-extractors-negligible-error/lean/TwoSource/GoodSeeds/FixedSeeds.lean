import TwoSource.GoodSeeds.Definition
import TwoSource.CorrelationBreaker

/-!
# From a uniform seed to most fixed seeds

A correlation breaker allows the other seeds to depend on the uniform one. Taking them to be the worst possible shows
that almost every fixed seed works against all other seeds at once.
-/

noncomputable section

namespace TwoSource

variable {Ω ι α Seed Seed' Advice Advice' β : Type} [Finite β] [Nonempty β] {μ : Law Ω} {u k : ℕ} {ε δ : ℝ}

/-- With the seed `y`, the first output is `δ`-close to uniform given the outputs with other advice, whatever their
seeds are. -/
def Breaks (CB : α → Seed → Advice → β) (μ : Law Ω) (X : Ω → Fin (u + 1) → α) (advice : Fin (u + 1) → Advice) (δ : ℝ)
    (y : Seed) : Prop :=
  ∀ seeds : Fin (u + 1) → Seed, seeds 0 = y → μ.UniformGiven (fun ω => CB (X ω 0) (seeds 0) (advice 0))
    (fun ω (j : {j // advice j ≠ advice 0}) => CB (X ω j) (seeds j) (advice j)) δ

/-- To check that a seed is good, it is enough to look at tuples of exactly `u + 1` evaluations. -/
theorem goodSeed_of_tuples {f : α → Seed → Advice → β} {X : ι → Ω → α} {i : ι} {seed : Seed}
    (h : ∀ (index : Fin (u + 1) → ι) (seeds : Fin (u + 1) → Seed) (advice : Fin (u + 1) → Advice),
      index 0 = i → seeds 0 = seed → μ.UniformGiven (fun ω => f (X (index 0) ω) (seeds 0) (advice 0))
        (fun ω (j : {j // (index j, advice j) ≠ (i, advice 0)}) => f (X (index j) ω) (seeds j) (advice j)) ε) :
    GoodSeed f μ X i u ε seed := by
  intro a J _ i' seed' a' few different
  obtain ⟨e⟩ : Nonempty (J ↪ Fin u) := Function.Embedding.nonempty_of_card_le (by simpa using few)
  obtain ⟨c, first, others⟩ : ∃ c : Fin (u + 1) → ι × Seed × Advice,
      c 0 = (i, seed, a) ∧ ∀ j, c (e j).succ = (i' j, seed' j, a' j) :=
    ⟨Fin.cons (i, seed, a) (Function.extend e (fun j => (i' j, seed' j, a' j)) fun _ => (i, seed, a)), by simp,
      fun j => by rw [Fin.cons_succ, e.injective.extend_apply]⟩
  refine ((h (fun j => (c j).1) (fun j => (c j).2.1) (fun j => (c j).2.2) (by rw [first]) (by rw [first])).congr
    fun ω _ => by rw [first]).of_determined fun ω _ ω' _ eq => funext fun j => ?_
  simpa only [others] using congrFun eq ⟨(e j).succ, by simpa only [first, others] using different j⟩

variable [Finite Seed] [Nonempty Seed] [Finite Seed'] [Nonempty Seed'] {CB : α → Seed → Advice → β}

theorem IsCorrelationBreaker.pr_not_breaks_le (h : IsCorrelationBreaker CB u k ε) {X : Ω → Fin (u + 1) → α}
    (source : μ.IsSource (X · 0) k) (advice : Fin (u + 1) → Advice) (pos : 0 < δ) :
    ((unif Seed).pr fun y => ¬Breaks CB μ X advice δ y) ≤ ε / δ := by
  classical
  have (y : Seed) : ∃ seeds : Fin (u + 1) → Seed, seeds 0 = y ∧ (¬Breaks CB μ X advice δ y →
      ¬μ.UniformGiven (fun ω => CB (X ω 0) (seeds 0) (advice 0))
        (fun ω (j : {j // advice j ≠ advice 0}) => CB (X ω j) (seeds j) (advice j)) δ) := by
    by_cases hy : Breaks CB μ X advice δ y
    · exact ⟨fun _ => y, rfl, absurd hy⟩
    · obtain ⟨seeds, fails⟩ := not_forall.1 hy
      exact ⟨seeds, (Classical.not_imp.1 fails).1, fun _ => (Classical.not_imp.1 fails).2⟩
  choose worst first fails using this
  have apart := h _ (μ.prod (unif Seed)) (fun w => X w.1) (fun w => worst w.2) advice
    (Finset.univ.filter fun j => advice j ≠ advice 0) ((Law.indep_fst_snd _ _).comp X worst)
    (fun x => by simpa only [Law.pr_prod', Law.ex_const] using source x)
    (by simpa only [first] using μ.prod_map_snd (unif Seed)) fun j hj => (Finset.mem_filter.1 hj).2
  refine (Law.pr_mono _ fails).trans (Law.UniformGiven.pr_not_le (A := fun ω y => CB (X ω 0) (worst y 0) (advice 0))
    (Z := fun ω y (j : {j // advice j ≠ advice 0}) => CB (X ω j) (worst y j) (advice j)) ?_ pos)
  refine Law.UniformGiven.of_determined apart fun w _ w' _ eq => ?_
  obtain ⟨seeds, outputs⟩ := Prod.mk.inj eq
  exact Prod.ext (by simpa only [first] using congrFun seeds 0)
    (funext fun j => congrFun outputs ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩⟩)

/-- The advice may be written in any injective way, and the bounds may be weakened. -/
theorem IsCorrelationBreaker.encode (h : IsCorrelationBreaker CB u k ε) {write : Advice' → Advice}
    (inj : Function.Injective write) (le : ε ≤ δ) : IsCorrelationBreaker (fun x y a => CB x y (write a)) u k δ :=
  fun Ω μ X Y advice J indep source seed different => Law.UniformGiven.mono
    (h Ω μ X Y (fun j => write (advice j)) J indep source seed fun j hj => inj.ne (different j hj)) le

/-- The seed may be read in any way that preserves the uniform law, and the source may have more entropy. -/
theorem MostSeedsGood.read {k' : ℕ} (h : MostSeedsGood CB k u ε) {read : Seed' → Seed} (uniform : law read = unif Seed)
    (le : k ≤ k') : MostSeedsGood (fun x seed a => CB x (read seed) a) k' u ε := by
  intro Ω ι _ μ X i few source distinct
  refine le_trans ?_ (h Ω ι μ X i few (source.mono le) distinct)
  rw [← pr_unif_comp uniform]
  refine Law.pr_mono _ fun seed => mt fun good => ?_
  intro a J _ i' seed'
  exact good a J i' fun j => read (seed' j)

end TwoSource
