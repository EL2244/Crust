import EvaluationWithoutOT.OneOracle.Fixing.Avoid
import EvaluationWithoutOT.OneOracle.Fixing.ShortKeys
import EvaluationWithoutOT.OneOracle.Fixing.Counting
import EvaluationWithoutOT.Sessions.Attackable
import EvaluationWithoutOT.Background.Experiments
import EvaluationWithoutOT.Background.Subsets

/-!
# From sources to almost every oracle (Propositions 6.10 and 6.12)

If the oracles on which a claim fails were not rare, they would look like a source to every efficient experiment. So a
bound on the advantage that holds under every source holds for almost every oracle. Likewise, if each source has an
attack, then almost every oracle is broken by one of these attacks, and the advice says which.

* `Tables` defines the distribution of the oracle, and `Avoid` finds one oracle outside all the rare events.
* `Dense` is the general argument that a noticeable set of oracles looks like a source.
* `Findings`, `Source`, `ShortKeys` and `Counting` describe the sources of our oracles.
-/

noncomputable section
namespace EvaluationWithoutOT
open Classical Shared
open Cryptography (QueryAlg)

variable {Addr Req Ans : Type} {S : ℕ → Service Addr Req Ans} {s t n : ℕ} {E : Tables Addr → Prop}
  {μ : Law (Tables Addr)}

/-! ## A set of oracles that is not rare looks like a source -/

variable (S) in
/-- Each experiment of size `t` is, for some oracle in `E`, at most `1 / n` above its mean under `μ`. -/
def LooksLike (t n : ℕ) (E : Tables Addr → Prop) (μ : Law (Tables Addr)) : Prop :=
  ∀ φ, IsExperiment (cheap S t) t φ → ∃ O, E O ∧ φ (oracle S O) ≤ (μ.ex fun O => φ (oracle S O)) + 1 / n

theorem LooksLike.mono (h : LooksLike S t (t + 1) E μ) (le : s ≤ t) : LooksLike S s (s + 1) E μ := fun φ experiment =>
  (h φ (experiment.mono (fun _ cheap => Nat.le_trans cheap le) le)).imp fun _ => .imp_right (·.trans (by gcongr))

/-- An experiment of size `t` is a mixture of functions that `t (b + 1)` findings certify. -/
theorem looksLike_of_dense {b : ℕ} {h : Finset (Finding Addr)} (size : ∀ κ ≤ t, (S κ).SizeAtMost b) (le : t ≤ s)
    (dense : (findings S s).Dense E h (Finding.Small S s) (t * (b + 1)) (1 / n)) :
    LooksLike S t n E ((findings S s).given h) := by
  intro φ experiment
  have atMostOne : (((findings S s).given h).ex fun O => φ (oracle S O)) ≤ 1 :=
    Law.ex_le_const _ fun O => experiment.le_one _
  have answers (q) (hq : q ∈ cheap S t) :=
    certified_oracle (S := S) q ((Query.κ_le_of_cheap hq).trans le) (size _ (Query.κ_le_of_cheap hq)).reads
  obtain ⟨G, each, mean⟩ := experiment
  obtain ⟨O, inE, low⟩ := dense (G.map fun g O => g (oracle S O)) fun _ mem => by
    obtain ⟨g, hg, rfl⟩ := Law.mem_support_map.1 mem
    obtain ⟨few, range⟩ := each g hg
    exact ⟨Evidence.certified_of_queryable answers few, fun O => (range _).1⟩
  simp only [Law.ex_map, ← mean] at low
  exact ⟨O, inE, by linarith [mul_le_mul_of_nonneg_left atMostOne (by positivity : (0 : ℝ) ≤ 1 / n)]⟩

theorem likely_of_not_rare (dep : DependsOn E {c | c.κ ≤ s}) (common : ¬(sessionsOracle S).Rare t {O | E O}) :
    1 / (8 * 4 ^ t) < (tablesLaw S s).pr fun O => (findings S s).Normal O ∧ E O := by
  have dep : DependsOn (fun O => (∀ κ ≤ s, CollisionFree S O κ) ∧ E O) {c | c.κ ≤ s} := fun x y e =>
    congrArg₂ And (propext (forall₂_congr fun κ le => (collisionFree_dependsOn S le e).to_iff)) (dep e)
  exact not_le.1 fun le => common ⟨_, .intro dep le, fun O e typical => ⟨fun κ _ => typical.collisionFree κ, e⟩⟩

/-- Every `n` steps at least double the probability. -/
private theorem enough_steps (t : ℕ) (pos : 0 < n) : 1 ≤ 1 / (8 * 4 ^ t) * (1 + 1 / n : ℝ) ^ (n * (2 * t + 3)) := by
  have doubles := one_add_mul_le_pow (a := (1 / n : ℝ)) (by linarith [show (0 : ℝ) ≤ 1 / n by positivity]) n
  rw [mul_one_div, div_self (Nat.cast_pos.2 pos).ne'] at doubles
  rw [one_div_mul_eq_div, one_le_div (by positivity), pow_mul]
  exact le_of_eq_of_le (by rw [pow_add, pow_mul]; norm_num [mul_comm]) (pow_le_pow_left₀ (by norm_num) doubles _)

/-- **A set of oracles that is not rare looks like a source.** The source reveals the keys wherever there are fewer than
`Y`, and `n · poly(t)` more findings. -/
theorem exists_source_of_not_rare (size : PolySize S) : ∃ b, PolyBounded b ∧ ∀ t n Y s : ℕ, 0 < n → t ≤ s → Y ≤ s →
    ∀ E : Tables Addr → Prop, DependsOn E {c | c.κ ≤ s} → ¬(sessionsOracle S).Rare t {O | E O} →
      ∃ h : Finset (Finding Addr), h.card ≤ (Y + 1) * (2 * Y) + n * b t ∧ (∀ f ∈ h, f.Small S s) ∧
        IsSource S s ((findings S s).given h) (revealedKeys S h) ∧
        (n * b t ≤ Y → IsSpreadSource S Y ((findings S s).given h) (revealedKeys S h)) ∧
        LooksLike S t n E ((findings S s).given h) := by
  obtain ⟨b, poly, size⟩ := size.exists_bound
  refine ⟨fun t => (2 * t + 3) * (t * (b t + 1)), by fun_prop, fun t n Y s hn ts Ys E dep common => ?_⟩
  -- Reveal the short keys, and then add findings as long as they make `E` likelier by a factor `1 + 1 / n`.
  obtain ⟨O, possible, ⟨normal, -⟩, start⟩ :=
    exists_raises_initialFindings Ys (by positivity) (fun _ => And.left) (likely_of_not_rare dep common)
  obtain ⟨h, card, small, pos, dense⟩ := start.exists_dense (fun _ => And.left) (by positivity) (by positivity)
    (enough_steps t hn) (Finding.Small S s) (t * (b t + 1))
  rw [Nat.mul_assoc] at card
  exact ⟨initialFindings S Y O ∪ h, (Finset.card_union_le ..).trans (Nat.add_le_add card_initialFindings card),
    Finset.forall_mem_union.2 ⟨small_initialFindings possible Ys, small⟩, isSource_given pos,
    fun few => isSpreadSource_given Ys normal (card.trans few) pos,
    fun φ experiment => (looksLike_of_dense (size t) ts dense φ experiment).imp fun _ => .imp_left And.right⟩

/-! ## Security -/

/-- **Security.** If an experiment has mean at most `ρ` under every source with `n · poly(t)` known keys, then it is
rare that its mean with a fixed oracle exceeds `ρ + 1 / n`. This is Proposition 6.10 before the union bound. -/
theorem rare_of_sources (size : PolySize S) : ∃ b, PolyBounded b ∧
    ∀ (t n : ℕ) (φ : (Query Req → Answer Ans) → ℝ) (ρ : ℝ), 0 < n → IsExperiment (cheap S t) t φ →
      (∀ μ known, IsSource S t μ known → known.card ≤ n * b t →
        (∀ O ∈ μ.support, ∀ k, O (.gen k) < (S k.κ).publicKeys k.κ) → (μ.ex fun O => φ (oracle S O)) ≤ ρ) →
      (sessionsOracle S).Rare t {O | ρ + 1 / n < φ (oracle S O)} := by
  obtain ⟨b, poly, source⟩ := exists_source_of_not_rare size
  refine ⟨fun t => b t * 2, by fun_prop, fun t n φ ρ hn experiment bound => by_contra fun common => ?_⟩
  have dep : DependsOn (fun O => φ (oracle S O)) {c | c.κ ≤ t} := fun x y e => by
    obtain ⟨G, each, mean⟩ := experiment
    simp only [mean]
    exact G.ex_congr_support fun g hg => (each g hg).1.dependsOn_tables e
  obtain ⟨h, card, -, src, -, looks⟩ := source t n 0 t hn le_rfl t.zero_le _
    (fun x y e => congrArg (ρ + 1 / n < ·) (dep e)) common
  obtain ⟨O, high, low⟩ := looks φ experiment
  have mean := bound _ _ src (card_revealedKeys.trans (by rw [← Nat.mul_assoc]; omega))
    fun O hO => gen_lt_publicKeys (Law.support_cond_subset _ _ hO)
  exact absurd high (not_lt.2 (by linarith))

/-! ## Attacks -/

/-- **The advice.** There is a list of `2 ^ poly(t)` sources such that every set of oracles that is not rare looks like
one of them. -/
theorem exists_list_of_sources (size : PolySize S) : ∃ b, PolyBounded b ∧
    ∀ t, ∃ (μ : ℕ → Law (Tables Addr)) (known : ℕ → Finset Key),
      ∀ E : Tables Addr → Prop, DependsOn E {c | c.κ ≤ t} → ¬(sessionsOracle S).Rare t {O | E O} →
        ∃ i < 2 ^ b t, IsSpreadSource S t (μ i) (known i) ∧ LooksLike S t (t + 1) E (μ i) := by
  obtain ⟨b, polyB, source⟩ := exists_source_of_not_rare size
  obtain ⟨u, polyU, count⟩ := size.few_findings
  obtain ⟨Y, polyY, hY⟩ : ∃ Y, PolyBounded Y ∧ ∀ t, Y t = t + (t + 1) * b t := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun t => (u (Y t) + 1) * ((Y t + 1) * (2 * Y t) + Y t), by fun_prop, fun t => ?_⟩
  specialize hY t
  obtain ⟨U, few, all⟩ := count (Y t)
  obtain ⟨name, named⟩ := exists_numbering_of_subsets few ((Y t + 1) * (2 * Y t) + Y t)
  refine ⟨fun i => (findings S (Y t)).given (name i), fun i => revealedKeys S (name i), fun E dep common => ?_⟩
  obtain ⟨h, card, small, -, spread, looks⟩ := source t (t + 1) (Y t) (Y t) t.succ_pos (by omega) le_rfl E
    (dep.mono fun _ hc => Nat.le_trans hc (by omega)) common
  obtain ⟨i, short, rfl⟩ := named h (fun f hf => all f (small f hf)) (by omega)
  exact ⟨i, short, (spread (by omega)).mono (by omega), looks⟩

variable {G : Goal} {π : QueryProtocol (Query Req) (Answer Ans) Bool} {q : ℕ}

/-- An attack that works on average under `μ` works somewhere in each set that looks like `μ`. For somewhere in the set
its loss is hardly above the mean. -/
theorem Goal.OnAverage.somewhere (h : G.OnAverage (μ.map (oracle S)) π (cheap S q) q) :
    ∃ A : ℕ × View → QueryAlg (Query Req) (Answer Ans) Bool, (∀ x, (A x).AsksWithin (cheap S q) q) ∧
      ∀ E, LooksLike S q (q + 1) E μ → ∃ O, E O ∧ G.Met (π.run (oracle S O)) fun x => (A x).run (oracle S O) := by
  obtain ⟨A, φ, few, experiment, met⟩ := h
  refine ⟨A, few, fun E looks => ?_⟩
  obtain ⟨O, inE, low⟩ := looks _ experiment.one_sub
  rw [Law.ex_sub, Law.ex_const, Nat.cast_add, Nat.cast_one] at low
  exact ⟨O, inE, met _ (by rw [Law.ex_map]; linarith)⟩

/-- Whether an attack succeeds depends only on the security parameters that it and the protocol can afford. -/
theorem Goal.met_dependsOn (G : Goal) {ok : Set (Query Req)} {A : ℕ × View → QueryAlg (Query Req) (Answer Ans) Bool}
    (within : π.Within (ok ∩ cheap S t) t) (few : ∀ x, (A x).AsksWithin (cheap S q) q) :
    DependsOn (fun O => G.Met (π.run (oracle S O)) fun x => (A x).run (oracle S O)) {c | c.κ ≤ q + t} := by
  intro O O' e
  have same {α ok n} {B : QueryAlg _ _ α} (hB : B.AsksWithin ok n) (sub : ok ⊆ cheap S (q + t)) :
      B.run (oracle S O) = B.run (oracle S O') := (Queryable.run (hB.mono sub le_rfl)).dependsOn_tables e
  have sub : ok ∩ cheap S t ⊆ cheap S (q + t) := fun _ h => Nat.le_trans h.2 (Nat.le_add_left ..)
  simp only [QueryProtocol.run, fun p v => same (within.say p v) sub, fun p v => same (within.output p v) sub,
    fun x => same (few x) fun _ h => Nat.le_trans h (Nat.le_add_right ..)]

/-- **Attacks.** The advice names a source, and the attack is the one for that source. This is Proposition 6.12(a)
before the union bound. -/
theorem Attackable.covered {allowed : Set (Query Req)} (h : Attackable S allowed G) (size : PolySize S) :
    G.Covered (sessionsOracle S) allowed := by
  obtain ⟨q, polyQ, attack⟩ := h
  obtain ⟨b, polyB, listed⟩ := exists_list_of_sources size
  refine ⟨fun t => b (q t + t) + q t, by fun_prop, fun t π within => ?_⟩
  obtain ⟨μ, known, listed⟩ := listed (q t + t)
  have forSource (i : ℕ) : ∃ A : ℕ × View → QueryAlg (Query Req) (Answer Ans) Bool,
      (∀ x, (A x).AsksWithin (cheap S (q t)) (q t)) ∧ (IsSpreadSource S (q t) (μ i) (known i) →
        ∀ E, LooksLike S (q t) (q t + 1) E (μ i) →
          ∃ O, E O ∧ G.Met (π.run (oracle S O)) fun x => (A x).run (oracle S O)) := by
    by_cases src : IsSpreadSource S (q t) (μ i) (known i)
    · exact (attack t _ _ src π within).somewhere.imp fun _ => .imp_right fun works _ => works
    · exact ⟨fun _ => .ret false, by simp, fun h => absurd h src⟩
  choose A few works using forSource
  refine ⟨A, fun i x => (few i x).mono (fun _ h => le_trans h (Nat.le_add_left ..)) (Nat.le_add_left ..), ?_⟩
  -- Were it not rare for all the attacks to fail, that set would look like a source, whose attack succeeds in it.
  let AllFail (O : Tables Addr) :=
    ∀ i < 2 ^ (b (q t + t) + q t), ¬G.Met (π.run (oracle S O)) fun x => (A i x).run (oracle S O)
  refine (sessionsOracle S).rare_mono (E := {O | AllFail O}) (by_contra fun common => ?_) (Nat.le_add_left t (q t))
    fun _ => id
  obtain ⟨i, short, src, looks⟩ := listed AllFail
    (fun O O' e => propext (forall₂_congr fun i _ => not_congr (G.met_dependsOn within (few i) e).to_iff)) common
  obtain ⟨O, fail, met⟩ := works i (src.mono (Nat.le_add_right ..)) AllFail (looks.mono (Nat.le_add_right ..))
  exact fail i (short.trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right ..))) met

end EvaluationWithoutOT
