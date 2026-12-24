import PermutablePRP.Puncturing.Circuits
import PermutablePRP.Puncturing.LazySampling

/-!
# Lemma 8.1: a key may be punctured at the points where it has been used

An experiment evaluates the function at points of its choice, each of which may depend on the values at the earlier ones. It
then receives the key punctured at exactly these points. The values look like those of a uniform function, and the seeds in the
punctured key look uniform and independent of them.

Nothing has to be guessed, because the experiment never sees a seed together with one of its descendants. It sees leaves below
its points, and nodes that branch off the paths to them. The paper replaces the seeds one expansion at a time. We replace them
one depth at a time (`Puncturing/Hybrids`), and within a depth one query at a time (`Puncturing/LazySampling`).
-/

noncomputable section
namespace PermutablePRP
open Complexity Cryptography Finset Hybrids

/-- An experiment that evaluates a function `F` at a set of `points`, and then receives a key that is punctured there. -/
structure Experiment (lam d ℓ : ℕ) (Y : Type) where
  points : Values lam d ℓ → Finset (Str d)
  out : Values lam d ℓ → Punctured lam → Y
  /-- The experiment looks at no other value of `F`, not even to choose its points. -/
  adaptive : ∀ F F', (∀ x ∈ points F, F' x = F x) → points F' = points F ∧ out F' = out F

namespace Experiment
variable {lam d ℓ : ℕ} {Y : Type} (E : Experiment lam d ℓ Y)

/-- The number of levels of the tree. -/
def levels (d ℓ : ℕ) : ℕ := d + ℓ.log2 + 2

/-- The outcome when the values and the punctured key both come from `tree`. -/
def run (tree : Seeds lam) : Y := E.out (values tree) (puncture tree (E.points (values tree)))

/-- In the real experiment the tree grows from a uniform key. -/
def real (G : Str lam → Str lam × Str lam) : Law Y := law fun k => E.run (ggm G k)

/-- In the ideal experiment the function is uniform, and the punctured key has independent uniform seeds. -/
def ideal : Law Y :=
  (unif (Values lam d ℓ)).bind fun F => (randomSeeds lam (levels d ℓ)).map fun U => E.out F (puncture U (E.points F))

theorem length_leaf (x : Str d) (j : Fin ℓ) : (leaf x j).length = d + ℓ.log2 + 1 := by
  rw [leaf, List.length_append, List.length_ofFn, List.length_ofFn, add_assoc]

theorem puncture_congr {t t' : Seeds lam} {S : Finset (Str d)} (h : ∀ p ∈ branches S, t' p = t p) :
    puncture t' S = puncture t S := List.map_congr_left fun p mem => by rw [h p (mem_sorted.1 mem)]

/-- Of the leaves below `S` and the nodes that branch off the paths to `S`, none lies below another. -/
theorem prefixFree (S : Finset (Str d)) :
    PrefixFree (levels d ℓ) ((S ×ˢ univ).image (fun v : Str d × Fin ℓ => leaf v.1 v.2) ∪ branches S) := by
  have branch {p} (mem : p ∈ branches S) : p.length ≤ d ∧ p ∉ paths S := (mem_filter.1 mem).2
  constructor <;> simp only [IsAntichain, Set.Pairwise, Pi.compl_apply, compl_iff_not, not_imp_not, mem_coe, mem_union, mem_image, mem_product]
  · rintro p (⟨v, -, rfl⟩ | mem)
    · exact (length_leaf ..).trans_lt (Nat.lt_succ_self _)
    · exact (branch mem).1.trans_lt (by unfold levels; omega)
  · rintro p (⟨v, -, rfl⟩ | hp) q (⟨w, hw, rfl⟩ | hq) above
    · exact above.eq_of_length (by rw [length_leaf, length_leaf])
    · exact absurd (above.length_le.trans (branch hq).1) (by rw [length_leaf]; omega)
    · exact absurd (mem_paths.2 ⟨w.1, hw.1,
        List.prefix_of_prefix_length_le above (List.prefix_append ..) (by simpa using (branch hp).1)⟩) (branch hp).2
    · -- The proper ancestors of a branching node are on the paths.
      rcases mem_insert.1 (mem_filter.1 hq).1 with rfl | child
      · exact List.prefix_nil.1 above
      obtain ⟨parent, onPath, child⟩ := mem_biUnion.1 child
      obtain ⟨b, rfl⟩ : ∃ b, q = parent ++ [b] := by grind
      obtain ⟨x, mem, toX⟩ := mem_paths.1 onPath
      exact (List.prefix_concat_iff.1 above).resolve_right fun h => (branch hp).2 (mem_paths.2 ⟨x, mem, h.trans toX⟩)

theorem readsAdaptively (D : Y → ℝ) : ReadsAdaptively (levels d ℓ) fun tree => D (E.run tree) := by
  refine ⟨_, fun t => prefixFree (E.points (values t)), fun t t' same => ?_⟩
  obtain ⟨points, out⟩ := E.adaptive (values t) (values t') fun x mem => funext fun j =>
    same _ (mem_union_left _ (mem_image.2 ⟨(x, j), by simpa using mem, rfl⟩))
  simp only [run, points, out, puncture_congr fun p mem => same p (mem_union_right _ mem), and_self]

/-- A tree of random seeds gives the ideal experiment, since a punctured key contains no leaf. -/
theorem randomSeeds_run : (randomSeeds lam (levels d ℓ)).map E.run = E.ideal := by
  have short (x : Str d) (j : Fin ℓ) : (leaf x j).length < levels d ℓ := (length_leaf ..).trans_lt (Nat.lt_succ_self _)
  let place (v : Str d × Fin ℓ) := pad (levels d ℓ) (leaf v.1 v.2)
  have distinct : place.Injective := fun v w h => by
    obtain ⟨point, number⟩ := List.append_inj (pad_injective (short ..) (short ..) h) (by simp)
    exact Prod.ext (List.ofFn_injective point)
      (Fin.ext (bin_injOn (v.2.2.trans Nat.lt_log2_self) (w.2.2.trans Nat.lt_log2_self) (List.ofFn_injective number)))
  -- Draw the leaves afresh.
  rw [randomSeeds, law_map, (isPart_extend distinct).law_eq, ideal, ← law_bijective (Equiv.curry (Str d) (Fin ℓ) _).bijective]
  refine (Law.bind_comm _ _ _).trans
    ((unif (Str d × Fin ℓ → Str lam)).bind_congr fun F => law_congr fun ω : Str (levels d ℓ) → Str lam => ?_)
  dsimp only
  have leaves : values (fun p => Function.extend place F ω (pad _ p)) = Function.curry F :=
    funext₂ fun x j => distinct.extend_apply F ω (x, j)
  rw [run, leaves]
  refine congrArg _ (puncture_congr fun p mem => Function.extend_apply' _ _ _ ?_)
  rintro ⟨v, eq⟩
  have high := (mem_filter.1 mem).2.1
  rw [← pad_injective (short ..) (by unfold levels; omega) eq, length_leaf] at high
  omega

/-- **Lemma 8.1, at one length,** for any observer `D` of the outcome, even one that uses it as an oracle. The hypothesis
`lazy` bounds the reduction: a test of size `S` can run the experiment and `D` with `t` challenges spliced in at any one depth. -/
theorem advantage_le {C : Tests} {G : Str lam → Str lam × Str lam} {D : Y → ℝ} {t S : ℕ} {ε : ℝ}
    (lazy : ∀ j < levels d ℓ, C.PlaysLazily (fun O => D (E.run (splice G (levels d ℓ) j O))) t S)
    (fooled : C.FooledBy G (S + 12 * (t * lam)) ε) (nonneg : 0 ≤ ε) :
    |(E.real G).ex D - E.ideal.ex D| ≤ levels d ℓ * (t * ε) := by
  rw [← randomSeeds_run]
  exact (E.readsAdaptively D).advantage_le (G := G) fun j hj => LazySampling.advantage_le (lazy j hj) fooled nonneg

end Experiment

open Experiment in
/-- **Lemma 8.1.** If an experiment runs in polynomial time, then its real and ideal outcomes are indistinguishable, with a
polynomial loss `s` that does not depend on the attacker. -/
theorem puncturing (C : Tests) {G : ∀ lam, Str lam → Str lam × Str lam} (hG : Efficient G) {α : Type} {e : α → Tree}
    {lam d ℓ m : α → ℕ} (E : ∀ a, Experiment (lam a) (d a) (ℓ a) (Str (m a)))
    (hlam : PTime e lam) (hd : PTime e d) (hℓ : PTime e ℓ) (hm : PTime e m)
    (efficient : OTime (fun p : Σ a, Seeds (lam a) => e p.1) (fun p => (E p.1).run p.2) fun p => seedOracle p.2) :
    ∃ s, PBound e s ∧ ∀ a S ε, 0 ≤ ε → C.FooledBy (G (lam a)) (S + s a) ε →
      C.Indist S (s a * ε) ((E a).real (G (lam a))) (E a).ideal := by
  have hn : PTime e fun a => levels (d a) (ℓ a) := by unfold levels; ptime
  obtain ⟨t, ht, circuit⟩ := hasOracleCirc_splice (q := fun _ => 0) hG (fun a tree _ => (E a).run tree) hlam hn (.const 0) hm
    (efficient.pull Sigma.fst ptree_ext)
  refine ⟨fun a => 9 * lazySize (levels (d a) (ℓ a)) (lam a + (lam a + lam a)) (t a) + 4 * m a + 12 * (t a * lam a) +
    levels (d a) (ℓ a) * t a, by unfold lazySize; ptime, fun a S ε nonneg fooled D test => ?_⟩
  refine ((E a).advantage_le (fun j hj => LazySampling.playsLazily (circuit a j hj) test 0) (fooled.mono ?_ le_rfl)
    nonneg).trans ?_
  · simp only [len_fun, len_prod, len_F2, Fintype.card_fin, Nat.mul_one]
    omega
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left ..) nonneg

end PermutablePRP
