import ThreeXors.Background.Probability.UniformOnSubspace
import ThreeXors.Compression.Noise.NoisePolynomial
import ThreeXors.ThinTables.Tables.IndistinguishabilityOnPublicSet

/-! # The public set

The public set consists of the common zeros of independent uniform tables, the aggregates. As in Lemma 12.47(f), with n
aggregates it has density 2^-n and costs n gates at each point. As in Lemma 12.47(b), indistinguishability on it is kept
when more aggregates are added. -/

open scoped Classical

noncomputable section

namespace Pke.BiasedNoise

open Pke.Keys

variable {X ι : Type} [Fintype X] [Fintype ι]

/-- The public set whose seed is a uniform member of each space `V i`, and whose points are their common zeros. -/
noncomputable def seedAtom (V : ι → Keys.Sub X) : Atom X (ι → Table X) := ⟨unifOn (.pi Set.univ V), zeros⟩

omit [Fintype X] in
theorem zeros_apply (κ : ι → Table X) (x : X → F2) : zeros κ x = ∏ i, (1 + κ i x) := Finset.prod_apply ..

/-- The public set costs one gate for each aggregate at each point. -/
theorem hasCirc_zeros : HasCirc (zeros : (ι → Table X) → Table X) (2 ^ Fintype.card X * Fintype.card ι) := by
  classical
  refine (HasCirc.pi_const fun x => (HasCirc.prod_unary (s := 0) Finset.univ (fun _ y => 1 + y)
    (f := fun i (κ : ι → Table X) => κ i x) fun i _ => IsProj.hasCirc (by fun_prop)).congr
      fun κ => zeros_apply κ x).mono (by simp)

/-- An additive map into the bits takes the value 0 on a uniform input with probability at least 1/2. -/
private theorem half_le_pr_eq_zero {Ω : Type} [AddGroup Ω] [Finite Ω] (f : Ω →+ F2) :
    1 / 2 ≤ (unif Ω).pr fun ω => f ω = 0 := by
  by_cases h : ∃ ω, f ω = 1
  · obtain ⟨ω, e⟩ := h
    have onto : Function.Surjective f := fun b => by
      rcases F2.eq_zero_or_one b with rfl | rfl
      exacts [⟨0, f.map_zero⟩, ⟨ω, e⟩]
    exact ((pr_eq_of_unif (law_of_surjective f onto) 0).trans (by simp)).ge
  · have zero (ω : Ω) : f ω = 0 := (F2.eq_zero_or_one _).resolve_right fun e => h ⟨ω, e⟩
    simp only [Law.pr, zero, ite_true, Law.ex_const]
    norm_num

/-- Each point lies in the public set with probability at least 2^-n, because each of the n aggregates vanishes there
with probability at least 1/2. -/
theorem le_pr_zeros (V : ι → Keys.Sub X) (x : X → F2) :
    1 / 2 ^ Fintype.card ι ≤ (unifOn (.pi Set.univ V)).pr fun κ : ι → Table X => zeros κ x = 1 := by
  classical
  have all (κ : ∀ i, V i) : zeros (fun i => (κ i : Table X)) x = 1 ↔ ∀ i, (κ i : Table X) x = 0 := by
    rw [zeros_apply]
    refine ⟨fun h i => ?_, fun h => by simp [h]⟩
    refine (F2.eq_zero_or_one _).resolve_right fun e => zero_ne_one (Eq.trans (Eq.symm ?_) h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [e, CharTwo.add_self_eq_zero])
  have prod := ex_unif_prod fun i (v : V i) => if (v : Table X) x = 0 then (1 : ℝ) else 0
  simp only [Finset.prod_boole, Finset.mem_univ, forall_const, ← Law.pr_eq] at prod
  rw [← unifOn_pi, pr_law, funext fun κ => propext (all κ), prod, ← one_div_pow, ← Finset.card_univ,
    ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
    half_le_pr_eq_zero (AddMonoidHom.mk' (fun v : V i => (v : Table X) x) fun _ _ => rfl)

omit [Fintype X] in
/-- The public set of several families of aggregates is the intersection of their public sets. -/
theorem zeros_sigma {J : Type} [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)] (κ : ∀ j, ι j → Table X) :
    (zeros fun p : Σ j, ι j => κ p.1 p.2) = ∏ j, zeros (κ j) := Fintype.prod_sigma _

/-- What is indistinguishable on the public set of one family of aggregates is so on the public set of all the families.
Fix the other families, and blank out the points that they exclude. -/
theorem indist_seedAtom_sigma {J : Type} [Fintype J] {ι : J → Type} [∀ j, Fintype (ι j)]
    (V : ∀ j, ι j → Keys.Sub X) (j : J) {s : ℕ} {ε : ℝ} {μ ν : Law (Table X)} (h : (seedAtom (V j)).Indist s ε μ ν) :
    (seedAtom fun p : Σ j, ι j => V p.1 p.2).Indist s ε μ ν := by
  classical
  -- For fixed aggregates `κ` of the other families, `cut κ` is the set of their common zeros. The reduction `f κ` adds
  -- them to the seed and restricts everything to this set.
  let cut (κ : ∀ j, ι j → Table X) : Table X := ∏ k ∈ Finset.univ.erase j, zeros (κ k)
  let f (κ : ∀ j, ι j → Table X) (y : (ι j → Table X) × Table X × (Unit → Table X)) :
      ((Σ j, ι j) → Table X) × Table X × (Unit → Table X) :=
    (fun p => Function.update κ j y.1 p.1 p.2, cut κ * y.2.1, fun u => cut κ * y.2.2 u)
  -- This costs no gates, because `κ` is fixed.
  have proj (κ) : IsProj (f κ) :=
    .prodMk (.pi fun p => (IsProj.apply p.2).comp ((IsProj.apply p.1).comp ((IsProj.const κ).update j IsProj.id.fst)))
      (.prodMk (.pi fun x => .const_mul _ (by fun_prop)) (.pi fun u => .pi fun x => .const_mul _ (by fun_prop)))
  -- Averaged over `κ`, it turns the view on one public set into the view on their intersection.
  have ind (κ : ∀ j, ι j → Table X) (a) :
      (zeros fun p : Σ j, ι j => Function.update κ j a p.1 p.2) = cut κ * zeros a := by
    rw [zeros_sigma, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Function.update_self]
    exact congrArg (· * _) (Finset.prod_congr rfl fun k hk => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  have view (μ : Law (Unit → Table X)) : (seedAtom fun p : Σ j, ι j => V p.1 p.2).view μ =
      (unif (∀ j i, V j i)).bind fun κ => ((seedAtom (V j)).view μ).map (f fun j i => κ j i) := by
    simp only [Atom.view, seedAtom, ← unifOn_pi, Law.bind_map, Law.map_map]
    rw [← law_equiv (Equiv.piCurry fun j i => V j i).symm, law_bind, unif_bind_update j]
    refine Law.bind_congr _ fun κ => Law.bind_congr _ fun a => congrArg μ.map (funext fun T => ?_)
    have val : (fun p : Σ j, ι j => ((Equiv.piCurry fun j i => V j i).symm (Function.update κ j a) p : Table X)) =
        fun p => Function.update (fun j i => (κ j i : Table X)) j (fun i => a i) p.1 p.2 := funext fun p =>
      congrFun (Function.apply_update (fun j (v : ∀ i, V j i) i => (v i : Table X)) κ j a p.1) p.2
    rw [val, ind]
    exact Prod.ext rfl (Prod.ext rfl (funext fun u => mul_left_comm ..))
  rw [Atom.Indist, Atom.IndistFam, view, view]
  exact Indist.bind _ fun κ => Indist.map_proj h (proj _)

end Pke.BiasedNoise
