import ThreeXors.ThinTables.Tables.BlindTables
import Foundations.Prob.Indist

/-! # Indistinguishability on a public set

Definition 12.46 and parts (a), (c), (d) of Lemma 12.47. The noise is secure only on a public random set of points
(`Atom`): the distinguisher sees the seed, the set, and the entries of a table on the set (`Atom.Indist`). This relation
allows hybrid arguments, fixing independent coins, and adding a fixed table at the cost of one gate per point. -/

open scoped Classical

noncomputable section

namespace Pke.Keys

/-- A public set (Definition 12.46): a random seed, and for each value of the seed the indicator of a set of points. -/
structure Atom (X K : Type) : Type where
  /-- The distribution of the seed. -/
  seed : Law K
  /-- The indicator function of the set. -/
  ind : K → Table X

namespace Atom
variable {X K ι : Type} (A : Atom X K)

/-- What the distinguisher sees of a random family of tables: the seed, the indicator of the set, and the tables with
zeros outside the set. -/
def view (μ : Law (ι → Table X)) : Law (K × Table X × (ι → Table X)) :=
  A.seed.bind fun k => μ.map fun T => (k, A.ind k, fun i => T i * A.ind k)

variable [Finite X] [Finite ι] [Bits K] {s s' : ℕ} {ε δ : ℝ}

/-- Two families of random tables are indistinguishable on the set, given the seed and the set. -/
def IndistFam (s : ℕ) (ε : ℝ) (μ ν : Law (ι → Table X)) : Prop := A.view μ ≈[s, ε] A.view ν

/-- Two random tables are indistinguishable on the set, given the seed and the set. -/
def Indist (s : ℕ) (ε : ℝ) (μ ν : Law (Table X)) : Prop :=
  A.IndistFam s ε (μ.map fun T (_ : Unit) => T) (ν.map fun T (_ : Unit) => T)

variable {A} {μ ν π : Law (Table X)}

theorem Indist.symm (h : A.Indist s ε μ ν) : A.Indist s ε ν μ := Pke.Indist.symm h

/-- Advantages add along a hybrid argument. -/
theorem Indist.trans (h : A.Indist s ε μ ν) (h' : A.Indist s δ ν π) : A.Indist s (ε + δ) μ π := Pke.Indist.trans h h'
theorem Indist.mono (h : A.Indist s ε μ ν) (hs : s' ≤ s) (he : ε ≤ δ) : A.Indist s' δ μ ν := Pke.Indist.mono h hs he
theorem Indist.nonneg (h : A.Indist s ε μ ν) : 0 ≤ ε := Pke.Indist.nonneg h

/-- Indistinguishability is preserved under mixing over coins drawn independently of the seed. -/
theorem IndistFam.bind {Ξ : Type} [Finite Ξ] (ρ : Law Ξ) {f g : Ξ → Law (ι → Table X)}
    (h : ∀ ξ, A.IndistFam s ε (f ξ) (g ξ)) : A.IndistFam s ε (ρ.bind f) (ρ.bind g) := by
  have e (f : Ξ → Law (ι → Table X)) : A.view (ρ.bind f) = ρ.bind fun ξ => A.view (f ξ) :=
    (ρ.bind_comm A.seed fun ξ k => (f ξ).map fun T => (k, A.ind k, fun i => T i * A.ind k)).symm
  unfold IndistFam
  rw [e, e]
  exact Pke.Indist.bind ρ h

/-- It suffices to prove indistinguishability for each fixed value of coins that are independent of the seed. -/
theorem Indist.bind {Ξ : Type} [Finite Ξ] (ρ : Law Ξ) {f g : Ξ → Law (Table X)}
    (h : ∀ ξ, A.Indist s ε (f ξ) (g ξ)) : A.Indist s ε (ρ.bind f) (ρ.bind g) := by
  unfold Indist
  rw [Law.bind_map, Law.bind_map]
  exact IndistFam.bind ρ h

section
variable {Ξ Ω Ω' : Type} [Finite Ξ] [Nonempty Ξ] [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

/-- The same, when the fixed coins are the first of a pair of uniform coins. -/
theorem Indist.law_prod {T : Ξ × Ω → Table X} {T' : Ξ × Ω' → Table X}
    (h : ∀ ξ, A.Indist s ε (law fun ω => T (ξ, ω)) (law fun ω => T' (ξ, ω))) : A.Indist s ε (law T) (law T') := by
  rw [Pke.law_prod T, Pke.law_prod T']
  exact Indist.bind _ h

/-- The same, when the fixed coins are the second of the pair. -/
theorem Indist.law_prod' {T : Ω × Ξ → Table X} {T' : Ω' × Ξ → Table X}
    (h : ∀ ξ, A.Indist s ε (law fun ω => T (ω, ξ)) (law fun ω => T' (ω, ξ))) : A.Indist s ε (law T) (law T') := by
  rw [Pke.law_prod' T, Pke.law_prod' T']
  exact Indist.bind _ h
end

/-- A hybrid argument along a set that grows one element at a time. -/
theorem Indist.chain_univ {κ : Type} [Fintype κ] [DecidableEq κ] {H : Finset κ → Law (Table X)}
    (step : ∀ a U, a ∉ U → A.Indist s ε (H (insert a U)) (H U)) :
    A.Indist s (Fintype.card κ * ε) (H Finset.univ) (H ∅) := by
  simpa [Indist, IndistFam] using Pke.Indist.chain_insert (fun _ => 0)
    (H := fun U => A.view ((H U).map fun T (_ : Unit) => T)) (fun a U ha _ => step a U ha) Finset.univ

/-- A fixed table can be added to both sides at the cost of one gate per point (Lemma 12.47(c)). -/
theorem Indist.add_const [Fintype X] (h : A.Indist s ε μ ν) (R : Table X) (hs : s' + 2 ^ Fintype.card X ≤ s) :
    A.Indist s' ε (μ.map fun T => R + T) (ν.map fun T => R + T) := by
  classical
  let f (p : K × Table X × (Unit → Table X)) : K × Table X × (Unit → Table X) :=
    (p.1, p.2.1, fun i x => R x * p.2.1 x + p.2.2 i x)
  -- The map f adds the part of R on the set to the view. It needs one gate for each point.
  have hf : HasCirc f (2 ^ Fintype.card X) := by
    have last : HasCirc (fun (p : K × Table X × (Unit → Table X)) (i : Unit) x => R x * p.2.1 x + p.2.2 i x)
        (Fintype.card Unit * (Fintype.card (X → F2) * 1)) :=
      HasCirc.pi_const fun i => HasCirc.pi_const fun x =>
        IsProj.op (fun a b => R x * a + b) (f := fun p : K × Table X × (Unit → Table X) => p.2.1 x)
          (g := fun p => p.2.2 i x) (by fun_prop) (by fun_prop)
    exact ((IsProj.id.fst.hasCirc (s := 0)).prodMk ((IsProj.id.snd.fst.hasCirc (s := 0)).prodMk last)).mono (by simp)
  have e (μ : Law (Table X)) : (A.view (μ.map fun T (_ : Unit) => T)).map f =
      A.view ((μ.map fun T => R + T).map fun T (_ : Unit) => T) := by
    simp only [view, Law.bind_map, Law.map_map, f, add_mul]
    rfl
  unfold Indist IndistFam
  rw [← e, ← e]
  exact Pke.Indist.map h hf hs

/-- Lemma 12.47(d): independent tables that are indistinguishable one by one on the same public set are so jointly, with
the sum of the advantages. The proof replaces one table at a time. -/
theorem Indist.pi {Ω Ω' : ι → Type} [Fintype ι] [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)]
    [∀ i, Nonempty (Ω' i)] {T : ∀ i, Ω i → Table X} {T' : ∀ i, Ω' i → Table X} {e : ι → ℝ}
    (h : ∀ i, A.Indist s (e i) (law (T i)) (law (T' i))) :
    A.IndistFam s (∑ i, e i) (law fun (ω : ∀ i, Ω i) i => T i (ω i)) (law fun (ω : ∀ i, Ω' i) i => T' i (ω i)) := by
  classical
  -- The hybrid H U has the tables T at the indices in U, and the tables T' elsewhere.
  let H (U : Finset ι) (p : ∀ i, Ω i × Ω' i) (i : ι) : Table X := if i ∈ U then T i (p i).1 else T' i (p i).2
  -- When the other tables are fixed, their parts on the set are projections of the indicator.
  have one (a : ι) (R : ι → Table X) : A.IndistFam s (e a) (law fun ω => Function.update R a (T a ω))
      (law fun ω => Function.update R a (T' a ω)) := by
    let f (p : K × Table X × (Unit → Table X)) : K × Table X × (ι → Table X) :=
      (p.1, p.2.1, Function.update (fun i x => R i x * p.2.1 x) a (p.2.2 ()))
    have hf : IsProj f := by fun_prop
    have e (μ : Law (Table X)) : (A.view (μ.map fun T (_ : Unit) => T)).map f =
        A.view (μ.map fun T => Function.update R a T) := by
      simp only [view, Law.bind_map, Law.map_map, f]
      refine Law.bind_congr _ fun k => congrArg μ.map (funext fun T => ?_)
      congr 2
      funext i
      by_cases hi : i = a
      · subst hi
        simp
      · simp only [Function.update_of_ne hi]
        rfl
    have := Pke.Indist.map_proj (h a) hf
    rwa [e, e] at this
  -- So two neighboring hybrids are indistinguishable: fix all coins but those of the index a.
  have step (a : ι) (U : Finset ι) (ha : a ∉ U) : A.IndistFam s (e a) (law (H (insert a U))) (law (H U)) := by
    rw [(isPart_update a).law_eq (H (insert a U)), (isPart_update a).law_eq (H U)]
    refine IndistFam.bind _ fun p => ?_
    have e₁ (c : Ω a × Ω' a) : H (insert a U) (Function.update p a c) = Function.update (H U p) a (T a c.1) := by
      funext i
      by_cases hi : i = a
      · subst hi
        simp [H]
      · simp [H, hi]
    have e₂ (c : Ω a × Ω' a) : H U (Function.update p a c) = Function.update (H U p) a (T' a c.2) := by
      funext i
      by_cases hi : i = a
      · subst hi
        simp [H, ha]
      · simp [H, hi]
    simp only [e₁, e₂]
    rw [law_fst fun ω => Function.update (H U p) a (T a ω), law_snd fun ω => Function.update (H U p) a (T' a ω)]
    exact one a _
  -- The two ends of the chain of hybrids are the two families.
  have chain := Pke.Indist.chain_insert (fun _ => 0) (H := fun U => A.view (law (H U)))
    (fun a U ha _ => step a U ha) Finset.univ
  have e₁ : law (H Finset.univ) = law fun (ω : ∀ i, Ω i) i => T i (ω i) := by
    rw [← law_equiv (Equiv.arrowProdEquivProdArrow ι Ω Ω').symm,
      ← law_fst (Ξ := ∀ i, Ω' i) fun (ω : ∀ i, Ω i) i => T i (ω i)]
    exact law_congr fun p => funext fun i => by simp [H]
  have e₂ : law (H ∅) = law fun (ω : ∀ i, Ω' i) i => T' i (ω i) := by
    rw [← law_equiv (Equiv.arrowProdEquivProdArrow ι Ω Ω').symm,
      ← law_snd (Ξ := ∀ i, Ω i) fun (ω : ∀ i, Ω' i) i => T' i (ω i)]
    exact law_congr fun p => funext fun i => by simp [H]
  rwa [e₁, e₂] at chain

end Atom

end Pke.Keys
