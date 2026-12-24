import ThreeXors.Background.Circuits.GaussianEliminationCircuit
import ThreeXors.Compression.Decoding.SpanOfRandomPoints
import ThreeXors.ThinTables.Tables.BlindTables

/-! # Reading a table from a list of points

The linear algebra in the decoder of Theorem 13.8. A table lies in a space `U` of small dimension, and is known at those
points of a short list that lie in a public set. A small circuit expresses other entries as linear combinations of the
known ones. For some list this works, on average over the seeds, at nearly as many points as the public set has
(`exists_reader_mean`), as in Lemma 13.7. -/

open scoped Classical

noncomputable section

namespace Pke.Keys.W

/-- The reader for a list `J` of points. Given the indicator `g` of the public set and a point `x`, it returns
coefficients and a flag. If the flag is set, the coefficients give the entry at `x` of every table in `U`. It succeeds
on the public set, except where the values `ev x` of a basis of `U` are not spanned by those at the known points. -/
theorem exists_reader_of_list {X : Type} [Fintype X] (U : Submodule F2 (Table X)) {d : ℕ}
    (hd : Module.finrank F2 U ≤ d) :
    ∃ ev : (X → F2) → Fin (Module.finrank F2 U) → F2, ∀ {M : ℕ} (J : Fin M → X → F2),
      ∃ read : Table X → (X → F2) → (Fin M → F2) × F2,
        (∀ g x, (read g x).2 = 1 → ∀ T ∈ U, T x = ∑ j, (read g x).1 j * (T (J j) * g (J j))) ∧
        (∀ g : Table X, ((unif (X → F2)).pr fun x => g x = 1) - ((unif (X → F2)).pr fun x =>
          (fun l => ev x l * g x) ∉ Submodule.span F2 (Set.range fun j l => ev (J j) l * g (J j))) ≤
            (unif (X → F2)).pr fun x => (read g x).2 = 1) ∧
        HasCirc read ((M + d + 1) ^ 5 + 2 ^ Fintype.card X * (4 * (M * d) + 2 * d)) := by
  classical
  -- A point `x` stands for the vector `ev x` of the values of a basis of `U`.
  let b := Module.finBasis F2 U
  let ev (x : X → F2) (l : Fin (Module.finrank F2 U)) : F2 := (b l : Table X) x
  refine ⟨ev, fun {M} J => ?_⟩
  -- The reader solves for `ev x` in terms of the vectors `v` of the known points, and checks the solution.
  obtain ⟨S, hS, solve⟩ := exists_solver (Fin M) (Fin (Module.finrank F2 U))
  let v (g : Table X) (j : Fin M) (l : Fin (Module.finrank F2 U)) : F2 := ev (J j) l * g (J j)
  refine ⟨fun g x => (fun j => ∑ l, ev x l * S (v g) l j,
    if ev x = ∑ j, (∑ l, ev x l * S (v g) l j) • v g j then 1 else 0), fun g x h T hT => ?_, fun g => ?_, ?_⟩
  -- A relation that holds for the basis holds for every table in `U`.
  · have h' : ev x = ∑ j, (∑ l, ev x l * S (v g) l j) • v g j := by
      by_contra ne
      simp [ne] at h
    have expand (y : X → F2) : T y = ∑ l, b.repr ⟨T, hT⟩ l * ev y l := by
      simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using
        (congrFun (congrArg Subtype.val (b.sum_repr ⟨T, hT⟩)) y).symm
    obtain ⟨c, hc⟩ : ∃ c, c = fun j => ∑ l, ev x l * S (v g) l j := ⟨_, rfl⟩
    simp only [← congrFun hc] at h' ⊢
    simp only [expand (J _), Finset.sum_mul, Finset.mul_sum]
    rw [expand x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [congrFun h' l, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul, v]; ring
  -- The solver succeeds whenever there is a solution.
  · have := (Law.pr_mono (unif (X → F2)) (E := fun x => g x = 1) fun x hx => ?_).trans (Law.pr_or_le _
      (fun x => (if ev x = ∑ j, (∑ l, ev x l * S (v g) l j) • v g j then (1 : F2) else 0) = 1)
      fun x => (fun l => ev x l * g x) ∉ Submodule.span F2 (Set.range fun j l => ev (J j) l * g (J j)))
    · linarith
    · refine or_iff_not_imp_right.2 fun mem => ite_eq_left (solve _ _ ?_)
      simpa [hx] using mem
  -- The solver runs once, and each point then takes a product of a matrix and a vector, and the check.
  · have hv : IsProj v := by fun_prop
    have each (x : X → F2) : HasCirc (fun p : Table X × (Fin (Module.finrank F2 U) → Fin M → F2) =>
        (fun j => ∑ l, ev x l * p.2 l j, if ev x = ∑ j, (∑ l, ev x l * p.2 l j) • v p.1 j then (1 : F2) else 0))
        (4 * (M * d) + 2 * d) := by
      have coef (j : Fin M) := HasCirc.sum (s := 0) Finset.univ fun l _ => IsProj.hasCirc
        (f := fun p : Table X × (Fin (Module.finrank F2 U) → Fin M → F2) => ev x l * p.2 l j) (by fun_prop)
      refine ((HasCirc.pi_const coef).prodMk (((IsProj.const (ev x)).hasCirc (s := 0)).eqTest (HasCirc.sum Finset.univ
        fun j _ => (coef j).smul (IsProj.hasCirc (s := 0) (by fun_prop))))).mono ?_
      have := Nat.mul_le_mul_left M hd
      simp only [Finset.card_univ, Fintype.card_fin, len_F2, len_fun, mul_one, zero_add, add_zero, mul_add]
      omega
    refine ((hS.comp_proj hv).share (HasCirc.pi_const each)).mono ?_
    simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card]
    gcongr

/-- Some list of `M ≥ D d` points has a reader whose rate of success, averaged over the seeds, is at least the density
of the public set minus 1/D. -/
theorem exists_reader_mean {X K : Type} [Fintype X] [Finite K] (U : Submodule F2 (Table X)) (μ : Law K)
    (ind : K → Table X) {D d M : ℕ} (hD : 0 < D) (hd : Module.finrank F2 U ≤ d) (hM : D * d ≤ M) (pos : 0 < M) :
    ∃ (J : Fin M → X → F2) (read : Table X → (X → F2) → (Fin M → F2) × F2),
      (∀ g x, (read g x).2 = 1 → ∀ T ∈ U, T x = ∑ j, (read g x).1 j * (T (J j) * g (J j))) ∧
      ((μ.ex fun k => (unif (X → F2)).pr fun x => ind k x = 1) - 1 / D ≤
        μ.ex fun k => (unif (X → F2)).pr fun x => (read (ind k) x).2 = 1) ∧
      HasCirc read ((M + d + 1) ^ 5 + 2 ^ Fintype.card X * (4 * (M * d) + 2 * d)) := by
  classical
  obtain ⟨ev, h⟩ := exists_reader_of_list U hd
  obtain ⟨J, hJ⟩ := exists_spanning_list_mean μ (fun k x l => ev x l * ind k x) hD (by rwa [Module.finrank_fin_fun])
    hM pos
  obtain ⟨read, sound, often, small⟩ := h J
  exact ⟨J, read, sound, (sub_le_sub_left hJ _).trans ((μ.ex_sub ..).ge.trans (μ.ex_mono fun k => often _)), small⟩

end Pke.Keys.W
