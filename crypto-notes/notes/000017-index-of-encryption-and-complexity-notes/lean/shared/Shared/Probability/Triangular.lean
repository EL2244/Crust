import Shared.Probability.Part

/-! # Triangular maps of independent coins -/

noncomputable section

variable {Ω Ω' Ξ ι : Type*} [Finite ι] {K K' A : ι → Type*} [∀ i, Finite (K i)] [∀ i, Nonempty (K i)]
  [∀ i, Finite (K' i)] [∀ i, Nonempty (K' i)]

/-- Hybrid argument for a single test `φ`. Entry `i` of `P` is determined by coin `i` and the coins of smaller
rank. With those coins fixed, and for arbitrary values of the other entries, `φ` distinguishes this entry
from `Y i` with advantage `e i`. The entries are exchanged starting from the last one. -/
theorem abs_ex_triangular_sub_le [Fintype ι] [DecidableEq ι] (rk : ι → ℕ) {P : (∀ i, K i) → ∀ i, A i}
    {Y : ∀ i, K' i → A i} {e : ι → ℝ} (φ : (∀ i, A i) → ℝ)
    (hdep : ∀ i k k', k i = k' i → (∀ j, rk j < rk i → k j = k' j) → P k i = P k' i)
    (h : ∀ i k w, |((law fun c => P (Function.update k i c) i).ex fun a => φ (Function.update w i a)) -
      (law (Y i)).ex fun a => φ (Function.update w i a)| ≤ e i) :
    |(law P).ex φ - (law fun (k : ∀ i, K' i) i => Y i (k i)).ex φ| ≤ ∑ i, e i := by
  let W (U : Finset ι) (k : ∀ i, K i) (k' : ∀ i, K' i) : ∀ i, A i := fun i => if i ∈ U then P k i else Y i (k' i)
  let H (U : Finset ι) : Law (∀ i, A i) := (unif (∀ i, K i)).bind fun k => law (W U k)
  have step (a : ι) (U : Finset ι) (ha : a ∉ U) (hmax : ∀ j ∈ U, rk j ≤ rk a) :
      |(H (insert a U)).ex φ - (H U).ex φ| ≤ e a := by
    have real (k k' c) : W (insert a U) (Function.update k a c) k' =
        Function.update (W U k k') a (P (Function.update k a c) a) := by
      funext j
      by_cases hj : j = a
      · subst hj; simp [W]
      · by_cases hU : j ∈ U
        · simp only [W, Finset.mem_insert, hU, or_true, ite_true, Function.update_of_ne hj]
          exact hdep j _ _ (Function.update_of_ne hj ..) fun l hl =>
            Function.update_of_ne (by rintro rfl; exact absurd (hmax j hU) (by omega)) ..
        · simp [W, hj, hU]
    have ideal (k k' c) : W U k (Function.update k' a c) = Function.update (W U k k') a (Y a c) := by
      funext j
      by_cases hj : j = a
      · subst hj; simp [W, ha]
      · simp [W, hj]
    have e1 : H (insert a U) = (unif _).bind fun k => (unif _).bind fun k' =>
        (law fun c => P (Function.update k a c) a).map (Function.update (W U k k') a) := by
      rw [show H (insert a U) = _ from unif_bind_update a _]
      refine Law.bind_congr _ fun k => ?_
      simp only [law, Law.map, real]
      exact Law.bind_comm ..
    have e2 : H U = (unif _).bind fun k => (unif _).bind fun k' =>
        (law (Y a)).map (Function.update (W U k k') a) := by
      refine Law.bind_congr _ fun k => ?_
      rw [show law (W U k) = _ from unif_bind_update a _]
      simp only [ideal]
      rfl
    rw [e1, e2]
    exact Law.abs_ex_sub_le_const _ fun k => Law.abs_ex_sub_le_const _ fun k' => h a k _
  have all (U : Finset ι) : |(H U).ex φ - (H ∅).ex φ| ≤ ∑ i ∈ U, e i := by
    induction U using Finset.induction_on_max_value rk with
    | empty => simp
    | insert a U ha hmax ih =>
      exact (abs_sub_le _ _ _).trans ((add_le_add (step a U ha hmax) ih).trans_eq (Finset.sum_insert ha).symm)
  have := all Finset.univ
  simp only [H, W, Finset.mem_univ, ite_true, Finset.notMem_empty, ite_false, law_const, Law.bind_const] at this
  exact this

/-- The law of a triangular map, in which entry `i` is determined by coin `i` and the coins of smaller rank
and is distributed as `Y i` once the latter are fixed. -/
theorem law_triangular [DecidableEq ι] (rk : ι → ℕ) {P : (∀ i, K i) → ∀ i, A i} {Y : ∀ i, K' i → A i}
    (hdep : ∀ i k k', k i = k' i → (∀ j, rk j < rk i → k j = k' j) → P k i = P k' i)
    (h : ∀ i k, (law fun c => P (Function.update k i c) i) = law (Y i)) :
    law P = law fun (k : ∀ i, K' i) i => Y i (k i) := by
  have := Fintype.ofFinite ι
  refine Law.ext' fun φ => sub_eq_zero.1 (abs_nonpos_iff.1 ?_)
  simpa using abs_ex_triangular_sub_le rk (e := 0) φ hdep fun i k w => by simp [h]

omit [Finite ι] [∀ i, Finite (K i)] [∀ i, Nonempty (K i)] in
/-- The map given by a triangular family of injections is itself injective. -/
theorem injective_triangular (rk : ι → ℕ) {P : (∀ i, K i) → ∀ i, K i → A i}
    (hdep : ∀ i k k', (∀ j, rk j < rk i → k j = k' j) → P k i = P k' i) (h : ∀ k i, Function.Injective (P k i)) :
    Function.Injective fun (k : ∀ i, K i) i => P k i (k i) := by
  refine fun k k' e => funext fun i => ?_
  induction hn : rk i using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    have e' : P k i (k i) = P k' i (k' i) := congrFun e i
    rw [hdep i k k' fun j hj => ih _ (hn ▸ hj) j rfl] at e'
    exact h k' i e'

omit [∀ i, Nonempty (K i)] in
theorem bijective_triangular_add [∀ i, AddGroup (K i)] (rk : ι → ℕ) {g : (∀ i, K i) → ∀ i, K i}
    (hdep : ∀ i k k', (∀ j, rk j < rk i → k j = k' j) → g k i = g k' i) :
    Function.Bijective fun k : ∀ i, K i => k + g k :=
  Finite.injective_iff_bijective.1 (injective_triangular rk (P := fun k i c => c + g k i)
    (fun i k k' h => by rw [hdep i k k' h]) fun _ _ => add_left_injective _)
/-- Additive case: if each entry is a new coin plus a function of coins of smaller rank, the result is uniform. -/
theorem law_triangular_add [∀ i, AddGroup (K i)] (rk : ι → ℕ) {g : (∀ i, K i) → ∀ i, K i}
    (hdep : ∀ i k k', (∀ j, rk j < rk i → k j = k' j) → g k i = g k' i) :
    (law fun k : ∀ i, K i => k + g k) = unif (∀ i, K i) :=
  law_bijective (bijective_triangular_add rk hdep)

/-- Independent coordinates: if the laws agree in each coordinate, then the joint laws agree. -/
theorem law_pi_congr {X : ∀ i, K i → A i} {Y : ∀ i, K' i → A i} (h : ∀ i, law (X i) = law (Y i)) :
    (law fun (k : ∀ i, K i) i => X i (k i)) = law fun (k : ∀ i, K' i) i => Y i (k i) := by
  classical
  exact law_triangular (fun _ => 0) (fun i k k' h _ => by simp [h]) fun i k => by simpa using h i
theorem law_pi_unif {X : ∀ i, K i → K' i} (h : ∀ i, law (X i) = unif (K' i)) :
    (law fun (k : ∀ i, K i) i => X i (k i)) = unif (∀ i, K' i) :=
  law_pi_congr (Y := fun _ k => k) h

/-- Independent uniform coordinates, each computed from two coins, form a uniform family. -/
theorem law_pi_pair_unif [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ]
    {X : ι → Ω × Ω' → Ξ} (h : ∀ i, law (X i) = unif Ξ) :
    (law fun (q : (ι → Ω) × (ι → Ω')) i => X i (q.1 i, q.2 i)) = unif (ι → Ξ) :=
  (law_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => Ω) fun _ => Ω').symm fun q i => X i (q i)).trans
    (law_pi_unif h)

/-- Selecting rows and columns of a uniform table by injections gives a uniform table. -/
theorem law_restrict₂ {M M' I I' : Type*} [Finite M] [Finite M'] [Finite I] [Finite I'] [Finite Ω] [Nonempty Ω]
    {e : M → M'} {r : I → I'} (he : Function.Injective e) (hr : Function.Injective r) :
    (law fun (A : M' → I' → Ω) m i => A (e m) (r i)) = unif (M → I → Ω) :=
  (law_comp (law_restrict he) fun (B : M → I' → Ω) m i => B m (r i)).trans (law_pi_unif fun _ => law_restrict hr)

/-- Submatrices of a uniform matrix are uniformly distributed. -/
theorem law_submatrix {m n m' n' : Type*} [Finite Ω] [Inhabited Ω] [Finite m] [Finite n] [Finite m'] [Finite n']
    {r : m' → m} {c : n' → n} (hr : Function.Injective r) (hc : Function.Injective c) :
    (law fun A : Matrix m n Ω => A.submatrix r c) = unif (Matrix m' n' Ω) := law_restrict₂ hr hc

/-- For a family of pairs, a uniform function of the first components and a uniform function of the second
components are jointly uniform. -/
theorem law_family_pair {A B A' B' : Type*} [Finite A] [Nonempty A] [Finite B] [Nonempty B] [Finite A'] [Nonempty A']
    [Finite B'] [Nonempty B'] {φ : (ι → A) → A'} {ψ : (ι → B) → B'} (hφ : law φ = unif A') (hψ : law ψ = unif B') :
    (law fun f : ι → A × B => (φ fun i => (f i).1, ψ fun i => (f i).2)) = unif (A' × B') :=
  (law_equiv (Equiv.arrowProdEquivProdArrow ι (fun _ => A) fun _ => B) fun p => (φ p.1, ψ p.2)).trans
    (law_pair_unif hφ fun _ => hψ)

/-- For a family of tuples, uniform functions of the separate coordinates are jointly uniform. -/
theorem law_family_pi {J : Type*} [Finite J] {A A' : J → Type*} [∀ j, Finite (A j)] [∀ j, Nonempty (A j)]
    [∀ j, Finite (A' j)] [∀ j, Nonempty (A' j)] {φ : ∀ j, (ι → A j) → A' j} (h : ∀ j, law (φ j) = unif (A' j)) :
    (law fun (f : ι → ∀ j, A j) j => φ j fun i => f i j) = unif (∀ j, A' j) :=
  (law_equiv (Equiv.piComm fun (_ : ι) j => A j) fun g j => φ j (g j)).trans (law_pi_unif h)
