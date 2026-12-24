import RankBarrier.Circuits.Building

/-!
# From a circuit over an extension to a circuit over the base field

Let `L = F(β)` have degree `k` over `F`. Every gate of a circuit over `L` is replaced by its `k` coordinates in the basis
`1, β, …, β^(k-1)`. Two values are multiplied as polynomials in `β`, and the result is then reduced to that basis. This
multiplies the size by `O(k²)` and keeps the grades, so it keeps the kind of the circuit.
-/

noncomputable section

namespace RankBarrier

open Module

variable {F L ι T : Type} [Field F] [Field L] [Algebra F L] [AddMonoid ι] [Grades T]

local notation "extend" => AddMonoidAlgebra.mapRingHom ι (algebraMap F L)

namespace Descent

variable {k : ℕ} {β : L} {S S' : Set (T × AddMonoidAlgebra F ι)} {t : T} {y : T × AddMonoidAlgebra L ι}

/-- The coordinates of the graded value `y` are at hand: each is at most one gate away from `S`. -/
def Represents (k : ℕ) (β : L) (S : Set (T × AddMonoidAlgebra F ι)) (y : T × AddMonoidAlgebra L ι) : Prop :=
  ∃ g : Fin k → AddMonoidAlgebra F ι, (∀ i, Derives F 1 S {(y.1, g i)}) ∧ ∑ i, β ^ i.1 • extend (g i) = y.2

theorem Represents.mono (h : Represents k β S y) (sub : S ⊆ S') : Represents k β S' y :=
  h.imp fun _ h => ⟨fun i => (h.1 i).inputs sub, h.2⟩

/-- The `2k` coefficients of a product of two polynomials in `β` take `O(k²)` gates. -/
theorem exists_product {t' t'' : T} {g g' : Fin k → AddMonoidAlgebra F ι} (hg : ∀ i, Derives F 1 S {(t, g i)})
    (hg' : ∀ i, Derives F 1 S {(t', g' i)}) (joins : Grades.Joins t t' t'') (β : L) :
    ∃ h : Fin (2 * k) → AddMonoidAlgebra F ι, Derives F (10 * k ^ 2) S (Set.range fun u => (t'', h u)) ∧
      ∑ u, β ^ u.1 • extend (h u) = (∑ i, β ^ i.1 • extend (g i)) * ∑ i, β ^ i.1 • extend (g' i) := by
  let degree (x : Fin k × Fin k) : Fin (2 * k) := ⟨x.1 + x.2, by omega⟩
  refine ⟨fun u => ∑ x with degree x = u, g x.1 * g' x.2, ?_, ?_⟩
  · refine (Derives.range (s := 5 * k) fun u => (Derives.sum fun x _ => (hg _).mul (hg' _) joins).mono ?_).mono
      (by rw [Fintype.card_fin]; linarith)
    have few : (Finset.univ.filter fun x => degree x = u).card ≤ (Finset.univ : Finset (Fin k)).card :=
      Finset.card_le_card_of_injOn Prod.fst (fun _ _ => by simp) fun x hx x' hx' eq => Prod.ext eq <| by
        simp [degree, Fin.ext_iff] at hx hx'
        omega
    rw [Finset.card_univ, Fintype.card_fin] at few
    have := u.2
    omega
  · rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type',
      ← Finset.sum_fiberwise_of_maps_to fun x _ => Finset.mem_univ (degree x)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← (Finset.mem_filter.1 hx).2, smul_mul_smul_comm, ← pow_add, map_mul]

variable (basis : Submodule.span F (Set.range fun i : Fin k => β ^ i.1) = ⊤)
include basis

/-- The coordinates of `c g` are constant multiples of `g`. -/
theorem exists_coordinates (c : L) :
    ∃ r : Fin k → F, ∀ g : AddMonoidAlgebra F ι, ∑ i, β ^ i.1 • extend (r i • g) = c • extend g := by
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (basis ▸ Submodule.mem_top (x := c))
  refine ⟨r, fun g => ?_⟩
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => AddMonoidAlgebra.ext (Finsupp.ext fun u => ?_)
  change β ^ i.1 * algebraMap F L (r i * g.coeff u) = r i • β ^ i.1 * algebraMap F L (g.coeff u)
  rw [map_mul, Algebra.smul_def]
  ring

/-- A combination over `L` of `2k` polynomials over `F` is reduced to the basis with `O(k²)` gates. -/
theorem exists_reduction {J : Type} [Fintype J] (few : Fintype.card J ≤ 2 * k) (c : J → L) {g : J → AddMonoidAlgebra F ι}
    (hg : ∀ j, Derives F 1 S {(t, g j)}) :
    ∃ S', Derives F (7 * k ^ 2) S S' ∧ Represents k β S' (t, ∑ j, c j • extend (g j)) := by
  choose r hr using fun j => exists_coordinates (ι := ι) basis (c j)
  refine ⟨_, (Derives.range (s := 7 * k) fun i => (Derives.sum (I := .univ) fun j _ => (hg j).smul (r j i)).mono ?_).mono
    (by rw [Fintype.card_fin]; linarith), fun i => ∑ j, r j i • g j,
    fun i => .done (Set.singleton_subset_iff.2 ⟨i, rfl⟩), ?_⟩
  · have := i.2
    rw [Finset.card_univ]
    omega
  · simp only [map_sum, Finset.smul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => hr j _)

/-- One gate over `L` takes `O(k²)` gates over `F`. -/
theorem simulate_gate {values : Set (T × AddMonoidAlgebra L ι)} (gate : OneGate L values y)
    (known : ∀ y ∈ values, Represents k β S y) : ∃ S', Derives F (17 * k ^ 2) S S' ∧ Represents k β S' y := by
  cases gate with
  | zero t => exact ⟨S, .done subset_rfl, 0, fun _ => .zero t, by simp⟩
  | add hf hf' =>
    obtain ⟨g, hg, rfl⟩ := known _ hf
    obtain ⟨g', hg', rfl⟩ := known _ hf'
    obtain ⟨S', derives, sum⟩ := exists_reduction basis (J := Fin k ⊕ Fin k) (by simp [two_mul])
      (Sum.elim (β ^ ·.1) (β ^ ·.1)) (g := Sum.elim g g') (Sum.rec hg hg')
    exact ⟨S', derives.mono (by omega), by rwa [Fintype.sum_sum_type] at sum⟩
  | smul c hf =>
    obtain ⟨g, hg, rfl⟩ := known _ hf
    obtain ⟨S', derives, multiple⟩ := exists_reduction basis (by simp [two_mul]) (fun i : Fin k => c * β ^ i.1) hg
    exact ⟨S', derives.mono (by omega), by simpa only [Finset.smul_sum, mul_smul] using multiple⟩
  | @mul _ _ t _ _ hf hf' joins =>
    obtain ⟨g, hg, rfl⟩ := known _ hf
    obtain ⟨g', hg', rfl⟩ := known _ hf'
    obtain ⟨h, multiply, eq⟩ := exists_product hg hg' joins β
    obtain ⟨S', reduce, product⟩ := exists_reduction basis (Fintype.card_fin _).le (fun u : Fin (2 * k) => β ^ u.1)
      fun u => .done (Set.singleton_subset_iff.2 (Set.mem_range_self (f := fun u => (t, h u)) u))
    exact ⟨S', (multiply.trans reduce).mono (by omega), eq ▸ product⟩

theorem simulate {s : ℕ} {inputs outputs : Set (T × AddMonoidAlgebra L ι)} (h : Derives L s inputs outputs)
    (known : ∀ y ∈ inputs, Represents k β S y) :
    ∃ S', Derives F (s * (17 * k ^ 2)) S S' ∧ ∀ y ∈ outputs, Represents k β S' y := by
  induction h generalizing S with
  | done sub => exact ⟨S, .done subset_rfl, fun y hy => known y (sub hy)⟩
  | gate one _ ih =>
    obtain ⟨S₁, first, new⟩ := simulate_gate basis one known
    obtain ⟨S₂, rest, all⟩ := ih (S := S ∪ S₁) <| Set.forall_mem_insert.2
      ⟨new.mono Set.subset_union_right, fun y hy => (known y hy).mono Set.subset_union_left⟩
    exact ⟨S₂, (first.andThen rest).mono (by linarith), all⟩

end Descent

/-- **Every coordinate of the output of a circuit over `L` has a circuit over `F` that is `O(k²)` times larger,** if the
inputs are polynomials over `F`. -/
theorem Derives.descend [Fintype F] [Fintype L] {s : ℕ} {t : T} {f : AddMonoidAlgebra L ι}
    {S : Set (T × AddMonoidAlgebra F ι)} {inputs : Set (T × AddMonoidAlgebra L ι)} (h : Derives L s inputs {(t, f)})
    (rational : inputs ⊆ Prod.map id extend '' S) (π : L →ₗ[F] F) :
    Derives F (20 * (s + 1) * finrank F L ^ 2) S {(t, AddMonoidAlgebra.map π.toAddMonoidHom f)} := by
  obtain ⟨β, basis⟩ : ∃ β : L, Submodule.span F (Set.range fun i : Fin (finrank F L) => β ^ i.1) = ⊤ :=
    let B := Field.powerBasisOfFiniteOfSeparable F L
    ⟨B.gen, by rw [B.finrank, ← B.coe_basis, B.basis.span_eq]⟩
  obtain ⟨S', derives, known⟩ := Descent.simulate (S := S) basis h fun _ hy => by
    obtain ⟨⟨t, g⟩, hg, rfl⟩ := rational hy
    obtain ⟨r, hr⟩ := Descent.exists_coordinates (ι := ι) basis 1
    exact ⟨fun i => r i • g, fun i => (of_mem hg).smul (r i), (hr g).trans (one_smul _ _)⟩
  obtain ⟨g, hg, rfl⟩ := known _ rfl
  have output : AddMonoidAlgebra.map π.toAddMonoidHom (∑ i, β ^ i.1 • extend (g i)) = ∑ i, π (β ^ i.1) • g i := by
    ext u
    simp [Finsupp.finsetSum_apply, map_sum, mul_comm (β ^ _), ← Algebra.smul_def, mul_comm (π _)]
  rw [output]
  refine (derives.trans (sum fun i _ => (hg i).smul _)).mono ?_
  rw [Finset.card_univ, Fintype.card_fin]
  have pos : 1 ≤ finrank F L := finrank_pos
  linarith [Nat.le_mul_self (finrank F L), Nat.zero_le (s * finrank F L ^ 2)]

end RankBarrier
