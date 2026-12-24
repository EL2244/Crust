import TwoRelators.Encoding.Words
import TwoRelators.Groups.Amalgams

/-!
# A solution of the commutation relations in which `w ≠ 1` fails the test (Lemma 4.2)

We enlarge `Q'` until `V_w` is a central element of infinite order, and further until each `fᵢ` is the commutator of elements
of orders 2 and 3. This group goes into one coordinate of a wreath product with `ℤ/6`, where `A₀` and `B₀` move it to others.
-/

namespace TwoRelators

open Function Subgroup Monoid Monoid.Coprod

variable {G H : Type} [Group G] [Group H] {k : ℕ} {R : List (Word k)} {w : Word k}

/-- The words `f₁, …, f_{d-2}` define an embedding of `Q'`. -/
def EmbedsProduct (R : List (Word k)) (f : Fin (k + 3) → G) : Prop :=
  ∃ ι : Product R →* G, Injective ι ∧ ι ∘ productGenerators R = generators f

theorem EmbedsProduct.map {f : Fin (k + 3) → G} {φ : G →* H} (hφ : Injective φ) :
    EmbedsProduct R f → EmbedsProduct R (φ ∘ f)
  | ⟨ι, hι, e⟩ => ⟨φ.comp ι, hφ.comp hι, congrArg (φ ∘ ·) e⟩

/-- The elements `f₁, …, f_d` show that `w ≠ 1`: the test word is central, and independent of each of them. -/
structure Detects (R : List (Word k)) (w : Word k) (f : Fin (k + 3) → G) : Prop where
  embeds : EmbedsProduct R f
  central : testWord w f ∈ center G
  rankTwo : ∀ i, HasRankTwo (f i) (testWord w f)

/-- The element `x = [w, f_{d-1}]` has infinite order in `Q' ∗ ⟨f_{d-1}⟩`. Add a central letter `c`, and a stable letter
`f_d` that conjugates `x` to `x c`. Then `V_w = c`. -/
theorem exists_detects (hw : w ∉ Complexity.wordProblem R) :
    ∃ (N : Type) (_ : Group N) (f : Fin (k + 3) → N), Detects R w f := by
  let one : Multiplicative ℤ := .ofAdd 1
  have hone : ¬IsOfFinOrder one := not_isOfFinOrder_ofAdd one_ne_zero
  obtain ⟨x, hx⟩ : ∃ x : Product R ∗ Multiplicative ℤ,
    x = comm (inl (FreeGroup.evalWord (original (productGenerators R)) w)) (inr one) := ⟨_, rfl⟩
  have infinite : ¬IsOfFinOrder x := hx ▸ not_isOfFinOrder_comm (mt evalWord_original_eq_one.1 hw) (by decide)
  have central : ((1, one) : (Product R ∗ Multiplicative ℤ) × Multiplicative ℤ) ∈ center _ :=
    mem_center_iff.2 fun g => Prod.ext (by simp) (mul_comm _ _)
  obtain ⟨N, _, φ, s, hφ, relation, hc, hs⟩ := exists_stableLetter (y := (x, one)) central (.prod infinite hone)
    (.of_quotient (mem_center_iff.1 central _) (not_isOfFinOrder_pair _ one_ne_zero) (.fst _ _) rfl infinite)
  let ψ := φ.comp (.inl _ _)
  let f : Fin (k + 3) → N := Fin.snoc (Fin.snoc (ψ.comp inl ∘ productGenerators R) (ψ (inr one))) s
  have first : generators f = ψ.comp inl ∘ productGenerators R := funext fun i => by simp [generators, f]
  have test : testWord w f = φ (1, one) := calc
    _ = comm (ψ x) s := by
      simp only [testWord, first, hx, map_comm, FreeGroup.map_evalWord, map_original]
      simp only [f, Fin.snoc_castSucc, Fin.snoc_last]
      rfl
    _ = φ ((x, 1)⁻¹ * (x, one)) := by rw [map_mul, map_inv, ← relation]; rfl
    _ = _ := by simp
  refine ⟨N, _, f, ⟨_, fun p q h => ?_, first.symm⟩, test ▸ hc, fun i => ?_⟩
  · exact inl_injective (congrArg Prod.fst (hφ h))
  · have rankTwo {g} (hg : ¬IsOfFinOrder g) : HasRankTwo (ψ g) (φ (1, one)) := (HasRankTwo.prod hg hone).map hφ
    rw [test]
    refine i.lastCases ?_ (Fin.lastCases ?_ fun i => ?_) <;>
      simp only [f, Fin.snoc_castSucc, Fin.snoc_last, comp_apply, MonoidHom.comp_apply]
    · exact hs
    · exact rankTwo (mt inr_injective.isOfFinOrder_iff.1 hone)
    · exact rankTwo (mt inl_injective.isOfFinOrder_iff.1 (not_isOfFinOrder_productGenerators i))

/-- `x` is a commutator `[α, β]` with `α² = β³ = 1`. -/
def IsTwoThreeCommutator (x : G) : Prop := ∃ α β : G, α ^ 2 = 1 ∧ β ^ 3 = 1 ∧ comm α β = x

theorem IsTwoThreeCommutator.map {x : G} (φ : G →* H) : IsTwoThreeCommutator x → IsTwoThreeCommutator (φ x)
  | ⟨α, β, hα, hβ, e⟩ => ⟨φ α, φ β, by rw [← map_pow, hα, map_one], by rw [← map_pow, hβ, map_one], by rw [← map_comm, e]⟩

/-- Any one element can be made such a commutator, by gluing on `(ℤ/2 ∗ ℤ/3) × ⟨c⟩` along `⟨x, c⟩`. -/
theorem exists_twoThreeCommutator {x c : G} (hc : c ∈ center G) (hx : HasRankTwo x c) :
    ∃ (E : Type) (_ : Group E) (φ : G →* E), Injective φ ∧ φ c ∈ center E ∧ IsTwoThreeCommutator (φ x) := by
  obtain ⟨y, hy, infinite⟩ : ∃ y : Multiplicative (ZMod 2) ∗ Multiplicative (ZMod 3),
      IsTwoThreeCommutator y ∧ ¬IsOfFinOrder y :=
    ⟨_, ⟨inl (.ofAdd 1), inr (.ofAdd 1), by rw [← map_pow]; exact map_one _, by rw [← map_pow]; exact map_one _, rfl⟩,
      not_isOfFinOrder_comm (by decide) (by decide)⟩
  obtain ⟨E, _, φ, ψ, hφ, glued, -, central⟩ := hx.exists_amalgam (.prod infinite (not_isOfFinOrder_ofAdd one_ne_zero))
  exact ⟨E, _, φ, hφ, central hc (mem_center_iff.2 fun g => Prod.ext (by simp) (mul_comm _ _)),
    glued ▸ hy.map (ψ.comp (.inl _ _))⟩

/-- The group `N` of Lemma 4.2. -/
theorem exists_detects_commutators (hw : w ∉ Complexity.wordProblem R) :
    ∃ (N : Type) (_ : Group N) (f : Fin (k + 3) → N), Detects R w f ∧ ∀ i, IsTwoThreeCommutator (f i) := by
  suffices ∀ l : List (Fin (k + 3)), ∃ (N : Type) (_ : Group N) (f : Fin (k + 3) → N),
    Detects R w f ∧ ∀ i ∈ l, IsTwoThreeCommutator (f i) by simpa using this (List.finRange _)
  intro l
  induction l with
  | nil => simpa using exists_detects hw
  | cons i l ih =>
    obtain ⟨N, _, f, hf, done⟩ := ih
    obtain ⟨E, _, φ, hφ, central, new⟩ := exists_twoThreeCommutator hf.central (hf.rankTwo i)
    refine ⟨E, _, φ ∘ f, ⟨hf.embeds.map hφ, ?_, ?_⟩, List.forall_mem_cons.2 ⟨new, fun j hj => (done j hj).map φ⟩⟩ <;>
      rw [testWord_comp]
    exacts [central, fun j => (hf.rankTwo j).map hφ]

/-- **Lemma 4.2.** If `w ≠ 1` in `Q`, the relations have a solution in `N ≀ ℤ/6` that detects it. The group `ℤ/6` is written
multiplicatively, so the coordinate `0` is `1` here. The generator of part (b) is the residue 5. -/
theorem exists_solution_wreath (hw : w ∉ Complexity.wordProblem R) :
    let S := Multiplicative (ZMod 6)
    ∃ (N : Type) (_ : Group N) (ι : Product R →* N) (c : N) (x : Letters k (WreathProduct N S S)),
      Injective ι ∧ c ∈ center N ∧ ¬IsOfFinOrder c ∧
      (x.Satisfy R ∧ (∀ i, x.A i ^ 2 = 1) ∧ ∀ i, x.B i ^ 3 = 1) ∧
      x.B 0 * x.A 0 = .inr (.ofAdd 5) ∧
      testWord w x.f = coordinate S 1 c ∧
      ∀ i, generators x.f i = coordinate S 1 (ι (productGenerators R i)) := by
  intro S
  obtain ⟨N, _, f, hf, commutators⟩ := exists_detects_commutators hw
  choose α β square cube commutator using commutators
  obtain ⟨ι, hι, e⟩ := hf.embeds
  let base : N →* WreathProduct N S S := coordinate S 1
  let top : S →* WreathProduct N S S := SemidirectProduct.inr
  let α₀ : S := .ofAdd 3
  let β₀ : S := .ofAdd 2
  let x : Letters k (WreathProduct N S S) := ⟨Fin.cons (top α₀) (base ∘ α), Fin.cons (top β₀) (base ∘ β)⟩
  have xf : x.f = base ∘ f := funext fun i => by simp [Letters.f, x, ← commutator]
  refine ⟨N, _, ι, testWord w f, x, hι, hf.central, (hf.rankTwo 0).symm.left,
    ⟨x.satisfy_iff.2 ⟨?_, ?_⟩, Fin.cases ?_ fun i => ?_, Fin.cases ?_ fun i => ?_⟩, (map_mul top β₀ α₀).symm,
    by rw [xf, testWord_comp], fun i => by rw [xf, generators_comp, ← e]; rfl⟩
  · -- The relations (4.1) hold because different coordinates commute.
    intro i j y hy z hz g hg
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (show y ∈ [1, β i].map base by simpa [x] using hy)
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 (show z ∈ [1, α j].map base by simpa [x] using hz)
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (show g ∈ [α₀, β₀, β₀ * α₀].map top by simpa [x] using hg)
    have moves : s • (1 : S) ≠ 1 := (by decide : ∀ s ∈ ([3, 2, 2 + 3] : List (ZMod 6)), s + 0 ≠ 0) s hs
    simpa [x] using commute_coordinate moves (α i ^ᶜ y) (β j ^ᶜ z)
  · -- The relations (4.2) hold because the relators are trivial in `N`.
    have commute : Commute (x.A 0) (x.B 0) := (Commute.all α₀ β₀).map top
    simp only [xf, generators_comp, ← e, productRelators_comp, List.forall_mem_cons, List.forall_mem_map]
    exact ⟨by simpa using commute, fun r hr => by simpa [productRelators_hold r hr] using commute⟩
  · simp [x, ← map_pow, show α₀ ^ 2 = 1 by decide]
  · simp [x, ← map_pow, square]
  · simp [x, ← map_pow, show β₀ ^ 3 = 1 by decide]
  · simp [x, ← map_pow, cube]

/-- What Lemma 4.3 uses of Lemma 4.2. Its parts (b) and (c) serve to make the product of six conjugates of `V_w` central. -/
structure Letters.IsSolution (x : Letters k G) (R : List (Word k)) (w : Word k) : Prop where
  satisfy : x.Satisfy R
  square : ∀ i, x.A i ^ 2 = 1
  cube : ∀ i, x.B i ^ 3 = 1
  embeds : EmbedsProduct R x.f
  central : x.sixConjugates w ∈ center G
  infinite : ¬IsOfFinOrder (x.sixConjugates w)

theorem exists_solution (hw : w ∉ Complexity.wordProblem R) :
    ∃ (M : Type) (_ : Group M) (x : Letters k M), x.IsSolution R w := by
  obtain ⟨N, _, ι, c, x, hι, central, infinite, ⟨satisfy, square, cube⟩, generator, test, embeds⟩ := exists_solution_wreath hw
  have spread : x.sixConjugates w ∈ center _ ∧ ¬IsOfFinOrder (x.sixConjugates w) := by
    have powers (j : ℕ) : ((x.B 0 * x.A 0) ^ j).right = .ofAdd 5 ^ j := generator ▸ map_pow SemidirectProduct.rightHom _ j
    rw [Letters.sixConjugates, test]
    refine conjProduct_coordinate central infinite ?_ ?_
    · simp only [List.mem_map, exists_exists_and_eq_and, powers]
      exact (by decide : ∀ ω : ZMod 6, ∃ j ∈ List.range 6, j • 5 + ω = 0)
    · simp only [List.pairwise_map, powers]
      exact (by decide : ∀ ω : ZMod 6, (List.range 6).Pairwise fun i j => i • 5 + ω = 0 → j • 5 + ω ≠ 0)
  exact ⟨_, _, x, satisfy, square, cube, ⟨(coordinate _ 1).comp ι, (coordinate_injective _).comp hι,
    funext fun i => (embeds i).symm⟩, spread.1, spread.2⟩

end TwoRelators
