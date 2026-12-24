import Mathlib
import ThreeXors.Compression.Noise.CircuitsForNoiseVector
import ThreeXors.Compression.NoiseSystem.CommonZerosOfSeed
import ThreeXors.ThinTables.Tables.ScalingAndMixing
import Foundations.Bits.DegreeSmul
import Foundations.Notions.Encryption
import Foundations.Notions.Kdm
import Foundations.Program.Closure

/-! # The view as a function of the revealed tables (Lemma 27.7(a), (b))

In invariance under shifts, the distinguisher sees the aggregates, the given tables and, at the common zeros, the noise
vector with or without a shift. This file writes that view as a function `viewOf` of a *display*, a family of tables
indexed like the revealed tables, and a *free part*. For a fixed free part the function has a small circuit. Invariance
follows if the two views are indistinguishable for a uniform display and free part (`shifts_of_viewOf`). -/

noncomputable section

namespace Pke.IndependentFactors.Shift

open Pke.Keys BiasedNoise BiasedNoise.Chart Classical

variable {X G ι : Type} (A B : Chart X G)

variable (ι) in
/-- Indices for a display. In order: the aggregates, the given tables, the shifts, the tables H'_g and q', and the main
cofactors p. -/
abbrev Listed : Type := ι ⊕ Draw A B ⊕ Option B.Lane ⊕ G ⊕ B.Lane × Bool ⊕ A.Lane

variable (ι) in
/-- What the distinguisher sees: the aggregates, the given tables and a vector of tables. -/
abbrev View : Type := (ι → Table X) × Tables A B × (Option B.Lane → Table X)

/-- A free part: the summand in the space S of each hidden table f_g, and the tables t'. It is what absorbs the unknown
summands of the identities. -/
abbrev Free : Type := (G → A.S) × ∀ l, B.B l

/-- The space of each table of a display. The table of the special frame `g₀` is not drawn, and gets the zero space. -/
noncomputable def listedSpace (V : ι → Keys.Sub X) (g₀ : G) : Listed ι A B → Keys.Sub X
  | .inl l => V l
  | .inr (.inl j) => if j = .inl g₀ then ⊥ else A.space B j
  | .inr (.inr (.inl o)) => o.elim A.P B.C
  | .inr (.inr (.inr (.inl g))) => B.H g
  | .inr (.inr (.inr (.inr (.inl x)))) => B.Q x.1 x.2
  | .inr (.inr (.inr (.inr (.inr l)))) => A.L l

variable {A B}

/-- The hidden tables, assembled from a free part and a display. -/
def others (f : Free A B) (u : Listed ι A B → Table X) : Tables B A
  | .inl g => f.1 g + u (.inr (.inr (.inr (.inl g))))
  | .inr (.inl l) => f.2 l
  | .inr (.inr (.inl x)) => u (.inr (.inr (.inr (.inr (.inl x)))))
  | .inr (.inr (.inr l)) => u (.inr (.inr (.inr (.inr (.inr l)))))

/-- The shift vector of a display. Its first component is multiplied by `m₀`. -/
def shiftOf (m₀ : Table X) (u : Listed ι A B → Table X) : Option B.Lane → Table X
  | none => m₀ * u (.inr (.inr (.inl none)))
  | some l => u (.inr (.inr (.inl (some l))))

variable [Fintype ι]

/-- Sets the vector to 0 away from the common zeros of the aggregates. -/
def onZeros (v : View ι A B) : View ι A B := (v.1, v.2.1, fun o => zeros v.1 * v.2.2 o)

variable [Fintype G]

/-- The view for a free part and a display, with `β` times the shift added to the noise vector. -/
noncomputable def viewOf (g₀ : G) (m₀ : Table X) (β : F2) (f : Free A B) (u : Listed ι A B → Table X) : View ι A B :=
  onZeros (fun i => u (.inl i), Tables.withFrame (fun j => u (.inr (.inl j))) g₀ m₀, fun o =>
    N (Tables.withFrame (fun j => u (.inr (.inl j))) g₀ m₀) (others f u) o + β • shiftOf m₀ u o)

variable [Fintype X]

theorem hasCirc_onZeros {Z : ℕ} (n : 2 ^ Fintype.card X ≤ Z) (few : Fintype.card (Listed ι A B) ≤ Z) :
    HasCirc (onZeros : View ι A B → _) (2 * Z ^ 2) := by
  have mul : HasCirc (fun p : View ι A B × Table X => ((p.1.1, p.1.2.1, fun o => p.2 * p.1.2.2 o) : View ι A B))
      (0 + (0 + Fintype.card (Option B.Lane) * (Fintype.card (X → F2) * 1))) :=
    (IsProj.hasCirc (by fun_prop)).prodMk ((IsProj.hasCirc (by fun_prop)).prodMk
      (.pi_const fun o => .pi_const fun x => IsProj.op (· * ·) (f := fun p : View ι A B × Table X => p.2 x)
        (g := fun p => p.1.2.2 o x) (by fun_prop) (by fun_prop)))
  refine ((hasCirc_zeros.comp_proj IsProj.id.fst).share mul).mono ?_
  simp only [Fintype.card_sum] at few
  have := Nat.mul_le_mul n (show Fintype.card ι ≤ Z by omega)
  have := Nat.mul_le_mul (show Fintype.card (Option B.Lane) ≤ Z by omega) n
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, mul_one, sq]
  omega

/-- Lemma 27.7(b): for a fixed free part, a small circuit computes the view from the display. -/
theorem hasCirc_viewOf {Z : ℕ} (n : 2 ^ Fintype.card X ≤ Z) (few : Fintype.card (Listed ι A B) ≤ Z) (g₀ : G)
    (m₀ : Table X) (β : F2) (f : Free A B) : HasCirc (viewOf (ι := ι) g₀ m₀ β f) (34 * Z ^ 3) := by
  -- An entry of a given table or of the shift needs no gate, and one of a hidden table at most one.
  have given : IsProj fun u : Listed ι A B → Table X => Tables.withFrame (fun j => u (.inr (.inl j))) g₀ m₀ := by
    unfold Tables.withFrame
    fun_prop
  have other (x j) : HasCirc (fun u : Listed ι A B → Table X => others f u j x) 1 := by
    rcases j with g | l | y | l
    · exact IsProj.op (· + ·) (.const _) (g := fun u : Listed ι A B → Table X => u _ x) (by fun_prop)
    all_goals exact IsProj.hasCirc (by unfold others; fun_prop)
  have shift (o x) : IsProj fun u : Listed ι A B → Table X => (β • shiftOf m₀ u o) x := by
    refine .const_mul β ?_
    cases o
    exacts [.const_mul (m₀ x) (by fun_prop), by unfold shiftOf; fun_prop]
  -- Compute each entry of the noise vector, add the shift, and restrict to the common zeros.
  have vec := HasCirc.pi_const fun o => HasCirc.pi_const fun x => (hasCirc_N
    (fun j => ((IsProj.apply x).comp ((IsProj.apply j).comp given)).hasCirc) (other x) o).add
      ((shift o x).hasCirc (s := 0))
  refine ((hasCirc_onZeros n few).comp (((IsProj.pi fun i => .apply (Sum.inl i)).hasCirc (s := 0)).prodMk
    ((given.hasCirc (s := 0)).prodMk vec))).mono ?_
  -- There are at most Z components with at most Z entries, each of which costs at most 31 Z gates.
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_option] at few
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, len_F2, Fintype.card_option,
    Fintype.card_prod, Fintype.card_bool]
  have one : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  calc _ ≤ 2 * Z ^ 2 + (0 + (0 + Z * (Z * (31 * Z)))) := by gcongr <;> omega
    _ = 2 * Z ^ 2 + 31 * Z ^ 3 := by ring
    _ ≤ _ := by omega

variable {V : ι → Keys.Sub X} {g₀ : G} {m₀ : Table X}

omit [Fintype ι] [Fintype G] in
/-- A uniform display and free part give independent uniform aggregates, given tables, hidden tables and shift. Both
sides are additive maps of uniform inputs, and they have the same range. -/
private theorem law_view_parts [Finite ι] [Finite G] :
    (law fun p : (∀ i, listedSpace A B V g₀ i) × Free A B => (fun i => (p.1 (.inl i) : Table X),
      Tables.withFrame (fun j => (p.1 (.inr (.inl j)) : Table X)) g₀ 0, others p.2 fun i => p.1 i,
      shiftOf m₀ fun i => (p.1 i : Table X))) =
    law fun p : ((∀ i, V i) × Coins A B × Coins B A) × A.shifts B m₀ =>
      (fun i => (p.1.1 i : Table X), p.1.2.1.val.withFrame g₀ 0, p.1.2.2.val, p.2.1) := by
  -- Both maps are additive, so it is enough to compare their ranges.
  have add (T T' : Tables A B) : (T + T').withFrame g₀ 0 = T.withFrame g₀ 0 + T'.withFrame g₀ 0 := by
    simp only [Tables.withFrame, ← Function.update_add, add_zero]
  refine law_eq_of_range_eq (.mk' _ fun p p' => Prod.ext rfl (Prod.ext (add ..) (Prod.ext (funext ?_) (funext ?_))))
    (.mk' _ fun p p' => Prod.ext rfl (Prod.ext (add ..) rfl)) (AddSubgroup.ext fun y => ⟨?_, ?_⟩)
  · rintro (g | l | x | l)
    exacts [add_add_add_comm .., rfl, rfl, rfl]
  · rintro (_ | l)
    exacts [mul_add .., rfl]
  -- The tables built from a display and a free part lie in their spaces.
  · rintro ⟨⟨u, f⟩, rfl⟩
    have given (j) : (u (.inr (.inl j)) : Table X) ∈ A.space B j := by
      have := (u (.inr (.inl j))).2
      simp only [listedSpace] at this
      split_ifs at this
      exacts [bot_le (a := A.space B j) this, this]
    have other (j) : (others f fun i => u i) j ∈ B.space A j := by
      rcases j with g | l | x | l
      exacts [Submodule.add_mem_sup (f.1 g).2 (u (.inr (.inr (.inr (.inl g))))).2, (f.2 l).2,
        (u (.inr (.inr (.inr (.inr (.inl x)))))).2, (u (.inr (.inr (.inr (.inr (.inr l)))))).2]
    have shift : (shiftOf m₀ fun i => (u i : Table X)) ∈ A.shifts B m₀ := by
      rintro (_ | l) -
      exacts [mem_scale.2 ⟨_, (u (.inr (.inr (.inl none)))).2, rfl⟩, (u (.inr (.inr (.inl (some l))))).2]
    exact ⟨((fun i => u (.inl i), fun j => ⟨_, given j⟩, fun j => ⟨_, other j⟩), ⟨_, shift⟩), rfl⟩
  -- Conversely, split each f_g into a member of S and one of H'(g), and write the first shift as a multiple of m₀.
  · rintro ⟨⟨⟨κ, ω, ω'⟩, z⟩, rfl⟩
    choose ϱ hϱ H hH split using fun g => Submodule.mem_sup.1 (ω' (.inl g)).2
    obtain ⟨a, ha, first⟩ := mem_scale.1 (z.2 none trivial)
    have given (j) : ω.val.withFrame g₀ 0 j ∈ listedSpace A B V g₀ (.inr (.inl j)) := by
      by_cases e : j = .inl g₀ <;> simp [listedSpace, Tables.withFrame, Coins.val, e]
    let u : ∀ i, listedSpace A B V g₀ i
      | .inl i => κ i
      | .inr (.inl j) => ⟨_, given j⟩
      | .inr (.inr (.inl none)) => ⟨a, ha⟩
      | .inr (.inr (.inl (some l))) => ⟨_, z.2 (some l) trivial⟩
      | .inr (.inr (.inr (.inl g))) => ⟨H g, hH g⟩
      | .inr (.inr (.inr (.inr (.inl x)))) => ω' (.inr (.inr (.inl x)))
      | .inr (.inr (.inr (.inr (.inr l)))) => ω' (.inr (.inr (.inr l)))
    refine ⟨(u, fun g => ⟨ϱ g, hϱ g⟩, fun l => ω' (.inr (.inl l))),
      Prod.ext rfl (Prod.ext (Function.update_idem ..) (Prod.ext (funext ?_) (funext ?_)))⟩
    · rintro (g | l | x | l)
      exacts [split g, rfl, rfl, rfl]
    · rintro (_ | l)
      exacts [first, rfl]

/-- Lemma 27.7(a): for a uniform display and free part, `viewOf` has the distribution in the definition of invariance
under shifts. -/
private theorem law_viewOf (β : F2) :
    (law fun p : (∀ i, listedSpace A B V g₀ i) × Free A B => viewOf g₀ m₀ β p.2 fun i => p.1 i) =
      law fun p : ((∀ i, V i) × Coins A B × Coins B A) × A.shifts B m₀ =>
        view V A B g₀ m₀ p.1.1 p.1.2 (β • p.2.1) := by
  have again (T : Tables A B) : (T.withFrame g₀ 0).withFrame g₀ m₀ = T.withFrame g₀ m₀ := Function.update_idem ..
  have := law_comp_congr (law_view_parts (A := A) (B := B) (V := V) (g₀ := g₀) (m₀ := m₀)) fun y =>
    onZeros (y.1, y.2.1.withFrame g₀ m₀, fun o => N (y.2.1.withFrame g₀ m₀) y.2.2.1 o + β • y.2.2.2 o)
  simp only [again] at this
  exact this

/-- Invariance under shifts holds if the views for β = 0 and β = 1 are indistinguishable, for a uniform display and free
part. -/
theorem shifts_of_viewOf {s : ℕ} {ε : ℝ} (h : ∀ m₀,
    (law fun p : (∀ i, listedSpace A B V g₀ i) × Free A B => viewOf g₀ m₀ 0 p.2 fun i => p.1 i) ≈[s, ε]
      law fun p : (∀ i, listedSpace A B V g₀ i) × Free A B => viewOf g₀ m₀ 1 p.2 fun i => p.1 i) :
    Shifts V A B g₀ s ε := fun m₀ => by
  have := h m₀
  simp only [law_viewOf, zero_smul, one_smul] at this
  rwa [law_fst fun p : _ × _ × _ => view V A B g₀ m₀ p.1 p.2 0] at this

end Pke.IndependentFactors.Shift
