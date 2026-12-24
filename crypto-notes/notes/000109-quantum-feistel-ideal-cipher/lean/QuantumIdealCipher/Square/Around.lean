import QuantumIdealCipher.Square.Entering
import QuantumIdealCipher.Chains.Size

/-! # The square commutes on formal variables

In a universe, both databases are functions of what the distinguisher knows: the real world holds `D(K) = F.held K` and
the ideal world `S(K) = ideal F K`. A query changes her knowledge from `K₁` to `K₂`.

```
D(K₁) ── real ──▶ D(K₂)
  │                 │
  Ψ                 Ψ
  ▼                 ▼
S(K₁) ── ideal ─▶ S(K₂)
```

So the way around this square brings back the real database. That is the core of the first claim of Lemma 13.2 of the
paper. The only care needed is that the pool must not run out on the way. -/

noncomputable section
namespace QuantumIdealCipher
variable {V : Type} [AddCommGroup V] [Module F2 V] {K : Submodule F2 V}

/-- If a circuit takes each of two finite sets of sketches into the other, it takes each onto the other. -/
theorem TestCircuit.onto_of_both_ways {C W ι : Type} [Finite C] [Fintype W] [DecidableEq W] {T : TestCircuit C W}
    {A B : Set ι} {f g : ι → Sketch C W V} (hA : A.Finite) (hB : B.Finite)
    (there : ∀ a ∈ A, ∃ b ∈ B, T.Moves K (f a) (g b)) (back : ∀ b ∈ B, ∃ a ∈ A, T.Moves K (g b) (f a)) :
    ∀ b ∈ B, ∃ a ∈ A, T.Moves K (f a) (g b) := by
  let run (u : C × Knowledge W V) := T.foldl (fun state S => S.runKnowledge state) u
  let states (f : ι → Sketch C W V) (A : Set ι) := (fun a => (f a).known K) '' A
  have into {A B f g} (h : ∀ a ∈ A, ∃ b ∈ B, T.Moves K (f a) (g b)) : run '' states f A ⊆ states g B := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨b, hb, moves⟩ := h a ha
    exact ⟨b, hb, Eq.symm moves⟩
  have injective {A B : Set ι} {f g : ι → Sketch C W V} (h : ∀ a ∈ A, ∃ b ∈ B, T.Moves K (f a) (g b)) :
      Set.InjOn run (states f A) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', -, rfl⟩ same
    obtain ⟨b, -, moves⟩ := h a ha
    have moves' : T.Moves K (f a') (g b) := same.symm.trans moves
    exact moves.inv.unique moves'.inv
  have count : (states g B).ncard ≤ (run '' states f A).ncard := by
    rw [(injective there).ncard_image, ← (injective back).ncard_image]
    exact Set.ncard_le_ncard (into back) (hA.image _)
  intro b hb
  obtain ⟨_, ⟨a, ha, rfl⟩, moves⟩ := (Set.eq_of_subset_of_ncard_le (into there) count (hB.image _)).ge ⟨b, hb, rfl⟩
  exact ⟨a, ha, moves⟩

namespace Joint
variable {net : Network} {J : Joint net} {P : Type} [Fintype P] [DecidableEq P] {F : Oracle net.roundShape V}
  {X Y : J.Contents V} {δ H H' : ℕ} {x x' : P → V} {Ψ : J.Circuit}

/-- The ideal world holds its database for `K`, and the real table is empty. -/
abbrev Contents.IsIdeal (Y : J.Contents V) (F : Oracle net.roundShape V) (K : Submodule F2 V) : Prop :=
  Y.Holds ∅ (ideal F K) (idealCiphers F K)

/-! ## The sides of the square -/

/-- `Ψ` turns the real database into the ideal one, and moves the pool by at most `δ`. -/
structure Converts (Ψ : J.Circuit) (δ : ℕ) : Prop where
  forward : ∀ {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {K} {X : J.Contents V},
    FitsIn F K J.cells → X.IsReal (F.held K) → δ ≤ J.pool →
    ∃ Y : J.Contents V, Y.IsIdeal F K ∧ |Y.height| ≤ δ ∧ ∀ passed, Ψ.Moves K (X.sketch passed) (Y.sketch passed)
  backward : ∀ {V : Type} [AddCommGroup V] [Module F2 V] {F : Oracle net.roundShape V} {K} {Y : J.Contents V},
    FitsIn F K J.cells → Y.IsIdeal F K → |Y.height| + δ ≤ J.pool →
    ∃ X : J.Contents V, X.Holds (F.held K) ∅ ∅ ∧ Ψ.Moves K X.sketch Y.sketch
  few_ciphers : Ψ.Preserves J.fewCiphers
  /-- It leaves the guards' records alone. -/
  records : ∀ passed, Ψ.Preserves {c | c.passed = passed}

/-- The circuit turns the query `x` into `x'`, and updates the real database. -/
def RealAnswer (real : J.Call P) (F : Oracle net.roundShape V) (K : Submodule F2 V) (x x' : P → V) : Prop :=
  ∀ X : J.Contents V, X.IsReal (F.held (withWords K x)) →
    ∃ X' : J.Contents V, X'.IsReal (F.held (withWords K x')) ∧ real.Moves K (.called x X.sketch) (.called x' X'.sketch)

/-- The circuit turns the query `x` into `x'`, and updates the ideal database. The height of the pool goes from at most
`H` to at most `H'`. -/
def IdealAnswer (ideal : J.Call P) (F : Oracle net.roundShape V) (K : Submodule F2 V) (x x' : P → V) (H H' : ℕ) :
    Prop :=
  ∀ Y : J.Contents V, Y.IsIdeal F (withWords K x) → |Y.height| ≤ H → ∃ Y' : J.Contents V,
    Y'.IsIdeal F (withWords K x') ∧ |Y'.height| ≤ H' ∧ ideal.Moves K (.called x Y.sketch) (.called x' Y'.sketch)

/-! ## The height of the pool in the ideal world -/

variable (J) in
/-- Converting the real database for `K`, by any circuit, leaves the pool at a height of at most `H`. -/
def HeightAtMost (F : Oracle net.roundShape V) (K : Submodule F2 V) (H : ℕ) : Prop :=
  ∀ X Y : J.Contents V, X.IsReal (F.held K) → Y.IsIdeal F K → Sketch.Linked K X.sketch Y.sketch → |Y.height| ≤ H

/-- The height depends neither on the order of the tables nor on the way from one database to the other. -/
theorem heightAtMost_of_linked (hX : X.IsReal (F.held (withWords K x))) (hY : Y.IsIdeal F (withWords K x))
    (linked : Sketch.Linked K (.called x X.sketch) (.called x Y.sketch)) (low : |Y.height| ≤ H) :
    J.HeightAtMost F (withWords K x) H := by
  intro X' Y' hX' hY' linked'
  obtain ⟨_, moves⟩ := (hX.linked hX'.toHolds (hX'.level.trans hX.level.symm) _ _).trans linked'
  rwa [← hY.height_eq hY' (linked.symm.trans ⟨_, moves.besideQuery⟩)]

theorem heightAtMost_of_moves (hX : X.IsReal (F.held K)) (hY : Y.IsIdeal F K) (moves : Ψ.Moves K X.sketch Y.sketch)
    (low : |Y.height| ≤ H) : J.HeightAtMost F K H := by
  have noQuery : K = withWords K (Empty.elim : Empty → V) := by simp [Set.range_eq_empty]
  rw [noQuery] at hX hY moves ⊢
  exact heightAtMost_of_linked hX hY ⟨_, moves.besideQuery⟩ low

theorem Converts.heightAtMost (h : Converts Ψ δ) (fits : FitsIn F K J.cells) (room : δ ≤ J.pool) :
    J.HeightAtMost F K δ := by
  intro X Y hX
  obtain ⟨Y', hY', low, moves⟩ := h.forward fits hX room
  exact heightAtMost_of_moves hX hY' (moves _) low X Y hX

/-! ## Once around -/

omit [Module F2 V] in
theorem finite_isReal (D : Set (net.Round V)) : {X : J.Contents V | X.IsReal D}.Finite := by
  have parts := (Table.finite_holds (s := J.cells) D).prod <|
    (Table.finite_holds (s := J.cells) (∅ : Set (net.Round V))).prod <|
      (Table.finite_holds (s := J.cipherCells) (∅ : Set (net.Cipher V))).prod (Set.toFinite J.work.idle)
  refine (parts.image fun (real, rounds, ciphers, work) => (⟨real, rounds, ciphers, 0, work⟩ : J.Contents V)).subset ?_
  intro X h
  exact ⟨(X.real, X.rounds, X.ciphers, X.work), ⟨h.real, h.rounds, h.ciphers, h.work⟩, by simp only [← h.level]⟩

/-- **Once around the square**, from `D(K₁)` through `S(K₁)`, `S(K₂)` and `D(K₂)` back to `D(K₁)`. On the way we learn
the height of the pool at `S(K₂)`. -/
theorem Converts.around {sq : Square P J.Control J.Register} (h : Converts sq.Ψ δ)
    (fits : FitsIn F (withWords K x) J.cells) (fits' : FitsIn F (withWords K x') J.cells)
    (there : RealAnswer sq.real F K x x') (back : RealAnswer sq.real F K x' x)
    (answer : IdealAnswer sq.ideal F K x x' H H') (height : J.HeightAtMost F (withWords K x) H)
    (room : H' + δ ≤ J.pool) (hX : X.IsReal (F.held (withWords K x))) :
    J.HeightAtMost F (withWords K x') H' ∧ ∃ Y : J.Contents V, Y.Holds (F.held (withWords K x)) ∅ ∅ ∧
      sq.around.Moves K (.called x X.sketch) (.called x Y.sketch) := by
  obtain ⟨S₁, hS₁, -, down⟩ := h.forward fits hX (by omega)
  obtain ⟨S₂, hS₂, low, across⟩ := answer S₁ hS₁ (height X S₁ hX hS₁ ⟨_, down _⟩)
  obtain ⟨D₂, hD₂, up⟩ := h.backward fits' hS₂ (by omega)
  have twoSides := (down _).besideQuery.append across
  have threeSides := twoSides.append up.besideQuery.inv
  -- The real circuit reaches the same database directly, so the pool is back at height 0.
  obtain ⟨X', hX', direct⟩ := there X hX
  have level : X'.height = D₂.height := hX'.height_eq hD₂ ⟨_, direct.inv.append threeSides⟩
  -- A query undoes itself, so the real circuit also leads from `D(K₂)` to `D(K₁)`. By counting, so does its inverse.
  obtain ⟨D₁, hD₁, last⟩ :=
    TestCircuit.onto_of_both_ways (finite_isReal _) (finite_isReal _) there back D₂ ⟨hD₂, level ▸ hX'.level⟩
  exact ⟨heightAtMost_of_linked hX' hS₂ ⟨_, direct.inv.append twoSides⟩ low,
    D₁, Contents.IsReal.toHolds hD₁, threeSides.append last.inv⟩

end Joint
end QuantumIdealCipher
