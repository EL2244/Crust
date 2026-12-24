import QuantumIdealCipher.Background.EvenStates
import QuantumIdealCipher.Square.Describing

/-! # Some of the registers of a large memory

A *view* says how to read and write a part of the control register, and where some of the words are. It gives a
placement without our having to name what is left over. -/

noncomputable section
namespace QuantumIdealCipher
open Matrix Shared.Quantum
variable {C W C' W' P V : Type}

/-- A word of a sketch that is zero or fresh. No circuit on other registers can notice such a word. -/
def ZeroOrFresh [Zero V] (word : Option V) : Prop := ∀ v, word = some v → v = 0

theorem zeroOrFresh_zero [Zero V] : ZeroOrFresh (some (0 : V)) := fun _ same => (Option.some.inj same).symm

theorem ZeroOrFresh.ite [Zero V] {word : Option V} (h : ZeroOrFresh word) (fresh : Prop) {_ : Decidable fresh} :
    ZeroOrFresh (if fresh then none else word) := by
  split_ifs
  · nofun
  · exact h

/-- The registers `C`, `W` among the registers `C'`, `W'`. -/
structure View (C W C' W' : Type) where
  get : C' → C
  set : C' → C → C'
  /-- Any one control value. The rest of the control register is represented by the values whose part is `base`. -/
  base : C
  word : W → W'
  word_injective : word.Injective
  get_set : ∀ c' c, get (set c' c) = c := by exact fun _ _ => rfl
  set_get : ∀ c', set c' (get c') = c' := by exact fun _ => rfl
  set_set : ∀ c' a b, set (set c' a) b = set c' b := by exact fun _ _ _ => rfl

namespace View
variable (v : View C W C' W')

def placement : Placement C W {c // v.get c = v.base} {w // ∀ i, v.word i ≠ w} C' W' where
  control :=
    { toFun p := v.set p.2 p.1
      invFun c := (v.get c, ⟨v.set c v.base, v.get_set _ _⟩)
      left_inv := fun ⟨c, rest, based⟩ =>
        Prod.ext (v.get_set _ _) (Subtype.ext (by simp only [v.set_set, ← based, v.set_get]))
      right_inv c := (v.set_set _ _ _).trans (v.set_get c) }
  word := .ofBijective (Sum.elim v.word Subtype.val) <| by
    refine ⟨v.word_injective.sumElim Subtype.val_injective fun i w => w.2 i, fun w => ?_⟩
    by_cases seen : ∃ i, v.word i = w
    · exact seen.elim fun i h => ⟨.inl i, h⟩
    · exact ⟨.inr ⟨w, not_exists.1 seen⟩, rfl⟩

/-! ## Runs on sketches -/

section Sketches
variable [AddCommGroup V] {m m' : Sketch C W V} {M M' : Sketch C' W' V}

/-- In `M` the view shows `m`, and in `M'` it shows `m'`. Nothing else differs, and the other words are zero or
fresh. -/
structure Sees (m m' : Sketch C W V) (M M' : Sketch C' W' V) : Prop where
  get : v.get M.1 = m.1
  set : v.set M.1 m'.1 = M'.1
  before : ∀ i, M.2 (v.word i) = m.2 i
  after : ∀ i, M'.2 (v.word i) = m'.2 i
  others : ∀ w, (∃ i, v.word i = w) ∨ M'.2 w = M.2 w ∧ ZeroOrFresh (M.2 w)

variable {v}

theorem Sees.symm (sees : v.Sees m m' M M') : v.Sees m' m M' M where
  get := by rw [← sees.set, v.get_set]
  set := by rw [← sees.set, v.set_set, ← sees.get, v.set_get]
  before := sees.after
  after := sees.before
  others w := (sees.others w).imp_right fun ⟨same, blank⟩ => ⟨same.symm, same ▸ blank⟩

variable [Module F2 V] {K : Submodule F2 V}

/-- Outside the view the two sketches are the same, and add nothing to what is known. -/
theorem Sees.exists_rest (sees : v.Sees m m' M M') :
    ∃ rest, M = v.placement.join (m, rest) ∧ M' = v.placement.join (m', rest) ∧ namedSpan rest.2 = ⊥ := by
  have others (w : {w // ∀ i, v.word i ≠ w}) := (sees.others w).resolve_left (not_exists.2 w.2)
  refine ⟨(v.placement.join.symm M).2, ?_, ?_, ?_⟩
  · exact v.placement.join.symm_apply_eq.1 (Prod.ext (Prod.ext sees.get (funext sees.before)) rfl)
  · refine v.placement.join.symm_apply_eq.1 (Prod.ext (Prod.ext sees.symm.get (funext sees.after)) ?_)
    refine Prod.ext (Subtype.ext ?_) (funext fun w => (others w).1)
    exact (congrArg (v.set · v.base) sees.set).symm.trans (v.set_set _ _ _)
  · exact le_bot_iff.1 (namedSpan_le.2 fun w u named => (others w).2 u named ▸ zero_mem _)

variable [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] [Fintype P] [DecidableEq P]

/-- What a circuit does on its own registers, it does in the view. -/
theorem Sees.moves (sees : v.Sees m m' M M') {T : TestCircuit C W} (h : T.Moves K m m') :
    (T.place v.placement).Moves K M M' := by
  obtain ⟨rest, rfl, rfl, blank⟩ := sees.exists_rest
  exact TestCircuit.Moves.place _ _ (by rwa [blank, sup_bot_eq])

/-- The same for a circuit that answers a query. -/
theorem Sees.answers (sees : v.Sees m m' M M') {T : TestCircuit C (P ⊕ W)} {x x' : P → V}
    (h : T.Moves K (.called x m) (.called x' m')) :
    (T.place (v.placement.withQuery P)).Moves K (.called x M) (.called x' M') := by
  obtain ⟨rest, rfl, rfl, blank⟩ := sees.exists_rest
  rw [Sketch.called, Sketch.called, ← Placement.withQuery_join, ← Placement.withQuery_join]
  exact TestCircuit.Moves.place _ _ (by rwa [blank, sup_bot_eq])

/-- The same for a circuit that answers a query with the help of an oracle. -/
theorem Sees.calls {σ : Shape} {O : Oracle σ V} (sees : v.Sees m m' M M') {T : OracleCircuit σ C (P ⊕ W)}
    {x x' : P → Option V} {y : σ.Port → Option V}
    (h : T.Moves O K (withCaller x ((default, m.1), Sum.elim y m.2))
      (withCaller x' ((default, m'.1), Sum.elim y m'.2))) :
    (T.place (v.placement.withQuery P)).Moves O K (withCaller x ((default, M.1), Sum.elim y M.2))
      (withCaller x' ((default, M'.1), Sum.elim y M'.2)) := by
  obtain ⟨rest, rfl, rfl, blank⟩ := sees.exists_rest
  have joined (x : P → Option V) (m : Sketch C W V) :
      ((v.placement.withQuery P).withPort σ).join (withCaller x ((default, m.1), Sum.elim y m.2), rest) =
        withCaller x ((default, (v.placement.join (m, rest)).1), Sum.elim y (v.placement.join (m, rest)).2) := by
    refine ((v.placement.withQuery P).withPort_join default y (m.1, Sum.elim x m.2) rest).trans ?_
    rw [v.placement.withQuery_join]
    rfl
  rw [← joined, ← joined]
  exact .place _ _ (by rwa [blank, sup_bot_eq])

end Sketches

variable [Fintype W] [Fintype W'] [DecidableEq W']

/-- A placed circuit keeps any condition on the control register that does not look at the view. -/
theorem preserves [DecidableEq W] (T : TestCircuit C W) {A : Set C'} (h : ∀ c ∈ A, ∀ a, v.set c a ∈ A) :
    (T.place v.placement).Preserves A := by
  intro _ placed c hc passes
  obtain ⟨S, -, rfl⟩ := List.mem_map.1 placed
  obtain ⟨⟨a, rest⟩, rfl⟩ := v.placement.control.surjective c
  rw [Step.next_placeIf]
  exact (congrArg (· ∈ A) (v.set_set rest a _)).mp (h _ hc _)

/-! ## Quantum states -/

variable [DecidableEq C] [Fintype C'] (starts : C' → Prop) (fresh : W' → Prop) {n : ℕ}

/-- Puts the registers outside the view in the initial state that `starts` and `fresh` describe. -/
def fill (n : ℕ) : Matrix (Registers C' W' n) (Registers C W n) ℂ :=
  v.placement.attach (evenOver (Cleared (starts ·.val) (fresh ·.val)))

variable [Fintype C] [DecidableEq W]

theorem isIsometry_fill (h : ∃ c, starts (v.set c v.base)) : IsIsometry (v.fill starts fresh n) := by
  obtain ⟨c, hc⟩ := h
  exact v.placement.isIsometry_attach (isState_evenOver ⟨(⟨_, v.get_set _ _⟩, 0), hc, fun _ _ => rfl⟩)

/-- The initial state of the view becomes that of the whole memory. -/
theorem fill_cleared {E : C → Prop} (h : ∀ c, starts c ↔ E (v.get c) ∧ starts (v.set c v.base)) :
    v.fill starts fresh n *ᵥ evenOver (Cleared E (fresh ∘ v.word)) = evenOver (Cleared starts fresh) := by
  rw [fill, Placement.attach_mulVec]
  refine funext (evenOver_mul v.placement.join.symm fun z => ?_)
  rw [Cleared, h, v.placement.word.surjective.forall, Sum.forall]
  exact and_and_and_comm

/-- Two basis states have the same amplitude if their parts in the view do, and the rest is initial in both or in
neither. -/
theorem fill_congr {φ : Ket (Registers C W n)} {z z' : Registers C' W' n}
    (own : φ (v.get z.1, z.2 ∘ v.word) = φ (v.get z'.1, z'.2 ∘ v.word))
    (control : starts (v.set z.1 v.base) ↔ starts (v.set z'.1 v.base))
    (words : ∀ w, (∃ i, v.word i = w) ∨ z.2 w = z'.2 w) :
    (v.fill starts fresh n *ᵥ φ) z = (v.fill starts fresh n *ᵥ φ) z' := by
  rw [fill, Placement.attach_mulVec]
  refine congrArg₂ (· * ·) own (evenOver_congr (and_congr control (forall₂_congr fun w _ => ?_)))
  exact ((words w).resolve_left (not_exists.2 w.2)).congr_left

end View
end QuantumIdealCipher
