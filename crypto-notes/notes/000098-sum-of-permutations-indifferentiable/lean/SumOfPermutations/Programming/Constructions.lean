import SumOfPermutations.Programming.Simulator
import SumOfPermutations.Constructions.Translations

/-!
# The simulators for the constructions are programs

It remains to see that a program can find its way in the two graphs, and can translate the queries.
-/

noncomputable section
namespace SumOfPermutations
open Family (G K)

section
variable {ι : Type 1} [Family ι] {A : ι → Type} [Data A]

theorem Drawable.bitAndElement {α : Type} [Choice α] [Finite α] [Nonempty α] (f : Bool → α) (h : Function.Bijective f) :
    Drawable fun i (_ : A i) => unif (α × G i) := by
  refine ((rational (1 / 2)).bind (k := fun i _ b => (unif (G i)).map fun g => (f b, g))
    (.map .element ((Elementary.id.fst.snd.switch fun b => .const (f b)).pair Elementary.id.snd))).congr fun i _ => ?_
  rw [unif_prod, ← law_bijective h, show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num, coin_half]
  rfl

/-! ## Two permutations -/

instance ProgrammableGraph.bipartite : ProgrammableGraph fun i : ι => bipartite (G i) where
  dataV := .pair (A := fun _ => Fin 2) (B := fun i => G i)
  dataZ := .element
  dataX := .element
  dataY := .element
  card_X _ := rfl
  defaults := show Elementary fun (i : ι) (_ : Unit) => ((0 : G i), ((0 : Fin 2), (0 : G i)), (0 : G i)) by program
  mate := show Elementary fun (i : ι) (p : (Fin 2 × G i) × G i) =>
    if p.1.1 = 0 then ((1 : Fin 2), -p.1.2 + p.2) else (0, p.2 + -p.1.2) by program
  color := Elementary.id (A := fun i : ι => G i)
  isColor := (Elementary.const (A := fun i : ι => G i) true).congr fun _ _ => @decide_eq_true _ (_) rfl
  drawV := .bitAndElement (fun b => cond b (1 : Fin 2) 0) (by decide)
  drawX := .element
  drawY := .element
  inputAddress _ := id
  vertexAddress _ := id
  addresses_injective _ := ⟨Function.injective_id, Function.injective_id⟩
  addresses := ⟨Elementary.id (A := fun i : ι => G i), Elementary.id (A := fun i : ι => Fin 2 × G i)⟩

namespace Elementary
variable {x : ∀ i, A i → G i} {side : ∀ i, A i → Fin 2} {e : ∀ i, A i → Entry (bipartite (G i))}

private theorem askInput (h : Elementary x) : Elementary fun i a => Ask.forward (Γ := bipartite (G i)) (x i a) :=
  forward (Γ := fun i : ι => bipartite (G i)) h

private theorem askOutput (hs : Elementary side) (h : Elementary x) :
    Elementary fun i a => Ask.inverse (Γ := bipartite (G i)) (side i a, x i a) :=
  inverse (Γ := fun i : ι => bipartite (G i)) (hs.pair h)

private theorem readSide (h : Elementary e) (hs : Elementary side) :
    Elementary fun i a => Translation.side (e i a) (side i a) :=
  have here : Elementary (B := fun i : ι => Fin 2 × G i) fun i a => (e i a).vertex := h.vertex
  have there : Elementary (B := fun i : ι => Fin 2 × G i) fun i a => (bipartite (G i)).mate (e i a).vertex (e i a).color :=
    h.vertex.mate h.color
  .ite (here.fst.same hs) here.snd there.snd

end Elementary

namespace Translation
variable (ι)

theorem isElementary_keyedSumOfTwo : IsElementary fun i : ι => keyedSumOfTwo (G i) (K i) where
  input := Elementary.id (A := fun i : ι => K i × G i)
  ask := by dsimp only [keyedSumOfTwo]; program [Elementary.askInput, Elementary.askOutput]
  read :=
    have both := Elementary.id (A := fun i : ι => ((Fin 2 × K i) × Bool × G i) × Entry (bipartite (G i)))
    .ite (both.fst.snd.fst.same (.const true)) (both.snd.readSide both.fst.fst.fst) both.snd.input

theorem isElementary_sumOfTwo : IsElementary fun i : ι => sumOfTwo (G i) where
  input := (Elementary.id (A := fun i : ι => Unit × G i)).snd
  ask := by dsimp only [sumOfTwo]; program [Elementary.askInput, Elementary.askOutput]
  read :=
    have both := Elementary.id (A := fun i : ι => (Fin 2 × Bool × G i) × Entry (bipartite (G i)))
    .ite (both.fst.snd.fst.same (.const true)) (both.snd.readSide both.fst.fst) both.snd.input

theorem isElementary_edmd : IsElementary fun i : ι => edmd (G i) where
  input := (Elementary.id (A := fun i : ι => Unit × G i)).snd
  ask := by dsimp only [edmd]; program [Elementary.askInput, Elementary.askOutput]
  read :=
    have both := Elementary.id (A := fun i : ι => (Fin 2 × Bool × G i) × Entry (bipartite (G i)))
    .ite (both.fst.snd.fst.same (.const true)) (both.snd.readSide both.fst.fst)
      (.ite (both.fst.fst.same (.const 0)) both.snd.input (both.snd.readSide (.const 0)))

end Translation
end

/-- The family of all finite groups, with all sets of keys. -/
instance : Family (FiniteGroup × Type) := @Family.mk _ (·.1.G) (·.2) (·.1.addGroup) (·.1.fintype)

namespace Translation

theorem exists_program_keyedSumOfTwo :
    ∃ S : SimulatorProgram (key ⊗ element) element ((.choice (Fin 2) ⊗ key) ⊗ bit ⊗ element) element,
      ∀ (G K : Type) [AddGroup G] [Fintype G], S.Implements G K (keyedSumOfTwo G K).simulator := by
  obtain ⟨S, h⟩ := Procedure.exists_program _ (elementary_start _) (isElementary_keyedSumOfTwo (FiniteGroup × Type)).answer
  exact ⟨S, fun G K _ _ => h (⟨G⟩, K)⟩

theorem exists_program_sumOfTwo : ∃ S : SimulatorProgram element element (.choice (Fin 2) ⊗ bit ⊗ element) element,
    ∀ (G : Type) [AddGroup G] [Fintype G], S.Implements G Unit (sumOfTwo G).simulator := by
  obtain ⟨S, h⟩ := Procedure.exists_program _ (elementary_start _) (isElementary_sumOfTwo FiniteGroup).answer
  exact ⟨S, fun G _ _ => h ⟨G⟩⟩

theorem exists_program_edmd : ∃ S : SimulatorProgram element element (.choice (Fin 2) ⊗ bit ⊗ element) element,
    ∀ (G : Type) [AddGroup G] [Fintype G], S.Implements G Unit (edmd G).simulator := by
  obtain ⟨S, h⟩ := Procedure.exists_program _ (elementary_start _) (isElementary_edmd FiniteGroup).answer
  exact ⟨S, fun G _ _ => h ⟨G⟩⟩

end Translation

/-! ## One permutation -/

/-- The family of the groups of bit strings, with all sets of keys. -/
structure Strings : Type 1 where
  length : ℕ
  keys : Type

instance : Family Strings := ⟨fun i => Bits i.length, (·.keys)⟩
instance : Data fun i : Strings => Bits i.length := .element

section
variable {A : Strings → Type} [Data A] {y y' : ∀ i, A i → ZMod 2 × G i}

private theorem Elementary.sameString {dec : ∀ i a, Decidable (y i a = y' i a)} (h : Elementary y) (h' : Elementary y') :
    Elementary fun i a => @decide (y i a = y' i a) (dec i a) := by
  have first := h.fst.same (dec := fun _ _ => Classical.dec _) h'.fst
  have rest := h.snd.sameElement (dec := fun _ _ => Classical.dec _) h'.snd
  refine (first.and rest).congr fun i a => ?_
  rw [Bool.eq_iff_iff, Bool.and_eq_true]
  simp only [decide_eq_true_eq]
  exact Prod.ext_iff

/-- A color is written as the string that it is. -/
def colorCode (i : Strings) (z : (complete i.length).Z) : ZMod 2 × G i := z.1

instance ProgrammableGraph.complete : ProgrammableGraph fun i : Strings => complete i.length :=
  letI := Data.via colorCode
  have isZero := Elementary.sameString (dec := fun _ _ => Classical.dec _) (.id (A := fun i => ZMod 2 × G i))
    ((Elementary.const 0).pair .zero)
  have draw : Drawable fun (i : Strings) (_ : Unit) => unif (ZMod 2 × G i) := .bitAndElement (cond · 1 0) (by decide)
  have color_eq (i : Strings) (y : ZMod 2 × G i) :
      colorCode i ((SumOfPermutations.complete i.length).color y) = @ite _ (y = (0, 0)) (Classical.dec _) (1, 0) y := by
    split_ifs with h
    exacts [congrArg Subtype.val (dite_eq_left h), congrArg Subtype.val (dite_eq_right h)]
  { dataV := .pair (A := fun _ => ZMod 2) (B := fun i => G i)
    dataZ := .via colorCode
    dataX := .element
    dataY := .pair (A := fun _ => ZMod 2) (B := fun i => G i)
    card_X _ := rfl
    defaults :=
      have zero := Elementary.zero (A := fun _ : Strings => Unit)
      (zero.pair (((Elementary.const (0 : ZMod 2)).pair zero).pair
        (.encode colorCode (d := fun _ _ => default) ((Elementary.const 1).pair zero))) :)
    mate :=
      have both := Elementary.id (A := fun i : Strings => (ZMod 2 × G i) × (SumOfPermutations.complete i.length).Z)
      have color := Elementary.decode colorCode both.snd
      ((Elementary.finite (α := ZMod 2) (· + ·) both.fst.fst color.fst).pair (both.fst.snd.add color.snd) :)
    color := (Elementary.encode colorCode ((Elementary.ite isZero ((Elementary.const 1).pair .zero) .id).congr color_eq) :)
    isColor := isZero.not.congr fun i y => by
      rw [Bool.eq_not_iff, Ne, decide_eq_decide]
      change ¬(colorCode i _ = y ↔ _)
      rw [color_eq]
      split_ifs with h
      exacts [by simp [h], fun same => h (same.1 rfl)]
    drawV := draw
    drawX := .element
    drawY := draw
    inputAddress _ := id
    vertexAddress _ y := (if y.1 = 0 then 0 else 1, y.2)
    addresses_injective _ := ⟨Function.injective_id,
      Function.Injective.prodMap (f := fun b : ZMod 2 => if b = 0 then (0 : Fin 2) else 1) (by decide) Function.injective_id⟩
    addresses :=
      have string := Elementary.id (A := fun i : Strings => ZMod 2 × G i)
      ⟨Elementary.id (A := fun i : Strings => G i),
        (string.fst.switch fun b => .const (if b = 0 then 0 else 1)).pair string.snd⟩ }

end

namespace Translation

/-- The queries of one permutation are translated in the same way, with or without a key. -/
private theorem elementary_ask_read {A : Strings → Type} [Data A] {q : ∀ i, A i → Bool × ZMod 2 × G i} (h : Elementary q) :
    (Elementary fun i a => ((sumOfOne i.length).ask (q i a)).2) ∧
      Elementary (B := fun i => ZMod 2 × G i) fun i (r : A i × Entry (complete i.length)) =>
        (sumOfOne i.length).read (q i r.1) r.2 := by
  let Γ (i : Strings) := complete i.length
  refine ⟨.ite (h.fst.same (.const true)) (.forward (Γ := Γ) h.snd.snd) (.inverse (Γ := Γ) h.snd), ?_⟩
  have both := Elementary.id (A := fun i => A i × Entry (complete i.length))
  have query := h.comp both.fst
  have tip {b} (hb : Elementary b) :
      Elementary (B := fun i => ZMod 2 × G i) fun i (r : A i × Entry (complete i.length)) => tip r.2 (b i r) :=
    .ite (hb.same (.const 0)) both.snd.vertex (both.snd.vertex.mate both.snd.color)
  exact .ite (query.fst.same (.const true)) (tip query.snd.fst)
    (.pair (.ite ((tip (.const 0)).sameString query.snd) (.const 0) (.const 1)) both.snd.input)

theorem exists_program_keyedSumOfOne : let string := Shape.choice (ZMod 2) ⊗ element
    ∃ S : SimulatorProgram (key ⊗ element) string (key ⊗ bit ⊗ string) string,
      ∀ (K : Type) (m : ℕ), S.Implements (Bits m) K (keyedSumOfOne K m).simulator := by
  have query := Elementary.id (A := fun i : Strings => K i × Bool × ZMod 2 × G i)
  have elementary : IsElementary (X := fun i => K i × G i) (Q := fun i => K i × Bool × ZMod 2 × G i)
      (R := fun i => ZMod 2 × G i) fun i : Strings => keyedSumOfOne (K i) i.length :=
    ⟨Elementary.id (A := fun i : Strings => K i × G i), query.fst.pair (elementary_ask_read query.snd).1,
      (elementary_ask_read query.snd).2⟩
  obtain ⟨S, h⟩ := Procedure.exists_program _ (elementary_start _) elementary.answer
  exact ⟨S, fun K m => h ⟨m, K⟩⟩

theorem exists_program_sumOfOne : let string := Shape.choice (ZMod 2) ⊗ element
    ∃ S : SimulatorProgram element string (bit ⊗ string) string, ∀ m, S.Implements (Bits m) Unit (sumOfOne m).simulator := by
  have query := Elementary.id (A := fun i : Strings => Bool × ZMod 2 × G i)
  have elementary : IsElementary (X := fun i => G i) (Q := fun i => Bool × ZMod 2 × G i) (R := fun i => ZMod 2 × G i)
      fun i : Strings => sumOfOne i.length :=
    ⟨(Elementary.id (A := fun i : Strings => Unit × G i)).snd, (Elementary.const ()).pair (elementary_ask_read query).1,
      (elementary_ask_read query).2⟩
  obtain ⟨S, h⟩ := Procedure.exists_program _ (elementary_start _) elementary.answer
  exact ⟨S, fun m => h ⟨m, Unit⟩⟩

end Translation
end SumOfPermutations
