import NoAdvice.PublicKeys.PathHiding.Components

/-! # Path hiding: puncturing the key of a node

The key of a node is punctured at one group, and the values of its program there are wired in. Then the labels at that
group look uniform, and so do the pads of the labels that nobody is given. This is the game 𝒢₁ in the proof of
Proposition 20.4. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
namespace NoAdvice.PathHiding
open Pke Pke.Path Pke.Path.Pass Pke.Path.Pass.System Unif Fast

/-- The output of `S.pad` for both children and all the labels of a group. -/
abbrev AllPads (n : ℕ) (C Pd : Type) : Type := F2 → C → F2 → V n × Pd
/-- A punctured key, and one label for each cell of the missing group. -/
abbrev Known (n : ℕ) (KX C : Type) : Type := KX × (C → V n)
/-- A key, and independent labels and pads for one group. -/
abbrev IdealKey (n : ℕ) (C Pd : Type) : Type := (V n × (C → V n)) × AllPads n C Pd

section Games
variable {n u w : ℕ} {St Out KX Om Pc Pd Ω R Text Rho Ξ : Type} [Bits Om] [Bits Pc]
  (S : System n u w St Out KX Om Pc Pd Ω R Text Rho Ξ) [Zero St] [Zero Out] [Zero KX] [Zero R] [AddCommGroup Pc]
  [Finite Pc] [Finite Pd] [Nonempty Pd] [Finite Ω] [Nonempty Ω] [Finite Rho] [Nonempty Rho] [Finite Ξ] [Nonempty Ξ]

/-- What is known of the key k: all of it away from the group g, and at g the labels of the bits β. -/
def reveal (g : Pass.Group u w) (β : Cell Om Pc → F2) (k : V n) : Known n KX (Cell Om Pc) :=
  (S.punc g k, S.labels k g β)

/-- From all the labels L of a group: those of the bits β, and the pads of all. -/
def spread (β : Cell Om Pc → F2) (k : KX) (L : Cell Om Pc → F2 → V n) :
    Known n KX (Cell Om Pc) × AllPads n (Cell Om Pc) Pd :=
  ((k, fun c => L c (β c)), fun b c v => S.pad (L c v) b)

/-- The pads of the known labels ℓ, which belong to the bits β, and the pads Z for the other labels. -/
def plantPads (β : Cell Om Pc → F2) (ℓ : Cell Om Pc → V n) (Z : AllPads n (Cell Om Pc) Pd) :
    AllPads n (Cell Om Pc) Pd :=
  fun b => plant₂ (fun c => S.pad (ℓ c) b) β (Z b)

/-- Given the punctured key, the labels of the bits β look uniform, and so do the pads of the other labels. -/
def labelGame : Pass.Group u w × (Cell Om Pc → F2) → Game (Known n KX (Cell Om Pc) × AllPads n (Cell Om Pc) Pd)
  | (g, β) =>
    { left := law fun k => spread S β (S.punc g k) (S.lab (S.leaf k g))
      right := law fun q : IdealKey n (Cell Om Pc) Pd => ((S.punc g q.1.1, q.1.2), plantPads S β q.1.2 q.2) }

/-- The program at level l with a punctured key, into which the values W at g are wired. -/
def wired (g : Pass.Group u w) (l : V u) (χ : F2 → Record n u w St KX) (known : Known n KX (Cell Om Pc))
    (W : F2 → Entry n (Cell Om Pc) R Out) (ρ : Rho) : Known n KX (Cell Om Pc) × Text :=
  (known, S.obf (body known.1 l χ, 1, g, W) ρ)

/-- The program of a node with the records χ, against one in which the known labels at g and the pads of the others are
uniform. The records χ' of the second may differ from χ at the group g, since the values there are wired in. -/
def punctureGame : (Pass.Group u w × (Cell Om Pc → F2)) × V u × (F2 → Record n u w St KX) × (F2 → Record n u w St KX) →
    Game (Known n KX (Cell Om Pc) × Text)
  | ((g, β), l, χ, χ') =>
    { legal := ∀ b g' P, g' ≠ g → S.entry l (χ b) g' P = S.entry l (χ' b) g' P
      left := (unif (V n)).bind fun k => law fun ρ => (reveal S g β k, S.obf (body (S.whole k) l χ, 0) ρ)
      right := (unif (IdealKey n (Cell Om Pc) Pd)).bind fun q =>
        law (wired S g l χ' (S.punc g q.1.1, q.1.2) fun b => S.entry l (χ b) g (plantPads S β q.1.2 q.2 b)) }

/-- Uniform labels may be drawn in two batches: those of the bits β, and the others. -/
theorem law_spread (g : Pass.Group u w) (β : Cell Om Pc → F2) :
    (law fun q : V n × _ => spread S β (S.punc g q.1) q.2) = (unif (V n × (Cell Om Pc → V n))).bind fun q =>
      law fun others : Cell Om Pc → V n =>
        ((S.punc g q.1, q.2), plantPads S β q.2 fun b c _ => S.pad (others c) b) := by
  rw [← law_comp_snd fun _ => law_plant₂_pair β, ← law_equiv (Equiv.prodAssoc ..), law_prod]
  refine Law.bind_congr _ fun q => law_congr fun l => Prod.ext (by simp [spread, plant₂]) (funext₃ fun b c v => ?_)
  by_cases known : v = β c <;> simp [spread, plantPads, plant₂, known]

/-- Only one uniform pad is used for each cell and child. -/
theorem labelGame_right (g : Pass.Group u w) (β : Cell Om Pc → F2) :
    (labelGame S (g, β)).right = (unif (V n × (Cell Om Pc → V n))).bind fun q =>
      law fun Y : Cell Om Pc → F2 → V n × Pd => ((S.punc g q.1, q.2), plantPads S β q.2 fun b c _ => Y c b) := by
  refine (law_prod _).trans (Law.bind_congr _ fun q => Eq.trans ?_ (law_comp (law_idle β) _))
  exact law_congr fun Z => Prod.ext rfl (funext fun b => (plant₂_idle ..).symm)

end Games

variable {α : Type} [HasInput α] {e : α → Unif.Tree} {n u w : α → ℕ} {St Out KX Om Pc Pd Ω R Text Rho Ξ : α → Type}
  [∀ a, Bits (Om a)] [∀ a, Bits (Pc a)] [∀ a, Coded (St a)] [∀ a, Coded (Out a)] [∀ a, Coded (KX a)]
  [∀ a, Coded (Om a)] [∀ a, Coded (Idx (Om a))] [∀ a, Coded (Pc a)] [∀ a, Coded (Idx (Pc a))] [∀ a, Coded (Pd a)]
  [∀ a, Coded (Ω a)] [∀ a, Coded (R a)] [∀ a, Coded (Text a)] [∀ a, Coded (Rho a)] [∀ a, Coded (Ξ a)]
  [∀ a, Zero (St a)] [∀ a, Zero (Out a)] [∀ a, Zero (KX a)] [∀ a, Zero (R a)] [∀ a, AddCommGroup (Pc a)]
  [∀ a, Finite (Pc a)] [∀ a, Finite (Pd a)] [∀ a, Nonempty (Pd a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)]
  [∀ a, Finite (Rho a)] [∀ a, Nonempty (Rho a)] [∀ a, Finite (Ξ a)] [∀ a, Nonempty (Ξ a)]
  {S : ∀ a, System (n a) (u a) (w a) (St a) (Out a) (KX a) (Om a) (Pc a) (Pd a) (Ω a) (R a) (Text a) (Rho a) (Ξ a)}

namespace Components
variable (h : Components e S)
include h

theorem ptime_plantPads : PTime (ext e fun a => (Cell (Om a) (Pc a) → F2) × (Cell (Om a) (Pc a) → V (n a)) ×
    AllPads (n a) (Cell (Om a) (Pc a)) (Pd a)) fun p => plantPads (S p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  components h
  unfold plantPads plant₂
  ptime

theorem ptime_wired : PTime (ext e fun a => Pass.Group (u a) (w a) × V (u a) ×
      (F2 → Record (n a) (u a) (w a) (St a) (KX a)) × Known (n a) (KX a) (Cell (Om a) (Pc a)) ×
      (F2 → Entry (n a) (Cell (Om a) (Pc a)) (R a) (Out a)) × Rho a)
    fun p => wired (S p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
  unfold wired
  ptime [h.obf, h.ptime_body]

/-- First the leaf at g becomes uniform, then all its labels, and then the pads of the unknown labels. -/
theorem labels : SecureGame e fun a => labelGame (S a) := by
  components h
  have : PTime (ext e fun a => (Cell (Om a) (Pc a) → F2) × KX a × (Cell (Om a) (Pc a) → F2 → V (n a)))
    fun p => spread (S p.1) p.2.1 p.2.2.1 p.2.2.2 := by unfold spread; ptime
  have := h.ptime_plantPads
  have pads := LooksUniform.pi (e := e) (ι := fun a => Cell (Om a) (Pc a)) (fun a _ => (S a).pad) h.pad.weaken
  refine .via (fun a (g, β) => law fun k : V (n a) × V (n a) => spread (S a) β ((S a).punc g k.1) ((S a).lab k.2)) ?_
    (.via (fun a (g, β) => law fun k : V (n a) × _ => spread (S a) β ((S a).punc g k.1) k.2) ?_ ?_)
  · exact h.leafKey.through (fun _ (g, _) => g) (fun a (_, β) (k, leaf) => spread (S a) β k ((S a).lab leaf))
      fun _ _ _ => ⟨trivial, rfl, rfl⟩
  · exact (SecureGame.single h.lab).reduction (fun a => V (n a)) (fun _ _ _ => ())
      (fun a (g, β) k L => spread (S a) β ((S a).punc g k) L) fun _ _ _ => ⟨fun _ => trivial, law_prod _, law_prod _⟩
  · exact (SecureGame.single pads).reduction (fun a => V (n a) × (Cell (Om a) (Pc a) → V (n a))) (fun _ _ _ => ())
      (fun a (g, β) (k, ℓ) Y => (((S a).punc g k, ℓ), plantPads (S a) β ℓ fun b c _ => Y c b))
      fun a (g, β) _ => ⟨fun _ => trivial, law_spread (S a) g β, labelGame_right (S a) g β⟩

/-- **The key of a node can be punctured.** Wiring in the values at g does not change the table of the program. After
that, the key is used only as in `labelGame`. -/
theorem puncture : SecureGame e fun a => punctureGame (S a) := by
  components h
  have := h.parts.entry
  have := h.ptime_body
  have := h.ptime_wired
  refine .via (fun a ((g, β), l, χ, χ') => (labelGame (S a) (g, β)).left.bind fun x =>
    law (wired (S a) g l χ' x.1 fun b => (S a).entry l (χ b) g (x.2 b))) ?_ ?_
  · exact h.obfuscator.reduction (fun a => V (n a))
      (fun a ((g, _), l, χ, χ') k => ((body ((S a).whole k) l χ, 0), body ((S a).punc g k) l χ', 1, g,
        fun b => (S a).entry l (χ b) g fun c v => (S a).pad ((S a).lab ((S a).leaf k g) c v) b))
      (fun a ((g, β), _) k text => (reveal (S a) g β k, text))
      (fun _ (_, l, _) agree => ⟨fun k => program_punc k l agree, rfl, rfl⟩)
      (hf := by unfold reveal System.labels; ptime)
  · exact h.labels.reduction Rho (fun _ x _ => x.1)
      (fun a ((g, _), l, χ, χ') ρ x => wired (S a) g l χ' x.1 (fun b => (S a).entry l (χ b) g (x.2 b)) ρ)
      fun a _ _ => ⟨fun _ => trivial, Law.bind_comm (unif (V (n a))) (unif _) _,
        Law.bind_comm (unif (IdealKey (n a) _ (Pd a))) (unif _) _⟩

end Components
end NoAdvice.PathHiding
