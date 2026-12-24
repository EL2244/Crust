import NoAdvice.PublicKeys.PathHiding.OneGate
import NoAdvice.PublicKeys.PathHiding.Views

/-! # Path hiding: moving the whole garbling into the public string

At each gate of a node, the view can be made by someone who knows the key of the node only away from that gate. Such a
person does not notice that the threshold passes the gate. So it can pass all the gates. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
namespace NoAdvice.PathHiding
open Pke Pke.Path Pke.Path.Pass Pke.Path.Pass.System Unif Fast

section Games
variable {n u w : ℕ} {St Out KX Om Pc Pd Ω R Text Rho Ξ : Type} [Bits Om] [Bits Pc]
  (S : System n u w St Out KX Om Pc Pd Ω R Text Rho Ξ) [Zero St] [Zero Out] [Zero KX] [Zero R] [AddCommGroup Pc]
  [Finite Pc] [Finite Pd] [Nonempty Pd] [Finite Ω] [Nonempty Ω] [Finite Rho] [Nonempty Rho] [Finite Ξ] [Nonempty Ξ]

/-- The node at level l with the threshold τ. Its level of the public string holds the masked garbling. -/
def thresholdNode (l : V u) (C : Children n u w St KX) (pub : Pass.Group u w → Pc) (τ : ℕ) (r : V n × V n × Rho) :
    Node n u w Pc Text :=
  let (c, k, ρ) := r
  (k, S.obf (body (S.whole k) l (atThreshold C (S.whole c) τ), 0) ρ, put pub l (masked S C))

/-- The path, and the level, the children and the public string of a node on it. -/
abbrev Position (n u w : ℕ) (St KX Pc : Type) : Type := Trail St × V u × Children n u w St KX × (Pass.Group u w → Pc)

/-- The view that comes from the node with the threshold τ. -/
def thresholdView (x : Position n u w St KX Pc) (τ : ℕ) : Law (View n u w Om Pc Text) :=
  let (path, l, C, pub) := x
  (law (thresholdNode S l C pub τ)).bind (view S path (num l))

/-- That view, made without the key at the gate j. -/
def gateView (x : Position n u w St KX Pc) (j τ : ℕ) : Law (View n u w Om Pc Text) :=
  let (path, l, C, pub) := x
  (nodeAt S l C j τ).bind fun node =>
    viewKnown S (l, bin w j) (bits (publicAt S C j)) path (num l) (node, put pub l (masked S C))

/-- The view does not need the key at the gate j. -/
def gateGame : Position n u w St KX Pc × ℕ × ℕ → Game (View n u w Om Pc Text)
  | (x, j, τ) => { left := thresholdView S x τ, right := gateView S x j τ }

/-- The threshold moves past all the gates. -/
def passGame (x : Position n u w St KX Pc) : Game (View n u w Om Pc Text) where
  left := thresholdView S x 0
  right := thresholdView S x (2 ^ w)

theorem cells_thresholdNode (l : V u) (C : Children n u w St KX) (pub : Pass.Group u w → Pc) (j τ r) :
    S.cells (thresholdNode S l C pub τ r).2.2 (l, bin w j) = bits (publicAt S C j) := by
  simp [System.cells, thresholdNode, System.put, publicAt]

theorem gateView_eq (path : Trail St) (l : V u) (C : Children n u w St KX) (pub : Pass.Group u w → Pc) (j τ : ℕ) :
    gateView S (path, l, C, pub) j τ = (unif (V n × V n × Rho)).bind fun r =>
      (knownGame S ((path, (l, bin w j), bits (publicAt S C j)), num l, thresholdNode S l C pub τ r)).right := by
  simp only [unif_prod, Law.bind_bind, Law.map_bind]
  rfl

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

theorem gate : SecureGame e fun a => gateGame (S a) := by
  components h
  have := h.few_levels
  exact h.known.reduction (fun a => V (n a) × V (n a) × Rho a)
    (fun a ((path, l, C, pub), j, τ) r =>
      ((path, (l, bin _ j), bits (publicAt (S a) C j)), num l, thresholdNode (S a) l C pub τ r))
    (fun _ _ _ x => x)
    (fun a ((path, l, C, pub), j, τ) _ =>
      ⟨fun r => ⟨le_rfl, cells_thresholdNode (S a) l C pub j τ r⟩, rfl, gateView_eq (S a) path l C pub j τ⟩)
    (by
      unfold thresholdNode
      ptime [h.ptime_publicAt, h.obf, h.ptime_body, h.ptime_atThreshold, h.ptime_put, h.ptime_masked])

/-- **The threshold moves past all the gates.** -/
theorem pass [∀ a, LinearBits (Pc a)] : SecureGame e fun a => passGame (S a) := by
  components h
  have := h.few_gates
  have := h.few_levels
  have := h.ptime_publicAt
  have := h.ptime_put
  have := h.ptime_masked
  refine .chain (fun a => thresholdView (S a)) (fun a => 2 ^ w a) (fun _ _ => ⟨rfl, rfl⟩)
    (.via (fun a (x, j) => gateView (S a) x j j) ?_ (.via (fun a (x, j) => gateView (S a) x j (j + 1)) ?_ ?_))
  · exact h.gate.special (fun _ (x, j) => (x, j, j)) fun _ _ _ => ⟨trivial, rfl, rfl⟩
  · exact h.switch.sample h.viewKnown_samplable (fun _ ((_, l, C, _), j) => (l, C, j))
      (fun a ((path, l, C, _), j) => ((path, (l, bin _ j), bits (publicAt (S a) C j)), num l))
      (fun a ((_, l, C, pub), _) node => (node, put pub l (masked (S a) C))) fun _ _ lt => ⟨lt, rfl, rfl⟩
  · exact h.gate.symm.special (fun _ (x, j) => (x, j, j + 1)) fun _ _ _ => ⟨trivial, rfl, rfl⟩

end Components
end NoAdvice.PathHiding
