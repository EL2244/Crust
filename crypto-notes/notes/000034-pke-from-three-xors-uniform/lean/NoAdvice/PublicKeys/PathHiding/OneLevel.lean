import NoAdvice.PublicKeys.PathHiding.AllGates

/-! # Path hiding: from a node to its child

The garbled obfuscator for the child on the path is moved into the public string, and is then simulated from the child's
program. After that, the node no longer knows the state of that child. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
namespace NoAdvice.PathHiding
open Pke Pke.Path Pke.Path.Pass Pke.Path.Pass.System Unif Fast
reuse Pke.Path.Pass.System in ThreeXors.PublicKeys.PathHiding.HybridsAlongPath : law_split law_reorder

/-- The public string, the key of the child on the path, and the three keys of its sibling. -/
abbrev Fixed (n u w : ℕ) (Pc : Type) : Type := (Pass.Group u w → Pc) × V n × V n × V n × V n

/-- Two experiments are equal because they draw the same coins in the same order. -/
scoped macro "same_coins" : tactic => `(tactic|
  (simp only [law, unif_prod, Law.bind_bind, Law.map_bind, Law.bind_map, Law.map_map] <;> rfl))

section Games
variable {n u w : ℕ} {St Out KX Om Pc Pd Ω R Text Rho Ξ : Type} [Bits Om] [Bits Pc]
  (S : System n u w St Out KX Om Pc Pd Ω R Text Rho Ξ) [Zero St] [Zero Out] [Zero KX] [Zero R] [AddCommGroup Pc]
  [Finite Pc] [Finite Pd] [Nonempty Pd] [Finite Ω] [Nonempty Ω] [Finite Rho] [Nonempty Rho] [Finite Ξ] [Nonempty Ξ]

/-- An honest node at level l in the state s. -/
def honestNode (l : V u) (s : St) (r : (Pass.Group u w → Pc) × V n × Kids n × Rho) : Node n u w Pc Text :=
  let (pub, k, kids, ρ) := r
  (k, S.obf (S.normal l s (S.whole k) kids, 0) ρ, pub)

section Direction
/-! The node is at level l and in the state s, and the path goes on in the direction b. -/
variable (l : V u) (s : St) (b : F2)

/-- The child on the path has the seed σ, and the key μ for its masks. -/
def children (y : Fixed n u w Pc) (σ μ : V n) : Children n u w St KX :=
  (b, S.record (Frame.succ l) (S.next s (b + 1)) y.2.2, (Frame.succ l, S.next s b, S.whole y.2.1, σ), μ)

/-- The node with the threshold τ. -/
def midway (τ : ℕ) : Law (Node n u w Pc Text) :=
  (unif (Fixed n u w Pc × V n × V n)).bind fun (y, σ, μ) => law (thresholdNode S l (children S l s b y σ μ) y.1 τ)

/-- The data of the honest node with the key k, whose child on the path has the seed σ and the key c for coins. -/
def honestData (y : Fixed n u w Pc) (σ c k : V n) : Datum n u w St Out KX Om Pc R :=
  (S.normal l s (S.whole k) fun b' => if b' = b then (y.2.1, σ, c) else y.2.2, 0)

/-- Its data once the seed and the state of that child are gone. -/
def spentData (y : Fixed n u w Pc) (μ c k : V n) : Datum n u w St Out KX Om Pc R :=
  (body (S.whole k) l fun b' =>
    if b' = b then spent (S.whole y.2.1) (S.whole c) μ else S.record (Frame.succ l) (S.next s (b + 1)) y.2.2, 0)

/-- Its data at the threshold τ. -/
def thresholdData (τ : ℕ) (y : Fixed n u w Pc) (σ μ c k : V n) : Datum n u w St Out KX Om Pc R :=
  (body (S.whole k) l (atThreshold (children S l s b y σ μ) (S.whole c) τ), 0)

/-- The honest node, if its level of the public string is the garbling plus v. -/
def shiftedNode (y : Fixed n u w Pc) (σ : V n) (v : V w → Pc) (r : V n × V n × Rho) : Node n u w Pc Text :=
  let (c, k, ρ) := r
  (k, S.obf (honestData S l s b y σ c k) ρ,
    put y.1 l fun j => S.pieces (Frame.succ l, S.next s b, S.whole y.2.1, σ) j + v j)

/-- The node that has lost the seed, if its level of the public string is the garbling v under a mask. -/
def spentNode (y : Fixed n u w Pc) (v : V w → Pc) (r : V n × V n × V n × Rho) : Node n u w Pc Text :=
  let (μ, c, k, ρ) := r
  (k, S.obf (spentData S l s b y μ c k) ρ, put y.1 l fun j => v j + S.mask μ j)

/-- The node, made from an honest child. -/
def fromChild : Law (Node n u w Pc Text) :=
  (law (honestNode S (Frame.succ l) (S.next s b))).bind fun child => law (up S l (b, S.next s (b + 1)) child)

/-- With the threshold 0, every garbled gate comes from the seed, as in the honest node. -/
theorem program_first (inner : num l ≠ S.depth) (y : Fixed n u w Pc) (σ μ c k : V n) :
    S.program (honestData S l s b y σ c k) = S.program (thresholdData S l s b 0 y σ μ c k) := by
  have zero : num (0 : V (w + 1)) = 0 := by simp [num]
  unfold honestData thresholdData
  funext x
  by_cases on : x.1 = b
  · simp [atThreshold, children, Parts.program, Frame.normal, body, Parts.entry, Parts.hidden, Frame.record, inner, on,
      zero, num_bin]
  · simp [atThreshold, children, Parts.program, Frame.normal, body, inner, on, F2.add_one_eq_of_ne on]

/-- With the threshold past all the gates, the seed is never read. -/
theorem program_last (y : Fixed n u w Pc) (σ μ c k : V n) :
    S.program (thresholdData S l s b (2 ^ w) y σ μ c k) = S.program (spentData S l s b y μ c k) := by
  unfold thresholdData spentData
  funext x
  by_cases on : x.1 = b <;>
    simp [atThreshold, children, Parts.program, body, spent, Parts.entry, Parts.hidden, on, num_threshold, num_lt]

/-- A uniform level of the public string is the garbling plus a uniform mask. -/
theorem law_honestNode : law (honestNode S l s) = (unif (Fixed n u w Pc × V n)).bind fun y =>
    (unif (V w → Pc)).bind fun v => law (shiftedNode S l s b y.1 y.2 v) := by
  rw [← law_comp (law_split l b fun k σ => S.pieces (Frame.succ l, S.next s b, S.whole k, σ))]
  same_coins

/-- The simulated garbling contains an honest child. -/
theorem fromChild_eq : fromChild S l s b = (unif (Fixed n u w Pc)).bind fun y =>
    (outerGame S (Frame.succ l, S.next s b, S.whole y.2.1)).right.bind fun v => law (spentNode S l s b y v) := by
  dsimp only [fromChild, outerGame]
  refine Eq.trans ?_ ((congrArg (·.bind fun q => law fun r =>
    up S l (b, S.next s (b + 1)) (honestNode S (Frame.succ l) (S.next s b) q.1) (q.2, r))
    (law_reorder (Ξ := Ξ)).symm).trans ?_) <;> same_coins

end Direction

/-- An honest inner node looks like one with the threshold 0, whose public string hides the garbling under a mask. -/
def enterGame : V u × St × F2 → Game (Node n u w Pc Text)
  | (l, s, b) => { legal := num l ≠ S.depth, left := law (honestNode S l s), right := midway S l s b 0 }

/-- Past the last gate, the node no longer uses the seed of its child, and can be made from the child's program. -/
def leaveGame : V u × St × F2 → Game (Node n u w Pc Text)
  | (l, s, b) => { left := midway S l s b (2 ^ w), right := fromChild S l s b }

/-- The view that comes from an honest inner node looks like the one that comes from its honest child. -/
def levelGame : Trail St × V u × St × F2 → Game (View n u w Om Pc Text)
  | (path, l, s, b) =>
    { legal := num l ≠ S.depth
      left := (law (honestNode S l s)).bind (view S path (num l))
      right := (fromChild S l s b).bind (view S path (num l)) }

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

theorem ptime_children :
    PTime (ext e fun a => (V (u a) × St a × F2) × Fixed (n a) (u a) (w a) (Pc a) × V (n a) × V (n a))
      fun p => children (S p.1) p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  unfold children
  ptime [h.ptime_record, h.ptime_succ, h.tree.next, h.whole]

/-- The mask becomes pseudorandom, and then the obfuscator hides the change of the data. -/
theorem enter : SecureGame e fun a => enterGame (S a) := by
  components h
  have := h.ptime_normal
  have := h.ptime_put
  have := h.ptime_children
  refine .via (fun a (l, s, b) => (unif (Fixed (n a) (u a) (w a) (Pc a) × V (n a))).bind fun y =>
    (law (S a).mask).bind fun v => law (shiftedNode (S a) l s b y.1 y.2 v)) ?_ ?_
  · exact (SecureGame.single h.mask.symm).reduction_random (fun a => Fixed (n a) (u a) (w a) (Pc a) × V (n a))
      (fun a => V (n a) × V (n a) × Rho a) (fun _ _ _ => ()) (fun a (l, s, b) y => shiftedNode (S a) l s b y.1 y.2)
      (fun a (l, s, b) _ => ⟨fun _ => trivial, law_honestNode (S a) l s b, rfl⟩)
      (hf := by unfold shiftedNode honestData; ptime [h.obf, h.pieces, h.ptime_succ, h.tree.next])
  · refine h.obfuscator.reduction (fun a => (Fixed (n a) (u a) (w a) (Pc a) × V (n a) × V (n a)) × V (n a) × V (n a))
      (fun a (l, s, b) ((y, σ, μ), c, k) => (honestData (S a) l s b y σ c k, thresholdData (S a) l s b 0 y σ μ c k))
      (fun a (l, s, b) ((y, σ, μ), _, k) text => (k, text, put y.1 l (masked (S a) (children (S a) l s b y σ μ))))
      (fun a (l, s, b) inner => ⟨fun _ => program_first (S a) l s b inner .., ?_, ?_⟩)
      (by unfold honestData thresholdData; ptime [h.ptime_body, h.ptime_atThreshold]) (by ptime [h.ptime_masked])
    all_goals
      dsimp only [enterGame, midway, obfuscatorGame]
      same_coins

/-- The obfuscator hides that the seed is dropped, and then the garbling is simulated. -/
theorem leave : SecureGame e fun a => leaveGame (S a) := by
  components h
  have := h.ptime_put
  have := h.ptime_children
  have := h.ptime_body
  have := h.ptime_succ
  have := h.tree.next
  have : PTime (ext e fun a => (V (u a) × St a × F2) × Fixed (n a) (u a) (w a) (Pc a) × V (n a) × V (n a) × V (n a))
      fun p => spentData (S p.1) p.2.1.1 p.2.1.2.1 p.2.1.2.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
    unfold spentData
    ptime [h.ptime_spent, h.ptime_record]
  refine .via (fun a (l, s, b) => (unif (Fixed (n a) (u a) (w a) (Pc a))).bind fun y =>
    (outerGame (S a) (Frame.succ l, (S a).next s b, (S a).whole y.2.1)).left.bind fun v =>
      law (spentNode (S a) l s b y v)) ?_ ?_
  · refine h.obfuscator.reduction (fun a => (Fixed (n a) (u a) (w a) (Pc a) × V (n a) × V (n a)) × V (n a) × V (n a))
      (fun a (l, s, b) ((y, σ, μ), c, k) =>
        (thresholdData (S a) l s b (2 ^ w a) y σ μ c k, spentData (S a) l s b y μ c k))
      (fun a (l, s, b) ((y, σ, μ), _, k) text => (k, text, put y.1 l (masked (S a) (children (S a) l s b y σ μ))))
      (fun a (l, s, b) _ => ⟨fun _ => program_last (S a) l s b .., ?_, ?_⟩)
      (by unfold thresholdData; have := h.few_gates; ptime [h.ptime_atThreshold]) (by ptime [h.ptime_masked])
    all_goals
      dsimp only [leaveGame, midway, obfuscatorGame, outerGame]
      same_coins
  · exact h.outer.reduction_random (fun a => Fixed (n a) (u a) (w a) (Pc a))
      (fun a => V (n a) × V (n a) × V (n a) × Rho a)
      (fun a (l, s, b) y => (Frame.succ l, (S a).next s b, (S a).whole y.2.1))
      (fun a (l, s, b) => spentNode (S a) l s b)
      (fun a (l, s, b) _ => ⟨fun _ => trivial, rfl, fromChild_eq (S a) l s b⟩)
      (hf := by unfold spentNode; ptime [h.obf, h.parts.mask])

/-- **One level of the path.** The threshold is introduced, passes all the gates, and is removed again. -/
theorem level [∀ a, LinearBits (Pc a)] : SecureGame e fun a => levelGame (S a) := by
  components h
  have := h.ptime_children
  have := h.few_levels
  refine .via (fun a (path, l, s, b) => (midway (S a) l s b 0).bind (view (S a) path (num l))) ?_
    (.via (fun a (path, l, s, b) => (midway (S a) l s b (2 ^ w a)).bind (view (S a) path (num l))) ?_ ?_)
  · exact h.enter.sample h.view_samplable (fun _ (_, node) => node) (fun _ (path, l, _) => (path, num l))
      (fun _ _ x => x) fun _ _ inner => ⟨inner, rfl, rfl⟩
  · exact h.pass.reduction (fun a => Fixed (n a) (u a) (w a) (Pc a) × V (n a) × V (n a))
      (fun a (path, l, s, b) (y, σ, μ) => (path, l, children (S a) l s b y σ μ, y.1)) (fun _ _ _ x => x)
      fun _ _ _ => ⟨fun _ => trivial, rfl, rfl⟩
  · exact h.leave.sample h.view_samplable (fun _ (_, node) => node) (fun _ (path, l, _) => (path, num l))
      (fun _ _ x => x) fun _ _ _ => ⟨trivial, rfl, rfl⟩

end Components
end NoAdvice.PathHiding
