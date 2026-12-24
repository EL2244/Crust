import NoAdvice.PublicKeys.PathHiding.OneLevel

/-! # Path hiding: down the path

The honest node moves down the path, one level at a time. Once it is the leaf, the view depends only on the states
beside the path and on the output at the leaf. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
namespace NoAdvice.PathHiding
open Pke Pke.Path Pke.Path.Pass Pke.Path.Pass.System Unif Fast

/-- No algorithm finds two roots that differ only along one path, and whose encodings it can tell apart. -/
def _root_.NoAdvice.HidesPaths {α : Type} [HasInput α] (e : α → Unif.Tree) {St Out R E : α → Type} {d : α → ℕ}
    [∀ a, Coded (St a)] [∀ a, Coded (E a)] [∀ a, Finite (R a)] [∀ a, Nonempty (R a)]
    (B : ∀ a, Encoding (St a) (Out a) (R a) (E a) (d a)) (P : ∀ a, Program (St a) (Out a)) : Prop :=
  Secure (sub (ext e fun a => St a × St a × V (d a)) fun p => (P p.1).AgreeOff p.2.1 p.2.2.1 p.2.2.2)
    (fun p => law ((B p.1.1).enc p.1.2.1)) fun p => law ((B p.1.1).enc p.1.2.2.1)

/-- The same as a game. -/
def pathGame {St Out R E : Type} {d : ℕ} [Finite R] [Nonempty R] (B : Encoding St Out R E d) (P : Program St Out) :
    St × St × V d → Game E
  | (s, s', z) => { legal := P.AgreeOff s s' z, left := law (B.enc s), right := law (B.enc s') }

theorem hidesPaths_iff {α : Type} [HasInput α] {e : α → Unif.Tree} {St Out R E : α → Type} {d : α → ℕ}
    [∀ a, Coded (St a)] [∀ a, Coded (E a)] [∀ a, Finite (R a)] [∀ a, Nonempty (R a)]
    {B : ∀ a, Encoding (St a) (Out a) (R a) (E a) (d a)}
    {P : ∀ a, Program (St a) (Out a)} : HidesPaths e B P ↔ SecureGame e fun a => pathGame (B a) (P a) :=
  ⟨fun h => ⟨h⟩, fun h => h.secure⟩

section Games
variable {n u w : ℕ} {St Out KX Om Pc Pd Ω R Text Rho Ξ : Type} [Bits Om] [Bits Pc]
  (S : System n u w St Out KX Om Pc Pd Ω R Text Rho Ξ) [Zero St] [Zero Out] [Zero KX] [Zero R] [AddCommGroup Pc]
  [Finite Pc] [Finite Pd] [Nonempty Pd] [Finite Ω] [Nonempty Ω] [Finite Rho] [Nonempty Rho] [Finite Ξ] [Nonempty Ξ]

/-- The directions of the path from the root s to the leaf z, and the states beside it. -/
def trail (s : St) (z : V S.depth) : Trail St := List.ofFn fun i => (z i, S.leaving s z i)

/-- The view that comes from the honest node at depth i on that path. -/
def viewFrom (s : St) (z : V S.depth) (i : ℕ) : Law (View n u w Om Pc Text) :=
  (law (honestNode S (bin u i) (S.node s ((List.ofFn z).take i)))).bind (view S (trail S s z) i)

/-- The encoding looks like the view that comes from the leaf z. -/
def descentGame : St × V S.depth → Game (View n u w Om Pc Text)
  | (s, z) => { left := law (S.encoding.enc s), right := viewFrom S s z S.depth }

/-- Leaves with the same output look alike. -/
def leafGame : St × St → Game (Node n u w Pc Text)
  | (s, s') =>
    { legal := S.out s = S.out s'
      left := law (honestNode S (bin u S.depth) s)
      right := law (honestNode S (bin u S.depth) s') }

theorem viewFrom_zero (s : St) (z : V S.depth) : law (S.encoding.enc s) = viewFrom S s z 0 := by
  rw [viewFrom, show bin u 0 = 0 from funext fun _ => by simp [bin, binDigit]]
  rfl

theorem viewFrom_depth (s : St) (z : V S.depth) : viewFrom S s z S.depth =
    (law (honestNode S (bin u S.depth) (S.node s (List.ofFn z)))).bind (view S (trail S s z) S.depth) := by
  rw [viewFrom, List.take_of_length_le List.length_ofFn.le]

/-- Consecutive depths are the two sides of `levelGame`. -/
theorem viewFrom_succ (depth : S.depth < 2 ^ u) (s : St) (z : V S.depth) {i : ℕ} (lt : i < S.depth) :
    let G := levelGame S (trail S s z, bin u i, S.node s ((List.ofFn z).take i), (List.ofFn z).getD i 0)
    G.legal ∧ viewFrom S s z i = G.left ∧ viewFrom S s z (i + 1) = G.right := by
  have value : num (bin u i) = i := num_bin (lt.trans depth)
  have bit : (List.ofFn z).getD i 0 = z ⟨i, lt⟩ := by simp [lt]
  have beside : (trail S s z).getD i (0, 0) =
      (z ⟨i, lt⟩, S.next (S.node s ((List.ofFn z).take i)) (z ⟨i, lt⟩ + 1)) := by
    simp [trail, lt, Program.leaving, Path.leave, Program.node, treeLeaf]
  simp only [levelGame, fromChild, viewFrom, Frame.succ, value, bit, ← beside, true_and]
  rw [List.take_succ_eq_append_getElem (by simpa using lt), Program.node_append, List.getElem_ofFn]
  exact ⟨lt.ne, rfl⟩

theorem program_leaf (depth : S.depth < 2 ^ u) {s s' : St} (out : S.out s = S.out s') (k : KX) (kids : Kids n) :
    S.program (S.normal (bin u S.depth) s k kids, 0) = S.program (S.normal (bin u S.depth) s' k kids, 0) :=
  funext fun _ => by simp [Parts.program, Frame.normal, num_bin depth, out]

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
variable (h : Components e S) (depth : ∀ a, (S a).depth < 2 ^ u a)
include h

theorem ptime_trail : PTime (ext e fun a => St a × V (S a).depth) fun p => trail (S p.1) p.2.1 p.2.2 := by
  components h
  unfold trail
  ptime [h.tree.leaving h.states h.system.depth]

include depth

/-- The program of a leaf returns its output and nothing else. -/
theorem leaf : SecureGame e fun a => leafGame (S a) := by
  components h
  have := h.ptime_normal
  refine h.obfuscator.reduction (fun a => (Pass.Group (u a) (w a) → Pc a) × V (n a) × Kids (n a))
    (fun a (s, s') (_, k, kids) => (((S a).normal (bin _ (S a).depth) s ((S a).whole k) kids, 0),
      ((S a).normal (bin _ (S a).depth) s' ((S a).whole k) kids, 0)))
    (fun _ _ (pub, k, _) text => (k, text, pub))
    fun a (s, s') out => ⟨fun _ => program_leaf (S a) (depth a) out _ _, ?_, ?_⟩
  all_goals
    dsimp only [leafGame, obfuscatorGame]
    same_coins

variable [∀ a, LinearBits (Pc a)]

/-- There is one hybrid for each depth. -/
theorem descent : SecureGame e fun a => descentGame (S a) := by
  components h
  have := h.ptime_trail
  have := h.tree.node h.states
  refine .chain (fun a (s, z) => viewFrom (S a) s z) (fun a => (S a).depth)
    (fun a (s, z) => ⟨viewFrom_zero (S a) s z, rfl⟩) ?_
  exact h.level.special
    (fun a ((s, z), i) => (trail (S a) s z, bin _ i, (S a).node s ((List.ofFn z).take i), (List.ofFn z).getD i 0))
    fun a ((s, z), _) lt => viewFrom_succ (S a) (depth a) s z lt

/-- **The encoding hides paths from algorithms.** Go down the path from one root, change the leaf, and go back up. -/
theorem hidesPaths : HidesPaths e (fun a => (S a).encoding) fun a => (S a).toProgram := by
  components h
  have := h.ptime_trail
  have := h.tree.node h.states
  rw [hidesPaths_iff]
  refine .via (fun a (s, _, z) => viewFrom (S a) s z (S a).depth) ?_
    (.via (fun a (_, s', z) => viewFrom (S a) s' z (S a).depth) ?_ ?_)
  · exact (h.descent depth).special (fun _ (s, _, z) => (s, z)) fun _ _ _ => ⟨trivial, rfl, rfl⟩
  · refine (h.leaf depth).sample h.view_samplable
      (fun a (s, s', z) => ((S a).node s (List.ofFn z), (S a).node s' (List.ofFn z)))
      (fun a (s, _, z) => (trail (S a) s z, (S a).depth)) (fun _ _ x => x)
      fun a (s, s', z) agree => ⟨agree.1, viewFrom_depth (S a) s z, (viewFrom_depth (S a) s' z).trans ?_⟩
    rw [show trail (S a) s' z = trail (S a) s z by rw [trail, trail, agree.2]]
    rfl
  · exact (h.descent depth).symm.special (fun _ (_, s', z) => (s', z)) fun _ _ _ => ⟨trivial, rfl, rfl⟩

end Components
end NoAdvice.PathHiding
