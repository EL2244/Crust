import Mathlib
import NoAdvice.Method.Private
import NoAdvice.PublicKeys.PathHiding.Puncturing

/-! # Path hiding: moving one garbled gate into the public string

The garbled gates below a threshold are read from the masked public string, and the others are computed from the seed of
the child. Moving the threshold past one gate goes unnoticed by someone who knows the key of the node only away from
that gate. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
namespace NoAdvice.PathHiding
open Pke Pke.Path Pke.Path.Pass Pke.Path.Pass.System Unif Fast
reuse Pke.Path.Pass.System in ThreeXors.PublicKeys.PathHiding.SwitchingOneGate : garbled entry_punc bind_garbled

/-- The direction of the child on the path, the record of its sibling, its seed, and the key of its masks. -/
abbrev Children (n u w : ℕ) (St KX : Type) : Type := F2 × Record n u w St KX × Seed n u St KX × V n

section Games
variable {n u w : ℕ} {St Out KX Om Pc Pd Ω R Text Rho Ξ : Type} [Bits Om] [Bits Pc]
  (S : System n u w St Out KX Om Pc Pd Ω R Text Rho Ξ) [Zero St] [Zero Out] [Zero KX] [Zero R] [AddCommGroup Pc]
  [Finite Pc] [Finite Pd] [Nonempty Pd] [Finite Ω] [Nonempty Ω] [Finite Rho] [Nonempty Rho] [Finite Ξ] [Nonempty Ξ]

/-- Given the key punctured at g, the coins that it gives at g look uniform. -/
def coinGame (g : Pass.Group u w) : Game (KX × Ω) where
  left := law fun c => (S.punc g c, S.coin (S.leaf c g))
  right := law fun c : V n × Ω => (S.punc g c.1, c.2)

/-- A punctured key, and an inner garbling of x with coins of its own. -/
def freshlyGarbled (g : Pass.Group u w) (p : Om × Pc) (act : Cell Om Pc → Pd) (x : Pass.Hidden n u w St KX Pc) :
    Law (KX × R) :=
  law fun q : V n × Ω × _ => (S.punc g q.1, S.garble q.2.1 x (plant₂ act (bits p) q.2.2))

/-- It goes unnoticed that the coins of the inner garbling come from the key. -/
def freshGame : Pass.Group u w × Pass.Hidden n u w St KX Pc × (Om × Pc) × (Cell Om Pc → Pd) → Game (KX × R)
  | (g, x, p, act) => { left := garbled S g p act x, right := freshlyGarbled S g p act x }

/-- `innerGame`, if the coins come from a key that is known away from the group g. -/
def keyedInnerGame : Pass.Group u w × Pass.Hidden n u w St KX Pc × Pass.Hidden n u w St KX Pc × (Om × Pc) ×
    (Cell Om Pc → Pd) → Game (KX × R)
  | (g, x, x', p, act) =>
    { legal := Pass.choose S.piece x p = Pass.choose S.piece x' p
      left := garbled S g p act x
      right := garbled S g p act x' }

/-- The records of the children, if the child on the path has the key c for its coins and the threshold τ. -/
def atThreshold (C : Children n u w St KX) (c : KX) (τ : ℕ) (b : F2) : Record n u w St KX :=
  let (direction, sibling, seed, μ) := C
  if b = direction then (seed, c, μ, bin (w + 1) τ) else sibling

/-- The masked garbling of the obfuscator for the child on the path. -/
def masked (C : Children n u w St KX) (j : V w) : Pc := let (_, _, seed, μ) := C; S.pieces seed j + S.mask μ j

/-- The public input of the inner garbling at the gate j. -/
def publicAt (C : Children n u w St KX) (j : ℕ) : Om × Pc := (S.wiring (bin w j), masked S C (bin w j))

/-- Its hidden input, under the threshold τ. -/
def hiddenAt (C : Children n u w St KX) (j τ : ℕ) : Pass.Hidden n u w St KX Pc :=
  let (_, _, seed, μ) := C
  S.hidden (seed, 0, μ, bin (w + 1) τ) (bin w j)

/-- The program of the node at level l with the threshold τ, and what is known of its key at the gate j. -/
def nodeAt (l : V u) (C : Children n u w St KX) (j τ : ℕ) : Law (Known n KX (Cell Om Pc) × Text) :=
  (unif (V n)).bind fun c => (unif (V n)).bind fun k => law fun ρ =>
    (reveal S (l, bin w j) (bits (publicAt S C j)) k, S.obf (body (S.whole k) l (atThreshold C (S.whole c) τ), 0) ρ)

/-- The punctured node, made around a punctured key for coins and an inner garbling at the gate j. -/
def around (l : V u) (C : Children n u w St KX) (j : ℕ) (q : IdealKey n (Cell Om Pc) Pd) (x : KX × R) (ρ : Rho) :
    Known n KX (Cell Om Pc) × Text :=
  wired S (l, bin w j) l (atThreshold C x.1 j) (S.punc (l, bin w j) q.1.1, q.1.2) (fun b =>
    if b = C.1 then (0, x.2, 0) else S.entry l C.2.1 (l, bin w j) (plantPads S (bits (publicAt S C j)) q.1.2 q.2 b)) ρ

/-- The node in which only the inner garbling at the gate j depends on τ. -/
def isolated (l : V u) (C : Children n u w St KX) (j τ : ℕ) : Law (Known n KX (Cell Om Pc) × Text) :=
  (unif (IdealKey n (Cell Om Pc) Pd)).bind fun q =>
    (garbled S (l, bin w j) (publicAt S C j) (fun c => (S.pad (q.1.2 c) C.1).2) (hiddenAt S C j τ)).bind fun x =>
      law (around S l C j q x)

/-- A threshold on either side of the gate j matters only for the inner garbling at j. -/
def isolationGame : (V u × Children n u w St KX × ℕ) × ℕ → Game (Known n KX (Cell Om Pc) × Text)
  | ((l, C, j), τ) => { legal := j < 2 ^ w ∧ j ≤ τ ∧ τ ≤ j + 1, left := nodeAt S l C j τ, right := isolated S l C j τ }

/-- The threshold moves past the gate j. -/
def switchGame : V u × Children n u w St KX × ℕ → Game (Known n KX (Cell Om Pc) × Text)
  | (l, C, j) => { legal := j < 2 ^ w, left := nodeAt S l C j j, right := nodeAt S l C j (j + 1) }

theorem num_threshold {τ : ℕ} (le : τ ≤ 2 ^ w) : num (bin (w + 1) τ) = τ :=
  num_bin (le.trans_lt (Nat.pow_lt_pow_succ one_lt_two))

/-- Away from the gate j, it does not matter on which side of j the threshold lies. -/
theorem entry_atThreshold (l : V u) (C : Children n u w St KX) {j τ : ℕ} (near : j < 2 ^ w ∧ j ≤ τ ∧ τ ≤ j + 1)
    (c : V n) (b g P) (ne : g ≠ (l, bin w j)) :
    S.entry l (atThreshold C (S.whole c) τ b) g P = S.entry l (atThreshold C (S.punc (l, bin w j) c) j b) g P := by
  dsimp only [atThreshold]
  split_ifs
  · refine entry_punc ne (fun i gate => ?_) ..
    have : num i ≠ j := fun eq => gate ((bin_num i).symm.trans (congrArg (bin w) eq))
    rw [num_threshold (by omega), num_threshold (by omega)]
    omega
  · rfl

/-- Removing the mask from the public string gives the same garbled gate as the seed. -/
theorem choose_hiddenAt [LinearBits Pc] (C : Children n u w St KX) {j : ℕ} (lt : j < 2 ^ w) :
    Pass.choose S.piece (hiddenAt S C j j) (publicAt S C j) =
      Pass.choose S.piece (hiddenAt S C j (j + 1)) (publicAt S C j) := by
  simp [hiddenAt, Parts.hidden, num_threshold lt.le, num_threshold (τ := j + 1) lt, num_bin lt, Pass.choose, publicAt,
    masked, System.pieces, add_assoc, LinearBits.add_self]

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

theorem coinsAt : SecureGame e fun a => coinGame (S a) := by
  components h
  have := h.parts.coin
  refine .via (fun a g => law fun c : V (n a) × V (n a) => ((S a).punc g c.1, (S a).coin c.2)) ?_ ?_
  · exact h.leafKey.through (fun _ g => g) (fun a _ (k, leaf) => (k, (S a).coin leaf)) fun _ _ _ => ⟨trivial, rfl, rfl⟩
  · exact (SecureGame.single h.coin).reduction (fun a => V (n a)) (fun _ _ _ => ())
      (fun a g c ω => ((S a).punc g c, ω)) fun _ _ _ => ⟨fun _ => trivial, law_prod _, law_prod _⟩

theorem fresh : SecureGame e fun a => freshGame (S a) := by
  components h
  have := h.parts.garble
  exact h.coinsAt.reduction (fun a => Cell (Om a) (Pc a) → F2 → Pd a) (fun _ (g, _) _ => g)
    (fun a (_, x, p, act) Z (k, ω) => (k, (S a).garble ω x (plant₂ act (bits p) Z)))
    (fun _ _ _ => ⟨fun _ => trivial, law_prod _,
      (law_equiv ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _)) _).symm.trans (law_prod _)⟩)
    (hf := by unfold plant₂; ptime)

/-- The inner garbling is still secure if its coins come from a key that is known away from its group. -/
theorem keyedInner : SecureGame e fun a => keyedInnerGame (S a) := by
  components h
  refine .via (fun a (g, x, _, p, act) => freshlyGarbled (S a) g p act x) ?_
    (.via (fun a (g, _, x', p, act) => freshlyGarbled (S a) g p act x') ?_ ?_)
  · exact h.fresh.special (fun _ (g, x, _, rest) => (g, x, rest)) fun _ _ _ => ⟨trivial, rfl, rfl⟩
  · exact h.inner.reduction (fun a => V (n a)) (fun _ (_, rest) _ => rest) (fun a (g, _) c r => ((S a).punc g c, r))
      fun _ _ same => ⟨fun _ => same, law_prod _, law_prod _⟩
  · exact h.fresh.symm.special (fun _ (g, _, rest) => (g, rest)) fun _ _ _ => ⟨trivial, rfl, rfl⟩

theorem ptime_atThreshold : PTime (ext e fun a => Children (n a) (u a) (w a) (St a) (KX a) × KX a × ℕ)
    fun p => atThreshold p.2.1 p.2.2.1 p.2.2.2 := by
  components h
  unfold atThreshold
  ptime

theorem ptime_masked : PTime (ext e fun a => Children (n a) (u a) (w a) (St a) (KX a)) fun p => masked (S p.1) p.2 := by
  components h
  unfold masked
  ptime [h.pieces, h.parts.mask]

theorem ptime_publicAt : PTime (ext e fun a => Children (n a) (u a) (w a) (St a) (KX a) × ℕ)
    fun p => publicAt (S p.1) p.2.1 p.2.2 := by
  components h
  unfold publicAt
  ptime [h.system.wiring, h.ptime_masked]

theorem ptime_hiddenAt : PTime (ext e fun a => Children (n a) (u a) (w a) (St a) (KX a) × ℕ × ℕ)
    fun p => hiddenAt (S p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  components h
  have : PTime e fun a => (0 : KX a) := h.parts.zeroSeed.fst.snd.snd.fst
  unfold hiddenAt
  ptime [h.parts.hidden]

theorem ptime_around : PTime (ext e fun a => V (u a) × Children (n a) (u a) (w a) (St a) (KX a) × ℕ ×
      IdealKey (n a) (Cell (Om a) (Pc a)) (Pd a) × (KX a × R a) × Rho a)
    fun p => around (S p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 := by
  components h
  have := h.parts.zeroOut
  unfold around
  ptime [h.ptime_wired, h.ptime_atThreshold, h.parts.entry, h.ptime_plantPads, h.ptime_publicAt]

/-- The key of the node is punctured at the gate j. -/
theorem isolation : SecureGame e fun a => isolationGame (S a) := by
  components h
  have := h.ptime_atThreshold
  have := h.ptime_publicAt
  refine h.puncture.reduction (fun a => V (n a))
    (fun a ((l, C, j), τ) c => (((l, bin _ j), bits (publicAt (S a) C j)), l,
      atThreshold C ((S a).whole c) τ, atThreshold C ((S a).punc (l, bin _ j) c) j))
    (fun _ _ _ x => x) fun a ((l, C, j), τ) near => ⟨entry_atThreshold (S a) l C near, rfl, ?_⟩
  exact (bind_garbled (S := S a) (l, bin _ j) (publicAt (S a) C j) C.1 C.2.1 C.2.2.1 C.2.2.2 (bin _ τ)
    (fun (q : V (n a) × (Cell (Om a) (Pc a) → V (n a))) b c => (S a).pad (q.2 c) b)
    fun q c W => law (wired (S a) (l, bin _ j) l (atThreshold C c j) ((S a).punc (l, bin _ j) q.1, q.2) W)).symm

/-- **The threshold moves past the gate j,** because the public string holds the garbled gate that the seed gives. -/
theorem switch [∀ a, LinearBits (Pc a)] : SecureGame e fun a => switchGame (S a) := by
  components h
  have := h.ptime_hiddenAt
  have := h.ptime_publicAt
  have := h.ptime_around
  refine .via (fun a (l, C, j) => isolated (S a) l C j j) ?_
    (.via (fun a (l, C, j) => isolated (S a) l C j (j + 1)) ?_ ?_)
  · exact h.isolation.special (fun _ x => (x, x.2.2)) fun _ _ lt => ⟨⟨lt, le_rfl, Nat.le_succ _⟩, rfl, rfl⟩
  · exact h.keyedInner.reduction_random (fun a => IdealKey (n a) (Cell (Om a) (Pc a)) (Pd a)) Rho
      (fun a (l, C, j) q => ((l, bin _ j), hiddenAt (S a) C j j, hiddenAt (S a) C j (j + 1), publicAt (S a) C j,
        fun c => ((S a).pad (q.1.2 c) C.1).2))
      (fun a (l, C, j) q x ρ => around (S a) l C j q x ρ)
      fun a (_, C, _) lt => ⟨fun _ => choose_hiddenAt (S a) C lt, rfl, rfl⟩
  · exact h.isolation.symm.special (fun _ x => (x, x.2.2 + 1)) fun _ _ lt => ⟨⟨lt, Nat.le_succ _, le_rfl⟩, rfl, rfl⟩

end Components
end NoAdvice.PathHiding
