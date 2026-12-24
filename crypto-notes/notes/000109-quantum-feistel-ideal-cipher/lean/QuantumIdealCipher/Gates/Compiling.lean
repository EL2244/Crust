import QuantumIdealCipher.Gates.Programs
import QuantumIdealCipher.Gates.Flips

/-! # The compiler runs in polynomial time

For a polynomial-time program, a stack of polynomial size suffices, and one algorithm computes the effects of all the
steps of the compiled circuit (`PProgram.compilesWithin`). The proof is an induction on the program, with one lemma for
each instruction. -/

noncomputable section
namespace QuantumIdealCipher
open Complexity Machine

section
variable {σ : Shape} {C W X ι : Type} [Fintype W] [DecidableEq W] {n : ℕ}

/-- The effect of each step of a circuit on one and the same basis state. -/
def CircuitFamily.effects (T : CircuitFamily σ C W X) (x : X) (s : (σ.Request × C) × (σ.Port ⊕ W → Word n)) :=
  T.map (Option.map fun S => (S x).effect s)

theorem CircuitFamily.effects_flatMap (l : List ι) (T : ι → CircuitFamily σ C W X) (x : X)
    (s : (σ.Request × C) × (σ.Port ⊕ W → Word n)) : effects (l.flatMap T) x s = l.flatMap fun i => (T i).effects x s :=
  List.map_flatMap

end

variable {α α' : Type} {e : α → Complexity.Tree} {e' : α' → Complexity.Tree} {σ : α → Shape} {C W E J X : α → Type}
  [∀ a, Coded (σ a).Tag] [∀ a, Coded (C a)] [∀ a, Coded (W a)] [∀ a, Fintype (W a)] [∀ a, Coded (E a)]
  [∀ a, Coded (J a)] [∀ a, Coded (X a)]

/-- One algorithm computes the effects of all the steps of `T`, on words of `n` bits. -/
abbrev PSteps [∀ a, DecidableEq (W a)] (e : α → Complexity.Tree) (n : α → ℕ)
    (T : ∀ a, CircuitFamily (σ a) (C a) (W a) (X a)) : Prop :=
  PTime (ext (ext e X) fun x => ((σ x.1).Request × C x.1) × ((σ x.1).Port ⊕ W x.1 → Word (n x.1)))
    fun x => (T x.1.1).effects x.1.2 x.2

/-! ## The size of the slots -/

/-- Values of `J` are written in slots of `m` bits, and read, in polynomial time. -/
def PCodec (e : α → Complexity.Tree) (J : α → Type) [∀ a, Coded (J a)] (m : α → ℕ) : Prop :=
  ∃ code : ∀ a, Codec (J a) (m a), (PTime (ext e J) fun x => (code x.1).put x.2) ∧
    PTime (ext e fun a => Word (m a)) fun x => (code x.1).get x.2

theorem PCodec.pull {m : α → ℕ} (h : PCodec e J m) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    PCodec e' (fun a => J (φ a)) fun a => m (φ a) :=
  let ⟨code, put, get⟩ := h
  ⟨fun a => code (φ a), put.pull _ (hφ.ext_map J), get.pull _ (hφ.ext_map fun a => Word (m a))⟩

/-- Any slot of at least `N` bits can hold a value of `J`. -/
def FitsInSlot (e : α → Complexity.Tree) (J : α → Type) [∀ a, Coded (J a)] (N : α → ℕ) : Prop :=
  ∀ m : α → ℕ, PTime e m → (∀ a, N a ≤ m a) → PCodec e J m

theorem Stored.exists_codec (h : Stored e J) : ∃ N : α → ℕ, PTime e N ∧ FitsInSlot e J N := by
  obtain ⟨write, format⟩ : ∃ write : ∀ a, J a → List Bool, Format e write := ⟨_, h.format⟩
  obtain ⟨N, hN, short⟩ := format.exists_bound
  obtain ⟨hwrite, -, read, hread, read_write⟩ := format
  refine ⟨N, hN, fun m hm room => ⟨fun a =>
    { put j i := bitRow (write a j) i.val
      get x := read a (List.ofFn fun i => decide (x i = 1))
      get_put j := by rw [ofFn_bitRow ((short a j).trans (room a)), read_write] }, ?_, ?_⟩⟩
  all_goals
    dsimp only [bitRow]
    ptime

/-- The sizes of the machine are known in polynomial time, and its slots can hold two control values. -/
structure Machine.Sizes (e : α → Complexity.Tree) (σ : α → Shape) (C W : α → Type) [∀ a, Coded (σ a).Tag]
    [∀ a, Coded (C a)] [∀ a, Coded (W a)] [∀ a, Fintype (W a)] (n L m : α → ℕ) : Prop where
  shape : PShape e σ
  words : Listed e W
  bits : PTime e n
  pool : PTime e L
  slot : PTime e m
  code : PCodec e (fun a => Flagged (C a) (L a) × Flagged (C a) (L a)) m

theorem Machine.Sizes.pull {n L m : α → ℕ} (h : Sizes e σ C W n L m) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    Sizes e' (σ <| φ ·) (C <| φ ·) (W <| φ ·) (n <| φ ·) (L <| φ ·) (m <| φ ·) :=
  ⟨h.shape.pull φ hφ, h.words.pull φ hφ, h.bits.pull φ hφ, h.pool.pull φ hφ, h.slot.pull φ hφ, h.code.pull φ hφ⟩

/-! ## The induction -/

/-- With `N` free slots of `N` bits, the program has a translation whose steps are computed in polynomial time. This
holds at any depth `k`, and for any polynomial-time way `env` to read its data from the stack. -/
def CompilesWithin (e : α → Complexity.Tree) (p : ∀ a, Program (σ a) (C a) (W a) (E a)) (N : α → ℕ) : Prop :=
  ∀ (X : α → Type) [∀ a, Coded (X a)] [∀ a, DecidableEq (C a)] [∀ a, DecidableEq (W a)] (n L D m k : α → ℕ)
    (env : ∀ a, X a → Stack (D a) (m a) → Option (E a)), Sizes e σ C W n L m → PTime e k →
    (PTime (ext (ext e X) fun x => Stack (D x.1) (m x.1)) fun x => env x.1.1 x.1.2 x.2) →
    (∀ a, N a + k a ≤ D a ∧ N a ≤ m a) → ∃ T : ∀ a, Machine.Circuit (σ a) (C a) (W a) (L a) (D a) (m a) (X a),
      (∀ a, Compiles (p a) (k a) (env a) (T a)) ∧ PSteps e n T

namespace CompilesWithin
open CircuitFamily
variable {p q : ∀ a, Program (σ a) (C a) (W a) (E a)} {N N' : α → ℕ}

theorem mono (h : CompilesWithin e p N) (le : ∀ a, N a ≤ N' a) : CompilesWithin e p N' :=
  fun X _ _ _ n L D m k env sizes hk henv room => h X n L D m k env sizes hk henv fun a =>
    ⟨(Nat.add_le_add_right (le a) _).trans (room a).1, (le a).trans (room a).2⟩

theorem skip : CompilesWithin e (fun a => (.skip : Program (σ a) (C a) (W a) (E a))) N := by
  intro X _ _ _ n L D m k env _ _ _ _
  refine ⟨_, fun _ => .skip, ?_⟩
  simp only [PSteps, effects, List.map_nil]
  ptime

theorem seq (h : CompilesWithin e p N) (h' : CompilesWithin e q N) :
    CompilesWithin e (fun a => .seq (p a) (q a)) N := by
  intro X _ _ _ n L D m k env sizes hk henv room
  obtain ⟨T, compiles, steps⟩ := h X n L D m k env sizes hk henv room
  obtain ⟨T', compiles', steps'⟩ := h' X n L D m k env sizes hk henv room
  exact ⟨_, fun a => (compiles a).seq (compiles' a), (steps.append steps').congr fun _ => List.map_append⟩

theorem inv (h : CompilesWithin e p N) : CompilesWithin e (fun a => (p a).inv) N := by
  intro X _ _ _ n L D m k env sizes hk henv room
  obtain ⟨T, compiles, steps⟩ := h X n L D m k env sizes hk henv room
  exact ⟨_, fun a => (compiles a).inv, steps.reverse.congr fun _ => List.map_reverse⟩

theorem each {l : ∀ a, List (J a)} {body : ∀ a, J a → Program (σ a) (C a) (W a) (E a)} (hl : PTime e l)
    (h : CompilesWithin (ext e J) (fun x => body x.1 x.2) (N ·.1)) :
    CompilesWithin e (fun a => .each (l a) (body a)) N := by
  intro X _ _ _ n L D m k env sizes hk henv room
  obtain ⟨T, compiles, steps⟩ := h (X ·.1) (n ·.1) (L ·.1) (D ·.1) (m ·.1) (k ·.1) (env ·.1) (sizes.pull _ ptree_ext)
    (hk.pull _ ptree_ext) (by ptime) (room ·.1)
  refine ⟨fun a => (l a).flatMap fun i => T ⟨a, i⟩, fun a => ?_, ?_⟩
  · dsimp only
    induction l a with
    | nil => exact .skip
    | cons i l ih => exact .seq (compiles ⟨a, i⟩) ih
  · simp only [PSteps, effects_flatMap] at steps ⊢
    ptime

theorem call {f : ∀ a, J a → E a} (h : CompilesWithin e p N) (hf : PTime (ext e J) fun x => f x.1 x.2) :
    CompilesWithin e (fun a => (p a).call (f a)) N := by
  intro X _ _ _ n L D m k env sizes hk henv room
  obtain ⟨T, compiles, steps⟩ := h X n L D m k (fun a x st => (env a x st).map (f a)) sizes hk (by ptime) room
  exact ⟨T, fun a => .call (compiles a), steps⟩

theorem when {cond : ∀ a, E a → C a → Bool} (hc : PTime₂ e E C cond) (fits : FitsInSlot e (fun _ => Bool) N')
    (h : CompilesWithin e p N) : CompilesWithin e (fun a => .when (cond a) (p a)) fun a => N a + N' a + 1 := by
  intro X _ _ _ n L D m k env sizes hk henv room
  have hm := sizes.slot
  obtain ⟨code, hput, hget⟩ := fits m hm (by grind only)
  obtain ⟨T, compiles, steps⟩ := h X n L D m (k · + 1)
    (fun a x st => if (code a).get (slot (k a) st) = some true then env a x (below (k a) st) else none)
    sizes (by ptime) (by ptime) (by grind only)
  refine ⟨_, fun a => .when (by grind only) (code a) (compiles a), ?_⟩
  simp only [PSteps, effects, List.map_cons, List.map_append, List.map_nil, Option.map_some]
  exact .cons (by ptime) (steps.append (by ptime))

theorem observe {I : α → Type} [∀ a, Coded (I a)] [∀ a, Fintype (I a)] [∀ a, Fintype (J a)] {kind : TestKind}
    {test : ∀ a, E a → C a → I a → Form (W a)} {before after : ∀ a, E a → C a → (I a → Bool) → J a}
    {body : ∀ a, Program (σ a) (C a) (W a) (E a × J a)} (hI : Listed e I) (fits : FitsInSlot e J N')
    (ht : PTime₂ e E C test) (hb : PTime₃ e E C I before) (ha : PTime₃ e E C I after) (h : CompilesWithin e body N) :
    CompilesWithin e (fun a => .observe kind (test a) (before a) (after a) (body a)) fun a => N a + N' a + 1 := by
  intro X _ _ _ n L D m k env sizes hk henv room
  have ⟨_, hW, hn, _, hm, _⟩ := sizes
  obtain ⟨code, hput, hget⟩ := fits m hm (by grind only)
  obtain ⟨T, compiles, steps⟩ := h X n L D m (k · + 1)
    (fun a x st => (env a x (below (k a) st)).bind fun e => ((code a).get (slot (k a) st)).map fun j => (e, j))
    sizes (by ptime) (by ptime) (by grind only)
  refine ⟨_, fun a => .observe (by grind only) (code a) (compiles a), ?_⟩
  simp only [PSteps, effects, List.map_cons, List.map_append, List.map_nil, Option.map_some]
  exact .cons (by ptime) (steps.append (by ptime))

theorem control {f undo : ∀ a, E a → C a → C a} (hf : PTime₂ e E C f) (hu : PTime₂ e E C undo) :
    CompilesWithin e (fun a => (.control (f a) (undo a) : Program (σ a) (C a) (W a) (E a))) fun _ => 1 := by
  intro X _ _ _ n L D m k env sizes hk henv room
  have hm := sizes.slot
  obtain ⟨code, hput, hget⟩ := sizes.code
  refine ⟨_, fun a => .control (by grind only) (code a), ?_⟩
  simp only [PSteps, effects, changeControl, List.map_cons, List.map_nil, Option.map_some]
  ptime

theorem assign {M undo : ∀ a, E a → C a → W a → Form (W a)} (hM : PTime₂ e E C M) (hu : PTime₂ e E C undo) :
    CompilesWithin e (fun a => (.assign (M a) (undo a) : Program (σ a) (C a) (W a) (E a))) N := by
  rintro X _ _ _ n L D m k env ⟨-, hW, hn, -, -, -⟩ - henv -
  refine ⟨_, fun a => .assign, ?_⟩
  simp only [PSteps, effects, changeWords, List.map_cons, List.map_nil, Option.map_some]
  ptime

theorem draw {i : ∀ a, W a} (hi : PTime e i) :
    CompilesWithin e (fun a => (.draw (i a) : Program (σ a) (C a) (W a) (E a))) fun _ => 1 := by
  rintro X _ _ _ n L D m k env ⟨-, -, -, hL, hm, code, hput, hget⟩ hk henv room
  refine ⟨_, fun a => .draw (by grind only) (code a), ?_⟩
  simp only [PSteps, effects, drawWord, changeControl, List.map_cons, List.map_nil, Option.map_some]
  ptime

theorem query {point : ∀ a, E a → C a → Option (Point (σ a) (Form (W a)))} {target : ∀ a, Fin (σ a).width → W a}
    (hp : PTime₂ e E C point) (ht : PTime e target) : CompilesWithin e (fun a => .query (point a) (target a)) N := by
  rintro X _ _ _ n L D m k env ⟨hσ, hW, hn, -, -, -⟩ - henv -
  refine ⟨_, fun a => .query, ?_⟩
  simp only [PSteps, effects, consult, List.map_append, List.map_reverse, List.map_cons, List.map_nil, Option.map_some,
    Option.map_none]
  ptime

end CompilesWithin

/-- **A polynomial-time program is compiled in polynomial time.** -/
theorem PProgram.compilesWithin {p : ∀ a, Program (σ a) (C a) (W a) (E a)} (h : PProgram e p) :
    ∃ N, PTime e N ∧ CompilesWithin e p N := by
  induction h with
  | skip => exact ⟨_, .const 0, .skip⟩
  | seq _ _ ih ih' =>
    obtain ⟨N, hN, ih⟩ := ih
    obtain ⟨N', hN', ih'⟩ := ih'
    exact ⟨_, hN.addNat hN', (ih.mono fun _ => Nat.le_add_right ..).seq (ih'.mono fun _ => Nat.le_add_left ..)⟩
  | inv _ ih => exact ih.imp fun _ => And.imp_right .inv
  | each bounded hl _ ih =>
    -- One polynomial bounds what the body needs for all values of the index.
    obtain ⟨M, hM, ih⟩ := ih
    obtain ⟨b, hb, le⟩ := hM.pbound.exists_forall_le bounded
    obtain ⟨N, hN, le'⟩ := hb.exists_ptime
    exact ⟨N, hN, .each hl (ih.mono fun x => (le x).trans (le' _))⟩
  | call _ hf ih => exact ih.imp fun _ => And.imp_right (.call · hf)
  | @when _ e _ _ _ _ _ _ _ _ _ _ _ hc _ ih =>
    obtain ⟨N, hN, ih⟩ := ih
    obtain ⟨N', hN', fits⟩ := (Stored.const (e := e) Bool).exists_codec
    exact ⟨_, (hN.addNat hN').succ, .when hc fits ih⟩
  | observe listed stored ht hb ha _ ih =>
    obtain ⟨N, hN, ih⟩ := ih
    obtain ⟨N', hN', fits⟩ := stored.exists_codec
    exact ⟨_, (hN.addNat hN').succ, .observe listed fits ht hb ha ih⟩
  | control hf hu => exact ⟨_, .const 1, .control hf hu⟩
  | assign hM hu => exact ⟨_, .const 0, .assign hM hu⟩
  | draw hi => exact ⟨_, .const 1, .draw hi⟩
  | query hp ht => exact ⟨_, .const 0, .query hp ht⟩

end QuantumIdealCipher
