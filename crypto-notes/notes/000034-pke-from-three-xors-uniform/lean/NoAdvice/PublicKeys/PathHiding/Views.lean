import NoAdvice.PublicKeys.PathHiding.Puncturing

/-! # Path hiding: from a node on the path up to the root

In the hybrids, the adversary's view is made from the program of one node on the path by climbing to the root. Climbing
uses the key of that node. But at every group of its own level or below, it can do with the labels that the public
string selects. For circuits this is shown by induction on the depth. Here it is one hybrid argument over the steps of
the climb, the game 𝒢₂ in the proof of Proposition 20.4. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
set_option linter.unusedSectionVars false
namespace NoAdvice.PathHiding
open Pke Pke.Path Pke.Path.Pass Pke.Path.Pass.System Unif Fast

/-- The key of a node, its obfuscated program, and the public string. -/
abbrev Node (n u w : ℕ) (Pc Text : Type) : Type := V n × Text × (Pass.Group u w → Pc)
/-- The same with only a part of the key. -/
abbrev KnownNode (n u w : ℕ) (KX C Pc Text : Type) : Type := (Known n KX C × Text) × (Pass.Group u w → Pc)
/-- Keys for the coins and the masks of the child on the path, the keys of its sibling, and coins of the simulator. -/
abbrev Fresh (n : ℕ) (Ξ : Type) : Type := (V n × V n) × (V n × V n × V n) × Ξ
/-- For each level, the direction that the path takes and the state of the other child. -/
abbrev Trail (St : Type) : Type := List (F2 × St)

section Games
variable {n u w : ℕ} {St Out KX Om Pc Pd Ω R Text Rho Ξ : Type} [Bits Om] [Bits Pc]
  (S : System n u w St Out KX Om Pc Pd Ω R Text Rho Ξ) [Zero St] [Zero Out] [Zero KX] [Zero R] [AddCommGroup Pc]
  [Finite Pc] [Finite Pd] [Nonempty Pd] [Finite Ω] [Nonempty Ω] [Finite Rho] [Nonempty Rho] [Finite Ξ] [Nonempty Ξ]

/-- The records of a node that the proof has passed. The path goes on to the child t.1, whose key is k, and the sibling
is in the state t.2. -/
def passed (l : V u) (t : F2 × St) (q : Fresh n Ξ) (k : KX) (b : F2) : Record n u w St KX :=
  if b = t.1 then spent k (S.whole q.1.1) q.1.2 else S.record (Frame.succ l) t.2 q.2.1

/-- Level l of the public string is replaced by a masked simulation of the garbling that outputs the child's program. -/
def simulated (l : V u) (q : Fresh n Ξ) (child : Text) (pub : Pass.Group u w → Pc) : Pass.Group u w → Pc :=
  put pub l fun j => S.sim q.2.2 child j + S.mask q.1.2 j

/-- The parent, at level l, of the node s. -/
def up (l : V u) (t : F2 × St) (s : Node n u w Pc Text) (ω : Fresh n Ξ × V n × Rho) : Node n u w Pc Text :=
  let (childKey, child, pub) := s
  let (q, k, ρ) := ω
  (k, S.obf (body (S.whole k) l (passed S l t q (S.whole childKey)), 0) ρ, simulated S l q child pub)

/-- The view that comes from a node at depth i. -/
def view (path : Trail St) (i : ℕ) (s : Node n u w Pc Text) : Law (View n u w Om Pc Text) :=
  (Rounds.run (fun m => up S (bin u m) (path.getD m (0, 0))) i s).map fun s => S.top s.1 s.2

section Known
variable (g : Pass.Group u w) (β : Cell Om Pc → F2)

/-- At the group g, only the labels of the bits β are kept. -/
def forget (s : Node n u w Pc Text) : KnownNode n u w KX (Cell Om Pc) Pc Text := ((reveal S g β s.1, s.2.1), s.2.2)

/-- The values of the parent at g, made from its own known labels and the known labels ℓ of the child. The other labels
of the child are hidden under the uniform pads Z. -/
def valuesAt (l : V u) (t : F2 × St) (q : Fresh n Ξ) (ℓ own : Cell Om Pc → V n) (Z : AllPads n (Cell Om Pc) Pd)
    (b : F2) : Entry n (Cell Om Pc) R Out :=
  if b = t.1 then (plant₂ (fun c => ℓ c + (S.pad (own c) b).1) β fun c v => (Z b c v).1, 0, 0)
  else S.entry l (S.record (Frame.succ l) t.2 q.2.1) g (plantPads S β own Z b)

/-- `up`, for someone who knows the keys only away from g. -/
def upKnown (l : V u) (t : F2 × St) (x : KnownNode n u w KX (Cell Om Pc) Pc Text)
    (ω : Fresh n Ξ × IdealKey n (Cell Om Pc) Pd × Rho) : KnownNode n u w KX (Cell Om Pc) Pc Text :=
  let (((childKey, ℓ), child), pub) := x
  let (q, ((k, own), Z), ρ) := ω
  (wired S g l (passed S l t q childKey) (S.punc g k, own) (valuesAt S g β l t q ℓ own Z) ρ, simulated S l q child pub)

/-- `S.top`, for someone who knows the key only away from g. -/
def topKnown (x : KnownNode n u w KX (Cell Om Pc) Pc Text) : View n u w Om Pc Text :=
  let (((k, ℓ), root), pub) := x
  (pub, fun g' => if g' = g then ℓ else fun c => S.lab (S.value k g') c (S.cells pub g' c), root)

/-- `view`, for someone who knows the key only away from g. -/
def viewKnown (path : Trail St) (i : ℕ) (x : KnownNode n u w KX (Cell Om Pc) Pc Text) : Law (View n u w Om Pc Text) :=
  (Rounds.run (fun m => upKnown S g β (bin u m) (path.getD m (0, 0))) i x).map (topKnown S g)

end Known

/-- At a level other than that of g, one may forget before climbing instead of afterwards. -/
def parentGame : (Pass.Group u w × (Cell Om Pc → F2)) × V u × (F2 × St) × Node n u w Pc Text →
    Game (KnownNode n u w KX (Cell Om Pc) Pc Text)
  | ((g, β), l, t, s) =>
    { legal := g.1 ≠ l
      left := law fun ω => forget S g β (up S l t s ω)
      right := law (upKnown S g β l t (forget S g β s)) }

/-- The view needs only the labels that the public string selects, at any group g at the level of the node or below. -/
def knownGame : (Trail St × Pass.Group u w × (Cell Om Pc → F2)) × ℕ × Node n u w Pc Text → Game (View n u w Om Pc Text)
  | ((path, g, β), i, s) =>
    { legal := i ≤ num g.1 ∧ S.cells s.2.2 g = β
      left := view S path i s
      right := viewKnown S g β path i (forget S g β s) }

theorem ne_level {g : Pass.Group u w} {m : ℕ} (lt : m < num g.1) : g.1 ≠ bin u m := fun eq =>
  lt.ne' ((congrArg num eq).trans (num_bin (lt.trans (num_lt g.1))))

/-- At the root, nothing is lost by forgetting. -/
theorem view_eq (path : Trail St) {g : Pass.Group u w} {i : ℕ} (le : i ≤ num g.1) (s : Node n u w Pc Text)
    {β : Cell Om Pc → F2} (selects : S.cells s.2.2 g = β) : view S path i s =
      (Rounds.run (fun m => up S (bin u m) (path.getD m (0, 0))) i s).map fun s => topKnown S g (forget S g β s) := by
  induction i generalizing s with
  | zero =>
    refine congrArg (fun ℓ => Law.pure (s.2.2, ℓ, s.2.1)) (funext fun g' => ?_)
    split_ifs with eq
    · rw [eq, selects]
    · rw [S.value_punc g _ g' eq]
      rfl
  | succ i ih =>
    exact Law.bind_congr (unif _) fun ω => ih (by omega) _ (by
      simpa only [up, simulated, System.cells, System.put, ne_level le, ite_false] using selects)

/-- Away from g, the parent does not need the key of its child at g. -/
theorem entry_passed (g : Pass.Group u w) (l : V u) (t : F2 × St) (k : V n) (q : Fresh n Ξ) (b g' P) (ne : g' ≠ g) :
    S.entry l (passed S l t q (S.whole k) b) g' P = S.entry l (passed S l t q (S.punc g k) b) g' P := by
  unfold passed
  split_ifs
  exacts [entry_spent_congr (by rw [S.value_whole, S.value_punc g k g' ne]) .., rfl]

/-- Uniform pads mask the unknown labels of the child, so these labels are not needed. -/
theorem law_upKnown {g : Pass.Group u w} (β : Cell Om Pc → F2) {l : V u} (off : g.1 ≠ l) (t : F2 × St)
    (s : Node n u w Pc Text) : law (upKnown S g β l t (forget S g β s)) = (unif (Fresh n Ξ)).bind fun q =>
      (punctureGame S ((g, β), l, passed S l t q (S.whole s.1), passed S l t q (S.punc g s.1))).right.map
        fun x => (x, simulated S l q s.2.1 s.2.2) := by
  refine (law_prod _).trans (Law.bind_congr _ fun q => (law_prod _).trans ?_)
  let shift (r : IdealKey n (Cell Om Pc) Pd) : IdealKey n (Cell Om Pc) Pd :=
    (r.1, Function.update r.2 t.1 fun c v => (S.lab (S.leaf s.1 g) c v + (r.2 t.1 c v).1, (r.2 t.1 c v).2))
  have inv : Function.Involutive shift := fun r => by simp [shift, ← add_assoc, LinearBits.add_self]
  have same (r) : valuesAt S g β l t q (S.labels s.1 g β) r.1.2 (shift r).2 =
      fun b => S.entry l (passed S l t q (S.whole s.1) b) g (plantPads S β r.1.2 r.2 b) := by
    funext b
    by_cases on : b = t.1
    · simp only [valuesAt, passed, shift, on, ite_true, Parts.entry, off, ite_false, spent, S.value_whole,
        Function.update_self]
      refine Prod.ext (funext₂ fun c v => ?_) rfl
      by_cases known : v = β c <;> simp [plantPads, plant₂, System.labels, known]
    · simp only [valuesAt, passed, plantPads, shift, on, ite_false, Function.update_of_ne on]
  conv_lhs => rw [← law_bijective inv.bijective, law_bind]
  simp only [punctureGame, ← same]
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

/-! ## Climbing takes polynomial time -/

theorem ptime_passed : PTime (ext e fun a => V (u a) × (F2 × St a) × Fresh (n a) (Ξ a) × KX a)
    fun p => passed (S p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  unfold passed
  ptime [h.ptime_spent, h.whole, h.ptime_record, h.ptime_succ]

theorem ptime_simulated :
    PTime (ext e fun a => V (u a) × Fresh (n a) (Ξ a) × Text a × (Pass.Group (u a) (w a) → Pc a))
      fun p => simulated (S p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  components h
  unfold simulated
  ptime [h.ptime_put, h.sim, h.parts.mask]

theorem ptime_valuesAt : PTime (ext e fun a => Pass.Group (u a) (w a) × (Cell (Om a) (Pc a) → F2) ×
      (V (u a) × (F2 × St a) × Fresh (n a) (Ξ a)) × (Cell (Om a) (Pc a) → V (n a)) × (Cell (Om a) (Pc a) → V (n a)) ×
      AllPads (n a) (Cell (Om a) (Pc a)) (Pd a))
    fun p => valuesAt (S p.1) p.2.1 p.2.2.1 p.2.2.2.1.1 p.2.2.2.1.2.1 p.2.2.2.1.2.2 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2 := by
  components h
  have := h.parts.zeroGarbling
  have := h.parts.zeroOut
  unfold valuesAt plant₂
  ptime [h.parts.entry, h.ptime_record, h.ptime_succ, h.ptime_plantPads]

theorem climbs : Rounds.Runs (ext e fun a => Trail (St a)) fun p m => up (S p.1) (bin _ m) (p.2.getD m (0, 0)) := by
  components h
  have := h.ptime_zeroState
  have := h.system.text
  have := h.coins.1.bounded
  exact ⟨by ptime, by ptime, by unfold up; ptime [h.obf, h.ptime_body, h.ptime_passed, h.ptime_simulated]⟩

theorem climbsKnown : Rounds.Runs (ext e fun a => Trail (St a) × Pass.Group (u a) (w a) × (Cell (Om a) (Pc a) → F2))
    fun p m => upKnown (S p.1) p.2.2.1 p.2.2.2 (bin _ m) (p.2.1.getD m (0, 0)) := by
  components h
  have := h.ptime_zeroState
  have := h.system.text
  have := h.keys
  have := h.coins.1.bounded
  exact ⟨by ptime, by ptime,
    by unfold upKnown; ptime [h.ptime_wired, h.ptime_valuesAt, h.ptime_passed, h.ptime_simulated]⟩

theorem view_samplable : Samplable e fun a (z : Trail (St a) × ℕ) => view (S a) z.1 z.2 :=
  Samplable.rounds (fun a path m => up (S a) (bin _ m) (List.getD path m (0, 0))) (fun a _ s => (S a).top s.1 s.2)
    h.climbs (by ptime [h.system.top])

theorem viewKnown_samplable :
    Samplable e fun a (z : (Trail (St a) × Pass.Group (u a) (w a) × (Cell (Om a) (Pc a) → F2)) × ℕ) =>
      viewKnown (S a) z.1.2.1 z.1.2.2 z.1.1 z.2 := by
  components h
  exact Samplable.rounds (Z := fun a => Trail (St a) × Pass.Group (u a) (w a) × (Cell (Om a) (Pc a) → F2))
    (fun a z m => upKnown (S a) z.2.1 z.2.2 (bin _ m) (z.1.getD m (0, 0))) (fun a z => topKnown (S a) z.2.1)
    h.climbsKnown (by unfold topKnown; ptime [h.parts.value, h.system.cells])

/-! ## Climbing without the whole key -/

/-- The key of the parent is punctured at g. Then its program needs the key of the child only away from g. -/
theorem parent : SecureGame e fun a => parentGame (S a) := by
  components h
  have := h.ptime_passed
  have := h.ptime_simulated
  exact h.puncture.reduction (fun a => Fresh (n a) (Ξ a))
    (fun a ((g, β), l, t, k, _) q =>
      ((g, β), l, passed (S a) l t q ((S a).whole k), passed (S a) l t q ((S a).punc g k)))
    (fun a (_, l, _, _, child, pub) q x => (x, simulated (S a) l q child pub))
    fun a ((g, β), l, t, s) off => ⟨entry_passed (S a) g l t s.1,
      (law_prod _).trans (Law.bind_congr _ fun _ => law_prod _), law_upKnown (S a) β off t s⟩

/-- **The view needs the key of the node only away from g.** The steps of the climb are changed one at a time. -/
theorem known : SecureGame e fun a => knownGame (S a) := by
  components h
  have := h.ptime_zeroState
  have rounds := SecureGame.simulate (X := fun a => Trail (St a) × Pass.Group (u a) (w a) × (Cell (Om a) (Pc a) → F2))
    (fun a z m => up (S a) (bin _ m) (z.1.getD m (0, 0)))
    (fun a z m => upKnown (S a) z.2.1 z.2.2 (bin _ m) (z.1.getD m (0, 0)))
    (fun a z => forget (S a) z.2.1 z.2.2) (fun _ z => num z.2.1.1) h.climbs⟪fun p => ⟨p.1, p.2.1⟩⟫ h.climbsKnown
    (by unfold forget reveal System.labels; ptime)
    (h.parent.special (fun _ ((path, place), m, s) => (place, bin _ m, path.getD m (0, 0), s))
      fun _ _ lt => ⟨ne_level lt, rfl, rfl⟩) (e := e)
  exact rounds.through (fun _ x => x) (fun a ((_, g, _), _) x => topKnown (S a) g x)
    (fun a ((path, _), _, s) legal => ⟨legal.1, view_eq (S a) path legal.1 s legal.2, rfl⟩)
    (hf := by unfold topKnown; ptime [h.parts.value, h.system.cells])

end Components
end NoAdvice.PathHiding
