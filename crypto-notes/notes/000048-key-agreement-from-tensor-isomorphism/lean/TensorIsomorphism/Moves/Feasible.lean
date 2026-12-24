import TensorIsomorphism.Basic.Branching
import TensorIsomorphism.Basic.LinearAlgebra

/-!
# Composing moves

A family of moves is *feasible* if the parties can run it, and the reduction can sample preimages of uniform objects, in
polynomial time. This survives composition, in which the preimage samplers run in reverse order and the distances add,
and it survives a choice between two moves. So it has to be shown only for the basic moves.
-/

noncomputable section
namespace TensorIsomorphism
open Complexity Cryptography

namespace Move

section OneMove
variable {X W X' W' X'' W'' : Type} {m : Move X W X' W'} {m' : Move X' W' X'' W''}

theorem Steers.andThen {Live : X → W → Prop} {Live' : X' → W' → Prop} {Live'' : X'' → W'' → Prop}
    (h : m.Steers Live Live') (h' : m'.Steers Live' Live'') : (m ⨟ m').Steers Live Live'' :=
  fun y w ρ live => h' _ _ ρ.2 (h y w ρ.1 live)

variable [Bits X] [Bits X'] [Bits X''] {μ : Law X} {μ' : Law X'} {μ'' : Law X''} {ζ ζ' : ℝ} {size size' : ℕ}

theorem HasPreimageSampler.mono (h : m.HasPreimageSampler μ μ' ζ size) (hζ : ζ ≤ ζ') (le : size ≤ size') :
    m.HasPreimageSampler μ μ' ζ' size' :=
  fun u =>
    let ⟨sampler, small, close⟩ := h u
    ⟨sampler, fun f hf => (small f hf).mono le, close.mono hζ⟩

theorem HasPreimageSampler.andThen (h : m.HasPreimageSampler μ μ' ζ size) (h' : m'.HasPreimageSampler μ' μ'' ζ' size') :
    (m ⨟ m').HasPreimageSampler μ μ'' (ζ + ζ') (size + size') := by
  rintro ⟨u, u'⟩
  obtain ⟨first, small, close⟩ := h u
  obtain ⟨second, small', close'⟩ := h' u'
  let join (p : X × m.Coins) (ρ' : m'.Coins) : X × m.Coins × m'.Coins := (p.1, p.2, ρ')
  refine ⟨second.bind fun f' => first.map fun f x => join (f (f' x).1) (f' x).2, fun _ mem => ?_, ?_⟩
  · obtain ⟨f', hf', mem⟩ := Law.mem_support_bind.1 mem
    obtain ⟨f, hf, rfl⟩ := Law.mem_support_map.1 mem
    have wiring : HasCirc (fun q : (X' × m'.Coins) × X × m.Coins => join q.2 q.1.2) 0 := IsProj.hasCirc (by fun_prop)
    exact (((small f hf).comp_proj IsProj.id.fst).share wiring).comp (small' f' hf')
  · have lower := close'.bind_left fun q => first.map fun f => (join (f q.1.1) q.1.2, q.2)
    have upper := close.bind_left fun q => m'.coins.map fun ρ' => (join q.1 ρ', m'.child u' q.2 ρ')
    have same := μ'.bind_congr fun x => m'.coins.bind_comm first fun ρ' f => .pure (join (f x) ρ', m'.child u' x ρ')
    exact ((lower.trans (.of_eq same le_rfl)).trans upper).mono (by linarith)

end OneMove

/-- How the preimage samplers work. Suppose that `put y x` changes `y` so that its child becomes `x`, and that this can
be undone. Then a fresh `y`, changed in this way, is a uniform parent of `x`. -/
theorem law_put {Y X' : Type} [Finite Y] [Nonempty Y] [Finite X'] [Nonempty X'] (child : Y → X') (put : Y → X' → Y)
    (child_put : ∀ y x, child (put y x) = x) (undo : ∀ y x, put (put y x) (child y) = y) :
    ((unif X').bind fun x => law fun y => (put y x, x)) = law fun y => (y, child y) := by
  let swap (p : Y × X') : Y × X' := (put p.1 p.2, child p.1)
  have involution : Function.Involutive swap := fun _ => Prod.ext (undo ..) (child_put ..)
  calc ((unif X').bind fun x => law fun y => (put y x, x))
    _ = law fun p : Y × X' => (put p.1 p.2, p.2) := (law_prod' fun p : Y × X' => (put p.1 p.2, p.2)).symm
    _ = law fun p => ((swap p).1, child (swap p).1) := by simp only [swap, child_put]
    _ = law fun p : Y × X' => (p.1, child p.1) :=
      law_comp (law_bijective involution.bijective) fun p => (p.1, child p.1)
    _ = law fun y => (y, child y) := law_fst fun y => (y, child y)

/-- Adding `lift y z` to a parent `y` adds `z` to its child, and this can be undone. -/
structure Lifts {Y X' : Type} [AddCommGroup Y] [AddCommGroup X'] (child : Y → X') (lift : Y → X' → Y) : Prop where
  adds : ∀ y z, child (y + lift y z) = child y + z
  undo : ∀ y z, lift (y + lift y z) (-z) = -lift y z

theorem Lifts.law_eq {Y X' : Type} [AddCommGroup Y] [Finite Y] [AddCommGroup X'] [Finite X'] {child : Y → X'}
    {lift : Y → X' → Y} (h : Lifts child lift) :
    ((unif X').bind fun x => law fun y => (y + lift y (x - child y), x)) = law fun y => (y, child y) :=
  have hits (y x) : child (y + lift y (x - child y)) = x := (h.adds ..).trans (add_sub_cancel ..)
  law_put child (fun y x => y + lift y (x - child y)) hits fun y x => by
    rw [hits, ← neg_sub x, h.undo, add_neg_cancel_right]

variable {α : Type} [Coded α] {X W X' W' X'' W'' : α → Type}
  [∀ a, Coded (X a)] [∀ a, Bits (X a)] [∀ a, Finite (X a)] [∀ a, Nonempty (X a)] [∀ a, Coded (W a)]
  [∀ a, Coded (X' a)] [∀ a, Bits (X' a)] [∀ a, Finite (X' a)] [∀ a, Nonempty (X' a)] [∀ a, Coded (W' a)]
  [∀ a, Coded (X'' a)] [∀ a, Bits (X'' a)] [∀ a, Finite (X'' a)] [∀ a, Nonempty (X'' a)] [∀ a, Coded (W'' a)]

/-- The moves are efficient, and on uniform objects they have preimage samplers of polynomial size and accuracy `ζ`. -/
structure Feasible (m : ∀ a, Move (X a) (W a) (X' a) (W' a)) (ζ : α → ℝ) : Prop extends IsEfficient m where
  preimages : ∃ size, PBound enc size ∧ ∀ a, (m a).HasPreimageSampler (unif _) (unif _) (ζ a) (size a)

variable {m : ∀ a, Move (X a) (W a) (X' a) (W' a)} {m' : ∀ a, Move (X' a) (W' a) (X'' a) (W'' a)} {ζ ζ' : α → ℝ}

/-- A preimage sampler that runs in polynomial time on a uniform seed gives the circuits. -/
theorem Feasible.of_sampler {Seed : α → Type} [∀ a, Coded (Seed a)] [∀ a, Finite (Seed a)] [∀ a, Nonempty (Seed a)]
    (parent : ∀ a, (m a).Child → Seed a → X' a → X a × (m a).Coins)
    (accurate : ∀ a u, Close (ζ a) ((unif (X' a)).bind fun x => law fun seed => (parent a u seed x, x))
      ((unif (X a)).bind fun y => (m a).coins.map fun ρ => ((y, ρ), (m a).child u y ρ)))
    (time : Efficient fun a (p : (m a).Child × Seed a × X' a) => parent a p.1 p.2.1 p.2.2) (seeds : Short Seed)
    (efficient : IsEfficient m) (parents : Written X) (children : Written X') : Feasible m ζ := by
  obtain ⟨_, outputs⟩ := parents.prod efficient.written
  obtain ⟨_, inputs⟩ := children
  have time := efficient_iff.1 time
  obtain ⟨size, small, circuit⟩ := hasCirc_seeded (fun a (s : (m a).Child × Seed a) => parent a s.1 s.2) (by polytime)
    ((Listed.bounded efficient.children.ptime).prod (short_iff.1 seeds)) inputs outputs
  refine ⟨efficient, size, small, fun a u => ⟨law (parent a u), fun _ mem => ?_, accurate a u⟩⟩
  obtain ⟨seed, rfl⟩ := mem_support_law.1 mem
  exact circuit a (u, seed)

theorem Feasible.mono (h : Feasible m ζ) (le : ∀ a, ζ a ≤ ζ' a) : Feasible m ζ' :=
  let ⟨size, small, preimages⟩ := h.preimages
  { h with preimages := ⟨size, small, fun a => (preimages a).mono (le a) le_rfl⟩ }

theorem Feasible.andThen (h : Feasible m ζ) (h' : Feasible m' ζ') :
    Feasible (fun a => m a ⨟ m' a) fun a => ζ a + ζ' a := by
  obtain ⟨size, small, first⟩ := h.preimages
  obtain ⟨size', small', second⟩ := h'.preimages
  have child := efficient_iff.1 h.child
  have child' := efficient_iff.1 h'.child
  have correct := efficient_iff.1 h.correct
  have correct' := efficient_iff.1 h'.correct
  exact {
    children := PTime.polyTime (Listed.prod h.children.ptime h'.children.ptime)
    short := short_iff.2 ((short_iff.1 h.short).prod (short_iff.1 h'.short))
    written := h.written.prod h'.written
    blank := (h.blank.ptime.pair h'.blank.ptime).polyTime
    coins := nearlySamplable_iff.2 ((nearlySamplable_iff.1 h.coins).prod (nearlySamplable_iff.1 h'.coins))
    child := by dsimp +instances only [Move.andThen]; efficiently
    correct := by dsimp +instances only [Move.andThen]; efficiently
    preimages := ⟨_, small.add small', fun a => (first a).andThen (second a)⟩ }

/-- A choice between two moves, each of which comes with the format `f` that it leads to. -/
theorem Feasible.ite {φ : Type} {Y V : α → φ → Type} [∀ a f, Coded (Y a f)] [∀ a f, Bits (Y a f)]
    [∀ a f, Finite (Y a f)] [∀ a f, Nonempty (Y a f)] [∀ a f, Coded (V a f)] {c : α → Prop} [DecidablePred c]
    {s t : ∀ a, Σ f, Move (X a) (W a) (Y a f) (V a f)} (hc : PDec enc c) (hs : Feasible (fun a => (s a).2) ζ)
    (ht : Feasible (fun a => (t a).2) ζ) : Feasible (fun a => (if c a then s a else t a).2) ζ :=
  let I (a) := Σ f, Move (X a) (W a) (Y a f) (V a f)
  let ⟨size, small, first⟩ := hs.preimages
  let ⟨size', small', second⟩ := ht.preimages
  { children := polyTime_ite hc (fun a (m : I a) => allOf m.2.Child) hs.children ht.children
    short := short_ite (fun a (m : I a) => m.2.Coins) hs.short ht.short
    written := written_ite (fun a (m : I a) => m.2.Coins) hc hs.written ht.written
    blank := polyTime_ite hc (fun a (m : I a) => (default : m.2.Coins)) hs.blank ht.blank
    coins := nearlySamplable_ite hc (fun a (m : I a) => m.2.coins) hs.coins ht.coins
    child := efficient_ite hc (fun a (m : I a) (p : _ × _ × _) => m.2.child p.1 p.2.1 p.2.2) hs.child ht.child
    correct := efficient_ite hc (fun a (m : I a) (p : _ × _ × _) => m.2.correct p.1 p.2.1 p.2.2) hs.correct ht.correct
    preimages := ⟨_, small.add small', fun a =>
      iteInduction (motive := fun m : I a => m.2.HasPreimageSampler (unif _) (unif _) (ζ a) (size a + size' a))
        (fun _ => (first a).mono le_rfl (Nat.le_add_right ..)) fun _ => (second a).mono le_rfl (Nat.le_add_left ..)⟩ }

/-- One polynomial bounds the preimage samplers of polynomially many levels. -/
theorem Feasible.all_levels {X W X' W' : α × ℕ → Type}
    [∀ l, Coded (X l)] [∀ l, Bits (X l)] [∀ l, Finite (X l)] [∀ l, Nonempty (X l)] [∀ l, Coded (W l)]
    [∀ l, Coded (X' l)] [∀ l, Bits (X' l)] [∀ l, Finite (X' l)] [∀ l, Nonempty (X' l)] [∀ l, Coded (W' l)]
    {m : ∀ l, Move (X l) (W l) (X' l) (W' l)} {ζ : α × ℕ → ℝ} (h : Feasible m ζ) {L : α → ℕ} (hL : PolyTime L) :
    ∃ size : α → ℕ, PBound enc size ∧
      ∀ a, ∀ j < L a, (m (a, j)).HasPreimageSampler (unif _) (unif _) (ζ (a, j)) (size a) := by
  obtain ⟨size, small, preimages⟩ := h.preimages
  obtain ⟨bound, hbound, le⟩ :=
    (small.pull (e' := ext enc fun a => Fin (L a)) (fun p => (p.1, p.2.val)) PTree.self).exists_forall_le
    (Listed.fin hL.ptime).bounded
  exact ⟨bound, hbound, fun a j lt => (preimages (a, j)).mono le_rfl (le ⟨a, j, lt⟩)⟩

end Move
end TensorIsomorphism
