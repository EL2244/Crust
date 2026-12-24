import NoAdvice.PublicKeys.Reduction
import NoAdvice.PublicKeys.Rounds

/-! # Path hiding: games with parameters

The proof of path hiding is a tower of games, and each of them has many parameters. We write them as the paper does. A
game sends a tuple of parameters to two sides, and to a condition that makes the tuple legal. A reduction computes the
parameters of one game from those of another. It has to keep them legal, but it never has to test that they are. -/

open scoped Classical

noncomputable section
namespace NoAdvice.PathHiding
open Pke Unif

/-- Two distributions that should look alike if a condition holds. -/
structure Game (β : Type) : Type where
  legal : Prop := True
  left : Law β
  right : Law β

variable {α : Type} {e : α → Unif.Tree} {X Y Z β γ σ : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
  [∀ a, Coded (Z a)] [∀ a, Coded (β a)] [∀ a, Coded (γ a)] [∀ a, Coded (σ a)]

/-- An algorithm draws from `K a z s`, with coins whose kind does not depend on s. -/
def Samplable (e : α → Unif.Tree) (K : ∀ a, Z a → σ a → Law (β a)) : Prop :=
  ∃ (Ω : (Σ a, Z a) → Type) (_ : ∀ p, Coded (Ω p)) (_ : ∀ p, Finite (Ω p)) (_ : ∀ p, Nonempty (Ω p))
    (f : ∀ p, σ p.1 → Ω p → β p.1), Coins (ext e Z) Ω ∧
    PTime (ext (ext (ext e Z) Ω) fun q => σ q.1.1) (fun r => f r.1.1 r.2 r.1.2) ∧ ∀ a z s, K a z s = law (f ⟨a, z⟩ s)

/-- Any number of rounds of a process can be drawn. -/
theorem Samplable.rounds {Ω : α → Type} [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)]
    (step : ∀ a, Z a → ℕ → σ a → Ω a → σ a) (finish : ∀ a, Z a → σ a → β a)
    (runs : Rounds.Runs (ext e Z) fun p => step p.1 p.2)
    (time : PTime (ext e fun a => Z a × σ a) fun p => finish p.1 p.2.1 p.2.2) :
    Samplable e fun a (z : Z a × ℕ) s => (Rounds.run (step a z.1) z.2 s).map (finish a z.1) := by
  obtain ⟨states, coins, round⟩ := runs.pull (e' := ext e fun a => Z a × ℕ) (fun p => ⟨p.1, p.2.1⟩) (by ptree)
  dsimp only at states coins round
  exact ⟨fun p => Fin p.2.2 → Ω p.1, inferInstance, inferInstance, inferInstance,
    fun p s ω => finish p.1 p.2.1 (Rounds.loop (step p.1 p.2.1) p.2.2 s ω), by ptime, by unfold Rounds.loop; ptime,
    fun a z s => congrArg (Law.map · _) (Rounds.run_eq ..)⟩

variable [HasInput α]

/-- No algorithm finds legal parameters at which it tells the two sides apart. -/
structure SecureGame (e : α → Unif.Tree) (G : ∀ a, X a → Game (β a)) : Prop where
  secure : Secure (sub (ext e X) fun p => (G p.1 p.2).legal) (fun p => (G p.1.1 p.1.2).left)
    fun p => (G p.1.1 p.1.2).right

namespace SecureGame
variable {G : ∀ a, X a → Game (β a)} {H : ∀ a, Y a → Game (γ a)}

/-- A game without parameters. -/
theorem single {μ ν : ∀ a, Law (β a)} (h : Secure e μ ν) :
    SecureGame e fun a (_ : Unit) => { left := μ a, right := ν a } :=
  ⟨(h.weaken (Ξ := fun _ => Unit)).restrict⟩

theorem symm (h : SecureGame e G) : SecureGame e fun a x => ⟨(G a x).legal, (G a x).right, (G a x).left⟩ :=
  ⟨h.secure.symm⟩

/-- A hybrid is inserted between the two sides. -/
theorem via (middle : ∀ a, X a → Law (β a)) (first : SecureGame e fun a x => ⟨(G a x).legal, (G a x).left, middle a x⟩)
    (second : SecureGame e fun a x => ⟨(G a x).legal, middle a x, (G a x).right⟩) : SecureGame e G :=
  ⟨first.secure.trans second.secure⟩

/-- Polynomially many hybrids are inserted. -/
theorem chain (hybrid : ∀ a, X a → ℕ → Law (β a)) (n : α → ℕ)
    (ends : ∀ a x, (G a x).left = hybrid a x 0 ∧ (G a x).right = hybrid a x (n a))
    (step : SecureGame e fun a (p : X a × ℕ) => ⟨p.2 < n a, hybrid a p.1 p.2, hybrid a p.1 (p.2 + 1)⟩)
    (hn : PTime e n := by ptime) : SecureGame e G := by
  have each := step.secure.pull (e' := ext (ext e X) fun p => Fin (n p.1)) fun q => ⟨⟨q.1.1, q.1.2, q.2⟩, q.2.2⟩
  have all := Secure.chain (e := ext e X) (fun p => hybrid p.1 p.2) hn.weaken each
  exact ⟨all.restrict.congr (fun _ => (ends ..).1) fun _ => (ends ..).2⟩

/-- The reduction plays H at the parameters φ, and applies f to the challenge. -/
theorem through (h : SecureGame e H) (φ : ∀ a, X a → Y a) (f : ∀ a, X a → γ a → β a)
    (ok : ∀ a x, (G a x).legal → (H a (φ a x)).legal ∧ (G a x).left = (H a (φ a x)).left.map (f a x) ∧
      (G a x).right = (H a (φ a x)).right.map (f a x))
    (hφ : PTime (ext e X) fun p => φ p.1 p.2 := by ptime)
    (hf : PTime (ext e fun a => γ a × X a) fun p => f p.1 p.2.2 p.2.1 := by ptime) : SecureGame e G :=
  ⟨h.secure.through (e' := sub (ext e X) fun p => (G p.1 p.2).legal)
    (fun p => ⟨⟨p.1.1, φ p.1.1 p.1.2⟩, (ok _ _ p.2).1⟩) (fun p => f p.1.1 p.1.2)
    (fun p => (ok _ _ p.2).2.1) fun p => (ok _ _ p.2).2.2⟩

/-- G is H at the parameters φ. -/
theorem special {H : ∀ a, Y a → Game (β a)} (h : SecureGame e H) (φ : ∀ a, X a → Y a)
    (ok : ∀ a x, (G a x).legal →
      (H a (φ a x)).legal ∧ (G a x).left = (H a (φ a x)).left ∧ (G a x).right = (H a (φ a x)).right)
    (hφ : PTime (ext e X) fun p => φ p.1 p.2 := by ptime) : SecureGame e G :=
  h.through φ (fun _ _ y => y) ok hφ

/-- The reduction first draws the coins Ξ. -/
theorem reduction (h : SecureGame e H) (Ξ : α → Type) [∀ a, Coded (Ξ a)] [∀ a, Finite (Ξ a)] [∀ a, Nonempty (Ξ a)]
    (φ : ∀ a, X a → Ξ a → Y a) (f : ∀ a, X a → Ξ a → γ a → β a)
    (ok : ∀ a x, (G a x).legal → (∀ ξ, (H a (φ a x ξ)).legal) ∧
      ((G a x).left = (unif (Ξ a)).bind fun ξ => (H a (φ a x ξ)).left.map (f a x ξ)) ∧
      (G a x).right = (unif (Ξ a)).bind fun ξ => (H a (φ a x ξ)).right.map (f a x ξ))
    (hφ : PTime (ext e fun a => Ξ a × X a) fun p => φ p.1 p.2.2 p.2.1 := by ptime)
    (hf : PTime (ext e fun a => γ a × Ξ a × X a) fun p => f p.1 p.2.2.2 p.2.2.1 p.2.1 := by ptime)
    (hΞ : Coins e Ξ := by ptime) : SecureGame e G :=
  ⟨h.secure.reduction (e' := sub (ext e X) fun p => (G p.1 p.2).legal) (fun p => Ξ p.1.1)
    (fun p ξ => ⟨⟨p.1.1, φ p.1.1 p.1.2 ξ⟩, (ok _ _ p.2).1 ξ⟩) (fun p => f p.1.1 p.1.2)
    (fun p => (ok _ _ p.2).2.1) fun p => (ok _ _ p.2).2.2⟩

/-- The reduction draws the coins Ξ before it has the challenge, and the coins Ω afterwards. -/
theorem reduction_random (h : SecureGame e H) (Ξ Ω : α → Type) [∀ a, Coded (Ξ a)] [∀ a, Finite (Ξ a)]
    [∀ a, Nonempty (Ξ a)] [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)]
    (φ : ∀ a, X a → Ξ a → Y a) (f : ∀ a, X a → Ξ a → γ a → Ω a → β a)
    (ok : ∀ a x, (G a x).legal → (∀ ξ, (H a (φ a x ξ)).legal) ∧
      ((G a x).left = (unif (Ξ a)).bind fun ξ => (H a (φ a x ξ)).left.bind fun y => law (f a x ξ y)) ∧
      (G a x).right = (unif (Ξ a)).bind fun ξ => (H a (φ a x ξ)).right.bind fun y => law (f a x ξ y))
    (hφ : PTime (ext e fun a => Ξ a × X a) fun p => φ p.1 p.2.2 p.2.1 := by ptime)
    (hf : PTime (ext e fun a => Ω a × γ a × Ξ a × X a) fun p => f p.1 p.2.2.2.2 p.2.2.2.1 p.2.2.1 p.2.1 := by ptime)
    (hΞ : Coins e Ξ := by ptime) (hΩ : Coins e Ω := by ptime) : SecureGame e G :=
  ⟨h.secure.reduction_random (e' := sub (ext e X) fun p => (G p.1 p.2).legal) (fun p => Ξ p.1.1)
    (Ω := fun p => Ω p.1.1) (fun p ξ => ⟨⟨p.1.1, φ p.1.1 p.1.2 ξ⟩, (ok _ _ p.2).1 ξ⟩) (fun p => f p.1.1 p.1.2)
    (fun p => (ok _ _ p.2).2.1) fun p => (ok _ _ p.2).2.2⟩

/-- The reduction passes the challenge, after applying f, to a sampler with the parameters z. -/
theorem sample (h : SecureGame e H) {K : ∀ a, Z a → σ a → Law (β a)} (hK : Samplable e K) (φ : ∀ a, X a → Y a)
    (z : ∀ a, X a → Z a) (f : ∀ a, X a → γ a → σ a)
    (ok : ∀ a x, (G a x).legal → (H a (φ a x)).legal ∧
      ((G a x).left = (H a (φ a x)).left.bind fun y => K a (z a x) (f a x y)) ∧
      (G a x).right = (H a (φ a x)).right.bind fun y => K a (z a x) (f a x y))
    (hφ : PTime (ext e X) fun p => φ p.1 p.2 := by ptime) (hz : PTime (ext e X) fun p => z p.1 p.2 := by ptime)
    (hf : PTime (ext e fun a => γ a × X a) fun p => f p.1 p.2.2 p.2.1 := by ptime) : SecureGame e G := by
  obtain ⟨Ω, _, _, _, draw, coins, time, eq⟩ := hK
  have start : SecureGame e fun a x =>
      ⟨(G a x).legal, (H a (φ a x)).left.map (f a x), (H a (φ a x)).right.map (f a x)⟩ :=
    h.through φ f (fun a x legal => ⟨(ok a x legal).1, rfl, rfl⟩) hφ hf
  have code : PTree (sub (ext e X) fun p => (G p.1 p.2).legal) fun p => ext e Z ⟨p.1.1, z p.1.1 p.1.2⟩ := by ptree
  have drawn := start.secure.random_map (Ξ := fun p => Ω ⟨p.1.1, z p.1.1 p.1.2⟩)
    (fun p => draw ⟨p.1.1, z p.1.1 p.1.2⟩) (coins.pull _ code)
    (time.pull _ ((code.ext_map Ω).ext_map fun q => σ q.1.1) :)
  simp only [eq] at ok
  exact ⟨drawn.congr (fun p => (ok _ _ p.2).2.1) fun p => (ok _ _ p.2).2.2⟩

/-- If the second process imitates each of the rounds below `limit` of the first, as far as the part π of the state is
concerned, then it imitates all of them together. -/
theorem simulate {Ω Ω' : α → Type} [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)] [∀ a, Coded (Ω' a)]
    [∀ a, Finite (Ω' a)] [∀ a, Nonempty (Ω' a)] (step : ∀ a, X a → ℕ → σ a → Ω a → σ a)
    (step' : ∀ a, X a → ℕ → β a → Ω' a → β a) (π : ∀ a, X a → σ a → β a) (limit : ∀ a, X a → ℕ)
    (runs : Rounds.Runs (ext e X) fun p => step p.1 p.2) (runs' : Rounds.Runs (ext e X) fun p => step' p.1 p.2)
    (hπ : PTime (ext e fun a => X a × σ a) fun p => π p.1 p.2.1 p.2.2)
    (round : SecureGame e fun a ((x, m, s) : X a × ℕ × σ a) =>
      ⟨m < limit a x, law fun ω => π a x (step a x m s ω), law (step' a x m (π a x s))⟩) :
    SecureGame e fun a ((x, i, s) : X a × ℕ × σ a) =>
      ⟨i ≤ limit a x, (Rounds.run (step a x) i s).map (π a x), Rounds.run (step' a x) i (π a x s)⟩ := by
  have code : PTree (sub (ext e fun a => X a × ℕ × σ a) fun p => p.2.2.1 ≤ limit p.1 p.2.1)
    fun p => ext e X ⟨p.1.1, p.1.2.1⟩ := by ptree
  have each := round.secure.pull
    (e' := sub (ext (sub (ext e fun a => X a × ℕ × σ a) fun p => p.2.2.1 ≤ limit p.1 p.2.1) fun p => ℕ × σ p.1.1)
      fun q => q.2.1 < q.1.1.2.2.1)
    fun q => ⟨⟨q.1.1.1.1, q.1.1.1.2.1, q.1.2⟩, q.2.trans_le q.1.1.2⟩
  have all := (runs.pull _ code).simulate (runs'.pull _ code) (n := fun p => p.1.2.2.1) (by ptime)
    (fun p => π p.1.1 p.1.2.1) (by ptime) each (s := fun p => p.1.2.2.2) (by ptime)
  exact ⟨all⟩

end SecureGame
end NoAdvice.PathHiding
