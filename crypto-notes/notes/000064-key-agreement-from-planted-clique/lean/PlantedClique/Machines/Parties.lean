import Shared.Probability.Basic
import Shared.Complexity.Circuit.Bool

/-!
# Two parties who carry out an experiment

The protocols are defined as *experiments*: from an input for Alice and one for Bob, an experiment draws Eve's view and
an output for each party. Here we say what it means for two separate parties to carry out an experiment, and show that
they can carry out a single step, two experiments in a row, or many side by side. Running times come in `Feasible.lean`.

So that the two roles are symmetric, both parties speak in every round. The rounds are counted down: after round `t`
there are `t` more.

A law is given by its expectations, so two experiments that make the same draws in the same order are equal by `rfl`,
however they are bracketed. Many proofs about machines end like that.
-/

noncomputable section

namespace PlantedClique.Machines

open Complexity

variable {I I' S S' T T' U U' V W X X' Y Y' Z Z' : Type} [Bits V] [Bits W] {k : ℕ}

/-! ## Transcripts -/

/-- For each round and each position `i : I` in a message, the bit that Alice sent and the bit that Bob sent. -/
abbrev Transcript (I : Type) : Type := ℕ → I → Bool × Bool

namespace Transcript

/-- The transcript in which nothing is said. -/
def silence : Transcript I := fun _ _ => (false, false)

/-- Write down that Alice says `a` and Bob says `b` in round `k`. -/
def record (τ : Transcript I) (k : ℕ) (a b : I → Bool) : Transcript I := fun t i => if t = k then (a i, b i) else τ t i

/-- The transcript of `k` rounds, if Alice says `a t` and Bob says `b t` in round `t`. -/
def ofRounds (k : ℕ) (a b : ℕ → I → Bool) : Transcript I := fun t i => if t < k then (a t i, b t i) else (false, false)

theorem ofRounds_succ (k : ℕ) (a b : ℕ → I → Bool) : ofRounds (k + 1) a b = (ofRounds k a b).record k (a k) (b k) := by
  funext t i
  grind [ofRounds, record]

/-- The transcript with the roles exchanged. -/
def swap (τ : Transcript I) : Transcript I := fun t i => (τ t i).swap

/-- The transcript `τ`, followed by the `k` rounds of `τ'`. -/
def append (τ : Transcript I) (k : ℕ) (τ' : Transcript I') : Transcript (I ⊕ I')
  | t, .inl i => if t < k then (false, false) else τ (t - k) i
  | t, .inr i => if t < k then τ' t i else (false, false)

end Transcript

/-- Each bit of the transcript `wires v` is a fixed bit of `v`, or a constant. So a circuit reads it off at no cost. -/
def IsWiring (wires : V → Transcript I) : Prop := ∀ t i, IsProj fun v => wires v t i

theorem IsWiring.record [Finite I] {wires : V → Transcript I} (free : IsWiring wires) (k : ℕ) {a b : V → I → Bool}
    (ha : IsProj a) (hb : IsProj b) : IsWiring fun v => (wires v).record k (a v) (b v) :=
  fun t i => .ite _ (((IsProj.apply i).comp ha).prodMk ((IsProj.apply i).comp hb)) (free t i)

/-! ## Parties -/

/-- How a party with states in `S` behaves in each round. A message has one bit for each element of `I`. -/
structure Strategy (I S : Type) where
  /-- From the number of the round and its state, the party draws a new state and a message. -/
  speak : ℕ → S → Law (S × (I → Bool))
  /-- Then it hears the message of the other party, and changes its state again. -/
  hear : ℕ → S → (I → Bool) → S

/-- A party with an input in `X` and an output in `Y`. -/
structure Party (I S X Y : Type) extends Strategy I S where
  /-- The input determines the first state. -/
  start : X → S
  /-- The last state determines the output. -/
  output : S → Y

/-- A given number of rounds between parties in the states `x` and `y`. The result is the transcript and the two final
states. -/
def talk (A : Strategy I S) (B : Strategy I T) : ℕ → S → T → Law (Transcript I × S × T)
  | 0, x, y => .pure (.silence, x, y)
  | t + 1, x, y => (A.speak t x).bind fun (x, a) => (B.speak t y).bind fun (y, b) =>
    (talk A B t (A.hear t x b) (B.hear t y a)).map fun (τ, states) => (τ.record t a b, states)

/-- A conversation of `k` rounds on the inputs `x` and `y`. The result is the transcript and the two outputs. -/
def converse (A : Party I S X X') (B : Party I T Y Y') (k : ℕ) (x : X) (y : Y) : Law (Transcript I × X' × Y') :=
  (talk A.toStrategy B.toStrategy k (A.start x) (B.start y)).map fun (τ, x, y) => (τ, A.output x, B.output y)

/-- In `k` rounds the two parties carry out the experiment `F`. Their outputs have the right distribution, and they tell
Eve no more than `F` does, since the transcript can be read off her view. -/
def CarryOut (A : Party I S X X') (B : Party I T Y Y') (k : ℕ) (F : X → Y → Law (V × X' × Y')) : Prop :=
  ∃ wires : V → Transcript I, IsWiring wires ∧
    ∀ x y, converse A B k x y = (F x y).map fun (view, outputs) => (wires view, outputs)

variable {A : Party I S X X'} {B : Party I T Y Y'} {F : X → Y → Law (V × X' × Y')}

/-! ## Changing roles, inputs and outputs -/

/-- The two roles are symmetric, since the two draws of a round are independent. -/
theorem talk_swap (A : Strategy I S) (B : Strategy I T) (k : ℕ) (x : S) (y : T) :
    talk B A k y x = (talk A B k x y).map fun (τ, x, y) => (τ.swap, y, x) := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    have swapped (τ : Transcript I) (a b) : τ.swap.record k b a = (τ.record k a b).swap :=
      funext₂ fun t i => (apply_ite Prod.swap _ (a i, b i) (τ t i)).symm
    simp only [talk, ih, Law.bind_map, Law.map_map, swapped]
    exact Law.bind_comm ..

theorem converse_swap (A : Party I S X X') (B : Party I T Y Y') (k : ℕ) (x : X) (y : Y) :
    converse B A k y x = (converse A B k x y).map fun (τ, a, b) => (τ.swap, b, a) := by
  rw [converse, talk_swap]
  rfl

/-- The parties may change roles. -/
theorem CarryOut.swap (h : CarryOut A B k F) :
    CarryOut B A k fun y x => (F x y).map fun (view, a, b) => (view, b, a) := by
  obtain ⟨wires, free, same⟩ := h
  refine ⟨fun v => (wires v).swap, fun t i => (free t i).snd.prodMk (free t i).fst, fun y x => ?_⟩
  rw [converse_swap, same]
  rfl

/-- The party applies `f` to its input and `g` to its output. -/
def Party.adapt (A : Party I S X X') (f : U → X) (g : X' → Z) : Party I S U Z where
  toStrategy := A.toStrategy
  start u := A.start (f u)
  output s := g (A.output s)

/-- Such parties carry out any experiment `G` that has their outputs, and whose view contains that of `F`. -/
theorem CarryOut.adapt (h : CarryOut A B k F) {G : U → U' → Law (W × Z × Z')} {f : U → X} {f' : U' → Y} {g : X' → Z}
    {g' : Y' → Z'} {view : W → V} (free : IsProj view) (eq : ∀ u u',
      ((F (f u) (f' u')).map fun (v, a, b) => (v, g a, g' b)) = (G u u').map fun (w, outputs) => (view w, outputs)) :
    CarryOut (A.adapt f g) (B.adapt f' g') k G := by
  obtain ⟨wires, wired, same⟩ := h
  refine ⟨fun w => wires (view w), fun t i => (wired t i).comp free, fun u u' => ?_⟩
  calc converse (A.adapt f g) (B.adapt f' g') k u u'
      = (converse A B k (f u) (f' u')).map fun (τ, a, b) => (τ, g a, g' b) := rfl
    _ = ((F (f u) (f' u')).map fun (v, a, b) => (v, g a, g' b)).map fun (v, outputs) => (wires v, outputs) := by
      rw [same]; rfl
    _ = _ := by rw [eq]; rfl

/-! ## A single step -/

/-- In every round this party draws from `μ` and announces `m`, so that the step can fill any number of rounds. It
outputs the last things that it drew and heard. Before the first draw it holds the value `blank x`. -/
def Party.step (μ : X → Law Z) (m : X → I → Bool) (blank : X → Z) :
    Party I (X × Z × (I → Bool)) X (Z × (I → Bool)) where
  start x := (x, blank x, fun _ => false)
  speak := fun _ (x, _, heard) => (μ x).map fun z => ((x, z, heard), m x)
  hear := fun _ (x, z, _) heard => (x, z, heard)
  output := fun (_, z, heard) => (z, heard)

/-- Two such parties each draw a value in private and learn the other's message. Eve sees the two messages. -/
theorem carryOut_step [Finite I] (μ : X → Law Z) (μ' : Y → Law Z') (m : X → I → Bool) (m' : Y → I → Bool)
    (blank : X → Z) (blank' : Y → Z') (k : ℕ) : CarryOut (.step μ m blank) (.step μ' m' blank') (k + 1) fun x y =>
      (μ x).bind fun z => (μ' y).map fun z' => ((m x, m' y), (z, m' y), (z', m x)) := by
  -- Only the draws of the last round count.
  have rounds (x y old old') :
      talk (Party.step μ m blank).toStrategy (Party.step μ' m' blank').toStrategy (k + 1) (x, old) (y, old') =
        (μ x).bind fun z => (μ' y).map fun z' =>
          (.ofRounds (k + 1) (fun _ => m x) fun _ => m' y, (x, z, m' y), (y, z', m x)) := by
    induction k generalizing old old' with
    | zero => rw [Transcript.ofRounds_succ]; rfl
    | succ k ih =>
      rw [talk, Transcript.ofRounds_succ]
      simp only [Party.step] at ih ⊢
      simp only [Law.map_bind, ih, Law.bind_map, Law.map_map, Law.bind_const]
  exact ⟨fun (a, b) => .ofRounds (k + 1) (fun _ => a) fun _ => b, fun t i => .ite _ (by fun_prop) (.const _),
    fun x y => congrArg (Law.map · _) (rounds ..)⟩

/-! ## One experiment after another -/

/-- Behave like `A`, and in the last `k` rounds like `A'`, on the output of `A`. Both outputs are kept. Until its time
comes, `A'` is started afresh after every round. -/
def Party.andThen (A : Party I S X Y) (k : ℕ) (A' : Party I' S' Y Z) : Party (I ⊕ I') (S × S') X (Y × Z) where
  start x := (A.start x, A'.start (A.output (A.start x)))
  speak := fun t (s, s') =>
    if t < k then (A'.speak t s').map fun (s', m) => ((s, s'), Sum.elim (fun _ => false) m)
    else (A.speak (t - k) s).map fun (s, m) => ((s, s'), Sum.elim m fun _ => false)
  hear := fun t (s, s') m =>
    if t < k then (s, A'.hear t s' fun i => m (.inr i))
    else let s := A.hear (t - k) s fun i => m (.inl i); (s, A'.start (A.output s))
  output := fun (s, s') => (A.output s, A'.output s')

variable {A' : Party I' S' X' Z} {B' : Party I' T' Y' Z'}

/-- The last `k` rounds belong to the second conversation. -/
theorem talk_andThen_of_le {j : ℕ} (le : j ≤ k) (x : S) (x' : S') (y : T) (y' : T') :
    talk (A.andThen k A').toStrategy (B.andThen k B').toStrategy j (x, x') (y, y') =
      (talk A'.toStrategy B'.toStrategy j x' y').map fun (τ', x', y') => (.append .silence k τ', (x, x'), (y, y')) := by
  induction j generalizing x' y' with
  | zero =>
    have nothing : .append .silence k .silence = (.silence : Transcript (I ⊕ I')) := by
      funext t i
      cases i <;> exact ite_self _
    simp only [talk, Law.map_pure, nothing]
  | succ j ih =>
    have late : j < k := le
    have recorded (τ : Transcript I) (τ' : Transcript I') (a b) : τ.append k (τ'.record j a b) =
        (τ.append k τ').record j (Sum.elim (fun _ => false) a) (Sum.elim (fun _ => false) b) := by
      funext t i
      cases i <;> simp only [Transcript.append, Transcript.record, Sum.elim_inl, Sum.elim_inr] <;> grind
    replace ih := ih late.le
    simp only [Party.andThen] at ih
    simp only [talk, Party.andThen, ite_eq_left late, Law.map_bind, ih, Law.bind_map, Law.map_map, Sum.elim_inr, recorded]

/-- The `j` rounds before them belong to the first. -/
theorem talk_andThen (j : ℕ) (x : S) (y : T) :
    talk (A.andThen k A').toStrategy (B.andThen k B').toStrategy (k + j)
        (x, A'.start (A.output x)) (y, B'.start (B.output y)) =
      (talk A.toStrategy B.toStrategy j x y).bind fun (τ, x, y) =>
        (talk A'.toStrategy B'.toStrategy k (A'.start (A.output x)) (B'.start (B.output y))).map fun (τ', x', y') =>
          (τ.append k τ', (x, x'), (y, y')) := by
  induction j generalizing x y with
  | zero => exact talk_andThen_of_le le_rfl ..
  | succ j ih =>
    have early : ¬k + j < k := by omega
    have recorded (τ : Transcript I) (τ' : Transcript I') (a b) : (τ.record j a b).append k τ' =
        (τ.append k τ').record (k + j) (Sum.elim a fun _ => false) (Sum.elim b fun _ => false) := by
      funext t i
      cases i <;> simp only [Transcript.append, Transcript.record, Sum.elim_inl, Sum.elim_inr] <;> grind
    simp only [Party.andThen] at ih
    rw [← add_assoc, talk, talk]
    simp only [Party.andThen, ite_eq_right early, Nat.add_sub_cancel_left, Law.map_bind, ih, Law.bind_map, Law.bind_bind,
      Law.map_map, Sum.elim_inl, recorded]

/-- Parties who can carry out two experiments can carry out one after the other. Eve sees both views. -/
theorem CarryOut.andThen {j : ℕ} {G : X' → Y' → Law (W × Z × Z')} (first : CarryOut A B j F)
    (second : CarryOut A' B' k G) : CarryOut (A.andThen k A') (B.andThen k B') (k + j) fun x y =>
      (F x y).bind fun (v, a, b) => (G a b).map fun (w, a', b') => ((v, w), (a, a'), (b, b')) := by
  obtain ⟨wires, free, same⟩ := first
  obtain ⟨wires', free', same'⟩ := second
  refine ⟨fun (v, w) => (wires v).append k (wires' w), ?_, fun x y => ?_⟩
  · rintro t (i | i)
    exacts [.ite _ (.const _) ((free _ i).comp IsProj.id.fst), .ite _ ((free' t i).comp IsProj.id.snd) (.const _)]
  calc _ = (converse A B j x y).bind fun (τ, a, b) => (converse A' B' k a b).map fun (τ', a', b') =>
        (τ.append k τ', (a, a'), (b, b')) := congrArg (Law.map · _) (talk_andThen j (A.start x) (B.start y))
    _ = _ := by simp only [same, same']; rfl

/-! ## Experiments side by side -/

section

variable {ι : Type} [Fintype ι] {I S T V X X' Y Y' : ι → Type} [∀ i, Bits (V i)]

/-- Turn a family of triples into three families. -/
@[simp] def unzip (o : ∀ i, V i × X i × Y i) : (∀ i, V i) × (∀ i, X i) × ∀ i, Y i :=
  (fun i => (o i).1, fun i => (o i).2.1, fun i => (o i).2.2)

/-- Behave like all the `A i` at once. -/
def Party.pi (A : ∀ i, Party (I i) (S i) (X i) (Y i)) : Party (Σ i, I i) (∀ i, S i) (∀ i, X i) (∀ i, Y i) where
  start x i := (A i).start (x i)
  speak t s := (Law.pi fun i => (A i).speak t (s i)).map fun drawn =>
    (fun i => (drawn i).1, fun ⟨i, j⟩ => (drawn i).2 j)
  hear t s m i := (A i).hear t (s i) fun j => m ⟨i, j⟩
  output s i := (A i).output (s i)

/-- Transcripts side by side. -/
def Transcript.pi (τ : ∀ i, Transcript (I i)) : Transcript (Σ i, I i) := fun t ⟨i, j⟩ => τ i t j

variable {A : ∀ i, Party (I i) (S i) (X i) (X' i)} {B : ∀ i, Party (I i) (T i) (Y i) (Y' i)}

/-- Two such parties hold independent conversations. -/
theorem talk_pi (k : ℕ) (x : ∀ i, S i) (y : ∀ i, T i) : talk (Party.pi A).toStrategy (Party.pi B).toStrategy k x y =
    ((Law.pi fun i => talk (A i).toStrategy (B i).toStrategy k (x i) (y i)).map unzip).map fun (τ, states) =>
      (.pi τ, states) := by
  induction k generalizing x y with
  | zero => simp only [talk, Law.pi_pure]; rfl
  | succ k ih =>
    simp only [talk, ih, Law.pi_bind, Law.pi_map]
    rfl

/-- Parties who can carry out each of several experiments in `k` rounds can carry out all of them in `k` rounds. -/
theorem CarryOut.pi {F : ∀ i, X i → Y i → Law (V i × X' i × Y' i)} (h : ∀ i, CarryOut (A i) (B i) k (F i)) :
    CarryOut (.pi A) (.pi B) k fun x y => (Law.pi fun i => F i (x i) (y i)).map unzip := by
  choose wires free same using h
  refine ⟨fun v => .pi fun i => wires i (v i), fun t ⟨i, j⟩ => (free i t j).comp (.apply i), fun x y => ?_⟩
  calc _ = ((Law.pi fun i => converse (A i) (B i) k (x i) (y i)).map unzip).map fun (τ, outputs) =>
        (Transcript.pi τ, outputs) := by simp only [converse, talk_pi, Law.pi_map]; rfl
    _ = _ := by simp only [same, Law.pi_map]; rfl

end

end PlantedClique.Machines
