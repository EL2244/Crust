import Deniable.Counter
import Deniable.Keys

/-!
# Alice's chain of keys (Sections 7.1 and 7.3)

Alice's state is a list of layers. The function key of each layer turns one of two ciphertexts into the two ciphertexts for the
next layer, and the last one outputs the result. A layer may also have a *spare*, the master key for the ciphertext that it does
not use. A layer with a spare spells the digit 0, and one without spells 1.

This file defines the three ways in which a state is made: it is dealt, it is simulated, or it is updated by a liar. None of them
depends on what the plaintexts (in `W`) and the results (in `R`) are.
-/

set_option synthInstance.maxSize 2000

noncomputable section
namespace Deniable
open Complexity Cryptography Filter

/-! ## Layers -/

/-- Two public keys, a function key for one of them, and perhaps the master key for the second. -/
structure Layer (pk key n : ℕ) where
  publicKeys : Str pk × Str pk
  functionKey : Str key
  spare : Option (Seed n)

namespace Layer

instance {pk key n : ℕ} : Coded (Layer pk key n) :=
  .comap (fun Λ : Layer pk key n => (Λ.publicKeys, Λ.functionKey, Λ.spare)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

variable {α : Type} {e : α → Tree} {pk key n : α → ℕ} {Λ : ∀ a, Layer (pk a) (key a) (n a)}

@[ptime] theorem publicKeys_time (h : PTime e Λ) : PTime e fun a => (Λ a).publicKeys := PTree.fst h
@[ptime] theorem functionKey_time (h : PTime e Λ) : PTime e fun a => (Λ a).functionKey := (PTree.snd h).fst
@[ptime] theorem spare_time (h : PTime e Λ) : PTime e fun a => (Λ a).spare := (PTree.snd h).snd

@[ptime] theorem mk_time {x : ∀ a, Str (pk a) × Str (pk a)} {y : ∀ a, Str (key a)} {z : ∀ a, Option (Seed (n a))}
    (hx : PTime e x) (hy : PTime e y) (hz : PTime e z) : PTime e fun a => mk (x a) (y a) (z a) := PTree.node hx (PTree.node hy hz)

@[ptime] theorem bounded (hpk : PTime e pk) (hkey : PTime e key) (hn : PTime e n) : Bounded e fun a => Layer (pk a) (key a) (n a) :=
  Bounded.of_codes (by ptime) (fun _ Λ => (Λ.publicKeys, Λ.functionKey, Λ.spare)) fun _ _ => rfl

@[ptime] theorem recognized (hpk : PTime e pk) (hkey : PTime e key) (hn : PTime e n) :
    Recognized e fun a => Layer (pk a) (key a) (n a) :=
  Recognized.of_codes (by ptime) (fun _ Λ => (Λ.publicKeys, Λ.functionKey, Λ.spare)) (fun _ _ => rfl)
    fun _ ⟨x, y, z⟩ => ⟨⟨x, y, z⟩, rfl⟩

end Layer

section
variable {pk key n : ℕ} {α : Type}

/-- The pair that has `used` in place `b`. -/
def arrange (b : F2) (used other : α) : α × α := if b = 0 then (used, other) else (other, used)

/-- The layer for the digit `b`. Its function key `K` belongs to the public key `used`. The `other` master key is kept if `b = 0`. -/
def layer (b : F2) (used : Str pk) (K : Str key) (other : Str pk × Seed n) : Layer pk key n :=
  ⟨arrange b used other.1, K, if b = 0 then some other.2 else none⟩

/-- The binary number that a state spells out. -/
def counter (A : List (Layer pk key n)) : List F2 := A.map fun Λ => if Λ.spare.isSome then 0 else 1

theorem counter_cons (Λ) (A : List (Layer pk key n)) : counter (Λ :: A) = (if Λ.spare.isSome then 0 else 1) :: counter A := rfl

@[simp] theorem counter_layer (b used K other) (A : List (Layer pk key n)) :
    counter (layer b used K other :: A) = b :: counter A := by
  rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [counter, layer]

/-- The public keys of the first layer, if there is one. -/
def firstKeys (A : List (Layer pk key n)) : Option (Str pk × Str pk) := A.head?.map fun Λ => Λ.publicKeys

@[simp] theorem firstKeys_cons (Λ) (A : List (Layer pk key n)) : firstKeys (Λ :: A) = some Λ.publicKeys := rfl

/-- The position of the last 0. -/
def lastZero : List F2 → ℕ
  | [] => 0
  | _ :: b => if 0 ∈ b then lastZero b + 1 else 0

end

/-! ## The functions that link the layers -/

variable (W R : ℕ → Type) [∀ n, Coded (W n)] [∀ n, Coded (R n)]

/-- The plaintexts are nodes of a tree. From a node one can go down by a block, and from the last node read off a result. -/
structure Links where
  extend : Algorithm (fun n => W n × Str n) W
  finish : Algorithm W R
  nodes : Bounded enc W
  results : Bounded enc R
  E : PublicKeys W

namespace Links
variable {W R} (S : Links W R) {n : ℕ}

/-- What a layer passes on: two ciphertexts, or the result. -/
abbrev Wire (n : ℕ) : Type := Str (S.E.ciphertext n) × Str (S.E.ciphertext n) ⊕ R n

/-- The functions `f_i`, described by the public keys of the next layer. They encrypt two neighbouring nodes below `V` to that
layer. If there is no next layer, they output the result. -/
def link (next : Option (Str (S.E.pk n) × Str (S.E.pk n))) (V : W n) : Law (S.Wire n) :=
  next.elim (pure (.inr (S.finish V))) fun (pk₀, pk₁) => do
    let t ← unif (Str n)
    let c₀ ← S.E.encrypt (pk₀, S.extend (V, t))
    let c₁ ← S.E.encrypt (pk₁, S.extend (V, addOne t))
    pure (.inl (c₀, c₁))

/-- A malformed pair of ciphertexts is read as zeros. -/
def ciphertexts (C : S.Wire n) : Str (S.E.ciphertext n) × Str (S.E.ciphertext n) := C.elim (fun c => c) fun _ => 0

end Links

/-- Function keys for the links. -/
structure Chain extends Links W R where
  {size : Length}
  F : FunctionKeys E (fun {n} => toLinks.link (n := n)) size

namespace Chain
variable {W R} (S : Chain W R) {n : ℕ}

/-- A sender state (Definition 7.1). -/
abbrev State (n : ℕ) : Type := List (Layer (S.E.pk n) (S.size n) n)

/-- A layer applies its function key to the ciphertext that its digit names. -/
def step (C : S.Wire n) (Λ : Layer (S.E.pk n) (S.size n) n) : S.Wire n :=
  S.F.decrypt (Λ.functionKey, if Λ.spare.isSome then (S.ciphertexts C).1 else (S.ciphertexts C).2)

/-- The input `C` is passed through all the layers. -/
def evaluate (A : S.State n) (C : S.Wire n) : S.Wire n := A.foldl (fun C Λ => S.step C Λ) C

/-! ## Dealing (Construction 7.2) -/

/-- Puts an honest layer with the digit `b` in front of `A`. -/
def dealLayer (b : F2) (A : S.State n) : Law (S.State n) := do
  let (pk, msk) ← S.E.gen n
  let other ← S.E.gen n
  let K ← S.F.keyGen (msk, firstKeys A)
  pure (layer b pk K other :: A)

/-- An honest state with a given counter. -/
def deal (n : ℕ) : List F2 → Law (S.State n)
  | [] => pure []
  | b :: rest => deal n rest >>= S.dealLayer b

/-- An honest state, with the two ciphertexts that Bob's dealer makes for it from the node `V`. -/
def honest (b : List F2) (V : W n) : Law (S.State n × S.Wire n) := do
  let A ← S.deal n b
  let C ← S.link (firstKeys A) V
  pure (A, C)

/-! ## Simulating (Construction 7.4) -/

/-- Puts a layer with the digit `b` in front of `A`, and makes an input on which it is programmed to output `C`. A ciphertext that
the spare opens holds the node `w`, and any other is a random string. -/
def simulateLayer : F2 × W n → S.State n × S.Wire n → Law (S.State n × S.Wire n)
  | (b, w), (A, C) => do
    let (pk, msk) ← S.E.gen n
    let other ← S.E.gen n
    let c ← unif (Str (S.E.ciphertext n))
    let c' ← (if b = 0 then S.E.encrypt (other.1, w) else unif (Str (S.E.ciphertext n)))
    let K ← S.F.program (msk, firstKeys A, c, C)
    pure (layer b pk K other :: A, .inl (arrange b c c'))

/-- Simulated layers are put in front of `rest`, from the last to the first. -/
def simulateLayers (rest : S.State n × S.Wire n) : List (F2 × W n) → Law (S.State n × S.Wire n)
  | [] => pure rest
  | s :: later => simulateLayers rest later >>= S.simulateLayer s

/-- `Sim`: a state with the counter `b`, and an input on which it has the result `r`. A spare in layer `i` opens the node `w i`. -/
def simulate (b : Str n) (w : Fin n → W n) (r : R n) : Law (S.State n × S.Wire n) :=
  S.simulateLayers ([], .inr r) (List.ofFn fun i => (b i, w i))

/-! ## Lying (Construction 7.5) -/

/-- Alice spends the spare of the layer `Λ`, whose input is `C`. She programs a key for the second ciphertext that leads into new
layers, each with a spare, and on to the result `r`. -/
def spend (Λ : Layer (S.E.pk n) (S.size n) n) (C : S.Wire n) (w : List (W n)) (r : R n) : Law (S.State n) := do
  let (A, C') ← S.simulateLayers ([], .inr r) (w.map (0, ·))
  let K ← S.F.program (Λ.spare.getD 0, firstKeys A, (S.ciphertexts C).2, C')
  pure (⟨Λ.publicKeys, K, none⟩ :: A)

/-- `Update`: Alice spends her last spare, and so adds one to her counter. -/
def update (w : List (W n)) (r : R n) (A : S.State n) (C : S.Wire n) : Law (S.State n) :=
  let h := lastZero (counter A)
  if 0 ∈ counter A then
    (S.spend (A.getD h ⟨0, 0, none⟩) (S.evaluate (A.take h) C) (w.drop (h + 1)) r).map (A.take h ++ ·)
  else pure A

/-! ## Counters and results -/

variable {S}

theorem counter_deal {b : List F2} {A : S.State n} (mem : A ∈ (S.deal n b).support) : counter A = b := by
  induction b generalizing A with
  | nil => simp_all [deal, counter]
  | cons b rest ih =>
    simp only [deal, dealLayer, Law.bind_eq, Law.pure_eq, Law.mem_support_bind, Law.support_pure, Finset.mem_singleton] at mem
    obtain ⟨A, mem, _, _, _, _, _, _, rfl⟩ := mem
    rw [counter_layer, ih mem]

theorem step_layer {b pk other msk next c c' C K} (mem : K ∈ (S.F.program (n := n) (msk, next, c, C)).support) :
    S.step (.inl (arrange b c c')) (layer b pk K other) = C := by
  by_cases h : b = 0 <;> simpa [step, layer, arrange, Links.ciphertexts, h] using S.F.programming mem

/-- Simulated layers have the digits they were given, and their evaluation reproduces the values that were programmed. -/
theorem of_simulateLayers {rest p : S.State n × S.Wire n} {steps} (mem : p ∈ (S.simulateLayers rest steps).support) :
    counter p.1 = steps.map Prod.fst ++ counter rest.1 ∧ S.evaluate p.1 p.2 = S.evaluate rest.1 rest.2 := by
  induction steps generalizing p with
  | nil => simp_all [simulateLayers]
  | cons s later ih =>
    simp only [simulateLayers, simulateLayer, Law.bind_eq, Law.pure_eq, Law.mem_support_bind, Law.support_pure,
      Finset.mem_singleton] at mem
    obtain ⟨q, mem, _, _, _, _, _, _, _, _, K, programmed, rfl⟩ := mem
    exact ⟨by simp [(ih mem).1], (congrArg (S.evaluate q.1) (step_layer programmed)).trans (ih mem).2⟩

theorem simulateLayers_append (rest : S.State n × S.Wire n) (front back : List (F2 × W n)) :
    S.simulateLayers rest (front ++ back) = S.simulateLayers rest back >>= (S.simulateLayers · front) := by
  induction front with
  | nil => rfl
  | cons s front ih => exact congrArg (· >>= S.simulateLayer s) ih

theorem evaluate_simulate {b w r} {p : S.State n × S.Wire n} (mem : p ∈ (S.simulate b w r).support) :
    S.evaluate p.1 p.2 = .inr r := (of_simulateLayers mem).2

end Chain

/-! ## Running times -/

section
variable {W R} {α : Type} {e : α → Tree} {n : α → ℕ}

@[ptime] theorem addOne_time {b : ∀ a, Str (n a)} (hn : PTime e n) (hb : PTime e b) : PTime e fun a => addOne (b a) := by
  unfold addOne
  ptime

@[ptime] theorem lastZero_time {b : α → List F2} (hb : PTime e b) : PTime e fun a => lastZero (b a) := by
  have le (b) : lastZero b ≤ b.length := by induction b <;> grind [lastZero]
  exact .listRecursion (σ := fun _ => lastZero) (fun _ _ b h => if 0 ∈ b then h + 1 else 0) (fun _ _ _ => rfl) (.le hb.length.pbound)
    (fun _ s suffix => (le s).trans suffix.length_le) hb (.const 0) (by ptime)

@[ptime] theorem Links.link_time (S : Links W R) {next : ∀ a, Option (Str (S.E.pk (n a)) × Str (S.E.pk (n a)))}
    {V : ∀ a, W (n a)} (hn : PTime e n) (hnext : PTime e next) (hV : PTime e V) : PSample e fun a => S.link (next a) (V a) := by
  simp only [link]
  ptime

namespace Chain
variable (S : Chain W R) {A : ∀ a, S.State (n a)} {C : ∀ a, S.Wire (n a)} {r : ∀ a, R (n a)}

theorem small_state {m : α → ℕ} (hn : PTime e n) (hm : PTime e m) :
    SmallIf e fun a (A : S.State (n a)) => (counter A).length ≤ m a := by
  simpa only [counter, List.length_map] using SmallIf.length_le hm.pbound (by ptime)

@[ptime] theorem evaluate_time (hn : PTime e n) (hA : PTime e A) (hC : PTime e C) : PTime e fun a => S.evaluate (A a) (C a) := by
  have := S.results.pull n hn
  simp only [evaluate, step, Links.ciphertexts]
  ptime

@[ptime] theorem deal_time {b : α → List F2} (hn : PTime e n) (hb : PTime e b) : PSample e fun a => S.deal (n a) (b a) :=
  psample_listRecursion (σ := fun a => S.deal (n a)) (f := fun _ => S.dealLayer) (fun _ => rfl) (fun _ _ _ => rfl)
    (S.small_state hn hb.length) (fun _ _ suffix _ mem => (congrArg List.length (counter_deal mem)).trans_le suffix.length_le)
    hb .nil (by simp only [dealLayer, layer, arrange, firstKeys]; ptime)

@[ptime] theorem simulateLayers_time {rest : ∀ a, S.State (n a) × S.Wire (n a)} {steps : ∀ a, List (F2 × W (n a))}
    (hn : PTime e n) (hrest : PTime e rest) (hsteps : PTime e steps) : PSample e fun a => S.simulateLayers (rest a) (steps a) := by
  have := S.results.pull n hn
  obtain ⟨b, hb, le⟩ : Bounded e fun a => S.Wire (n a) := by ptime
  have wires : SmallIf e fun a (_ : S.Wire (n a)) => True := ⟨b, hb, fun a C _ => le a C⟩
  refine psample_listRecursion (σ := fun a => S.simulateLayers (rest a)) (f := fun _ => S.simulateLayer) (fun _ => rfl)
    (fun _ _ _ => rfl) ((S.small_state hn (hsteps.length.addNat hrest.fst.length)).prod wires)
    (fun _ _ suffix _ mem => ⟨?_, trivial⟩) hsteps hrest (by simp only [simulateLayer, layer, arrange, firstKeys]; ptime)
  simp only [(of_simulateLayers mem).1]
  simpa [counter] using suffix.length_le

@[ptime] theorem update_time {w : ∀ a, List (W (n a))} (hn : PTime e n) (hw : PTime e w) (hr : PTime e r) (hA : PTime e A)
    (hC : PTime e C) : PSample e fun a => S.update (w a) (r a) (A a) (C a) := by
  have : PTime e fun a => counter (A a) := by unfold counter; ptime
  simp only [update, spend, firstKeys, Links.ciphertexts]
  ptime

end Chain
end
end Deniable
