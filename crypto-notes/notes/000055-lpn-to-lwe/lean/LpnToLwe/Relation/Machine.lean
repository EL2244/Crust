import LpnToLwe.Circuits.Running
import LpnToLwe.Generator.Definition

/-!
# A machine that runs the generator

The machine of Section 18.2 has a control state and a memory. In a step it reads one bit of the memory and one public
bit, overwrites the former, and changes its control state. Its subroutine loads a word `v` of the memory into the
control state, and then computes an output symbol of the generator that is selected by `v`.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Finset

/-- The rule for one step. The control state determines which bits are read. -/
structure Rule (K B Pub : Type) where
  register : K → B
  publicBit : K → Option Pub
  next : K → F2 → F2 → K × F2

variable {K V B Pub Y : Type} [DecidableEq B]

/-- The new control state and the new bit, if the register holds `β`. -/
def Rule.act (I : Rule K B Pub) (pub : Pub → F2) (k : K) (β : F2) : K × F2 := I.next k β ((I.publicBit k).elim 0 pub)

def Rule.apply (I : Rule K B Pub) (pub : Pub → F2) (s : K × (B → F2)) : K × (B → F2) :=
  Prod.map id (Function.update s.2 (I.register s.1)) (I.act pub s.1 (s.2 (I.register s.1)))

/-- The control state and the memory after some steps. -/
def Rule.run (rules : ℕ → Rule K B Pub) (pub : Pub → F2) (s : K × (B → F2)) : ℕ → K × (B → F2)
  | 0 => s
  | t + 1 => (rules t).apply pub (run rules pub s t)

/-- One machine with `T` steps leads from `A y` to `A' y`, for every `y`. -/
def Steps (pub : Y → Pub → F2) (T : ℕ) (A A' : Y → K × (B → F2)) : Prop :=
  ∃ rules : ℕ → Rule K B Pub, ∀ y, Rule.run rules (pub y) (A y) T = A' y

namespace Steps
variable {pub : Y → Pub → F2} {T T' b : ℕ} {A A' A'' : Y → K × (B → F2)} {σ : Y → B → F2}

theorem congr (h : Steps pub T A A') (e : ∀ y, A' y = A'' y) : Steps pub T A A'' := funext e ▸ h

theorem trans (h : Steps pub T A A') (h' : Steps pub T' A' A'') : Steps pub (T + T') A A'' := by
  obtain ⟨first, h⟩ := h
  obtain ⟨second, h'⟩ := h'
  let both (t : ℕ) := if t < T then first t else second (t - T)
  refine ⟨both, fun y => ?_⟩
  have early (t) (ht : t ≤ T) : Rule.run both (pub y) (A y) t = Rule.run first (pub y) (A y) t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Rule.run, ih (by omega), show both t = first t from ite_eq_left ht, Rule.run]
  rw [← h']
  clear h'
  induction T' with
  | zero => exact (early T le_rfl).trans (h y)
  | succ t ih => rw [← add_assoc, Rule.run, ih, show both (T + t) = second t by simp [both], Rule.run]

/-- A part of the control state selects the machine. -/
theorem select {A' : V → Y → K × (B → F2)} (h : ∀ v, Steps pub T A (A' v)) (v : Y → V) :
    Steps pub T (fun y => ((v y, (A y).1), (A y).2)) fun y => ((v y, (A' (v y) y).1), (A' (v y) y).2) := by
  choose rules h using h
  refine ⟨fun t => ⟨fun k => (rules k.1 t).register k.2, fun k => (rules k.1 t).publicBit k.2,
    fun k β p => Prod.map (Prod.mk k.1) id ((rules k.1 t).next k.2 β p)⟩, fun y => ?_⟩
  simp only [← h]
  clear h
  induction T with
  | zero => rfl
  | succ t ih => rw [Rule.run, ih]; rfl

theorem write (q : Y → K) (σ : Y → B → F2) (r : B) (f : K → F2) :
    Steps pub 1 (fun y => (q y, σ y)) fun y => (q y, Function.update (σ y) r (f (q y))) :=
  ⟨fun _ => ⟨fun _ => r, fun _ => none, fun k _ _ => (k, f k)⟩, fun _ => rfl⟩

variable [Inhabited B]

theorem refl (A : Y → K × (B → F2)) : Steps pub 0 A A :=
  ⟨fun _ => ⟨default, default, fun k β _ => (k, β)⟩, fun _ => rfl⟩

theorem read (q : Y → K) {a : Y → F2} (f : K → F2 → K)
    (readable : a ∈ insert 0 ((Set.range fun p y => pub y p) ∪ Set.range fun r y => σ y r)) :
    Steps pub 1 (fun y => (q y, σ y)) fun y => (f (q y) (a y), σ y) := by
  rcases readable with rfl | ⟨p, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨fun _ => ⟨default, default, fun k β _ => (f k 0, β)⟩, by simp [Rule.act, Rule.apply, Rule.run]⟩
  · exact ⟨fun _ => ⟨default, fun _ => p, fun k β c => (f k c, β)⟩, by simp [Rule.act, Rule.apply, Rule.run]⟩
  · exact ⟨fun _ => ⟨fun _ => r, default, fun k β _ => (f k β, β)⟩, by simp [Rule.act, Rule.apply, Rule.run]⟩

/-- Load a word into the control state, bit by bit. -/
theorem load (q ξ : Y → Str b)
    (readable : ∀ i, (ξ · i) ∈ insert 0 ((Set.range fun p y => pub y p) ∪ Set.range fun r y => σ y r)) :
    Steps pub b (fun y => (q y, σ y)) fun y => (ξ y, σ y) := by
  suffices ∀ s : Finset (Fin b), Steps pub #s (fun y => (q y, σ y))
      fun y => (fun i => if i ∈ s then ξ y i else q y i, σ y) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using refl _
  | insert i s new ih =>
    rw [card_insert_of_notMem new]
    exact (ih.trans (read _ (Function.update · i ·) (readable i))).congr fun y =>
      Prod.ext (funext fun i' => by by_cases h : i' = i <;> simp [h]) rfl

/-- A step of a program takes three steps of the machine. -/
theorem of_holds [NeZero b] {work : Finset B} {τ : ℕ} {Z : Finset (Y → F2)} (q : Y → Str b)
    (holds : Holds ((Set.range fun p y => pub y p) ∪ contents σ (↑work)ᶜ) #work τ Z) :
    ∃ q' σ', Stores σ work Z σ' ∧ Steps pub (3 * τ) (fun y => (q y, σ y)) fun y => ((q' : Y → Str b) y, σ' y) := by
  induction holds with
  | start τ =>
    refine ⟨q, σ, ⟨by simp, by simp⟩, ?_⟩
    induction 3 * τ with
    | zero => exact refl _
    | succ _ ih => exact ih.trans (read q (fun k _ => k) (.inl rfl))
  | @step τ Z Z' u v op _ hu hv old room ih =>
    obtain ⟨q', σ', stores, steps⟩ := ih
    replace steps := (steps.trans (read q' (fun _ β _ => β) (stores.readable hu))).trans
      (read _ (fun k β _ => op (k 0) β) (stores.readable hv))
    by_cases mem : (fun y => op (u y) (v y)) ∈ Z'
    · obtain ⟨r, stores'⟩ := stores.allocate mem old room
      exact ⟨_, _, stores', steps.trans (write _ σ' r (· 0))⟩
    · exact ⟨_, σ', ⟨stores.keeps, fun z hz => stores.holds z ((old z hz).resolve_left (ne_of_mem_of_not_mem hz mem))⟩,
        steps.trans (read _ (fun k _ => k) (.inl rfl))⟩

end Steps

variable {κ : Type} {b space time : ℕ} [NeZero b] [Inhabited B]

/-- The subroutine. It loads the word `v` at the registers `word`, counting the work space as zero, and leaves the
output symbol number `index v` in the control state. It changes only the work space. -/
theorem Generator.exists_subroutine (G : Generator κ b space time) {work : Finset B} {seed : Fin space → B}
    (apart : ∀ r, seed r ∉ work) (room : b + space ≤ #work) (word : Fin b → B) (index : Str b → κ) :
    ∃ rules : ℕ → Rule (Str b × Str b) B G.Pub, ∀ pub σ, ∃ v σ', (∀ r ∉ work, σ' r = σ r) ∧
      Rule.run rules pub (0, σ) (b + 1 + (3 * (b * time) + b)) =
        ((v, G.out (pub, σ ∘ seed) (index fun i => if word i ∈ work then 0 else σ (word i))), σ') := by
  let Y := (G.Pub → F2) × (B → F2)
  let v (y : Y) : Str b := fun i => if word i ∈ work then 0 else y.2 (word i)
  have load := Steps.load (pub := Prod.fst) (σ := Prod.snd) (fun _ => 0) v fun i => by
    by_cases h : word i ∈ work
    exacts [.inl (funext fun _ => ite_eq_left h), .inr (.inr ⟨word i, funext fun _ => (ite_eq_right h).symm⟩)]
  have compute (w : Str b) : ∃ σ' : Y → B → F2, (∀ r ∉ work, ∀ y, σ' y r = y.2 r) ∧ Steps Prod.fst (3 * (b * time) + b)
      (fun y => (v y, y.2)) fun y => (G.out (y.1, y.2 ∘ seed) (index w), σ' y) := by
    obtain ⟨Z, holds, results⟩ : Computes ((Set.range fun p (y : Y) => y.1 p) ∪ contents Prod.snd (↑work)ᶜ) #work
        (b * time) (Set.range fun i (y : Y) => G.out (y.1, y.2 ∘ seed) (index w) i) := by
      refine ((Computes.family (G.computes (index w))).comp fun y : Y => (y.1, y.2 ∘ seed)).mono ?_ (by simpa) (by simp)
        (Set.range_subset_iff.2 fun i => ⟨_, ⟨i, rfl⟩, rfl⟩)
      rintro _ ⟨_, ⟨p, rfl⟩ | ⟨r, rfl⟩, rfl⟩
      exacts [.inl ⟨p, rfl⟩, .inr ⟨seed r, apart r, rfl⟩]
    obtain ⟨q, σ', stores, steps⟩ := Steps.of_holds (pub := Prod.fst) v holds
    exact ⟨σ', stores.keeps, steps.trans (.load q _ fun i => stores.readable (.inr (results ⟨i, rfl⟩)))⟩
  choose σ' keeps steps using compute
  obtain ⟨rules, runs⟩ := ((Steps.select (fun _ => load) fun _ => (0 : Str b)).trans
    (.read (σ := Prod.snd) (fun y => (0, v y)) (fun k _ => (k.2, k.2)) (.inl rfl))).trans (Steps.select steps v)
  exact ⟨rules, fun pub σ => ⟨_, _, fun r hr => keeps _ r hr (pub, σ), runs (pub, σ)⟩⟩

end LpnToLwe
