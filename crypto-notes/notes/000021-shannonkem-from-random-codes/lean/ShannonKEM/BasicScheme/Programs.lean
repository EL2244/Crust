import ShannonKEM.Background.Circuits.GateCounts
import ShannonKEM.Bridge.Means
import ShannonKEM.Bridge.Programs
/-!
# Putting programs together

Costs add up when one program runs after another, since each can be given memories of its own. Coins
cost nothing: a randomized program is a distribution on programs.
-/
noncomputable section
namespace ShannonKEM.KEM.Basic
open Sum Function
variable {X Y U ι κ ι' O : Type} {c c' n : ℕ} {W V T : Wires X} {m m' : X → Memory} {b : X → Bits κ}

/-- The memories whose names start with `tag`. -/
def part (tag : ℕ) (m : Memory) : Memory := fun p => m (tag :: p.1, p.2)

/-- The memories after a word is written. -/
def stored (m : Memory) (place : List ℕ × List Bit) (word : List Bit) : Memory :=
  fun p => if p = place then word else m p

@[simp] theorem part_stored (tag m name address word) :
    part tag (stored m (tag :: name, address) word) = stored (part tag m) (name, address) word := by
  funext ⟨_, _⟩; simp [part, stored]

private theorem run_store (name address word) (M : Program Empty Empty O ι) (x m) :
    (Program.store name address word M).run id x m =
      M.run id x (stored m (name, address.map x) (word.map x)) := rfl

private theorem relocate (N : Program Empty Empty O ι) (σ : ι → ι') :
    ∃ M : Program Empty Empty O ι', M.cost 1 = N.cost 1 ∧
      ∀ x m, M.run id x m = N.run id (x ∘ σ) (part 1 m) := by
  induction N generalizing ι' with
  | out τ => exact ⟨.out (σ ∘ τ), rfl, fun _ _ => rfl⟩
  | gate op i j N ih =>
    obtain ⟨M, cost, run⟩ := ih (Option.map σ)
    exact ⟨.gate op (σ i) (σ j) M, by simp [Program.cost, cost], fun x m => (run _ m).trans
      (congrArg (N.run id · _) (funext fun o => by cases o <;> rfl))⟩
  | load name address width N ih =>
    obtain ⟨M, cost, run⟩ := ih (Sum.map id σ)
    exact ⟨.load (1 :: name) (address.map σ) width M, by simp [Program.cost, cost], fun x m =>
      (run _ m).trans (congrArg (N.run id · _) (funext fun o => by cases o <;> simp [part]))⟩
  | store name address word N ih =>
    obtain ⟨M, cost, run⟩ := ih σ
    exact ⟨.store (1 :: name) (address.map σ) (word.map σ) M, by simp [Program.cost, cost],
      fun x m => by simp [run_store, run]⟩
  | hash τ N ih =>
    obtain ⟨M, cost, run⟩ := ih (Sum.map id σ)
    exact ⟨.hash (σ ∘ τ) M, by simp [Program.cost, cost], fun x m => (run _ m).trans
      (congrArg (N.run id · _) (funext fun o => by cases o <;> rfl))⟩

private theorem append (M : Program Empty Empty κ ι) (keep : ι' → ι)
    (N : Program Empty Empty O (ι' ⊕ κ)) :
    ∃ P : Program Empty Empty O ι, P.cost 1 = N.cost 1 + M.cost 1 ∧
      ∀ x m, P.run id x m = N.run id (x ∘ keep ⧺ M.run id x (part 0 m)) (part 1 m) := by
  induction M with
  | out τ => simpa only [comp_elim, Program.run, Program.cost, add_zero] using relocate N (keep ⧺ τ)
  | gate op i j M ih =>
    obtain ⟨P, cost, run⟩ := ih (some ∘ keep)
    exact ⟨.gate op i j P, by simp [Program.cost, cost, add_assoc], fun x m => run _ m⟩
  | load name address width M ih =>
    obtain ⟨P, cost, run⟩ := ih (inr ∘ keep)
    exact ⟨.load (0 :: name) address width P, by simp [Program.cost, cost, add_assoc], fun x m => run _ m⟩
  | store name address word M ih =>
    obtain ⟨P, cost, run⟩ := ih keep
    have other (m a w) : part 1 (stored m (0 :: name, a) w) = part 1 m := by
      funext ⟨_, _⟩; simp [part, stored]
    exact ⟨.store (0 :: name) address word P, by simp [Program.cost, cost, add_assoc],
      fun x m => by simp [run_store, run, other]⟩
  | hash τ M ih =>
    obtain ⟨P, cost, run⟩ := ih (inr ∘ keep)
    exact ⟨.hash τ P, by simp [Program.cost, cost, add_assoc], fun x m => run _ m⟩

/-- A program of cost `c` computes `b x` from constants, the wires `W` and the memories `m x`. -/
def Computable (c : ℕ) (W : Wires X) (m : X → Memory) (b : X → Bits κ) : Prop :=
  ∀ (ι : Type) (w : X → Bits ι), (∀ g, Has W g → vec w g) →
    ∃ M : Program Empty Empty κ ι, M.cost 1 ≤ c ∧ ∀ x, M.run id (w x) (m x) = b x

/-- Memories that nothing has been written to. -/
abbrev unused : X → Memory := fun _ _ => []

private theorem covers_both {w : X → Bits ι} {w' : X → Bits ι'} (all : ∀ g, Has W g → vec w g)
    (old : ∀ i, vec w' fun x => w x i) (new : ∀ g, T g → vec w' g) :
    ∀ g, Has (both W T) g → vec w' g := by
  have up (g) (h : Has W g) : vec w' g := by obtain ⟨i, rfl⟩ := all g h; exact old i
  rintro g ((h | h) | h)
  exacts [up g (.inl h), new g h, up g (.inr h)]

theorem covers_constants (a : X → Bits ι) : ∀ g, Has (vec a) g → vec (fun x => a x ⧺ id) g := by
  rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
  exacts [⟨inl i, rfl⟩, ⟨inr c, rfl⟩]

namespace Computable

theorem mono (h : Computable c W m b) (le : c ≤ c') (more : ∀ g, W g → Has V g) :
    Computable c' V m b := fun ι w all =>
  (h ι w fun g hg => all g (hg.up more)).imp fun _ h => ⟨h.1.trans le, h.2⟩

theorem le (h : Computable c W m b) (le : c ≤ c') : Computable c' W m b := h.mono le fun _ => .inl

theorem out (h : HasV W b) : Computable c W m b := fun _ _ all =>
  (pick h all).elim fun σ same => ⟨.out σ, Nat.zero_le _, same⟩

theorem gates (cost : Cost n W T) : Computable c (both W T) m b → Computable (n + c) W m b := by
  induction cost with
  | done has => exact fun next => next.mono (by omega) fun g h => h.elim .inl (has g)
  | gate op g g' hg hg' _ ih =>
    intro next ι w all
    obtain ⟨i, rfl⟩ := all g hg
    obtain ⟨j, rfl⟩ := all g' hg'
    obtain ⟨M, cost, run⟩ := ih (next.mono le_rfl fun _ h => .inl (h.imp_left .inl)) (Option ι)
      (fun x o => o.elim (op (w x i) (w x j)) (w x))
      (covers_both all (fun i => ⟨some i, rfl⟩) fun _ h => ⟨none, h⟩)
    exact ⟨.gate op i j M, by rw [Program.cost]; omega, run⟩

theorem load {u : X → Bits U} (has : HasV W u) (name) (address : List U) (n : ℕ)
    (next : Computable c (both W (vec fun x (i : Fin n) => (m x (name, address.map (u x))).getD i 0)) m b) :
    Computable (address.length + n + 1 + c) W m b := fun ι w all => by
  obtain ⟨σ, same⟩ := pick has all
  obtain ⟨M, cost, run⟩ := next (Fin n ⊕ ι)
    (fun x => (fun i : Fin n => (m x (name, address.map (u x))).getD i 0) ⧺ w x)
    (covers_both all (fun i => ⟨inr i, rfl⟩) fun _ ⟨i, h⟩ => ⟨inl i, h⟩)
  exact ⟨.load name (address.map σ) n M, by rw [Program.cost, List.length_map]; omega,
    fun x => by rw [Program.run, List.map_map, same, run]⟩

theorem store {u : X → Bits U} {v : X → Bits ι'} (hu : HasV W u) (hv : HasV W v) (name)
    (address : List U) (word : List ι')
    (next : Computable c W (fun x => stored (m x) (name, address.map (u x)) (word.map (v x))) b) :
    Computable (address.length + word.length + 1 + c) W m b := fun ι w all => by
  obtain ⟨σ, same⟩ := pick hu all
  obtain ⟨τ, same'⟩ := pick hv all
  obtain ⟨M, cost, run⟩ := next ι w all
  exact ⟨.store name (address.map σ) (word.map τ) M, by simp only [Program.cost, List.length_map]; omega,
    fun x => by rw [run_store, List.map_map, List.map_map, same, same']; exact run x⟩

/-- One program after another. -/
theorem bind {d : X → Bits O} (first : Computable n W unused b)
    (next : Computable c (both W (vec b)) unused d) : Computable (n + c) W unused d := fun ι w all => by
  obtain ⟨M, costM, runM⟩ := first ι w all
  obtain ⟨N, costN, runN⟩ := next (ι ⊕ κ) (fun x => w x ⧺ b x)
    (covers_both all (fun i => ⟨inl i, rfl⟩) fun _ ⟨i, h⟩ => ⟨inr i, h⟩)
  obtain ⟨P, cost, run⟩ := append M id N
  exact ⟨P, by omega, fun x => by rw [run, ← runN, ← runM]; rfl⟩

/-- One program for each bit. -/
theorem each [Fintype κ] (h : ∀ i, Computable c W unused fun x (_ : Unit) => b x i) :
    Computable (Fintype.card κ * c) W unused b := by
  classical
  have some (s : Finset κ) : Computable (s.card * c) W unused fun x i => if i ∈ s then b x i else 0 := by
    induction s using Finset.induction_on with
    | empty => exact out fun i => by simpa using Has.const 0
    | insert a s new ih =>
      refine (ih.bind (((h a).mono le_rfl fun _ h => .inl (.inl h)).bind (c := 0) (out fun i => ?_))).le
        (by rw [Finset.card_insert_of_notMem new, Nat.succ_mul]; omega)
      by_cases same : i = a
      · exact .inl (.inr ⟨(), by simp [same]⟩)
      · exact .inl (.inl (.inr ⟨i, by simp [same]⟩))
  simpa using some Finset.univ

/-- A program for `b` runs on any wires that hold its input. -/
theorem comp {a : X → Bits ι} {V : Wires Y} (h : Computable c (vec a) unused b) (φ : Y → X)
    (has : HasV V fun y => a (φ y)) : Computable c V unused fun y => b (φ y) := fun ι' w all => by
  obtain ⟨N, cheap, runN⟩ := h _ _ (covers_constants a)
  obtain ⟨σ, same⟩ := pick (W := V) (v := fun y => a (φ y) ⧺ id) (Sum.rec has Has.const) all
  obtain ⟨M, cost, run⟩ := relocate N σ
  exact ⟨M, by omega, fun y => by rw [run, same]; exact runN (φ y)⟩

theorem of_program {In Out : Type} (E : ClassicalProgram noQueries In Out) :
    Computable E.cost (vec id) unused E.eval := fun ι w all => by
  obtain ⟨σ, same⟩ := pick (W := vec id) (v := fun x : Bits In => x ⧺ (0 : Bits E.Wire))
    (Sum.rec (fun i => .inl ⟨i, rfl⟩) fun _ => Has.const 0) all
  obtain ⟨M, cost, -, run⟩ := Bridge.steps_to_program E.output E.steps σ
  exact ⟨M, cost, fun x => by rw [run, same]; rfl⟩

/-- Two more gates make the constants. -/
theorem to_program {In : Type} {b : Bits In → Bits κ} (h : Computable c (vec id) unused b) (i : In) :
    ∃ E : ClassicalProgram noQueries In κ, E.cost ≤ c + 2 ∧ ∀ x, E.eval x = b x := by
  obtain ⟨M, cheap, run⟩ := h (Option (Option In)) (fun x o => o.elim 1 fun o => o.elim 0 x) (by
    rintro _ (⟨i, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨some (some i), rfl⟩
    · obtain rfl | rfl : c = 0 ∨ c = 1 := by revert c; decide
      exacts [⟨some none, rfl⟩, ⟨none, rfl⟩])
  obtain ⟨E, -, cost, eval⟩ :=
    Bridge.of_program (.gate (fun _ _ => 0) i i (.gate (fun _ _ => 1) none none M)) id
  exact ⟨E, by simp only [Program.cost] at cost; omega, fun x => (eval x).trans (run x)⟩

end Computable

/-- A randomized program of cost `c` accepts with probability `ψ x`. -/
def IsTest (c : ℕ) (W : Wires X) (m : X → Memory) (ψ : X → ℝ) : Prop :=
  ∃ μ : Law {f : X → Bits Unit // Computable c W m f}, ∀ x, ψ x = μ.pr (·.1 x () = 1)

namespace IsTest
variable {ψ ψ' : X → ℝ}

theorem congr (h : IsTest c W m ψ) (same : ∀ x, ψ' x = ψ x) : IsTest c W m ψ' := funext same ▸ h

theorem imp (h : IsTest c W m ψ) (build : ∀ f : X → Bits Unit, Computable c W m f → Computable c' V m' f) :
    IsTest c' V m' ψ :=
  h.elim fun μ rate => ⟨μ.map fun f => ⟨f.1, build _ f.2⟩, rate⟩

theorem ex {Ω : Type} (ν : Law Ω) {ψ : Ω → X → ℝ} (h : ∀ ω, IsTest c W m (ψ ω)) :
    IsTest c W m fun x => ν.ex (ψ · x) := by
  choose μ rate using h
  exact ⟨ν.bind μ, fun x => ν.ex_congr fun ω => rate ω x⟩

/-- Gates prepare the input of a test. -/
theorem comp {a : X → Bits ι} {V : Wires Y} (h : IsTest c (vec a) unused ψ) (φ : Y → X)
    (cost : Cost n V (vec fun y => a (φ y))) : IsTest (n + c) V unused fun y => ψ (φ y) :=
  h.elim fun μ rate => ⟨μ.map fun f => ⟨_, .gates cost (f.2.comp φ fun i => .inl (.inr ⟨i, rfl⟩))⟩,
    fun y => rate (φ y)⟩

theorem of_programs {In : Type} (test : Law (ClassicalProgram noQueries In Unit))
    (cheap : ∀ B ∈ test.support, B.cost ≤ c) :
    IsTest c (vec id) unused fun x => test.pr fun B => B.eval x () = 1 :=
  ⟨test.map fun B => if h : B.cost ≤ c then ⟨B.eval, (Computable.of_program B).le h⟩
    else ⟨0, .out fun _ => Has.const 0⟩,
    fun x => test.pr_congr_support fun B hB => by simp only [dite_eq_left (cheap B hB)]⟩

end IsTest
end ShannonKEM.KEM.Basic
