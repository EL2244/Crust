import ShannonKEM.GeneralForm.Decoding
import ShannonKEM.SquareRootBound.Trial.OneInstance
/-!
# Building a solver step by step

The reduction is a circuit that calls a test many times, while the assumption concerns programs without
subroutines. This file has the rules by which such a program is put together, from its last step back to
its first. Coins can be fixed, since some choice of them is as good as the average.

If every call of the test can be simulated in `t` steps, with memories that no earlier call has used, then
decoding stays hard for circuits that call the test at the price `t` (`CanSimulate.decodingIsHardGiven`).

Throughout, `X` is the set of instances. A wire is given by its value on each instance, and so is the
state of the memories.
-/
noncomputable section
namespace ShannonKEM
open Classical Sum
variable {X O J J' Z B D R Ω : Type} {y : X → O → Bit} {W T : Wires X} {m : X → Memory}
  {c c' n t : ℕ} {v : ℚ}

/-- Given the wires `W` and the memories `m`, some program of cost at most `c` outputs `y` on a fraction
at least `v` of the instances. -/
def CanOutput (y : X → O → Bit) (W : Wires X) (m : X → Memory) (c : ℕ) (v : ℚ) : Prop :=
  ∀ (ι : Type) (w : X → ι → Bit), (∀ g, W g → vec w g) →
    ∃ M : Program Empty Empty O ι, M.cost 1 ≤ c ∧ v ≤ Pr fun x => M.run id (w x) (m x) = y x

/-- Every bit of the string `u` is on one of the wires `W`. -/
def AmongWires (W : Wires X) (u : X → J → Bit) : Prop := ∀ j, W fun x => u x j

/-- A program can then name the wires that hold `u`. -/
theorem AmongWires.exists_names {u : X → J → Bit} {w : X → J' → Bit} (h : AmongWires W u)
    (given : ∀ g, W g → vec w g) : ∃ σ : J → J', ∀ x, w x ∘ σ = u x := by
  choose σ hσ using fun j => given _ (h j)
  exact ⟨σ, fun x => funext fun j => (congrFun (hσ j) x).symm⟩

namespace CanOutput

theorem mono (h : CanOutput y W m c v) (more : c ≤ c') : CanOutput y W m c' v :=
  fun ι w given => (h ι w given).imp fun _ ⟨cheap, succeeds⟩ => ⟨cheap.trans more, succeeds⟩

theorem mono_wires (h : CanOutput y W m c v) (more : ∀ g, W g → T g) : CanOutput y T m c v :=
  fun ι w given => h ι w fun g hg => given g (more g hg)

theorem congr {f g : X → ℚ} (h : CanOutput y W m c (avg f)) (same : ∀ x, g x = f x) :
    CanOutput y W m c (avg g) :=
  (funext same : g = f) ▸ h

/-- Coins are free: the program has the best value of `z` built in. -/
theorem fix_coins [Fintype Z] [Nonempty Z] {f : Z → X → ℚ} (h : ∀ z, CanOutput y W m c (avg (f z))) :
    CanOutput y W m c (avg fun x => avg fun z => f z x) := by
  obtain ⟨z, best⟩ := exists_ge fun z => avg (f z)
  rw [avg_comm]
  exact fun ι w given => (h z ι w given).imp fun _ ⟨cheap, succeeds⟩ => ⟨cheap, best.trans succeeds⟩

/-- Start with a gate. -/
theorem gate (op : Bit → Bit → Bit) {p q : X → Bit} (hp : W p) (hq : W q)
    (rest : CanOutput y (fun f => W f ∨ f = fun x => op (p x) (q x)) m c v) :
    CanOutput y W m (c + 1) v := by
  intro ι w given
  obtain ⟨i, rfl⟩ := given p hp
  obtain ⟨j, rfl⟩ := given q hq
  obtain ⟨M, cheap, succeeds⟩ := rest (Option ι) (fun x o => o.elim (op (w x i) (w x j)) (w x)) <| by
    rintro g (old | new)
    · exact (given g old).elim fun k hk => ⟨some k, hk⟩
    · exact ⟨none, new⟩
  exact ⟨.gate op i j M, Nat.succ_le_succ cheap, succeeds⟩

/-- Start with a circuit of `n` gates that computes the wires `T`. -/
theorem gates (circuit : Cost n W T) :
    (∀ V : Wires X, (∀ {g}, Has W g → Has V g) → (∀ g, T g → Has V g) → CanOutput y (Has V) m c v) →
      CanOutput y (Has W) m (c + n) v := by
  induction circuit with
  | done present => exact fun rest => (rest _ id present).mono (by omega)
  | gate op g h hg hh _ ih =>
    intro rest
    have later := ih fun V old new => rest V (fun has => old (has.up fun _ q => .inl (.inl q))) new
    refine gate op hg hh (later.mono_wires ?_)
    rintro f (wire | constant)
    exacts [wire.imp_left .inl, .inl (.inr constant)]

/-- Two gates on any wire `p` make the constants 0 and 1. -/
theorem with_constants {p : X → Bit} (hp : W p) (rest : CanOutput y (Has W) m c v) :
    CanOutput y W m (c + 2) v := by
  refine gate (fun _ _ => 0) hp hp (gate (fun _ _ => 1) (.inl hp) (.inl hp) (rest.mono_wires ?_))
  rintro g (wire | ⟨b, rfl⟩)
  · exact .inl (.inl wire)
  · rcases F01 b with rfl | rfl
    exacts [.inl (.inr rfl), .inr rfl]

/-- Start by reading a word of `n` bits from the memory `r`. -/
theorem load (r : List ℕ) (address : List J) (n : ℕ) {u : X → J → Bit} (hu : HasV W u)
    (rest : ∀ V : Wires X, (∀ {g}, Has W g → Has V g) →
      HasV V (fun x (i : Fin n) => (m x (r, address.map (u x))).getD i 0) → CanOutput y (Has V) m c v) :
    CanOutput y (Has W) m (c + (address.length + n + 1)) v := by
  intro ι w given
  obtain ⟨σ, hσ⟩ := AmongWires.exists_names hu given
  let loaded (x : X) (i : Fin n) := (m x (r, address.map (u x))).getD i 0
  have later := rest (both W (vec loaded)) (·.imp_left .inl) fun i => .inl (.inr ⟨i, rfl⟩)
  obtain ⟨M, cheap, succeeds⟩ := later _ (fun x => Sum.elim (loaded x) (w x)) <| by
    rintro g ((old | ⟨i, new⟩) | constant)
    · exact (given g (.inl old)).elim fun i hi => ⟨inr i, hi⟩
    · exact ⟨inl i, new⟩
    · exact (given g (.inr constant)).elim fun i hi => ⟨inr i, hi⟩
  refine ⟨.load r (address.map σ) n M, ?_, ?_⟩
  · rw [Program.cost, List.length_map]; omega
  · simpa only [Program.run, List.map_map, hσ] using succeeds

/-- Start by writing a word into the memory `r`. -/
theorem store (r : List ℕ) (address : List J) (word : List J') {u : X → J → Bit} {u' : X → J' → Bit}
    (hu : AmongWires W u) (hu' : AmongWires W u')
    (rest : CanOutput y W
      (fun x p => if p = (r, address.map (u x)) then word.map (u' x) else m x p) c v) :
    CanOutput y W m (c + (address.length + word.length + 1)) v := by
  intro ι w given
  obtain ⟨σ, hσ⟩ := hu.exists_names given
  obtain ⟨σ', hσ'⟩ := hu'.exists_names given
  obtain ⟨M, cheap, succeeds⟩ := rest ι w given
  refine ⟨.store r (address.map σ) (word.map σ') M, ?_, ?_⟩
  · rw [Program.cost, List.length_map, List.length_map]; omega
  · simpa only [Program.run, List.map_map, hσ, hσ'] using succeeds

end CanOutput

/-! ## Subroutines -/

/-- The memories whose names start with `r` or a greater number are empty. -/
def MemoriesEmptyFrom (r : ℕ) (m : Memory) : Prop := ∀ i, r ≤ i → ∀ l u, m (i :: l, u) = []

/-- A call of the test `test` on the input `u` can be replaced by `t` steps. Of the empty memories, these use
only those whose names start with `r`. The rest of the program succeeds with probability `pay x b` if the
answer is `b`. -/
def CanSimulate (test : Ω → (B → Bit) → Prop) (t : ℕ) : Prop :=
  ∀ (X O : Type) (y : X → O → Bit) (W : Wires X) (u : X → B → Bit) (m : X → Memory) (r c : ℕ)
      (pay : X → Prop → ℚ),
    AmongWires W u → (∀ x, MemoriesEmptyFrom r (m x)) →
    (∀ (V : Wires X) (m' : X → Memory) (b : X → Prop), (∀ g, W g → V g) → V (fun x => bit (b x)) →
      (∀ x, MemoriesEmptyFrom (r + 1) (m' x)) → CanOutput y V m' c (avg fun x => pay x (b x))) →
    CanOutput y W m (c + t) (avg fun x => avg fun ω => pay x (test ω (u x)))

/-- A circuit that calls the test becomes a program of the same cost, which succeeds as often. -/
theorem CanSimulate.canOutput {test : Ω → (B → Bit) → Prop} (simulate : CanSimulate test t) {I : Type}
    (y : X → O → Bit) (p : OracleCircuit B O I) (W : Wires X) (s : X → I → Bit) (m : X → Memory) (r : ℕ)
    (wires : AmongWires W s) (empty : ∀ x, MemoriesEmptyFrom r (m x)) :
    CanOutput y W m (p.cost t) (avg fun x => p.hit test (y x) (s x)) := by
  induction p generalizing W m r with
  | out output =>
    intro ι w given
    obtain ⟨σ, hσ⟩ := wires.exists_names given
    exact ⟨.out (σ ∘ output), le_rfl, by simp only [← hσ]; exact le_rfl⟩
  | gate op i j p ih =>
    exact .gate op (wires i) (wires j) <| ih _ (fun x o => o.elim (op (s x i) (s x j)) (s x)) m r
      (fun | none => .inr rfl | some k => .inl (wires k)) empty
  | call input p ih =>
    refine simulate X O y W (fun x => s x ∘ input) m r _
      (fun x b => p.hit test (y x) fun o => o.elim (bit b) (s x)) (fun _ => wires _) empty ?_
    intro V m' b old answer stillEmpty
    exact ih V (fun x o => o.elim (bit (b x)) (s x)) m' _
      (fun | none => answer | some k => old _ (wires k)) stillEmpty

/-- Decoding stays hard for circuits that may call a test at the cost of simulating it. -/
theorem CanSimulate.decodingIsHardGiven {test : Ω → (B → Bit) → Prop} {w n r k : ℕ}
    (simulate : CanSimulate test t) (assumption : DecodingIsHard w n r k) :
    DecodingIsHardGiven test t w n r k := by
  intro p small
  let given (x : Table (Fin r) (Fin n) × OfWeight (Fin n) k) : Fin r × Option (Fin n) → Bit :=
    fun (i, o) => o.elim (x.1 i ⬝ᵥ x.2.1) (x.1 i)
  obtain ⟨M, cheap, succeeds⟩ := simulate.canOutput (fun x => x.2.1) p (vec given) given (fun _ _ => []) 0
    (fun j => ⟨j, rfl⟩) (fun _ _ _ _ _ => rfl) _ given fun _ => id
  rw [Pr, avg_prod, avg_prod] at succeeds
  exact lt_of_le_of_lt succeeds (assumption M (cheap.trans small))

/-! ## A random function, kept in memory -/

/-- The value stored in the entry `e` if its first bit says that there is one, and otherwise the fresh
value `z`. -/
def storedOrFresh (e : Option R → Bit) (z : R → Bit) : R → Bit :=
  fun i => if e none = 1 then e (some i) else z i

/-- A string of bits, as an address. -/
def addressOfBits [Fintype D] (q : D → Bit) : List Bit := (elements D).map q

theorem addressOfBits_injective [Fintype D] {p q : D → Bit} (same : addressOfBits p = addressOfBits q) :
    p = q :=
  funext fun j => List.map_inj_left.1 same j (enum_spec.2 j)

end ShannonKEM
