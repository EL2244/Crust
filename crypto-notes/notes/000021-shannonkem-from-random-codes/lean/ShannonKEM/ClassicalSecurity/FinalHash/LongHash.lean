import ShannonKEM.Background.Circuits.CircuitsOnWires
import ShannonKEM.ClassicalSecurity.SimulatedDecapsulation.SimulatorCost
import ShannonKEM.GeneralForm.Games
/-!
# Building an attacker on the pre-keys, step by step

The inner game has no long hash. An attacker in it can simulate one: she draws its values as they are
needed, and keeps them in a table. She has no coins, but each block that she would draw can be fixed at
its best value.

Throughout, `x : X` is an outcome of the game. It determines the hash function `H x`, the decryption
oracles `D x`, and what is on her wires and in her memory. `Attains` says what the rest of her program
can achieve from a given point on, and `Supplies` describes a subroutine.
-/
variable [ShannonKEM.Transform.KeyLength]
noncomputable section
namespace ShannonKEM.Transform.Cca
open Classical Sum
variable {X K C J J' I B O : Type} {lm h h' d c n : ℕ} {Λ : (X → ℚ) → ℚ} {H : X → Hash lm}
  {D : X → K → (C → Bit) → Option (Fin 320) → Bit} {W V : Wires X} {m : X → Memory} {v : X → ℚ}

/-! ## The rest of a program -/

/-- From the wires `W` and the memory `m`, some program of cost `c` scores at least as well as one that
accepts with probability `v x`. The score `Λ` will be her advantage. Hash and decryption queries cost `h`
and `d`. -/
def Attains (Λ : (X → ℚ) → ℚ) (H : X → Hash lm) (D : X → K → (C → Bit) → Option (Fin 320) → Bit)
    (h d c : ℕ) (W : Wires X) (m : X → Memory) (v : X → ℚ) : Prop :=
  ∀ (ι : Type) (w : X → ι → Bit), (∀ g, Has W g → vec w g) →
    ∃ M : InnerAttacker lm K C ι, M.cost h d ≤ c ∧
      Λ v ≤ Λ fun x => ind (M.run (H x) (D x) (w x) (m x) = 1)

/-- The score of a program that draws a uniform block is the mean of the scores for each block. -/
def CommutesWithMeans (Λ : (X → ℚ) → ℚ) : Prop :=
  ∀ f : Block → X → ℚ, (Λ fun x => avg fun z => f z x) = avg fun z => Λ (f z)

theorem Attains.mono (rest : Attains Λ H D h d c W m v) (le : c ≤ n) : Attains Λ H D h d n W m v :=
  fun ι w wires => (rest ι w wires).imp fun _ => And.imp_left (·.trans le)

theorem Attains.congr {u : X → ℚ} (rest : Attains Λ H D h d c W m v) (same : ∀ x, u x = v x) :
    Attains Λ H D h d c W m u :=
  (funext same : u = v) ▸ rest

/-- Draw a uniform block, by building in the best one. -/
theorem Attains.draw (linear : CommutesWithMeans Λ) {f : Block → X → ℚ} (rest : ∀ z, Attains Λ H D h d c W m (f z)) :
    Attains Λ H D h d c W m fun x => avg fun z => f z x := by
  obtain ⟨z, best⟩ := exists_ge fun z => Λ (f z)
  exact fun ι w wires => (rest z ι w wires).imp fun _ => And.imp_right ((linear f).trans_le best).trans

/-- Output a wire. -/
theorem Attains.out {y : X → Bit} (hy : Has W y) : Attains Λ H D h d 0 W m fun x => ind (y x = 1) := by
  intro ι w wires
  obtain ⟨i, rfl⟩ := wires _ hy
  exact ⟨.out i, le_rfl, le_rfl⟩

/-- Run a circuit of `n` gates. The rest has the old wires and its results `V`. -/
theorem Attains.gates (circuit : Cost n W V) :
    (∀ V' : Wires X, (∀ {g}, Has W g → Has V' g) → (∀ g, V g → Has V' g) → Attains Λ H D h d c V' m v) →
      Attains Λ H D h d (c + n) W m v := by
  induction circuit with
  | done results => exact fun rest => (rest _ id results).mono (by omega)
  | gate op g g' left right _ ih =>
    intro rest ι w wires
    obtain ⟨a, rfl⟩ := wires g left
    obtain ⟨b, rfl⟩ := wires g' right
    have others := ih fun V old => rest V fun has => old (has.up fun _ has => .inl (.inl has))
    obtain ⟨M, cost, score⟩ := others (Option ι) (fun x o => o.elim (op (w x a) (w x b)) (w x)) (by
      rintro g ((old | rfl) | constant)
      · exact (wires g (.inl old)).elim fun i hi => ⟨some i, hi⟩
      · exact ⟨none, rfl⟩
      · exact (wires g (.inr constant)).elim fun i hi => ⟨some i, hi⟩)
    exact ⟨.gate op a b M, by rw [InnerAttacker.cost]; omega, score⟩

/-- Make a hash query. -/
theorem Attains.hash {q : X → HashInput lm → Bit} (hq : HasV W q)
    (rest : Attains Λ H D h d c (both W (vec fun x => H x (q x))) m v) : Attains Λ H D h d (c + h) W m v := by
  intro ι w wires
  obtain ⟨σ, query⟩ := pick hq wires
  obtain ⟨M, cost, score⟩ := rest _ _ (wider wires _)
  exact ⟨.hash σ M, Nat.add_le_add_right cost h, by simpa only [InnerAttacker.run, query] using score⟩

/-- Make a query to the decryption oracle `κ`. -/
theorem Attains.dec (κ : K) {q : X → C → Bit} (hq : HasV W q)
    (rest : Attains Λ H D h d c (both W (vec fun x => D x κ (q x))) m v) : Attains Λ H D h d (c + d) W m v := by
  intro ι w wires
  obtain ⟨σ, query⟩ := pick hq wires
  obtain ⟨M, cost, score⟩ := rest _ _ (wider wires _)
  exact ⟨.dec κ σ M, Nat.add_le_add_right cost d, by simpa only [InnerAttacker.run, query] using score⟩

/-- Read `n` bits from the memory `r`. -/
theorem Attains.load (r : List ℕ) (ad : List J) (n : ℕ) {u : X → J → Bit} (hu : HasV W u)
    (rest : Attains Λ H D h d c
      (both W (vec fun x (i : Fin n) => (m x (r, ad.map (u x))).getD i 0)) m v) :
    Attains Λ H D h d (c + (ad.length + n + 1)) W m v := by
  intro ι w wires
  obtain ⟨σ, address⟩ := pick hu wires
  obtain ⟨M, cost, score⟩ := rest _ _ (wider wires _)
  refine ⟨.load r (ad.map σ) n M, ?_, ?_⟩
  · simpa only [InnerAttacker.cost, List.length_map, Nat.add_le_add_iff_right] using cost
  · simpa only [InnerAttacker.run, List.map_map, address] using score

/-- Write a word to the memory `r`. -/
theorem Attains.store (r : List ℕ) (ad : List J) (wd : List J') {u : X → J → Bit} {u' : X → J' → Bit}
    (hu : HasV W u) (hu' : HasV W u')
    (rest : Attains Λ H D h d c W
      (fun x p => if p = (r, ad.map (u x)) then wd.map (u' x) else m x p) v) :
    Attains Λ H D h d (c + (ad.length + wd.length + 1)) W m v := by
  intro ι w wires
  obtain ⟨σ, address⟩ := pick hu wires
  obtain ⟨σ', word⟩ := pick hu' wires
  obtain ⟨M, cost, score⟩ := rest ι w wires
  refine ⟨.store r (ad.map σ) (wd.map σ') M, ?_, ?_⟩
  · simpa only [InnerAttacker.cost, List.length_map, Nat.add_le_add_iff_right] using cost
  · simpa only [InnerAttacker.run, List.map_map, address, word] using score

/-- The whole program on the input `w`. Four more steps make the constants 0 and 1. -/
theorem Attains.exists_attacker {w : X → J → Bit} (rest : Attains Λ H D h d c (vec w) m v) :
    ∃ M : InnerAttacker lm K C J, M.cost h d ≤ c + 4 ∧
      Λ v ≤ Λ fun x => ind (M.run (H x) (D x) (w x) (m x) = 1) := by
  obtain ⟨M, cost, score⟩ := rest (Option (Option (Fin 1 ⊕ J)))
    (fun x o => o.elim 1 fun o => o.elim 0 (Sum.elim (fun i => (m x ([], [])).getD i 0) (w x))) (by
      rintro g (⟨i, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨some (some (inr i)), rfl⟩
      · rcases F01 b with rfl | rfl
        exacts [⟨some none, rfl⟩, ⟨none, rfl⟩])
  refine ⟨.load [] [] 1 (.gate (fun _ _ => 0) (inl 0) (inl 0) (.gate (fun _ _ => 1) none none M)),
    ?_, score⟩
  simp only [InnerAttacker.cost, List.length_nil]
  omega

/-! ## Tables -/

set_option maxRecDepth 20000
variable [Fintype B]

/-- Look up `u` in the table that the memory `r` holds. -/
theorem Attains.get [Fintype O] {r : List ℕ} {tb : X → (B → Bit) → O → Bit} (ht : HoldsTable r m tb)
    {u : X → B → Bit} (hu : HasV W u)
    (rest : ∀ V : Wires X, (∀ {g}, Has W g → Has V g) → HasV V (fun x => tb x (u x)) →
      Attains Λ H D h d c V m v) :
    Attains Λ H D h d (c + (Nat.card B + Nat.card O + 1)) W m v := by
  rw [← length_elements (α := B), ← length_elements (α := O)]
  refine Attains.load r (elements B) (elements O).length hu (rest _ (·.imp_left .inl) fun i => ?_)
  exact .inl (.inr ⟨⟨_, List.idxOf_lt_length_of_mem (enum_spec.2 i)⟩,
    funext fun x => (ht x (u x) i).symm⟩)

/-- Enter `z` under `u`. The other memories do not change. -/
theorem Attains.put [Fintype O] {r : List ℕ} {tb : X → (B → Bit) → O → Bit} (ht : HoldsTable r m tb)
    {u : X → B → Bit} {z : X → O → Bit} (hu : HasV W u) (hz : HasV W z)
    (rest : ∀ m', HoldsTable r m' (fun x => Function.update (tb x) (u x) (z x)) →
      (∀ x p, p.1 ≠ r → m' x p = m x p) → Attains Λ H D h d c W m' v) :
    Attains Λ H D h d (c + (Nat.card B + Nat.card O + 1)) W m v := by
  rw [← length_elements (α := B), ← length_elements (α := O)]
  refine Attains.store r (elements B) (elements O) hu hz
    (rest _ (fun x q i => ?_) fun x p other => ite_eq_right fun same => other (congrArg Prod.fst same))
  show _ = Function.update (tb x) (u x) (z x) q i
  by_cases same : q = u x
  · rw [same, Function.update_self, ite_eq_left (by rfl)]
    simp [List.idxOf_lt_length_of_mem (enum_spec.2 i)]
  · rw [← addressOfBits, ite_eq_right fun address => same (addressOfBits_injective (Prod.mk.inj address).2), ht,
      Function.update_of_ne same]

/-! ## Subroutines that use the long hash -/

/-- For each input of the long hash, a bit that says whether its value has been drawn, and that value. -/
abbrev LongHashTable (B : Type) : Type := (B → Bit) → Option (Fin 1088) → Bit

/-- The function `G`, with the values that have been drawn in place of its own. -/
def withDrawnValues (tb : LongHashTable B) (G : LongHash B) : LongHash B := fun q => storedOrFresh (tb q) (G q)

/-- In `n` steps the string `val x G` can be added to the wires `W`, where `G` is the simulated long hash.
This holds whatever the rest of the program does with the string, and `Ψ` is the probability that the rest
accepts. The table is in the memory `[]`, and no other memory changes. -/
def Supplies (Λ : (X → ℚ) → ℚ) (H : X → Hash lm) (D : X → K → (C → Bit) → Option (Fin 320) → Bit)
    (h d n : ℕ) (W : Wires X) (val : X → LongHash B → I → Bit) : Prop :=
  ∀ (m : X → Memory) (tb : X → LongHashTable B) (Ψ : X → LongHash B → (I → Bit) → ℚ) (c : ℕ), HoldsTable [] m tb →
    (∀ (V : Wires X) m' tb' z, (∀ {g}, Has W g → Has V g) → HasV V z → HoldsTable [] m' tb' →
      (∀ x p, p.1 ≠ [] → m' x p = m x p) →
      Attains Λ H D h d c V m' fun x => avg fun G => Ψ x (withDrawnValues (tb' x) G) (z x)) →
    Attains Λ H D h d (c + n) W m fun x =>
      avg fun G => Ψ x (withDrawnValues (tb x) G) (val x (withDrawnValues (tb x) G))

section
variable {val : X → LongHash B → I → Bit} {n' : ℕ}

theorem Supplies.of_le {val' : X → LongHash B → I → Bit} (run : Supplies Λ H D h d n W val) (le : n ≤ n')
    (same : ∀ x G, val x G = val' x G) : Supplies Λ H D h d n' W val' :=
  funext₂ same ▸ fun m tb Ψ c table rest => (run m tb Ψ c table rest).mono (by omega)

/-- What is on the wires costs nothing. -/
theorem Supplies.of_hasV {y : X → I → Bit} (hy : HasV W y) :
    Supplies Λ H D h d 0 W fun x (_ : LongHash B) => y x :=
  fun m tb _ _ table rest => rest W m tb y id hy table fun _ _ _ => rfl

/-- One subroutine after another. The second is given the result `y` of the first. -/
theorem Supplies.andThen (first : Supplies Λ H D h d n W val) (f : X → LongHash B → (I → Bit) → O → Bit)
    (second : ∀ (V : Wires X) y, (∀ {g}, Has W g → Has V g) → HasV V y →
      Supplies Λ H D h d n' V fun x G => f x G (y x)) :
    Supplies Λ H D h d (n' + n) W fun x G => f x G (val x G) := by
  intro m tb Ψ c table rest
  rw [← Nat.add_assoc]
  refine first m tb (fun x G y => Ψ x G (f x G y)) _ table fun V₁ m₁ tb₁ y old₁ hy table₁ others₁ => ?_
  refine second V₁ y old₁ hy m₁ tb₁ Ψ c table₁ fun V₂ m₂ tb₂ z old₂ hz table₂ others₂ => ?_
  exact rest V₂ m₂ tb₂ z (fun has => old₂ (old₁ has)) hz table₂
    fun x p other => (others₂ x p other).trans (others₁ x p other)

/-- A circuit, and then a subroutine. -/
theorem Supplies.after_gates (circuit : Cost n W V)
    (second : ∀ V' : Wires X, (∀ {g}, Has W g → Has V' g) → (∀ g, V g → Has V' g) →
      Supplies Λ H D h d n' V' val) : Supplies Λ H D h d (n' + n) W val := by
  intro m tb Ψ c table rest
  rw [← Nat.add_assoc]
  exact Attains.gates circuit fun V₁ old₁ results => second V₁ old₁ results m tb Ψ c table
    fun V₂ m₂ tb₂ z old₂ => rest V₂ m₂ tb₂ z fun has => old₂ (old₁ has)

end

theorem Supplies.hashQuery {q : X → HashInput lm → Bit} (hq : HasV W q) :
    Supplies Λ H D h d h W fun x (_ : LongHash B) => H x (q x) :=
  fun m tb _ _ table rest => Attains.hash hq (rest _ m tb (fun x => H x (q x)) (·.imp_left .inl)
    (fun i => .inl (.inr ⟨i, rfl⟩)) table fun _ _ _ => rfl)

theorem Supplies.decryptionQuery (k : K) {q : X → C → Bit} (hq : HasV W q) :
    Supplies Λ H D h d d W fun x (_ : LongHash B) => D x k (q x) :=
  fun m tb _ _ table rest => Attains.dec k hq (rest _ m tb (fun x => D x k (q x)) (·.imp_left .inl)
    (fun i => .inl (.inr ⟨i, rfl⟩)) table fun _ _ _ => rfl)

/-- **A query to the long hash** is simulated within its price `h'`. -/
theorem Supplies.longHash (l : CommutesWithMeans Λ) (hh : 2 * Nat.card B + 2 ^ 12 ≤ h') {q : X → B → Bit} (hq : HasV W q) :
    Supplies Λ H D h d h' W fun x (G : LongHash B) => G (q x) := by
  intro m tb Ψ c table rest
  -- Draw the value `z` of the uniform function at the query.
  let drawn (z x G) := withDrawnValues (tb x) (Function.update G (q x) z)
  refine (Attains.draw l (f := fun z x => avg fun G => Ψ x (drawn z x G) (drawn z x G (q x)))
    fun z => ?_).congr fun x => (avg_set (q x) _).trans (avg_comm _)
  -- Look up the query, take `z` if it is new, and enter the answer.
  refine (Attains.get (c := c + (Nat.card B + Nat.card (Option (Fin 1088)) + 1) + Nat.card (Fin 1088) * 1)
    table hq fun V₁ old₁ entry => ?_).mono (by simp only [Finite.card_option, Nat.card_fin]; omega)
  refine Attains.gates (Cost.vec (v := fun x => storedOrFresh (tb x (q x)) z) fun i =>
    (entry none).op (fun known b => if known = 1 then b else z i) (entry (some i)))
    fun V₂ old₂ answer => ?_
  refine Attains.put table (fun i => old₂ (old₁ (hq i))) (z := fun x o => o.elim 1 (storedOrFresh (tb x (q x)) z))
    (fun | none => .const 1 | some i => hasV answer i) fun m' table' others => ?_
  refine (rest V₂ m' _ _ (fun has => old₂ (old₁ has)) (hasV answer) table' others).congr fun x =>
    avg_congr fun G => congr (congrArg _ (funext fun p => ?_))
      (by simp only [drawn, withDrawnValues, Function.update_self])
  -- The new table describes the same function.
  by_cases same : p = q x
  · simp only [drawn, withDrawnValues, same, Function.update_self]
    rfl
  · simp only [drawn, withDrawnValues, Function.update_of_ne same]

/-- So a circuit that queries the long hash is simulated within its cost. -/
theorem Supplies.circuit (linear : CommutesWithMeans Λ) (price : 2 * Nat.card B + 2 ^ 12 ≤ h')
    {N : Program B (Fin 1088) O J} (isCircuit : IsCircuit N) {s : X → J → Bit} (hs : HasV W s) :
    Supplies Λ H D h d (N.cost h') W fun x (G : LongHash B) => N.run G (s x) fun _ => [] := by
  induction N generalizing W with
  | out σ => exact Supplies.of_hasV (y := fun x => s x ∘ σ) fun i => hs (σ i)
  | gate op a b N ih =>
    exact Supplies.after_gates ((hs a).op op (hs b)) fun V old result =>
      ih isCircuit (s := fun x o => o.elim (op (s x a) (s x b)) (s x))
        fun | none => result _ rfl | some i => old (hs i)
  | load | store => exact False.elim isCircuit
  | hash σ N ih =>
    exact (Supplies.longHash linear price (q := fun x => s x ∘ σ) fun i => hs (σ i)).andThen
      (fun x G y => N.run G (Sum.elim y (s x)) fun _ => []) fun V y old hy =>
        ih isCircuit (s := fun x => Sum.elim (y x) (s x)) fun | inl i => hy i | inr i => old (hs i)

end ShannonKEM.Transform.Cca
