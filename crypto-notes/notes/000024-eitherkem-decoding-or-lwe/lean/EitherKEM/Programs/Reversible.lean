import EitherKEM.Programs.ReversibleGates
import EitherKEM.Programs.Routines
/-!
# A routine as a reversible circuit

To answer a query in superposition, the solver runs its routine on qubits. Each gate gets a new qubit, a table is
searched entry by entry, and at the end everything but the answer is erased.

A qubit is described by its value, which is a function of the *situation* `ω`: the oracles, the state and the query.
-/
noncomputable section
namespace EitherKEM
open Classical Sum Function ShannonKEM.KEM
open ShannonKEM (Bit Bits)
open Complexity (F2 HasCirc IsProj Faithful Idx bit len)
variable {I : QuantumInterface} {Ω A B C M S X Y : Type} {m n k : ℕ}

/-- The work of running a routine forwards and backwards. -/
def Cost.reversible (c : Cost) : ℕ := 6 * c.steps + 18 * c.stored + 2 ^ 20 * c.hashes

namespace Reversible

/-- The bits of a string that depends on the situation. -/
def bitsOf (u : Ω → Bits A) : Set (Ω → F2) := Set.range fun a ω => u ω a

/-- The same for any value that is written as bits. -/
def wiresOf [Wired X] (x : Ω → X) : Set (Ω → F2) := Set.range fun j ω => bit j (x ω)

section
variable (O : Ω → I.Oracles) (c : Ω → Bits C)

/-- Given the oracles `O`, wires that hold `c` and qubits that hold the functions `K`, the string `v` can be added to
other qubits with work `n`. The adder may borrow spare qubits that are zero. -/
def Reaches (K : Set (Ω → F2)) (v : Ω → Bits B) (n : ℕ) : Prop :=
  ∀ (A : Type) (σ : Ω → Bits A), K ⊆ bitsOf σ →
    ∃ (Spare : Type) (_ : Fintype Spare) (δ : I.Oracles → Bits C → Bits (A ⊕ Spare) → Bits B),
      Adds δ n ∧ ∀ ω, δ (O ω) (c ω) (σ ω ⧺ 0) = v ω

/-- At an extra cost of `m`, any computation from `K` may use the functions `T` too. They are erased only at its end, so
that nothing is computed more than twice. -/
def Provides (K T : Set (Ω → F2)) (m : ℕ) : Prop :=
  ∀ (B : Type) (v : Ω → Bits B) (n : ℕ), (∀ K', K ⊆ K' → T ⊆ K' → Reaches O c K' v n) → Reaches O c K v (n + m)

end

variable {O : Ω → I.Oracles} {c : Ω → Bits C} {K T U : Set (Ω → F2)}

/-! ## Gates and queries -/

theorem Reaches.congr {v v' : Ω → Bits B} (h : Reaches O c K v m) (le : m ≤ n) (same : ∀ ω j, v ω j = v' ω j) :
    Reaches O c K v' n := fun A σ holds =>
  have ⟨Spare, finite, δ, adds, value⟩ := h A σ holds
  ⟨Spare, finite, δ, adds.mono le, fun ω => (value ω).trans (funext (same ω))⟩

theorem reaches_gates [Fintype B] (few : k ≤ 2) (control : B → Option C) (x : B → Ω → Bits (Fin k))
    (held : ∀ j, bitsOf (x j) ⊆ K) (op : B → Bits (Fin k) → Bit) :
    Reaches O c K (fun ω j => if ∀ w ∈ control j, c ω w = 1 then op j (x j ω) else 0) (3 * Fintype.card B) := by
  intro A σ holds
  choose reads value using fun j i => holds (held j ⟨i, rfl⟩)
  refine ⟨Unit, inferInstance, _, adds_gates few control (fun j => inl ∘ reads j) op, fun ω => funext fun j => ?_⟩
  exact if_congr Iff.rfl (congrArg (op j) (funext fun i => congrFun (value j i) ω)) rfl

theorem reaches_copy [Fintype B] {v : Ω → Bits B} (held : bitsOf v ⊆ K) : Reaches O c K v (3 * Fintype.card B) :=
  (reaches_gates (k := 1) (by decide) (fun _ => none) (fun j ω _ => v ω j)
    (fun j => Set.range_subset_iff.2 fun _ => held ⟨j, rfl⟩) fun _ x => x 0).congr le_rfl fun _ _ => ite_eq_left nofun

/-- The constants and the classical wires can be put on qubits. -/
theorem reaches_wires [Fintype C] : Reaches O c K (fun ω => id ⧺ c ω) (3 * (2 + Fintype.card C)) := by
  refine (reaches_gates (B := Bit ⊕ C) (k := 0) (by decide) getRight? (fun _ _ => Fin.elim0)
    (fun _ => Set.range_subset_iff.2 nofun) fun j _ => (id ⧺ 1) j).congr (by simp) ?_
  rintro ω (b | w)
  · exact ite_eq_left nofun
  · rcases Complexity.F2.eq_zero_or_one (c ω w) with value | value <;> simp [value]

/-- The input of a query is copied first, since a query needs distinct qubits. -/
theorem reaches_query [Fintype (I.Query I.hash)] {x : Ω → Bits (I.Query I.hash)} (held : bitsOf x ⊆ K) :
    Reaches O c K (fun ω => O ω I.hash (x ω)) (1 + I.cost I.hash + 2 * (3 * Fintype.card (I.Query I.hash))) := by
  intro A σ holds
  choose reads value using fun j => holds (held ⟨j, rfl⟩)
  have copy := adds_gates (I := I) (C := C) (k := 1) (by decide) (fun _ => none) (fun j _ => reads j) fun _ x => x 0
  have query := (adds_query (I := I) (C := C)).restrict (M := (A ⊕ I.Query I.hash) ⊕ Unit) (Embedding.inr.trans .inl)
  refine ⟨I.Query I.hash ⊕ Unit, inferInstance, _, copy.around query,
    fun ω => congrArg (O ω I.hash) (funext fun j => ?_)⟩
  exact (zero_add _).trans (congrFun (value j) ω)

/-! ## Intermediate values -/

theorem Reaches.provides [Fintype M] {u : Ω → Bits M} (h : Reaches O c K u m) : Provides O c K (bitsOf u) (2 * m) := by
  intro B v n next A σ holds
  obtain ⟨N, _, δ, first, value⟩ := h A σ holds
  obtain ⟨N', _, δ', second, value'⟩ := next (bitsOf fun ω => (σ ω ⧺ (0 : Bits N)) ⧺ u ω)
    (holds.trans (Set.range_subset_iff.2 fun a => ⟨inl (inl a), rfl⟩))
    (Set.range_subset_iff.2 fun j => ⟨inr j, rfl⟩) _ _ fun _ => id
  refine ⟨N ⊕ M ⊕ N', inferInstance, _, (first.around second).restrict (Equiv.sumAssoc A N (M ⊕ N')).toEmbedding,
    fun ω => (congrArg (δ' _ _) (funext ?_)).trans (value' ω)⟩
  rintro (((a | _) | j) | _)
  iterate 2 rfl
  · exact (zero_add _).trans (congrFun ((congrArg (δ _ _) (funext (by rintro (_ | _) <;> rfl))).trans (value ω)) j)
  · rfl

theorem provides_of_subset (held : T ⊆ K) : Provides O c K T 0 := fun _ _ _ next => next K (fun _ => id) held

theorem Provides.bind (h : Provides O c K T m) (h' : ∀ K', K ⊆ K' → T ⊆ K' → Provides O c K' U n) :
    Provides O c K U (m + n) := fun B v _ next =>
  (h B v _ fun K' more held => h' K' more held B v _ fun K'' most => next K'' (more.trans most)).congr (by omega)
    fun _ _ => rfl

theorem Provides.mono (h : Provides O c K T m) (le : m ≤ n) (among : U ⊆ K ∪ T) : Provides O c K U n :=
  fun B v _ next =>
  (h B v _ fun K' more held => next K' more (among.trans (Set.union_subset more held))).congr (by omega) fun _ _ => rfl

/-! ## Circuits and routines -/

variable [Wired S] [Wired X] [Wired Y]

theorem provides_circuit {f : X → Y} (circuit : HasCirc f n) {x : Ω → X} (constants : ∀ b, (fun _ => b) ∈ K)
    (held : wiresOf x ⊆ K) : Provides O c K (wiresOf fun ω => f (x ω)) (6 * n) := by
  obtain ⟨size, small, wires, gates, outputs⟩ := circuit
  suffices all : Provides O c K ((fun w ω => w (x ω)) '' wires) (6 * size) from
    all.mono (by omega) (Set.range_subset_iff.2 fun j => .inr ⟨_, outputs j, rfl⟩)
  clear small outputs
  induction gates with
  | start =>
    refine provides_of_subset ?_
    rintro _ ⟨w, input, rfl⟩
    exact Complexity.comp_mem_of_mem_inputs (fun j => held ⟨j, rfl⟩) constants input
  | @gate _ _ a b op _ ha hb before =>
    refine before.bind (n := 6) fun K' _ held => ?_
    have gate := reaches_gates (O := O) (c := c) (K := K') (B := Unit) le_rfl (fun _ => none)
      (fun _ ω => ![a (x ω), b (x ω)])
      (fun _ => Set.range_subset_iff.2 (Fin.forall_fin_two.2 ⟨held ⟨a, ha, rfl⟩, held ⟨b, hb, rfl⟩⟩))
      fun _ y => op (y 0) (y 1)
    refine gate.provides.mono (by simp) ?_
    rintro _ ⟨w, rfl | old, rfl⟩
    exacts [.inr ⟨(), funext fun _ => ite_eq_left nofun⟩, .inl (held ⟨w, old, rfl⟩)]

/-- Without a memory, a table is searched entry by entry. -/
theorem hasCirc_lookup [Faithful X] {ι : Type} (entries : List ι) {address : S → ι → X} {word : S → ι → Y}
    (addresses : ∀ i, IsProj (address · i)) (words : ∀ i, IsProj (word · i)) :
    HasCirc (fun p : S × X => lookup entries (address p.1) (word p.1) p.2)
      (3 * (entries.length * (len X + len Y + 2))) := by
  induction entries with
  | nil => exact (IsProj.const none).hasCirc
  | cons i entries later =>
    have found : IsProj fun p : S × X => some (word p.1 i) := fun
      | inl _ => Complexity.const_mem_inputs 1
      | inr j => (words i).comp IsProj.id.fst j
    have width : len (Option Y) = 1 + len Y := (Nat.card_sum (α := Unit) (β := Idx Y)).trans (by simp [len])
    have here := HasCirc.decideEq (s := 0) (t := 0) ((addresses i).comp IsProj.id.fst).hasCirc
      (IsProj.id.snd (β := S)).hasCirc
    exact ((here.ifThenElse (found.hasCirc (s := 0)) later).congr fun _ => lookup_cons i).mono
      (by rw [List.length_cons, Nat.succ_mul entries.length]; omega)

theorem wiresOf_pair {x : Ω → X} {y : Ω → Y} (hx : wiresOf x ⊆ K) (hy : wiresOf y ⊆ K) :
    wiresOf (fun ω => (x ω, y ω)) ⊆ K := Set.range_subset_iff.2 fun
  | inl j => hx ⟨j, rfl⟩
  | inr j => hy ⟨j, rfl⟩

theorem wiresOf_string [Finite A] (u : Ω → Bits A) : wiresOf u = bitsOf u :=
  Set.Subset.antisymm (Set.range_subset_iff.2 fun j => ⟨j.1, rfl⟩) (Set.range_subset_iff.2 fun a => ⟨⟨a, ()⟩, rfl⟩)

theorem provides_routine {O : Ω → randomFunction.Oracles} {f : randomFunction.Oracles → S → X → Y} {cost : Cost}
    (routine : Routine randomFunction f cost) {s : Ω → S} {x : Ω → X} (constants : ∀ b, (fun _ => b) ∈ K)
    (state : wiresOf s ⊆ K) (input : wiresOf x ⊆ K) :
    Provides O c K (wiresOf fun ω => f (O ω) (s ω) (x ω)) cost.reversible := by
  induction routine generalizing K with
  | circuit small =>
    exact (provides_circuit small constants (wiresOf_pair state input)).mono (by simp [Cost.reversible]) fun _ => .inr
  | query k =>
    rw [wiresOf_string] at input ⊢
    exact (reaches_query (I := randomFunction) input).provides.mono (by simp [Cost.reversible, Cost.query, hashGates])
      fun _ => .inr
  | table entries addresses words =>
    exact (provides_circuit (hasCirc_lookup entries addresses words) constants (wiresOf_pair state input)).mono
      (by simp only [Cost.reversible, Cost.table]; omega) fun _ => .inr
  | comp _ _ second first =>
    exact ((first constants state input).bind fun _ more =>
      second (fun b => more (constants b)) (state.trans more)).mono
      (by simp only [Cost.reversible, Cost.add_def]; omega) fun _ => .inr
  | prodMk _ _ first second =>
    refine ((first constants state input).bind fun _ more left =>
      (second (fun b => more (constants b)) (state.trans more) (input.trans more)).mono le_rfl
        (wiresOf_pair (fun _ h => .inl (left h)) fun _ => .inr)).mono ?_ fun _ => .inr
    simp only [Cost.reversible, Cost.add_def]
    omega
  | mono _ le ih =>
    refine (ih constants state input).mono ?_ fun _ => .inr
    simp only [Cost.reversible, Cost.le_iff] at le ⊢
    omega

end Reversible

open Reversible in
/-- **A routine can be run in superposition,** with the bits of its state on classical wires. -/
theorem Routine.exists_adder [Wired S] [Finite A] [Fintype B] {f : randomFunction.Oracles → S → Bits A → Bits B}
    {cost : Cost} (routine : Routine randomFunction f cost) :
    ∃ (Spare : Type) (_ : Fintype Spare) (δ : randomFunction.Oracles → Bits (Idx S) → Bits (A ⊕ Spare) → Bits B),
      Adds δ (3 * Fintype.card B + cost.reversible + 6 * (2 + len S)) ∧
      ∀ O s x, δ O (fun j => bit j s) (x ⧺ 0) = f O s x := by
  have loads := (reaches_wires (Ω := randomFunction.Oracles × S × Bits A) (O := (·.1)) (c := fun ω j => bit j ω.2.1)
    (K := bitsOf (·.2.2))).provides
  have runs := loads.bind fun _ input loaded => provides_routine routine (s := (·.2.1)) (x := (·.2.2))
    (fun b => loaded ⟨inl b, rfl⟩) (Set.range_subset_iff.2 fun j => loaded ⟨inr j, rfl⟩) (by rwa [wiresOf_string])
  rw [wiresOf_string] at runs
  obtain ⟨Spare, finite, δ, adds, value⟩ := runs B _ _ (fun _ _ => reaches_copy) A (·.2.2) fun _ => id
  exact ⟨Spare, finite, δ, adds.mono (by rw [Complexity.card_idx]; omega), fun O s x => value (O, s, x)⟩

end EitherKEM
