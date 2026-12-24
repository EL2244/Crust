import ShannonKEM.Quantum.Simulation.Comparisons
/-!
# Counting classical gates

A bit in a circuit is a function of the *situation* `ω`: the input, the random function, and whatever
else varies. We describe a circuit by the set of such functions that it knows, and count the gates
that it needs to know more. A table in a memory is known in the same sense.
-/
noncomputable section
namespace ShannonKEM.KEM.Simulation
open Classical Sum Function
variable {Ω ι κ J : Type}

/-- What the solver can know: a bit on a wire, or a table in a memory. -/
inductive Item (Ω : Type)
  | bit (g : Ω → Bit)
  | table (a b : ℕ) (T : Ω → Bits (Fin a) → Bits (Fin b))

/-- The known bits, as the wires that control a gadget. -/
abbrev BitsIn (K : Set (Item Ω)) : Type := {g // Item.bit g ∈ K}

/-- A function as a table. -/
def tableOf [Fintype ι] [Fintype κ] (T : Ω → Bits ι → Bits κ) : Item Ω :=
  .table _ _ fun ω x o => T ω (fun i => x (Fintype.equivFin ι i)) ((Fintype.equivFin κ).symm o)

/-- The table that says whether a string is in a list. -/
def listTable [Fintype ι] {S : ℕ} (list : Fin S → Ω → Bits ι) : Item Ω :=
  tableOf fun ω x (_ : Unit) => truth (∃ s, x = list s ω)

/-- The bits of a string that depends on the situation. -/
def bitsOf (v : Ω → Bits ι) : Set (Item Ω) := Set.range fun i => .bit fun ω => v ω i

theorem bitsOf_subset {v : Ω → Bits ι} {K : Set (Item Ω)} :
    bitsOf v ⊆ K ↔ ∀ i, Item.bit (fun ω => v ω i) ∈ K := Set.range_subset_iff

/-- Gates, queries to the random function and reads of memory, of total cost `n`, lead from `K` to
`T`. A query costs three hashes, and 1088 gates to copy the answer. -/
inductive Derives (R : Ω → RandomFunction) : ℕ → Set (Item Ω) → Set (Item Ω) → Prop
  | none : Derives R 0 ∅ ∅
  | const (b : Bit) : Derives R 1 ∅ (bitsOf fun _ (_ : Unit) => b)
  | gate (op : Bit → Bit → Bit) (x : Ω → Bits Bool) :
    Derives R 1 (bitsOf x) (bitsOf fun ω (_ : Unit) => op (x ω true) (x ω false))
  | query (x : Ω → Bits (Fin 1600)) : Derives R 151650 (bitsOf x) (bitsOf fun ω => R ω (x ω))
  | load {a b : ℕ} (T : Ω → Bits (Fin a) → Bits (Fin b)) (x : Ω → Bits (Fin a)) :
    Derives R (a + b + 1) (insert (.table a b T) (bitsOf x)) (bitsOf fun ω => T ω (x ω))
  | trans {n m : ℕ} {K T U : Set (Item Ω)} : Derives R n K T → Derives R m T U → Derives R (n + m) K U
  | mono {n m : ℕ} {K K' T T' : Set (Item Ω)} :
    Derives R n K T → n ≤ m → K ⊆ K' → T' ⊆ K' ∪ T → Derives R m K' T'

/-- The string `v` can be computed from `K` at the cost `n`. -/
def Known (R : Ω → RandomFunction) (K : Set (Item Ω)) (n : ℕ) (v : Ω → Bits ι) : Prop :=
  Derives R n K (bitsOf v)

/-- The same for one bit. -/
abbrev KnownBit (R : Ω → RandomFunction) (K : Set (Item Ω)) (n : ℕ) (b : Ω → Bit) : Prop :=
  Known R K n fun ω (_ : Unit) => b ω

/-- The function `F` can be evaluated at any known argument, at the cost `n`. -/
def Evaluates (R : Ω → RandomFunction) (K : Set (Item Ω)) (n : ℕ) (F : Ω → Bits ι → Bits κ) : Prop :=
  ∀ ⦃K'⦄, K ⊆ K' → ∀ ⦃x⦄, Known R K' 0 x → Known R K' n fun ω => F ω (x ω)

variable {R : Ω → RandomFunction} {K K' : Set (Item Ω)} {n m : ℕ} {u u' : Ω → Bits ι}
  {v : Ω → Bits κ} {a b : Ω → Bit}

namespace Known

theorem given (h : bitsOf u ⊆ K) : Known R K 0 u :=
  Derives.mono .none le_rfl (Set.empty_subset _) fun _ hg => .inl (h hg)

theorem more (h : Known R K n u) (sub : K ⊆ K') : Known R K' n u :=
  Derives.mono h le_rfl sub fun _ => .inr

/-- Each bit of `v` is a bit of `u`. -/
theorem select (h : Known R K n u) (le : n ≤ m) (from_u : ∀ k, ∃ i, ∀ ω, u ω i = v ω k) :
    Known R K m v :=
  Derives.mono h le (fun _ hg => hg) 
    (bitsOf_subset.2 fun k => .inr ((from_u k).imp fun _ same => congrArg Item.bit (funext same)))

theorem le (h : Known R K n u) (le : n ≤ m) : Known R K m u := h.select le fun i => ⟨i, fun _ => rfl⟩

theorem congr (h : Known R K n u) (le : n ≤ m) (same : ∀ ω i, u ω i = u' ω i) : Known R K m u' :=
  h.select le fun i => ⟨i, (same · i)⟩

theorem comp (h : Known R K n u) (σ : κ → ι) : Known R K n fun ω k => u ω (σ k) :=
  h.select le_rfl fun k => ⟨σ k, fun _ => rfl⟩

theorem bit (h : Known R K n u) (i : ι) : KnownBit R K n (u · i) := h.comp fun _ => i

/-- Compute `u` once, and store it. -/
theorem store (h : Known R K n u) (next : ∀ ⦃K'⦄, K ⊆ K' → bitsOf u ⊆ K' → Known R K' m v) :
    Known R K (n + m) v :=
  Derives.trans (Derives.mono h le_rfl (fun _ hg => hg) fun _ hg => hg)
    (next (K' := K ∪ bitsOf u) (fun _ => .inl) fun _ => .inr)

theorem bind (h : Known R K n u) (next : ∀ ⦃K'⦄, K ⊆ K' → Known R K' 0 u → Known R K' m v) :
    Known R K (n + m) v := h.store fun _ sub stored => next sub (given stored)

theorem append (hu : Known R K n u) (hv : Known R K m v) : Known R K (n + m) fun ω => u ω ⧺ v ω :=
  Derives.trans (Derives.mono hu le_rfl (fun _ hg => hg) fun _ hg => hg)
    (Derives.mono (K' := K ∪ bitsOf u) hv le_rfl (fun _ => .inl) (bitsOf_subset.2 fun
      | inl i => .inl (.inr ⟨i, rfl⟩)
      | inr k => .inr ⟨k, rfl⟩))

theorem family [Fintype J] {u : J → Ω → Bits ι} (h : ∀ j, Known R K n (u j)) :
    Known R K (Fintype.card J * n) fun ω (p : J × ι) => u p.1 ω p.2 := by
  have some (s : Finset J) : Known R K (s.card * n) fun ω (p : {j // j ∈ s} × ι) => u p.1 ω p.2 := by
    induction s using Finset.induction_on with
    | empty =>
      exact (given (bitsOf_subset.2 fun p => (Finset.notMem_empty _ p.1.2).elim)).le (Nat.zero_le _)
    | insert j s new ih =>
      refine (ih.append (h j)).select (by rw [Finset.card_insert_of_notMem new, Nat.succ_mul]) ?_
      rintro ⟨⟨k, hk⟩, i⟩
      rcases Finset.mem_insert.1 hk with rfl | old
      exacts [⟨inr i, fun _ => rfl⟩, ⟨inl (⟨k, old⟩, i), fun _ => rfl⟩]
  exact (some Finset.univ).comp fun p : J × ι => (⟨p.1, Finset.mem_univ _⟩, p.2)

/-- One bit at a time. -/
theorem bitwise [Fintype ι] (size : Fintype.card ι ≤ m) (h : ∀ i, KnownBit R K n (u · i)) :
    Known R K (m * n) u :=
  ((family h).comp fun i : ι => (i, ())).le (Nat.mul_le_mul_right _ size)

theorem const (x : Bits ι) : Known R K 2 fun _ => x := by
  have one (b : Bit) : KnownBit R K 1 fun _ => b := more (Derives.const b) (Set.empty_subset _)
  exact (family one).select (by simp) fun i => ⟨(x i, ()), fun _ => rfl⟩

theorem gate (op : Bit → Bit → Bit) (ha : KnownBit R K n a) (hb : KnownBit R K m b) :
    KnownBit R K (n + m + 1) fun ω => op (a ω) (b ω) :=
  Derives.trans ((append ha hb).select le_rfl (v := fun ω i => cond i (a ω) (b ω)) fun
    | true => ⟨inl (), fun _ => rfl⟩
    | false => ⟨inr (), fun _ => rfl⟩) (Derives.gate op fun ω i => cond i (a ω) (b ω))

theorem query {x : Ω → Bits (Fin 1600)} (h : Known R K n x) :
    Known R K (n + 151650) fun ω => R ω (x ω) := Derives.trans h (Derives.query x)

theorem zipWith [Fintype ι] (op : Bit → Bit → Bit) (h : Known R K n u) (h' : Known R K m u') :
    Known R K (n + m + Fintype.card ι) fun ω i => op (u ω i) (u' ω i) :=
  (h.append h').bind fun _ _ both =>
    (bitwise le_rfl fun i => gate op (both.bit (inl i)) (both.bit (inr i))).le (by simp)

theorem add [Fintype ι] (h : Known R K n u) (h' : Known R K m u') :
    Known R K (n + m + Fintype.card ι) fun ω => u ω + u' ω := zipWith (· + ·) h h'

/-- A bit that is accumulated over the positions of a string. -/
theorem accumulate [Fintype ι] (h : Known R K n u) (total : Finset ι → Bits ι → Bit) (start : Bit)
    (op : Bit → Bit → Bit) (empty : ∀ x, total ∅ x = start)
    (step : ∀ i s x, i ∉ s → total (insert i s) x = op (x i) (total s x)) :
    KnownBit R K (n + (Fintype.card ι + 2)) fun ω => total Finset.univ (u ω) :=
  h.bind fun K' _ h => by
    have some (s : Finset ι) : KnownBit R K' (s.card + 2) fun ω => total s (u ω) := by
      induction s using Finset.induction_on with
      | empty => exact (const fun _ => start).congr (by simp) fun _ _ => (empty _).symm
      | insert i s new ih =>
        exact Known.congr (gate op (h.bit i) ih) (by rw [Finset.card_insert_of_notMem new]; omega)
          fun _ _ => (step i s _ new).symm
    exact some _

theorem sum [Fintype ι] (h : Known R K n u) :
    KnownBit R K (n + (Fintype.card ι + 2)) fun ω => ∑ i, u ω i :=
  h.accumulate (fun s x => ∑ i ∈ s, x i) 0 (· + ·) (fun _ => Finset.sum_empty)
    fun _ _ _ new => Finset.sum_insert new

theorem any [Fintype ι] (h : Known R K n u) :
    KnownBit R K (n + (Fintype.card ι + 2)) fun ω => truth (∃ i, u ω i = 1) :=
  Known.congr (h.accumulate (fun s x => truth (∃ i ∈ s, x i = 1)) 0 (fun a b => truth (a = 1 ∨ b = 1))
    (fun _ => truth_neg (by simp)) fun _ _ _ _ => truth_congr (by simp)) le_rfl
    fun _ _ => truth_congr (by simp)

theorem equals [Fintype ι] (h : Known R K n u) (h' : Known R K m u') :
    KnownBit R K (n + m + 2 * Fintype.card ι + 5) fun ω => truth (u ω = u' ω) :=
  Known.congr (gate (fun a _ => truth (a ≠ 1)) (zipWith (fun a b => truth (a ≠ b)) h h').any
    (const fun _ => 0)) (by omega) fun _ _ => truth_congr (by simp [funext_iff])

theorem ite [Fintype ι] {p : Ω → Prop} [∀ ω, Decidable (p ω)] (hp : KnownBit R K 0 fun ω => truth (p ω))
    (h : Known R K n u) (h' : Known R K m u') :
    Known R K (n + m + 3 * Fintype.card ι) fun ω => if p ω then u ω else u' ω := by
  have bits := comp hp fun _ : ι => ()
  refine (add (zipWith (fun c a => if c = 1 then a else 0) bits h)
    (zipWith (fun c a => if c = 1 then 0 else a) bits h')).congr (by omega) fun ω i => ?_
  by_cases c : p ω <;> simp [c]

/-- A string that is read beyond its end. -/
theorem bitAt {k : ℕ} {u : Ω → Bits (Fin k)} (h : Known R K n u) :
    Known R K (n + 2) fun ω => ShannonKEM.bitAt (u ω) :=
  (h.append (const fun _ : Unit => 0)).select le_rfl fun p =>
    if lt : p < k then ⟨inl ⟨p, lt⟩, fun _ => by rw [ShannonKEM.bitAt, dite_eq_left lt]; rfl⟩
    else ⟨inr (), fun _ => by rw [ShannonKEM.bitAt, dite_eq_right lt]; rfl⟩

end Known

theorem evaluates_table [Fintype ι] [Fintype κ] {T : Ω → Bits ι → Bits κ} (h : tableOf T ∈ K) :
    Evaluates R K (Fintype.card ι + Fintype.card κ + 1) T := fun K' sub x hx =>
  Known.le ((hx.comp (Fintype.equivFin ι).symm).store fun K'' sub' address => by
    have read : Known R K'' _ _ := (Derives.load
      (fun ω x o => T ω (fun i => x (Fintype.equivFin ι i)) ((Fintype.equivFin κ).symm o))
      fun ω i => x ω ((Fintype.equivFin ι).symm i)).mono le_rfl
      (Set.insert_subset (sub' (sub h)) address) fun _ => .inr
    exact (read.comp (Fintype.equivFin κ)).congr (u' := fun ω => T ω (x ω)) le_rfl (by simp))
    (Nat.zero_add (Fintype.card ι + Fintype.card κ + 1)).le

namespace Evaluates
variable {F F' : Ω → Bits ι → Bits κ}

theorem more (h : Evaluates R K n F) (sub : K ⊆ K') : Evaluates R K' n F :=
  fun _ sub' => h fun _ hg => sub' (sub hg)

theorem le (h : Evaluates R K n F) (le : n ≤ m) : Evaluates R K m F :=
  fun _ sub _ hx => (h sub hx).le le

theorem apply (h : Evaluates R K n F) (hu : Known R K m u) : Known R K (m + n) fun ω => F ω (u ω) :=
  hu.bind fun _ sub hu => h sub hu

theorem congr (h : Evaluates R K n F) (le : n ≤ m) (same : ∀ ω x k, F ω x k = F' ω x k) :
    Evaluates R K m F' := fun _ sub _ hx => (h sub hx).congr le fun _ _ => same ..

end Evaluates
end ShannonKEM.KEM.Simulation
