import EKEM.Machine.Cells
import EKEM.Machine.Computes

/-! # Straight-line computations in classical memory

Every intermediate bit, address and table gets a scratch array of its own. -/

noncomputable section
namespace EKEM.Machine
open Complexity Shared.Quantum

variable {P X Array Qubit ι κ α β : Type} [Fintype Qubit] [DecidableEq Qubit] [Bits α] [Bits β]

/-- The cells hold the value `y`. -/
def Keeps (place : Idx β → Cell Array) (y : β) (M : Memory Array) : Prop := ∀ j, M (place j) = F2.toBool (bit j y)

@[simp] theorem toBool_bit (j : Idx Bool) (b : Bool) : F2.toBool (bit j b) = b := F2.toBool_ofBool b

/-- The memory, which was `m₀` at first, after the first `used` scratch arrays have been written. -/
structure Snapshot (E : Setting P Qubit) (scratch : ℕ ↪ Array) (m₀ : P → Memory Array) where
  used : ℕ
  mem : P → Memory Array
  changes : ∀ p, Changes (cells scratch) (m₀ p) (mem p)

namespace Snapshot
variable {E : Setting P Qubit} {scratch : ℕ ↪ Array} {m₀ : P → Memory Array} {σ σ' σ'' : Snapshot E scratch m₀}
  {s t u a N : ℕ}

def Leads (t : ℕ) (σ σ' : Snapshot E scratch m₀) : Prop :=
  σ.used ≤ σ'.used ∧ Updates E t {c | ∃ i, σ.used ≤ i ∧ scratch i = c.1} σ.mem σ'.mem

/-- Some scratch array begins with the bits `v`. -/
def Packed (σ : Snapshot E scratch m₀) (v : P → Fin N → Bool) : Prop :=
  ∃ i < σ.used, ∀ p (j : Fin N), σ.mem p (scratch i, j) = v p j

abbrev Stored (σ : Snapshot E scratch m₀) (v : P → Bool) : Prop := σ.Packed fun p (_ : Fin 1) => v p

theorem Leads.refl : Leads t σ σ := ⟨le_rfl, .refl⟩

theorem Leads.trans (h : Leads s σ σ') (h' : Leads t σ' σ'') (le : s + t ≤ u) : Leads u σ σ'' :=
  ⟨h.1.trans h'.1, (h.2.trans (h'.2.mono le_rfl fun _ ⟨i, le, eq⟩ => ⟨i, h.1.trans le, eq⟩)).mono le le_rfl⟩

theorem Packed.keep {v : P → Fin N → Bool} (h : σ.Packed v) (leads : Leads t σ σ') : σ'.Packed v :=
  let ⟨i, lt, eq⟩ := h
  ⟨i, lt.trans_le leads.1, fun p j =>
    (leads.2.changes p _ fun ⟨_, le, same⟩ => not_le.2 lt (scratch.injective same ▸ le)).trans (eq p j)⟩

theorem newArray {m : P → Memory Array} {v : P → Fin N → Bool} (h : Updates E t {c | c.1 = scratch σ.used} σ.mem m)
    (eq : ∀ p (j : Fin N), m p (scratch σ.used, j) = v p j) : ∃ σ', Leads t σ σ' ∧ σ'.Packed v :=
  ⟨⟨σ.used + 1, m, fun p => (σ.changes p).trans ((h.changes p).mono fun _ eq => ⟨_, Eq.symm eq⟩)⟩,
    ⟨Nat.le_succ _, h.mono le_rfl fun _ eq => ⟨_, le_rfl, Eq.symm eq⟩⟩, σ.used, Nat.lt_succ_self _, eq⟩

theorem fill {v : P → Fin N → Bool}
    (h : ∀ (j : Fin N) (m : P → Memory Array), (∀ p (c : Cell Array), c.1 ≠ scratch σ.used → m p c = σ.mem p c) →
      Sets E t m (scratch σ.used, j) (v · j)) : ∃ σ', Leads (N * t) σ σ' ∧ σ'.Packed v := by
  obtain ⟨m, updates, eq⟩ := Updates.fill (m := σ.mem) (dst := fun j : Fin N => (scratch σ.used, j.val))
    (fun _ _ eq => Fin.ext (congrArg Prod.snd eq)) fun j m same => h j m fun p c ne => same p c fun ⟨_, eq⟩ =>
      ne (eq ▸ rfl)
  exact newArray (updates.mono (by simp) fun _ ⟨_, eq⟩ => eq ▸ rfl) eq

theorem set {v : P → Bool} (h : Sets E t σ.mem (scratch σ.used, 0) v) : ∃ σ', Leads t σ σ' ∧ σ'.Stored v :=
  let ⟨_, updates, eq⟩ := h
  newArray (updates.mono le_rfl (by simp)) fun p j => by simpa using eq p

theorem many [Fintype ι] (v : ι → P → Fin N → Bool)
    (h : ∀ i s σ', Leads s σ σ' → ∃ σ'', Leads t σ' σ'' ∧ σ''.Packed (v i)) :
    ∃ σ', Leads (Fintype.card ι * t) σ σ' ∧ ∀ i, σ'.Packed (v i) := by
  classical
  suffices ∀ I : Finset ι, ∃ σ', Leads (I.card * t) σ σ' ∧ ∀ i ∈ I, σ'.Packed (v i) by simpa using this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨σ, .refl, by simp⟩
  | insert i I hi ih =>
    obtain ⟨σ', first, old⟩ := ih
    obtain ⟨σ'', second, new⟩ := h i _ σ' first
    exact ⟨σ'', first.trans second (by rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]),
      (Finset.forall_mem_insert ..).2 ⟨new, fun j hj => (old j hj).keep second⟩⟩

theorem pack {v : P → Fin N → Bool} (h : ∀ j, σ.Stored (v · j)) : ∃ σ', Leads N σ σ' ∧ σ'.Packed v := by
  simpa using fill (σ := σ) (t := 1) (v := v) fun j m same =>
    let ⟨i, lt, eq⟩ := h j
    .load (scratch i) fun p => (same p _ (scratch.injective.ne lt.ne)).trans (eq p 0)

theorem Packed.register {q : P → Fin a → Bool} (h : σ.Packed q) :
    ∃ array, ∀ p, Register.read ⟨array, 0, a⟩ (σ.mem p) = .ofFn (q p) :=
  let ⟨i, _, eq⟩ := h
  ⟨scratch i, fun p => by simp [Register.read, first_eq_ofFn, eq]⟩

theorem lookup {q : P → Fin a → Bool} (hq : σ.Packed q) (short : a ≤ 1024) (place : Option Array) {v : P → Bool}
    (h : ∀ p, contents place (E.input p) (σ.mem p) (number (.ofFn (q p))) = v p) : ∃ σ', Leads 1 σ σ' ∧ σ'.Stored v :=
  let ⟨array, eq⟩ := hq.register
  set (.fetch place ⟨array, 0, a⟩ fun p => by
    rw [Register.address, eq, List.take_of_length_le (by simpa using short), h])

variable (sit : P → X)

def Has (σ : Snapshot E scratch m₀) : Set (X → F2) := {w | σ.Stored fun p => F2.toBool (w (sit p))}

theorem stores {T : Set (X → F2)} (h : Stores (σ.Has sit) t T) : ∃ σ', Leads t σ σ' ∧ T ⊆ σ'.Has sit := by
  induction h with
  | start => exact ⟨σ, .refl, le_rfl⟩
  | @products t k S a b _ ha hb ih =>
    obtain ⟨σ₁, leads, has⟩ := ih
    choose A ltA eqA using fun i => has (ha i)
    choose B ltB eqB using fun i => has (hb i)
    obtain ⟨σ₂, leads', new⟩ := set (σ := σ₁) <| .products (fun i => (scratch (A i), 0)) (fun i => (scratch (B i), 0))
      (fun i => by simp [(ltA i).ne]) fun i => by simp [(ltB i).ne]
    refine ⟨σ₂, leads.trans leads' le_rfl, Set.insert_subset ?_ fun _ h => (has h).keep leads'⟩
    have back (c : F2) : (if F2.toBool c then 1 else 0) = c := F2.ofBool_toBool c
    have eqA (i p) : σ₁.mem p (scratch (A i), 0) = _ := eqA i p 0
    have eqB (i p) : σ₁.mem p (scratch (B i), 0) = _ := eqB i p 0
    simp only [eqA, eqB, back] at new
    exact new
  | @lookups t k a b S table address short _ htable haddress ih =>
    obtain ⟨σ₁, leads₁, has⟩ := ih
    obtain ⟨σ₂, leads₂, tables⟩ := many (σ := σ₁)
      (fun j p (u : Fin (2 ^ a)) => F2.toBool (table (fun l => F2.ofBool (u.val.testBit l)) j (sit p)))
      fun j _ _ leads => pack fun u => (has (htable _ j)).keep leads
    obtain ⟨σ₃, leads₃, addresses⟩ := many (σ := σ₂) (fun i p l => F2.toBool (address i l (sit p)))
      fun i _ _ leads => pack fun l => ((has (haddress i l)).keep leads₂).keep leads
    obtain ⟨σ₄, leads₄, results⟩ := many (σ := σ₃) (t := 1)
      (fun (i : Fin k × Fin b) p (_ : Fin 1) => F2.toBool (table (address i.1 · (sit p)) i.2 (sit p)))
      fun i _ _ leads => by
        obtain ⟨array, -, eq⟩ := ((tables i.2).keep leads₃).keep leads
        refine lookup ((addresses i.1).keep leads) short (some (scratch array)) fun p =>
          (eq p ⟨_, (number_lt _).trans_eq (by rw [List.length_ofFn])⟩).trans ?_
        simp [testBit_number, padded_ofFn]
    have rest := (leads₂.trans leads₃ le_rfl).trans leads₄ le_rfl
    refine ⟨σ₄, leads₁.trans rest ?_, Set.union_subset (fun _ h => (has h).keep rest) (Set.range_subset_iff.2 results)⟩
    simp only [Fintype.card_prod, Fintype.card_fin]
    linarith

theorem carries {hash : X → Hash} {table : κ → X → ℕ → Bool} (hhash : ∀ p, E.hash p = hash (sit p))
    {place : κ → Option Array} (apart : ∀ k i, place k ≠ some (scratch i))
    (htable : ∀ p k, contents (place k) (E.input p) (m₀ p) = table k (sit p)) :
    Carries ⟨.classical, hash, Set.range table⟩ (Has (E := E) (scratch := scratch) (m₀ := m₀) sit) Leads where
  refl _ := .refl
  trans := Leads.trans
  keep leads _ h := Packed.keep h leads
  gate := nofun
  stores _ _ _ _ := stores sit
  query {σ a q} b ha hb hq := by
    obtain ⟨σ₁, leads₁, packed⟩ := pack (σ := σ) (v := fun p => q (sit p)) fun j => by
      simpa only [Has, Set.mem_ofPred_eq, toBool_bit] using
        show (fun x => bit (α := Bool) () (q x j)) ∈ σ.Has sit from hq ⟨⟨j, ()⟩, rfl⟩
    obtain ⟨array, eq⟩ := packed.register
    obtain ⟨σ₂, leads₂, answer⟩ := newArray (σ := σ₁) (v := fun p (j : Fin b) => hash (sit p) (.ofFn (q (sit p))) j)
      (.hash ⟨array, 0, a⟩ ⟨scratch σ₁.used, 0, b⟩ ha hb) fun p j => by simp [Register.write, eq, hhash]
    obtain ⟨σ₃, leads₃, new⟩ := many (σ := σ₂) (t := 2)
      (fun (j : Fin b) p (_ : Fin 1) => F2.toBool (bit (α := Bool) () (hash (sit p) (.ofFn (q (sit p))) j)))
      fun j _ _ leads => by
        obtain ⟨i, lt, eq⟩ := answer.keep leads
        exact set (.copy (scratch i, j) (by simp [lt.ne]) fun p => by rw [eq, toBool_bit])
    exact ⟨σ₃, (leads₁.trans leads₂ le_rfl).trans leads₃ (by simp [hashCost, Nat.mul_comm]),
      wires_subset.2 fun j => new j.1⟩
  entry := by
    rintro - σ a _ q short ⟨k, rfl⟩ hq
    obtain ⟨σ₁, leads₁, packed⟩ := pack (σ := σ) (v := fun p => q (sit p)) fun j => by
      simpa only [Has, Set.mem_ofPred_eq, toBool_bit] using
        show (fun x => bit (α := Bool) () (q x j)) ∈ σ.Has sit from hq ⟨⟨j, ()⟩, rfl⟩
    obtain ⟨σ₂, leads₂, new⟩ := lookup packed short (place k)
      (v := fun p => F2.toBool (bit (α := Bool) () (table k (sit p) (number (.ofFn (q (sit p)))))))
      fun p => by rw [(σ₁.changes p).contents (apart k), htable, toBool_bit]
    exact ⟨σ₂, leads₁.trans leads₂ le_rfl, wires_subset.2 fun _ => new⟩

end Snapshot

open Snapshot in
/-- A classical computation is a piece of program. It reads `u` from the cells `src` and leaves `v` in the cells `dst`,
which may overlap them. -/
theorem _root_.EKEM.Computes.block {hash : X → Hash} {table : κ → X → ℕ → Bool} {u : X → α} {v : X → β} {t : ℕ}
    (h : Computes ⟨.classical, hash, Set.range table⟩ (wires u) v t) (scratch : ℕ ↪ Array) (src : Idx α → Cell Array)
    (dst : Idx β → Cell Array) (place : κ → Option Array) (inj : dst.Injective) (hsrc : ∀ j, src j ∉ cells scratch)
    (hdst : ∀ j, dst j ∉ cells scratch) (hplace : ∀ k i, place k ≠ some (scratch i)) :
    ∃ act, Block (t + 2 * len α + len β + 3) (cells scratch ∪ Set.range dst) act
      (fun _ _ _ (ψ : Ket (Qubit → Bool)) => ψ) ∧
      ∀ x input M, Keeps src (u x) M → (∀ k, contents (place k) input M = table k x) →
        Keeps dst (v x) (act (hash x) input M) := by
  let P := {p : X × (ℕ → Bool) × Memory Array // Keeps src (u p.1) p.2.2 ∧
    ∀ k, contents (place k) p.2.1 p.2.2 = table k p.1}
  let E : Setting P Qubit := ⟨fun p => hash p.1.1, fun p => p.1.2.1⟩
  let σ₀ : Snapshot E scratch fun p => p.1.2.2 := ⟨0, fun p => p.1.2.2, fun _ => .refl⟩
  obtain ⟨σ₁, leads₁, zero⟩ := set (σ := σ₀) .clear
  obtain ⟨σ₂, leads₂, one⟩ := set (σ := σ₁) .one
  obtain ⟨σ₃, leads₃, given⟩ := many (σ := σ₂) (fun j p (_ : Fin 1) => F2.toBool (bit j (u p.1.1))) fun j _ σ _ =>
    set (.copy (src j) (fun eq => hsrc j ⟨σ.used, eq ▸ rfl⟩) fun p => (σ.changes p _ (hsrc j)).trans (p.2.1 j))
  obtain ⟨σ₄, leads₄, result⟩ := (carries (E := E) (fun p => p.1.1) (fun _ => rfl) hplace fun p =>
    p.2.2).computes (m := σ₃) h
    (wires_subset.2 given) fun c => by
      rcases F2.eq_zero_or_one c with rfl | rfl
      exacts [(zero.keep leads₂).keep leads₃, one.keep leads₃]
  obtain ⟨m, last, eq⟩ := Updates.fill (E := E) (m := σ₄.mem) inj (v := fun p j => F2.toBool (bit j (v p.1.1)))
    fun j m same =>
      let ⟨i, _, eq⟩ := wires_subset.1 result j
      .load (scratch i) fun p => (same p _ fun ⟨k, eq⟩ => hdst k ⟨i, eq ▸ rfl⟩).trans (eq p 0)
  have all := ((leads₁.trans leads₂ le_rfl).trans leads₃ le_rfl).trans leads₄ le_rfl
  obtain ⟨act, block, run⟩ := (all.2.mono le_rfl (D' := cells scratch ∪ Set.range dst)
    fun _ ⟨i, _, eq⟩ => .inl ⟨i, eq⟩).trans (last.mono le_rfl Set.subset_union_right)
  refine ⟨act, block.mono (by simp only [card_idx]; omega) le_rfl, fun x input M hu ht j => ?_⟩
  exact (congrFun (run ⟨(x, input, M), hu, ht⟩) _).trans (eq _ j)

end EKEM.Machine
