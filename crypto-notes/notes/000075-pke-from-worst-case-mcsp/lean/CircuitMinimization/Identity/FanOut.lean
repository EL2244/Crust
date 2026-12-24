import Foundations.Bits.Strings
import Foundations.Circuit.Boolean

/-! # From a circuit to a graph of small degree

We list, for each gate, its two arguments and then its value. An argument is copied from the last place where it was listed. So a large
fan-out becomes a chain of copies, which is the simplest of the paper's trees. -/

noncomputable section
namespace CircuitMinimization.Identity
open Pke Finset

variable {n : ℕ}

/-- A graph of degree at most 6, with at most E edges, that computes f. Each node sends one bit along its outgoing edges. That bit is a
function of two others, each of which is an input, a constant, or the bit of an incoming edge. -/
structure Network (f : V n → F2) (E : ℕ) : Type 1 where
  nodes : ℕ
  Edge : Type
  [fin : Fintype Edge]
  (source target : Edge → Fin nodes)
  value : Fin nodes → V n → F2
  output : Edge
  forward : ∀ e, (source e).val < (target e).val
  degree : ∀ a, #{e | source e = a ∨ target e = a} ≤ 6
  few : Fintype.card Edge ≤ E
  gate : ∀ a, ∃ (op : F2 → F2 → F2) (arg : Bool → V n → F2), (∀ x, value a x = op (arg false x) (arg true x)) ∧
    ∀ b, arg b ∈ inputs (V n) ∨ ∃ e, target e = a ∧ value (source e) = arg b
  computes : value (source output) = f

attribute [instance] Network.fin

/-- Each entry of the list is an input, a repetition, or a function of the two entries before it. -/
def IsListing (entry : ℕ → V n → F2) : Prop :=
  ∀ k, entry k ∈ inputs (V n) ∨ (∃ j < k, entry j = entry k) ∨
    2 ≤ k ∧ ∃ op : F2 → F2 → F2, entry k = fun x => op (entry (k - 2) x) (entry (k - 1) x)

theorem exists_listing {m : ℕ} {S : Set (V n → F2)} (circuit : Circuit (inputs (V n)) m S) :
    ∃ entry, IsListing entry ∧ ∀ f ∈ S, f ∈ inputs (V n) ∨ ∃ k < 3 * m, entry k = f := by
  induction circuit with
  | start => exact ⟨fun _ _ => 0, fun _ => .inl (const_mem_inputs 0), fun f => .inl⟩
  | @gate m S a b op _ ha hb ih =>
    obtain ⟨old, listing, lists⟩ := ih
    obtain ⟨entry, before, first, second, after⟩ : ∃ entry : ℕ → V n → F2, (∀ k < 3 * m, entry k = old k) ∧ entry (3 * m) = a ∧
        entry (3 * m + 1) = b ∧ ∀ k, 3 * m + 2 ≤ k → entry k = fun x => op (a x) (b x) :=
      ⟨fun k => if k < 3 * m then old k else if k = 3 * m then a else if k = 3 * m + 1 then b else fun x => op (a x) (b x),
        fun k h => ite_eq_left h, by simp, (ite_eq_right (by omega)).trans (by simp),
        fun k h => (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))⟩
    have listed {f} (mem : f ∈ S) {k} (late : 3 * m ≤ k) : f ∈ inputs (V n) ∨ ∃ j < k, entry j = f :=
      (lists f mem).imp id fun ⟨j, early, eq⟩ => ⟨j, by omega, (before j early).trans eq⟩
    refine ⟨entry, fun k => ?_, fun f mem => ?_⟩
    · obtain early | rfl | rfl | rfl | late : k < 3 * m ∨ k = 3 * m ∨ k = 3 * m + 1 ∨ k = 3 * m + 2 ∨ 3 * m + 2 < k := by omega
      · rw [before k early, before (k - 2) (by omega), before (k - 1) (by omega)]
        exact (listing k).imp id (.imp (fun ⟨j, lt, eq⟩ => ⟨j, lt, (before j (by omega)).trans eq⟩) id)
      · exact (listed (first ▸ ha) le_rfl).imp id .inl
      · exact (listed (second ▸ hb) (Nat.le_succ _)).imp id .inl
      · exact .inr (.inr ⟨by omega, op, by rw [after _ le_rfl, ← first, ← second]; rfl⟩)
      · exact .inr (.inl ⟨3 * m + 2, late, by rw [after _ le_rfl, after k late.le]⟩)
    · rcases mem with rfl | mem
      · exact .inr ⟨3 * m + 2, by omega, after _ le_rfl⟩
      · exact listed mem (by omega)

/-- An entry is joined to the next two entries, and to its next repetition. -/
def Feeds (entry : ℕ → V n → F2) (j k : ℕ) : Prop :=
  j < k ∧ (k ≤ j + 2 ∨ entry j = entry k ∧ ∀ i, j < i → i < k → entry i ≠ entry k)

/-- The three kinds of edges. -/
def kind (j k : ℕ) : Fin 3 := ⟨min (k - j - 1) 2, by omega⟩

/-- The edges of one kind form a matching. -/
theorem Feeds.matching {entry : ℕ → V n → F2} {j k j' k' : ℕ} (h : Feeds entry j k) (h' : Feeds entry j' k')
    (same : kind j k = kind j' k') : j = j' ↔ k = k' := by
  have same : min (k - j - 1) 2 = min (k' - j' - 1) 2 := congrArg Fin.val same
  obtain ⟨lt, near | ⟨eq, next⟩⟩ := h
  · have := h'.1; omega
  obtain ⟨lt', near | ⟨eq', next'⟩⟩ := h'
  · omega
  constructor <;> rintro rfl <;> refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
  · exact next k' lt' h (eq'.symm.trans eq)
  · exact next' k lt h (eq.symm.trans eq')
  · exact next' j h lt eq
  · exact next j' h lt' eq'

theorem IsListing.network {entry : ℕ → V n → F2} (listing : IsListing entry) {m E : ℕ} (room : (m + 2) * 3 ≤ E) :
    Nonempty (Network (entry m) E) := by
  classical
  let Edge := {p : Fin (m + 2) × Fin (m + 2) // Feeds entry p.1 p.2}
  have unique (e e' : Edge) (same : kind e.1.1 e.1.2 = kind e'.1.1 e'.1.2) (meet : e.1.1 = e'.1.1 ∨ e.1.2 = e'.1.2) : e = e' := by
    have := e.2.matching e'.2 same
    rw [Fin.val_inj, Fin.val_inj] at this
    exact Subtype.ext (Prod.ext (meet.elim id this.2) (meet.elim this.1 id))
  have three (S : Finset Edge) (meet : ∀ e ∈ S, ∀ e' ∈ S, e.1.1 = e'.1.1 ∨ e.1.2 = e'.1.2) : #S ≤ 3 :=
    (card_le_card_of_injOn (t := univ) (fun e : Edge => kind e.1.1 e.1.2) (fun _ _ => mem_univ _)
      fun e he e' he' same => unique e e' same (meet e he e' he')).trans (by simp)
  have edge (a : Fin (m + 2)) {j} (h : Feeds entry j a) : ∃ e : Edge, e.1.2 = a ∧ entry e.1.1 = entry j :=
    ⟨⟨(⟨j, h.1.trans a.2⟩, a), h⟩, rfl, rfl⟩
  refine ⟨{
    nodes := m + 2, Edge, source := fun e => e.1.1, target := fun e => e.1.2, value := fun a => entry a
    output := ⟨(⟨m, by omega⟩, ⟨m + 1, by omega⟩), Nat.lt_succ_self m, .inl (Nat.le_succ _)⟩
    forward := fun e => e.2.1, computes := rfl, degree := fun a => ?_, few := ?_, gate := fun a => ?_ }⟩
  · rw [filter_or]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (three _ fun e he e' he' => .inl ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm))
      (three _ fun e he e' he' => .inr ((mem_filter.1 he).2.trans (mem_filter.1 he').2.symm)))
  · refine (Fintype.card_le_of_injective (fun e : Edge => (e.1.2, kind e.1.1 e.1.2)) fun e e' same =>
      unique e e' (Prod.mk.inj same).2 (.inr (Prod.mk.inj same).1)).trans ?_
    rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  · obtain input | ⟨j, lt, eq⟩ | ⟨two, op, eq⟩ := listing a
    · exact ⟨fun b _ => b, fun _ => entry a, fun _ => rfl, fun _ => .inl input⟩
    · obtain ⟨j, mem, last⟩ := exists_max_image ((range a).filter fun j => entry j = entry a) (fun j => j)
        ⟨j, mem_filter.2 ⟨mem_range.2 lt, eq⟩⟩
      obtain ⟨lt, eq⟩ := mem_filter.1 mem
      exact ⟨fun b _ => b, fun _ => entry j, fun x => (congrFun eq x).symm, fun _ => .inr (edge a ⟨mem_range.1 lt,
        .inr ⟨eq, fun i above below same => not_le.2 above (last i (mem_filter.2 ⟨mem_range.2 below, same⟩))⟩⟩)⟩
    · refine ⟨op, fun b => entry (a - bif b then 1 else 2), congrFun eq, fun b => .inr (edge a ?_)⟩
      cases b <;> exact ⟨by simp only [cond]; omega, .inl (by simp only [cond]; omega)⟩

/-- A circuit with s gates is a network with at most 10 s edges. -/
theorem exists_network {f : V n → F2} {s : ℕ} (small : HasCirc f s) (large : 6 ≤ s) : Nonempty (Network f (10 * s)) := by
  obtain ⟨m, le, S, circuit, mem⟩ := hasCirc_F2.1 small
  obtain ⟨entry, listing, lists⟩ := exists_listing circuit
  obtain input | ⟨k, lt, rfl⟩ := lists f mem
  · exact IsListing.network (entry := fun _ => f) (m := 0) (fun _ => .inl input) (by omega)
  · exact listing.network (by omega)

end CircuitMinimization.Identity
