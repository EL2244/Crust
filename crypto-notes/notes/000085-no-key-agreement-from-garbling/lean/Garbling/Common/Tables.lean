import Garbling.Common.Counting
import Shared.Probability.Basic

/-!
# Unread entries are fresh

Lazy sampling, in the form in which we use it: once a procedure has read some entries of the table, chosen adaptively,
the others are still independent of all that it has seen. The table `D.piecewise H H'` agrees with `H` on `D` and with
`H'` elsewhere.
-/

noncomputable section
namespace Garbling
open Cryptography Classical

variable {α : Type} {mode : Mode} {s : Finset Query}

/-- The table with independent entries for the queries in `s`. An experiment of bounded cost cannot tell it from the
whole random table if `s` is large enough (see `RandomTable`), so the attacks are analysed with finite laws alone. -/
def tableOn (mode : Mode) (s : Finset Query) : Law Table :=
  (Law.pi fun q : s => entry mode q).map fun H q => if h : q ∈ s then H ⟨q, h⟩ else .error

/-- Exchanging the entries of two independent tables outside a fixed set leaves them independent. -/
theorem ex_swap_piecewise (D : Finset Query) (φ : Table → Table → ℝ) :
    ((tableOn mode s).ex fun H => (tableOn mode s).ex fun H' => φ (D.piecewise H H') (D.piecewise H' H)) =
      (tableOn mode s).ex fun H => (tableOn mode s).ex fun H' => φ H H' := by
  let μ (q : s) := (entry mode q).prod (entry mode q)
  have pairs (ψ : Table → Table → ℝ) : ((tableOn mode s).ex fun H => (tableOn mode s).ex fun H' => ψ H H') =
      (Law.pi μ).ex fun G => ψ (fun q => if h : q ∈ s then (G ⟨q, h⟩).1 else .error)
        fun q => if h : q ∈ s then (G ⟨q, h⟩).2 else .error := by
    simp only [μ, Law.pi_prod, tableOn, Law.ex_map, Law.ex_prod]
  have same (q : s) : ((μ q).map fun r => if q.1 ∈ D then r else r.swap) = μ q := by
    split_ifs; exacts [Law.map_id _, Law.prod_map_swap _ _]
  have := Law.pi_map μ fun q r => if q.1 ∈ D then r else r.swap
  simp only [same] at this
  rw [pairs, pairs]
  conv_rhs => rw [this, Law.ex_map]
  refine Law.ex_congr _ fun G => ?_
  congr 1 <;> funext q <;> by_cases q ∈ D <;> simp [Finset.piecewise, *]

/-- To compute `f H` it is enough to read the entries `read H`, and these entries also show that there is no more to
read. -/
def Reads (f : Table → α) (read : Table → Finset Query) : Prop :=
  ∀ H H', (∀ q ∈ read H, H' q = H q) → f H' = f H ∧ read H' = read H

variable {f : Table → α} {read : Table → Finset Query}

theorem reads_run (A : QueryAlg Query Answer α) : Reads A.run fun H => (A.asked H).toFinset := fun H H' h =>
  have h' : ∀ q ∈ A.asked H, H' q = H q := fun q hq => h q (List.mem_toFinset.2 hq)
  ⟨QueryAlg.run_congr h', congrArg List.toFinset (QueryAlg.asked_congr h')⟩

theorem Reads.piecewise_eq (h : Reads f read) (H H' : Table) : f ((read H).piecewise H H') = f H :=
  (h H _ fun _ hq => ite_eq_left hq).1

/-- Two runs are the same unless the tables differ on a query that both of them read. -/
theorem Reads.eq_of_agree (h : Reads f read) {H H' : Table} (agree : ∀ q ∈ read H, q ∈ read H' → H' q = H q) :
    f H' = f H ∧ read H' = read H := by
  have h₁ := h H ((read H).piecewise H H') fun q hq => ite_eq_left hq
  have h₂ := h H' ((read H).piecewise H H') fun q hq => by
    unfold Finset.piecewise; split_ifs with h; exacts [(agree q h hq).symm, rfl]
  exact ⟨h₂.1.symm.trans h₁.1, h₂.2.symm.trans h₁.2⟩

/-- Exchanging the unread entries of two independent tables leaves them independent. -/
theorem Reads.ex_swap (h : Reads f read) (φ : Table → Table → ℝ) :
    ((tableOn mode s).ex fun H => (tableOn mode s).ex fun H' => φ ((read H).piecewise H H') ((read H).piecewise H' H)) =
      (tableOn mode s).ex fun H => (tableOn mode s).ex fun H' => φ H H' := by
  have split (ψ : Finset Query → Table → Table → ℝ) :
      ((tableOn mode s).ex fun H => (tableOn mode s).ex fun H' => ψ (read H) H H') =
        ∑ D ∈ (tableOn mode s).support.image read,
          (tableOn mode s).ex fun H => (tableOn mode s).ex fun H' => if read H = D then ψ D H H' else 0 := by
    simp only [← Law.ex_sum]
    refine Law.ex_congr_support _ fun H hH => Law.ex_congr _ fun H' => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_image_of_mem _ hH)]
  rw [split fun D H H' => φ (D.piecewise H H') (D.piecewise H' H), split fun _ => φ]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [← ex_swap_piecewise D fun H H' => if read H = D then φ H H' else 0]
  refine Law.ex_congr _ fun H => Law.ex_congr _ fun H' => if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
  · exact (h H _ fun q hq => ite_eq_left (e ▸ hq)).2.trans e
  · exact (h (D.piecewise H H') H fun q hq => (ite_eq_left (e ▸ hq)).symm).2.trans e

/-- After the entries that were read are drawn again, the table is independent of the result. -/
theorem Reads.ex_refresh (h : Reads f read) (φ : α → Table → ℝ) :
    ((tableOn mode s).ex fun H => (tableOn mode s).ex fun H' => φ (f H) ((read H).piecewise H' H)) =
      (tableOn mode s).ex fun H => (tableOn mode s).ex fun H' => φ (f H) H' := by
  rw [← h.ex_swap fun H H' => φ (f H) H']
  simp only [h.piecewise_eq]

/-- The entries that were not read may be drawn again. -/
theorem Reads.ex_resample (h : Reads f read) (φ : α → Table → ℝ) :
    ((tableOn mode s).ex fun H => (tableOn mode s).ex fun H' => φ (f H) ((read H).piecewise H H')) =
      (tableOn mode s).ex fun H => φ (f H) H := by
  simpa only [h.piecewise_eq, Law.ex_const] using h.ex_swap (mode := mode) (s := s) fun H _ => φ (f H) H

theorem mem_support_tableOn {H : Table} :
    H ∈ (tableOn mode s).support ↔ ∀ q, if q ∈ s then H q ∈ (entry mode q).support else H q = .error := by
  simp only [tableOn, Law.mem_support_map, Law.mem_support_pi]
  constructor
  · rintro ⟨G, hG, rfl⟩ q
    by_cases hq : q ∈ s
    · simpa only [ite_eq_left hq, dite_eq_left hq] using hG ⟨q, hq⟩
    · simp only [ite_eq_right hq, dite_eq_right hq]
  · refine fun h => ⟨fun q => H q, fun q => by simpa only [ite_eq_left q.2] using h q, funext fun q => ?_⟩
    have := h q
    split_ifs at this ⊢
    exacts [rfl, this.symm]

theorem short_of_mem_support {H : Table} (h : H ∈ (tableOn mode s).support) (q : Query) : (H q).Short q.length := by
  have hq := mem_support_tableOn.1 h q
  split_ifs at hq
  swap; exact .inl hq
  have word {k : ℕ} {r : Answer} (h : r ∈ (law (Answer.word (n := k))).support) (le : k ≤ q.length) :
      r.Short q.length := by
    obtain ⟨w, -, rfl⟩ := Law.mem_support_map.1 h
    exact .inr ⟨_, rfl, by simpa using le⟩
  match mode, q with
  | .rejecting, .hash v | .blind, .hash v => exact word hq (le_max_right _ _)
  | .rejecting, .garble z | .blind, .garble z => exact word hq le_rfl
  | .rejecting, .eval e => exact .inl (by simpa [entry] using hq)
  | .blind, .eval e =>
    have := e.shape.proper; have := e.shape.size_le_u
    exact word hq (by simp only [Query.length]; omega)

/-- Each entry has its own law. -/
theorem ex_tableOn_apply {q : Query} (h : q ∈ s) (φ : Answer → ℝ) :
    ((tableOn mode s).ex fun H => φ (H q)) = (entry mode q).ex φ := by
  simp only [tableOn, Law.ex_map, dite_eq_left h]
  exact Law.ex_pi_apply (fun q : s => entry mode q) ⟨q, h⟩ φ

end Garbling
