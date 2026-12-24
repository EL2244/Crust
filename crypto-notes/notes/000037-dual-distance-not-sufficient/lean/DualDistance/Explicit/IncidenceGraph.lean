import DualDistance.Background.ParityChecks
import DualDistance.Explicit.Moore
import Shared.Algebra.Graphs.Moore

/-!
# Systems without short cycles

The *incidence graph* of a system joins each equation to its variables. If it has no short cycle, then by the Moore
bound, any part of it with noticeably more edges than vertices has to be large. With three variables in each equation, a
parity check gives such a part, and so does a set of equations that fails to expand.
-/

namespace DualDistance.System
open Bipartite Finset Sum
variable (S : System) {m k l : ℕ}

/-- Each equation is joined to its variables. -/
def incidenceGraph : SimpleGraph (Fin S.M ⊕ Fin S.N) where
  Adj
    | inl e, inr x | inr x, inl e => x ∈ S.vars e
    | _, _ => False
  symm := ⟨by rintro (_ | _) (_ | _) h <;> exact h⟩
  loopless := ⟨by rintro (_ | _) h <;> exact h⟩

/-- The incidence graph has no cycle through `m` or fewer equations. -/
def NoShortCycle (m : ℕ) : Prop := (2 * m : ℕ) < S.incidenceGraph.egirth

variable {S} {T : Finset (Fin S.M)}

/-- A set of equations that contains each of its variables more than `l` times is large. -/
theorem NoShortCycle.pow_lt_card_of_stars (girth : S.NoShortCycle m) (hm : 2 ≤ m) (arity : S.HasArity (k + 1))
    (nonempty : T.Nonempty) (stars : ∀ x, (S.star x ∩ T).Nonempty → l < #(S.star x ∩ T)) : (k * l) ^ (m / 2) < #T := by
  classical
  refine (pow_lt_card_of_lt_egirth (s := T.map .inl) (t := (neighbors S.vars T).map .inr)
    ((Nat.cast_le.2 (by omega)).trans_lt girth) (by omega) nonempty.map ?_ ?_).trans_eq (card_map _)
  · refine forall_mem_map.2 fun e he => (arity e).ge.trans (card_le_card_of_injOn inr ?_ inr_injective.injOn)
    exact fun x hx => mem_filter.2 ⟨mem_map_of_mem _ ((mem_neighbors _).2 ⟨e, he, hx⟩), hx⟩
  · refine forall_mem_map.2 fun x hx => ?_
    obtain ⟨e, he, hx⟩ := (mem_neighbors _).1 hx
    refine (stars x ⟨e, mem_inter.2 ⟨mem_star_iff.2 hx, he⟩⟩).trans_le
      (card_le_card_of_injOn inl ?_ inl_injective.injOn)
    exact fun e he => mem_filter.2 ⟨mem_map_of_mem _ (mem_inter.1 he).2, mem_star_iff.1 (mem_inter.1 he).1⟩

/-- The Moore bound for irregular graphs, applied to a set of equations and its variables. -/
theorem NoShortCycle.moore_bound (girth : S.NoShortCycle m) (arity : S.HasArity k) (nonempty : T.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) (dense : c * (#T + #(neighbors S.vars T)) ≤ #T * k) : c ^ m ≤ #T + #(neighbors S.vars T) := by
  classical
  let part : T ⊕ neighbors S.vars T ↪ Fin S.M ⊕ Fin S.N := .sumMap (.subtype _) (.subtype _)
  let G := S.incidenceGraph.comap part
  let edge (a : Σ e : T, S.vars e) : G.edgeSet :=
    ⟨s(inl a.1, inr ⟨a.2, (mem_neighbors _).2 ⟨a.1, a.1.2, a.2.2⟩⟩), a.2.2⟩
  have injective : Function.Injective edge := fun a b h => by
    obtain ⟨first, second⟩ : a.1 = b.1 ∧ a.2.1 = b.2.1 := by simpa [edge] using congrArg Subtype.val h
    exact Sigma.subtype_ext first second
  have edges : #T * k ≤ #G.edgeFinset := by
    rw [G.edgeFinset_card]
    exact le_of_eq_of_le (by simp [arity _]) (Fintype.card_le_of_injective edge injective)
  have := nonempty.to_subtype
  have vertices : (#T + #(neighbors S.vars T) : ℝ) = Fintype.card (T ⊕ neighbors S.vars T) := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Nat.cast_add]
  rw [vertices] at dense ⊢
  exact G.moore_bound hc (dense.trans (mod_cast edges))
    (girth.trans_le (SimpleGraph.Embedding.comap part _).isContained.egirth_le)

/-- A system without cycles through `m` equations expands by any factor below `k - 1`, on sets of size `2 ^ Ω(m)`. -/
theorem exists_expanding {α : ℝ} (hα : α < k - 1) :
    ∃ b > (1 : ℝ), ∀ (S : System) (m : ℕ), S.NoShortCycle m → S.HasArity k → S.Expanding (b ^ m) α := by
  obtain ⟨b, hb, room⟩ : ∃ b > (1 : ℝ), b ^ k * (1 + α) < k :=
    (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa [lt_sub_iff_add_lt'] using hα)).exists_gt
  refine ⟨b, hb, fun S m girth arity T small => le_of_not_gt fun few => ?_⟩
  have nonempty : T.Nonempty := nonempty_iff_ne_empty.2 (by rintro rfl; simp [neighbors] at few)
  have several : #T ≠ 1 := fun one => by
    obtain ⟨e, rfl⟩ := card_eq_one.1 one
    linarith [show k < α by simpa [neighbors, arity e] using few]
  have vertices : (#T + #(neighbors S.vars T) : ℝ) < #T * (1 + α) := by linarith
  refine lt_irrefl ((b ^ k) ^ m) ?_
  calc (b ^ k) ^ m ≤ #T + #(neighbors S.vars T) :=
        girth.moore_bound arity nonempty (by positivity) (by grw [vertices.le, mul_left_comm, room.le])
    _ < #T * k := vertices.trans_le (by gcongr; linarith)
    _ ≤ #T ^ k := by exact_mod_cast Nat.mul_le_pow several k
    _ ≤ (b ^ k) ^ m := by grw [small, pow_right_comm]

end DualDistance.System
