import CliqueToHypergraph.Signs.Uncorrelated
import PlantedClique.TensorPca.HardNetwork.OpenNetworks
import PlantedClique.TensorPca.HardNetwork.Secrets

/-!
# Closing a network (Step 2 of Lemma 14.10)

Put one more node on the cycle, just before the root, and join its third leg to the open one. If the tensor on the new
node passes the index of the cycle on unchanged, then the contraction is a coordinate of the old partial
contraction. And that tensor can be imitated by uniform signs, since a contraction is linear in it.
-/

noncomputable section

namespace PlantedClique.Pca.HardNetwork.OpenNetwork

open CliqueToHypergraph Finset

variable {h m : ℕ} (H : OpenNetwork h)

/-- The nodes of the closed network are the old ones and a new one, `none`. -/
def label (h : ℕ) : Fin (2 * h + 2) ≃ Option (Node h) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_option, card_node])

/-- The cycle, with the new node before the root. -/
def closedNext : Equiv.Perm (Option (Node h)) := .swap none (some none) * H.next.optionCongr

@[simp] theorem closedNext_none : H.closedNext none = some none := rfl

@[simp] theorem closedNext_some (u : Node h) : H.closedNext (some u) = (H.next u).map some := by
  cases next : H.next u <;> simp [closedNext, next, Equiv.swap_apply_def]

/-- The matching, with the new node matched to the root. -/
def closedMate : Option (Node h) → Option (Node h)
  | none => some none
  | some none => none
  | some (some (.inl p)) => some (some (.inr (H.mate.symm p)))
  | some (some (.inr p)) => some (some (.inl (H.mate p)))

/-- The longer cycle still goes through all nodes. -/
theorem closedNext_cycle (u w : Option (Node h)) : H.closedNext.SameCycle u w := by
  have root : H.closedNext.SameCycle none (some none) := ⟨1, by simp⟩
  have old : ∀ w, H.closedNext.SameCycle none (some w) := H.cycle_induction root fun w reached => by
    cases next : H.next w
    exacts [root, by simpa [next] using reached.apply_right]
  have all : ∀ w, H.closedNext.SameCycle none w := Option.forall.2 ⟨.rfl, old⟩
  exact .trans (all u).symm (all w)

/-- The closed network. -/
def close : Network (2 * h + 2) where
  next := (label h).symm.permCongr H.closedNext
  mate u := (label h).symm (H.closedMate (label h u))
  cycle u w := (H.closedNext_cycle (label h u) (label h w)).imp fun j reaches => by
    rw [← Equiv.permCongrHom_coe, ← map_zpow]
    simp [reaches]
  involutive := (label h).symm.surjective.forall.2 <| by rintro (_ | _ | p | p) <;> simp [closedMate]
  mate_ne := (label h).symm.surjective.forall.2 <| by rintro (_ | _ | p | p) <;> simp [closedMate]

/-- The tensor `t` on the new node, and the tensors `z` on the old ones. -/
def adjoin {α : Type} (t : Triple m → α) (z : Node h → Triple m → α) (q : Fin (2 * h + 2) × Triple m) : α :=
  (label h q.1).elim t z q.2

/-- The tensor that joins its first two legs, and has the index `x` on the third. -/
def passOn (x : Fin m) (c : Triple m) : ℝ := if c 0 = c 1 ∧ c 2 = x then 1 else 0

/-- The contraction of the closed network, with the new node set apart. -/
theorem contraction_adjoin (t : Triple m → ℝ) (z : Node h → Triple m → ℝ) :
    H.close.contraction (adjoin t z) = (∑ c : Option (Node h) → Triple m
      with ∀ u, c u 1 = c (H.closedNext u) 0 ∧ c u 2 = c (H.closedMate u) 2, t (c none) * ∏ u, z u (c (some u)))
        / threshold m ^ (2 * h + 2) := by
  rw [sum_filter, threshold_pow]
  refine congrArg (· / _) (Fintype.sum_equiv ((label h).arrowCongr (.refl _)) _ _ fun c => if_congr ?_ ?_ rfl)
  · exact (label h).forall_congr fun u => by simp [close]
  · rw [← (label h).symm.prod_comp, Fintype.prod_option]
    simp [adjoin, -Fintype.prod_option]

/-- If the new node only passes the index on, what remains is the partial contraction. -/
theorem contraction_passOn (z : Node h → Triple m → ℝ) (x : Fin m) :
    H.close.contraction (adjoin (passOn x) z) = H.contract z x / threshold m ^ (2 * h + 2) := by
  let indices (i : Edge h → Fin m) (u : Option (Node h)) := u.elim ![i (.inl none), i (.inl none), x] (H.entry i x)
  rw [contraction_adjoin]
  simp only [passOn, boole_mul, sum_filter, ← ite_and]
  -- The terms that survive are exactly those of the form `indices i`.
  refine congrArg (· / _) (Fintype.sum_of_injective indices ?_ _ _ (fun c other => ite_eq_right ?_) fun i => ?_).symm
  · exact fun i i' same => eq_of_entry_eq fun u => congrFun same (some u)
  · -- A term that survives has this form, with `i` read off the first legs and the left third legs.
    rintro ⟨joined, passes, rfl⟩
    have cycle (u : Node h) : c (some u) 1 = c (some (H.next u)) 0 := by
      rw [(joined _).1, closedNext_some]
      cases H.next u
      exacts [passes.trans (joined none).1, rfl]
    refine other ⟨Sum.elim (fun u => c (some u) 0) fun p => c (some (some (.inl p))) 2, funext₂ fun u d => .symm ?_⟩
    fin_cases d
    · cases u
      exacts [passes.trans (joined none).1, rfl]
    · cases u
      exacts [(joined none).1, cycle _]
    · obtain _ | _ | p | p := u
      exacts [rfl, (joined _).2, rfl, (joined _).2]
  · -- And every term of this form survives.
    refine (ite_eq_left ⟨fun u => ⟨?_, ?_⟩, rfl, rfl⟩).symm
    · obtain _ | u := u
      · rfl
      rw [closedNext_some]
      change i (.inl (H.next u)) = _
      cases H.next u <;> rfl
    · obtain _ | _ | p | p := u
      exacts [rfl, rfl, congrArg (fun p => i (.inr p)) (H.mate.apply_symm_apply p).symm, rfl]

/-- Uniform signs on the new node, weighted by their inner product with `t`, act like `t`. -/
theorem ex_mul_contraction_adjoin (t : Triple m → ℝ) (z : Node h → Triple m → ℝ) :
    ((unif (Triple m → Bool)).ex fun y => (∑ c, t c * sgn (y c)) * H.close.contraction (adjoin (fun c => sgn (y c)) z))
      = H.close.contraction (adjoin t z) := by
  have orthonormal (c c' : Triple m) :
      ((unif (Triple m → Bool)).ex fun y => sgn (y c) * sgn (y c')) = if c = c' then 1 else 0 := by
    split_ifs with same
    · simp [same]
    · simpa [signs_zero] using signs_uncorrelated (fun _ : Triple m => 0) same
  have reproduces (c') : ((unif (Triple m → Bool)).ex fun y => (∑ c, t c * sgn (y c)) * sgn (y c')) = t c' := by
    simp [sum_mul, mul_assoc, Law.ex_sum, Law.ex_const_mul, orthonormal]
  simp only [contraction_adjoin, ← mul_div_assoc, mul_sum, ← mul_assoc, Law.ex_div_const, Law.ex_sum, Law.ex_mul_const,
    reproduces]

end PlantedClique.Pca.HardNetwork.OpenNetwork
