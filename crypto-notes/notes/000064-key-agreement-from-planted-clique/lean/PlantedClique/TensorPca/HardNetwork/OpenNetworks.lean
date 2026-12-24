import Shared.Probability.Basic

/-!
# Networks with one open leg

Such a network has an odd number of nodes. Its first and second legs form one cycle, and its third legs are matched
except for that of the root, which stays open. So its contraction is a vector, the *partial contraction*.

The paper sums over all these networks. We keep to those whose matching joins a fixed half of the nodes to the other
half. They are fewer only by an exponential factor, and they are easier to count.
-/

noncomputable section

namespace PlantedClique.Pca.HardNetwork

open Equiv Finset

/-- The root, which is `none`, and `h` nodes on each side of the matching. -/
abbrev Node (h : ℕ) := Option (Fin h ⊕ Fin h)

/-- The second leg of `u` is joined to the first leg of `next u`. The third leg of the right node `p` is joined to that
of the left node `mate p`. -/
@[ext] structure OpenNetwork (h : ℕ) where
  /-- The next node on the cycle. -/
  next : Perm (Node h)
  /-- The matching. -/
  mate : Perm (Fin h)
  cycle : ∀ u w, next.SameCycle u w

namespace OpenNetwork

variable {h : ℕ}

/-! ## There are many networks -/

instance : Finite (OpenNetwork h) :=
  .of_injective (fun H => (H.next, H.mate)) fun _ _ same => OpenNetwork.ext_iff.2 (Prod.ext_iff.1 same)

instance : Fintype (OpenNetwork h) := .ofFinite _

theorem card_node (h : ℕ) : Fintype.card (Node h) = 2 * h + 1 := by simp [two_mul]

instance : Nonempty (OpenNetwork h) :=
  have ⟨next, cycle, _⟩ := (univ : Finset (Node h)).exists_cycleOn
  ⟨next, 1, fun u w => cycle.2 (mem_univ u) (mem_univ w)⟩

/-- There are at least `(2 h)! h!` networks, since there are `(2 h)!` cycles through all nodes. -/
theorem factorial_le_card (pos : 0 < h) : (2 * h).factorial * h.factorial ≤ Fintype.card (OpenNetwork h) := by
  have through {σ : Perm (Node h)} (long : σ.cycleType = {2 * h + 1}) (u w : Node h) : σ.SameCycle u w :=
    have all : σ.support = univ := eq_univ_of_card _ (by simp [← σ.sum_cycleType, long, two_mul])
    have moves (u : Node h) : σ u ≠ u := Perm.mem_support.1 (all ▸ mem_univ u)
    (Perm.card_cycleType_eq_one.1 (by simp [long])).sameCycle (moves u) (moves w)
  calc _ = Fintype.card ({σ : Perm (Node h) // σ.cycleType = {2 * h + 1}} × Perm (Fin h)) := by
        rw [Fintype.card_prod, Fintype.card_subtype, Perm.card_of_cycleType_singleton (by omega) (card_node h).ge]
        simp [Fintype.card_perm, two_mul]
    _ ≤ _ := Fintype.card_le_of_injective (fun (σ, mate) => ⟨σ, mate, through σ.2⟩) fun _ _ same => by grind

/-! ## Edges -/

/-- An edge of the cycle is named by the node that it enters, and an edge of the matching by its left end. -/
abbrev Edge (h : ℕ) := Node h ⊕ Fin h

variable (H : OpenNetwork h) {X Ω : Type}

/-- The two ends of an edge. -/
def ends : Edge h → Node h × Node h
  | .inl u => (u, H.next.symm u)
  | .inr p => (some (.inl p), some (.inr (H.mate.symm p)))

/-- What each node passes on to the next reaches all of them. -/
theorem cycle_induction {P : Node h → Prop} {u : Node h} (start : P u) (step : ∀ w, P w → P (H.next w)) (w : Node h) :
    P w := by
  obtain ⟨j, rfl⟩ := (H.cycle u w).exists_nat_pow_eq
  exact Function.Iterate.rec P start step j

/-- A network is connected: if two nodes have different colors, then so do the two ends of some edge. -/
theorem exists_cut_edge (S : Node h → Ω) {u w : Node h} (differ : S u ≠ S w) :
    ∃ e, S (H.ends e).1 ≠ S (H.ends e).2 := by
  by_contra! uncut
  have step (x : Node h) : S (H.next x) = S x := by simpa [ends] using uncut (.inl (H.next x))
  exact differ (H.cycle_induction (P := (S · = S w)) rfl (fun x => (step x).trans) u)

/-- The entry that is selected at the node `u` by the indices `i` on the edges and `x` on the open leg. -/
def entry (i : Edge h → X) (x : X) (u : Node h) : Fin 3 → X :=
  ![i (.inl u), i (.inl (H.next u)), u.elim x fun p => i (.inr (p.elim id H.mate))]

theorem comp_entry (f : X → Ω) (i : Edge h → X) (x : X) (u : Node h) :
    (fun d => f (H.entry i x u d)) = H.entry (fun e => f (i e)) (f x) u := by
  funext d
  fin_cases d <;> cases u <;> rfl

/-! ## The partial contraction -/

variable [Fintype X]

/-- The partial contraction, with the tensor `z u` on the node `u`. It is not normalized. -/
def contract (z : Node h → (Fin 3 → X) → ℝ) (x : X) : ℝ := ∑ i : Edge h → X, ∏ u, z u (H.entry i x u)

theorem contract_const_mul (t : ℝ) (z : Node h → (Fin 3 → X) → ℝ) (x : X) :
    H.contract (fun u c => t * z u c) x = t ^ (2 * h + 1) * H.contract z x := by
  simp only [contract, prod_mul_distrib, prod_const, card_univ, card_node, mul_sum]

/-- The contraction is linear in each tensor. -/
theorem contract_sum [Fintype Ω] (z : Node h → Ω → (Fin 3 → X) → ℝ) (x : X) :
    H.contract (fun u c => ∑ b, z u b c) x = ∑ S : Node h → Ω, H.contract (fun u => z u (S u)) x := by
  simp only [contract, Fintype.prod_sum]
  exact sum_comm

theorem abs_contract_le {z z' : Node h → (Fin 3 → X) → ℝ} (le : ∀ u c, |z u c| ≤ z' u c) (x : X) :
    |H.contract z x| ≤ H.contract z' x := by
  grw [contract, abs_sum_le_sum_abs]
  simp only [contract, abs_prod]
  gcongr
  exact le _ _

/-- Independent tensors may be replaced by their means. -/
theorem ex_contract (μ : Law Ω) (z : Node h → Ω → (Fin 3 → X) → ℝ) (x : X) :
    ((μ.iid (Node h)).ex fun ω => H.contract (fun u => z u (ω u)) x) = H.contract (fun u c => μ.ex (z u · c)) x := by
  simp only [contract, Law.ex_sum]
  exact sum_congr rfl fun i _ => Law.ex_pi_prod _ fun u ω => z u ω (H.entry i x u)

/-- A product of two contractions is one contraction, over pairs of indices. -/
theorem contract_mul_contract (z z' : Node h → (Fin 3 → X) → ℝ) (x : X × X) : H.contract z x.1 * H.contract z' x.2
    = H.contract (fun u c => z u (fun d => (c d).1) * z' u fun d => (c d).2) x := by
  rw [contract, contract, sum_mul_sum, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (arrowProdEquivProdArrow _ _ _) _ _ fun i => ?_).symm
  simp only [comp_entry, prod_mul_distrib]
  rfl

/-- If each tensor is the cube of a vector, then each edge contributes an inner product. -/
theorem contract_cubes (f : Node h → X → ℝ) (x : X) :
    H.contract (fun u c => ∏ d, f u (c d)) x = f none x * ∏ e, f (H.ends e).1 ⬝ᵥ f (H.ends e).2 := by
  simp only [dotProduct]
  rw [Fintype.prod_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have first : ∏ u, f u (H.entry i x u 0) = ∏ u, f u (i (.inl u)) := rfl
  have second : ∏ u, f u (H.entry i x u 1) = ∏ u, f (H.next.symm u) (i (.inl u)) :=
    Fintype.prod_equiv H.next _ _ fun u => by rw [Equiv.symm_apply_apply]; rfl
  have third : ∏ u, f u (H.entry i x u 2)
      = f none x * ((∏ p, f (some (.inl p)) (i (.inr p))) * ∏ p, f (some (.inr (H.mate.symm p))) (i (.inr p))) := by
    rw [Fintype.prod_option, Fintype.prod_sum_type]
    exact congrArg _ (congrArg _ (Fintype.prod_equiv H.mate _ _ fun p => by rw [Equiv.symm_apply_apply]; rfl))
  simp only [Fin.prod_univ_three, prod_mul_distrib, first, second, third, Fintype.prod_sum_type, ends]
  ring

/-! ## Different networks share few terms -/

omit [Fintype X] in
/-- In every network, the entries determine the indices in the same way. -/
theorem eq_of_entry_eq {H H' : OpenNetwork h} {i i' : Edge h → X} {x : X}
    (same : ∀ u, H.entry i x u = H'.entry i' x u) : i = i' :=
  funext (Sum.rec (fun u => congrFun (same u) 0) fun p => congrFun (same (some (.inl p))) 2)

/-- Two different networks share at most one in `m` of their terms, where `m` is the number of indices. For a common
term has the same index on two particular edges. -/
theorem card_common_terms_le [DecidableEq X] {H H' : OpenNetwork h} (differ : H ≠ H') (x : X) :
    #{i : Edge h → X | ∀ u, H.entry i x u = H'.entry i x u} * Fintype.card X ≤ Fintype.card (Edge h → X) := by
  obtain ⟨e, e', distinct, equal⟩ : ∃ e e' : Edge h, e ≠ e' ∧
      ∀ i : Edge h → X, (∀ u, H.entry i x u = H'.entry i x u) → i e = i e' := by
    rw [Ne, OpenNetwork.ext_iff, not_and_or, Equiv.ext_iff, Equiv.ext_iff, not_forall, not_forall] at differ
    obtain ⟨u, differ⟩ | ⟨p, differ⟩ := differ
    · exact ⟨_, _, Sum.inl_injective.ne differ, fun i same => congrFun (same u) 1⟩
    · exact ⟨_, _, Sum.inr_injective.ne differ, fun i same => congrFun (same (some (.inr p))) 2⟩
  -- So it is determined by its indices on the edges other than the second of these.
  rw [Fintype.card_congr (funSplitAt e' X), Fintype.card_prod, mul_comm]
  gcongr
  refine card_le_card_of_injOn (fun i a => i a.1) (fun _ _ => mem_univ _) fun i common j common' same => ?_
  have same (a : Edge h) (other : a ≠ e') : i a = j a := congrFun same ⟨a, other⟩
  have common := equal i (by simpa using common)
  have common' := equal j (by simpa using common')
  grind

end OpenNetwork

end PlantedClique.Pca.HardNetwork
