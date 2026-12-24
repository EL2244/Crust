import QuantumLubyRackoff.FiveRounds.Forests
import QuantumLubyRackoff.FiveRounds.Rigid

/-! # Few answers allow a rematching

This is Lemma 11.3 for fixed outer functions. A new entry `e` joins a rigid forest `J`. A rematching has to link its word
`c e` to some old entry `k`, and then `c e` is determined by `k` and `σ k`. This alone would leave `#J ^ 2` values of `c e`.
But the moved edges form a subforest whose leaves are at `e`, at `k` and at the exceptional entries, and that leaves few
choices of `σ k`. -/

namespace QuantumLubyRackoff.Five
open Equiv Finset
variable {E G : Type} [DecidableEq E] [AddCommGroup G] [DecidableEq G] {a c r d : E → G} {J Q : Finset E} {e e₀ : E}
  {σ τ : Perm E}

/-- The entries with a false link that is an accident: it does not come from a neighboring edge at each end (11.5). Only the
input of the new entry `e₀` matters here. -/
def exceptional (a c r d : E → G) (e₀ : E) (J : Finset E) : Finset E :=
  {i ∈ J | ∃ i' ∈ insert e₀ (J.erase i), ∃ i'' ∈ J, ¬(r i' = r i ∧ d i'' = d i) ∧ a i' + c i'' = a i + c i}

/-- Equation (11.6): the new partners of any other entry are its neighbors. -/
theorem Rematching.neighbors (re : Rematching a c (insert e J) σ τ) (same : ∀ i, σ i = i ↔ τ i = i) (ha : a e = a e₀)
    (hr : r e = r e₀) {i : E} (hi : i ∈ J) (old : τ i ≠ e) (ordinary : i ∉ exceptional a c r d e₀ J) :
    r (σ i) = r i ∧ d (τ i) = d i := by
  by_contra accident
  have moved : σ i ≠ i := fun fixed => accident (by simp [fixed, (same i).1 fixed])
  have hτ : τ i ∈ J := (mem_insert.1 (perm_mem re.right (mem_insert_of_mem hi))).resolve_left old
  refine ordinary (mem_filter.2 ⟨hi, ?_⟩)
  rcases mem_insert.1 (perm_mem re.left (mem_insert_of_mem hi)) with new | hσ
  · exact ⟨e₀, mem_insert_self _ _, τ i, hτ, by rwa [← hr, ← new], by rw [← ha, ← new, re.links]⟩
  · exact ⟨σ i, mem_insert_of_mem (mem_erase.2 ⟨moved, hσ⟩), τ i, hτ, accident, re.links i⟩

variable [Finite E]

/-- If all entries outside `Q` are matched with neighbors, then the moved edges have their leaves at `Q` and at the new
entry, and these are also the only places to which `σ` can send an entry of `Q`. -/
theorem Rematching.moved (re : Rematching a c (insert e J) σ τ) (same : ∀ i, σ i = i ↔ τ i = i)
    (neighbors : ∀ i ∈ J, i ∉ Q → τ i ≠ e ∧ r (σ i) = r i ∧ d (τ i) = d i) :
    LeavesIn r (insert (r e) (Q.image r)) {i ∈ J | σ i ≠ i} ∧ LeavesIn d (Q.image d) {i ∈ J | σ i ≠ i} ∧
      ∀ k ∈ Q, r (σ k) ∈ insert (r e) (Q.image r) := by
  have stays (i : E) (out : r i ∉ insert (r e) (Q.image r)) : r (σ i) = r i := by
    by_cases hi : i ∈ insert e J
    · exact (neighbors i ((mem_insert.1 hi).resolve_left fun new => out (by simp [new]))
        fun hQ => out (mem_insert_of_mem (mem_image_of_mem r hQ))).2.1
    · rw [re.left i hi]
  refine ⟨fun i hi out => ?_, fun i hi out => ?_, fun k hk => ?_⟩
  · obtain ⟨hi, moved⟩ := mem_filter.1 hi
    have hσ : σ i ∈ J := (mem_insert.1 (perm_mem re.left (mem_insert_of_mem hi))).resolve_left
      fun new => out (by rw [← stays i out, new]; exact mem_insert_self _ _)
    exact ⟨σ i, mem_filter.2 ⟨hσ, σ.injective.ne moved⟩, moved, stays i out⟩
  · obtain ⟨hi, moved⟩ := mem_filter.1 hi
    obtain ⟨old, -, neighbor⟩ := neighbors i hi fun hQ => out (mem_image_of_mem d hQ)
    have hτ : τ i ∈ J := (mem_insert.1 (perm_mem re.right (mem_insert_of_mem hi))).resolve_left old
    have moved : τ i ≠ i := mt (same i).2 moved
    exact ⟨τ i, mem_filter.2 ⟨hτ, mt (same _).1 (τ.injective.ne moved)⟩, moved, neighbor⟩
  · -- At any other vertex `σ` permutes the edges among themselves, so there is no room for `σ k`.
    by_contra out
    apply σ.perm_symm_on_of_perm_on_finite (p := (r · ∉ insert (r e) (Q.image r))) (fun i out => by rwa [stays i out]) out
    rw [symm_apply_apply]
    exact mem_insert_of_mem (mem_image_of_mem r hk)

/-- For a given input, at most 3 m (λ + 1) values of `c e` destroy rigidity without a collision, where λ of the m old entries
are exceptional. -/
theorem few_rematchings (rigid : Rigid a c J) (forest : Acyclic r d J) (e₀ : E) :
    ∃ C : Finset G, #C ≤ #J * (3 * (#(exceptional a c r d e₀ J) + 1)) ∧
      ∀ e, a e = a e₀ → r e = r e₀ → a e ∉ J.image a → c e ∉ J.image c → c e ∉ C → Rigid a c (insert e J) := by
  choose! C contains few complete using fun k (hk : k ∈ J) => forest.exists_few_edges
    (Q := insert k (exceptional a c r d e₀ J)) (insert_subset hk (filter_subset _ _)) (insert_nonempty _ _) (r e₀)
  refine ⟨J.biUnion fun k => (insert e₀ ((C k).erase k)).image fun j => a k + c k - a j,
    card_biUnion_le_card_mul _ _ _ fun k hk => ?_, fun e ha hr fresh_a fresh_c unlisted => ?_⟩
  · refine card_image_le.trans ((card_insert_le _ _).trans ?_)
    rw [card_erase_add_one (contains k hk (mem_insert_self _ _))]
    exact (few k hk).trans (Nat.mul_le_mul_left 3 (card_insert_le _ _))
  have new : e ∉ J := fun he => fresh_a (mem_image_of_mem a he)
  have distinct {f : E → G} (h : Set.InjOn f J) (fresh : f e ∉ J.image f) : Set.InjOn f (insert e J : Finset E) := by
    rw [coe_insert]
    exact (Set.injOn_insert new).2 ⟨h, by simpa using fresh⟩
  refine ⟨distinct rigid.left fresh_a, distinct rigid.right fresh_c, fun {σ τ} re => ?_⟩
  have same := re.fixes_iff (distinct rigid.left fresh_a) (distinct rigid.right fresh_c)
  -- It is enough to show that the new entry is not moved, because `J` is rigid.
  suffices fixed : τ e = e by
    have outside (i : E) (hi : i ∉ J) : τ i = i := if h : i = e then h ▸ fixed else re.right i (by simp [h, hi])
    exact rigid.unique ⟨fun i hi => (same i).2 (outside i hi), outside, re.links⟩
  by_contra e_moved
  obtain ⟨k, linked⟩ := τ.surjective e
  have k_moved : τ k ≠ k := fun fixed => e_moved (by rw [← linked, fixed, fixed])
  have hk : k ∈ J := (mem_insert.1 (not_not.1 (mt (re.right k) k_moved))).resolve_left fun h => k_moved (linked.trans h.symm)
  obtain ⟨left, right, lands⟩ := re.moved (r := r) (d := d) (Q := insert k (exceptional a c r d e₀ J)) same fun i hi out =>
    have old : τ i ≠ e := fun h => out (τ.injective (h.trans linked.symm) ▸ mem_insert_self _ _)
    ⟨old, re.neighbors same ha hr hi old fun h => out (mem_insert_of_mem h)⟩
  -- Equation (11.4).
  have value : a k + c k - a (σ k) = c e := by rw [← re.links k, linked, add_sub_cancel_left]
  refine unlisted (mem_biUnion.2 ⟨k, hk, mem_image.2 ?_⟩)
  rcases mem_insert.1 (perm_mem re.left (mem_insert_of_mem hk)) with hσ | hσ
  · exact ⟨e₀, mem_insert_self _ _, by rw [← value, hσ, ha]⟩
  · have moved : σ k ≠ k := mt (same k).1 k_moved
    rw [hr] at left lands
    exact ⟨σ k, mem_insert_of_mem (mem_erase.2 ⟨moved, complete k hk _ (filter_subset _ _) left right _
      (mem_filter.2 ⟨hσ, σ.injective.ne moved⟩) (lands k (mem_insert_self _ _))⟩), value⟩

end QuantumLubyRackoff.Five
