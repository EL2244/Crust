import DenseCNF.Lifting.Blocks
import DenseCNF.Differs
/-!
# A strategy for the binary pigeonhole principle (Theorem 11.2)

The blocks are the pigeons. A pigeon whose unmarked bits are drawn is in one of two holes, and the adversary keeps these
pairs apart. So few holes are taken that the choice of a new pair is still balanced.
-/
namespace DenseCNF.Blocks
open ProofSystems Finset Function
variable {m ℓ : ℕ}

/-- The binary digits of a hole. -/
def digits (ℓ hole : ℕ) (t : Fin ℓ) : Bool := hole.testBit t

theorem exists_digits_eq (s : Fin ℓ → Bool) : ∃ hole : Fin (2 ^ ℓ), digits ℓ hole = s :=
  ⟨⟨Nat.ofBits s, Nat.ofBits_lt_two_pow s⟩, funext fun t => Nat.testBit_ofBits_lt s t t.2⟩

theorem notIn_eq (i : Fin m) (hole : ℕ) : notIn ℓ i hole = differs (i, ·) (digits ℓ hole) := List.ofFn_eq_map.symm

theorem forall_mem_binaryPigeonhole {P : Clause (Fin m × Fin ℓ) → Prop} :
    (∀ C ∈ binaryPigeonhole m ℓ, P C) ↔ ∀ i j, i < j → ∀ hole < 2 ^ ℓ, P (notIn ℓ i hole ++ notIn ℓ j hole) := by
  simp only [binaryPigeonhole, List.forall_mem_flatMap, List.forall_mem_map]; simp

theorem not_satisfiable_binaryPigeonhole (more : 2 ^ ℓ < m) : ¬(binaryPigeonhole m ℓ).Satisfiable := by
  rintro ⟨x, holds⟩
  have apart (i j : Fin m) (lt : i < j) : curry x i ≠ curry x j := by
    obtain ⟨hole, h⟩ := exists_digits_eq (curry x j)
    have clause := forall_mem_binaryPigeonhole.1 holds i j lt hole hole.2
    rw [notIn_eq, notIn_eq, holds_differs_append, holds_differs, h] at clause
    exact fun same => clause same rfl
  exact more.not_ge (by simpa using Fintype.card_le_of_injective (curry x) fun i j => by grind)

/-- At most `4 |T ∪ D|` strings are ruled out for a new pigeon: two holes for each earlier one, and either value of the
marked bit. -/
theorem exists_taken {marked : Fin m → Fin ℓ} {T D : Finset (Fin m)} {x drawn : Fin m → Fin ℓ → Bool} {i : Fin m}
    (robust : Robust (fun T x => Set.InjOn x T) marked T x D drawn) (new : i ∉ T ∪ D) :
    ∃ taken : Finset (Fin ℓ → Bool), #taken ≤ 4 * #(T ∪ D) ∧ ∀ s ∉ taken, ∀ b,
      Robust (fun T x => Set.InjOn x T) marked T x (insert i D) (update drawn i (update s (marked i) b)) := by
  let hole (k : Fin m) (b : Bool) := if k ∈ T then x k else update (drawn k) (marked k) b
  refine ⟨((T ∪ D) ×ˢ (univ : Finset (Bool × Bool))).image fun (k, b, b') => update (hole k b) (marked i) b',
    card_image_le.trans (by rw [card_product, mul_comm]; rfl), fun s free b y old same => ?_⟩
  rw [forall_mem_insert] at same
  have earlier (k) (hk : k ∈ D) : ∀ j ≠ marked k, y k j = drawn k j := by
    simpa only [update_of_ne (ne_of_mem_of_not_mem (mem_union_right T hk) new)] using same.2 k hk
  beta_reduce
  rw [union_insert, coe_insert, Set.injOn_insert new]
  refine ⟨robust y old earlier, fun ⟨k, hk, collision⟩ => free ?_⟩
  have in_hole : hole k (y k (marked k)) = y k := by
    simp only [hole]; split_ifs with hT
    exacts [(old k hT).symm, (eq_update_iff.2 ⟨rfl, earlier k ((mem_union.1 hk).resolve_left hT)⟩).symm]
  refine mem_image.2 ⟨(k, y k (marked k), s (marked i)), mem_product.2 ⟨hk, mem_univ _⟩, ?_⟩
  exact update_eq_iff.2 ⟨rfl, fun j hj => by rw [in_hole, collision, same.1 j hj, update_self, update_of_ne hj]⟩

/-- With `n` holes, the adversary can place more than `n / 16` pigeons in distinct holes, with balance `1 / 3`. -/
theorem strategy_binaryPigeonhole (hℓ : 1 ≤ ℓ) :
    Strategy (binaryPigeonhole m ℓ) (2 ^ ℓ / 16 + 1) (1 / 3) fun T x => Set.InjOn x T where
  empty := by simp
  restrict _ _ _ apart fewer := apart.mono fewer
  safe T x apart := forall_mem_binaryPigeonhole.2 fun i j lt hole _ within => by
    simp only [List.forall_mem_append, notIn, List.forall_mem_map, List.mem_finRange, true_imp_iff] at within
    rw [notIn_eq, notIn_eq, holds_differs_append, holds_differs]
    exact fun hi hj => lt.ne (apart (within.1 ⟨0, hℓ⟩) (within.2 ⟨0, hℓ⟩) (hi.trans hj.symm))
  extend T N x marked apart disjoint room := by
    refine canDraw_of_invariant (Robust _ marked T x) (fun y old _ => ?_) fun D hD i hi new drawn robust => ?_
    · simpa using apart.congr fun i hi => (old i hi).symm
    have new' : i ∉ T ∪ D := by simp [new, disjoint_right.1 disjoint hi]
    obtain ⟨taken, few, keeps⟩ := exists_taken robust new'
    have fewer : #(insert i (T ∪ D)) ≤ #(T ∪ N) :=
      card_le_card (insert_subset (mem_union_right T hi) (union_subset_union_right hD))
    rw [card_insert_of_notMem new'] at fewer
    have total : #taken + #takenᶜ = 2 ^ ℓ := by simp
    have large : 3 * 2 ^ ℓ ≤ 4 * #takenᶜ := by omega
    have nonempty : takenᶜ.Nonempty := card_pos.1 (by have := Nat.two_pow_pos ℓ; omega)
    refine ⟨unifOn takenᶜ nonempty, balanced_of_large _ ?_, fun s hs => keeps s (by simpa [support_unifOn] using hs)⟩
    have : (3 * 2 ^ ℓ : ℝ) ≤ 4 * #takenᶜ := mod_cast large
    rw [Fintype.card_fin]; linarith

end DenseCNF.Blocks
