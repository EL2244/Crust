import OneKey.Ratio.PathLemma

/-!
# A composition of partly known permutations

How likely is a composition of uniform permutations, of which some entries are known, to contain given pairs? We add the
pairs one at a time. Given the paths of the earlier pairs, the permutations are again uniform extensions of known entries,
and the path lemma applies with those paths deleted.
-/

namespace OneKey
open Equiv Finset

variable {X : Type} {r : ℕ}

/-- The composition of the first `t` permutations. -/
def upTo (π : Fin r → Perm X) : ℕ → Perm X
  | 0 => 1
  | t + 1 => (if h : t < r then π ⟨t, h⟩ else 1) * upTo π t

theorem upTo_succ (π : Fin r → Perm X) {t : ℕ} (lt : t < r) : upTo π (t + 1) = π ⟨t, lt⟩ * upTo π t := by
  rw [upTo, dite_eq_left lt]

theorem upTo_congr {r' t : ℕ} {π : Fin r → Perm X} {π' : Fin r' → Perm X} (le : t ≤ r) (le' : t ≤ r')
    (same : ∀ s (lt : s < t), π ⟨s, by omega⟩ = π' ⟨s, by omega⟩) : upTo π t = upTo π' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [upTo_succ π le, upTo_succ π' le', same t (by omega), ih (by omega) (by omega) fun s lt => same s (by omega)]

/-- Each permutation contains the known edges of its layer. -/
def Extends (π : Fin r → Perm X) (A : ℕ → Finset (X × X)) : Prop := ∀ i, Contains (π i) (A i)

variable [Fintype X] [DecidableEq X] {A G : ℕ → Finset (X × X)} {E : Finset (X × X)}

omit [DecidableEq X] in
private theorem pr_and_apply (i : Fin r) (F : (Fin r → Perm X) → Prop) (Q : Perm X → Prop)
    (others : ∀ π a, F (Function.update π i a) ↔ F π) :
    ((unif (Fin r → Perm X)).pr fun π => F π ∧ Q (π i)) = (unif (Fin r → Perm X)).pr F * (unif (Perm X)).pr Q := by
  classical
  rw [unif_pi, Law.pr_pi_update _ i, Law.pr_eq _ F, ← Law.ex_mul_const]
  refine Law.ex_congr _ fun π => ?_
  by_cases h : F π <;> simp [others, h]

/-- `walk` is the distribution of the path from `x`, given the known edges. -/
theorem pr_extends_and_upTo (hG : ∀ t < r, IsPartialPerm (G t)) (x : X) {t : ℕ} (le : t ≤ r) (v : X) :
    ((unif (Fin r → Perm X)).pr fun π => Extends π G ∧ upTo π t x = v) =
      (unif (Fin r → Perm X)).pr (Extends · G) * walk G x t v := by
  induction t generalizing v with
  | zero => by_cases eq : v = x <;> simp [upTo, walk, eq, eq_comm (a := x)]
  | succ t ih =>
    rw [Law.pr_eq_sum_fiber _ _ fun π => upTo π t x, walk, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    let F (π : Fin r → Perm X) := (∀ j ≠ ⟨t, le⟩, Contains (π j) (G j)) ∧ upTo π t x = u
    have others (π a) : F (Function.update π ⟨t, le⟩ a) ↔ F π := by
      refine and_congr (forall₂_congr fun j ne => by rw [Function.update_of_ne ne]) ?_
      rw [upTo_congr (π := Function.update π ⟨t, le⟩ a) (π' := π) (by omega) (by omega) fun s lt =>
        Function.update_of_ne (Fin.ne_of_val_ne lt.ne) _ _]
    have split (π) : Extends π G ∧ upTo π t x = u ↔ F π ∧ Contains (π ⟨t, le⟩) (G t) :=
      ⟨fun h => ⟨⟨fun j _ => h.1 j, h.2⟩, h.1 _⟩, fun h =>
        ⟨fun j => if eq : j = ⟨t, le⟩ then eq ▸ h.2 else h.1.1 j eq, h.1.2⟩⟩
    rw [← mul_assoc, ← ih (by omega), Law.pr_congr _ split, pr_and_apply _ F (Contains · (G t)) others, mul_assoc,
      ← pr_contains_and (hG t le), ← pr_and_apply _ F _ others]
    refine Law.pr_congr _ fun π => ?_
    rw [← and_assoc (a := F π), ← split, upTo_succ π le, Perm.mul_apply]
    exact ⟨by rintro ⟨rfl, a, b⟩; exact ⟨⟨a, rfl⟩, b⟩, by rintro ⟨⟨a, rfl⟩, b⟩; exact ⟨rfl, a, b⟩⟩

/-- The known edges, together with the paths from the inputs of `E`. -/
private def reveal (A : ℕ → Finset (X × X)) (E : Finset (X × X)) (π : Fin r → Perm X) (t : ℕ) : Finset (X × X) :=
  A t ∪ (inputs E).image fun x => (upTo π t x, upTo π (t + 1) x)

omit [Fintype X] in
private theorem extends_reveal {π : Fin r → Perm X} (h : Extends π A) : Extends π (reveal A E π) := fun i =>
  contains_union.2 ⟨h i, forall_mem_image.2 fun x _ => by rw [upTo_succ π i.2]; rfl⟩

omit [Fintype X] in
/-- To reveal the same paths as `π₀` is to contain them. -/
private theorem reveal_eq_iff {π₀ : Fin r → Perm X} (hE : Contains (upTo π₀ r) E) (π : Fin r → Perm X) :
    ((fun i : Fin r => reveal A E π i) = fun i : Fin r => reveal A E π₀ i) ∧ Extends π A ∧ Contains (upTo π r) E ↔
      Extends π (reveal A E π₀) := by
  refine ⟨fun ⟨eq, h, _⟩ i => (congrFun eq i : reveal A E π i = reveal A E π₀ i) ▸ extends_reveal h i, fun h => ?_⟩
  have same (x : X) (hx : x ∈ inputs E) (t : ℕ) (le : t ≤ r) : upTo π t x = upTo π₀ t x := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [upTo_succ π le, Perm.mul_apply, ih (by omega)]
      exact h ⟨t, le⟩ (upTo π₀ t x, upTo π₀ (t + 1) x) (mem_union_right _ (mem_image_of_mem _ hx))
  refine ⟨funext fun i => congrArg (A i ∪ ·) (image_congr fun x hx => ?_), fun i => (contains_union.1 (h i)).1,
    fun e he => (same _ (mem_image_of_mem _ he) r le_rfl).trans (hE e he)⟩
  exact Prod.ext (same x hx i i.2.le) (same x hx (i + 1) i.2)

/-- One more pair. -/
private theorem pr_one_more (half : ∀ t < r, 2 * (#E + #(A t)) ≤ Fintype.card X) {x y : X} (hx : x ∉ inputs E)
    (hy : y ∉ outputs E) :
    (1 - joinCost A r x y) * ((unif (Fin r → Perm X)).pr fun π => Extends π A ∧ Contains (upTo π r) E) ≤
      (Fintype.card X - #E) *
        (unif (Fin r → Perm X)).pr fun π => (Extends π A ∧ Contains (upTo π r) E) ∧ upTo π r x = y := by
  rw [Law.pr_eq_sum_fiber _ _ fun π (i : Fin r) => reveal A E π i,
    Law.pr_eq_sum_fiber _ (fun π => _ ∧ upTo π r x = y) fun π (i : Fin r) => reveal A E π i, mul_sum, mul_sum]
  refine sum_le_sum fun paths _ => ?_
  by_cases possible : ∃ π : Fin r → Perm X,
    (fun i : Fin r => reveal A E π i) = paths ∧ Extends π A ∧ Contains (upTo π r) E
  swap
  · rw [Law.pr_eq_zero _ fun π h => possible ⟨π, h⟩, Law.pr_eq_zero _ fun π h => possible ⟨π, h.1, h.2.1⟩, mul_zero, mul_zero]
  obtain ⟨π₀, rfl, hA, hE⟩ := possible
  have deleted : Deleted (reveal A E π₀) A (fun t => (inputs E).image (upTo π₀ t)) r #E :=
    { whole := fun t lt => (extends_reveal hA ⟨t, lt⟩).isPartialPerm
      rest := fun t lt => (hA ⟨t, lt⟩).isPartialPerm
      half := fun t lt => by
        have : #(reveal A E π₀ t) ≤ #(A t) + #E :=
          (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans card_image_le) _)
        have := half t lt
        omega
      card := fun t _ => (card_image_of_injective _ (upTo π₀ t).injective).trans hE.isPartialPerm.card_inputs
      closed := fun t _ => forall_mem_image.2 fun x hx =>
        ⟨upTo π₀ (t + 1) x, mem_image_of_mem _ hx, mem_union_right _ (mem_image.2 ⟨x, hx, rfl⟩)⟩
      other := fun t _ e he off => (mem_union.1 he).resolve_right fun on =>
        off (mem_image.2 ((mem_image.1 on).imp fun x h => ⟨h.1, congrArg Prod.fst h.2⟩)) }
  have bound := path_lemma deleted (x := x) (y := y) (by simpa [upTo] using hx) fun mem =>
    (mem_image.1 mem).elim fun x h => hy (h.2 ▸ hE.apply_mem_outputs.2 h.1)
  rw [Law.pr_congr _ (reveal_eq_iff hE), Law.pr_congr _ fun π => and_assoc.symm.trans (and_congr_left' (reveal_eq_iff hE π)),
    pr_extends_and_upTo deleted.whole x le_rfl]
  exact (mul_le_mul_of_nonneg_right bound (Law.pr_nonneg _ _)).trans_eq (by ring)

/-- The composition contains `E` nearly as often as a uniform permutation does. The costs of the pairs add up. -/
theorem pr_composition_contains (hE : IsPartialPerm E) (half : ∀ t < r, 2 * (#E + #(A t)) ≤ Fintype.card X) :
    (1 - ∑ e ∈ E, joinCost A r e.1 e.2) * (unif (Fin r → Perm X)).pr (Extends · A) ≤
      (Fintype.card X).descFactorial #E * (unif (Fin r → Perm X)).pr fun π => Extends π A ∧ Contains (upTo π r) E := by
  induction E using Finset.induction_on with
  | empty => simp [Contains]
  | insert e E new ih =>
    obtain ⟨x, y⟩ := e
    rw [card_insert_of_notMem new] at half ⊢
    have hE' := hE.mono (subset_insert _ E)
    have half' (t : ℕ) (lt : t < r) : 2 * (#E + #(A t)) ≤ Fintype.card X := le_trans (by omega) (half t lt)
    have step := pr_one_more half' (x := x) (y := y)
      (fun mem => (mem_inputs.1 mem).elim fun v hv => new (hE.output_eq (mem_insert_of_mem hv) (mem_insert_self _ E) ▸ hv))
      (fun mem => (mem_outputs.1 mem).elim fun u hu => new (hE.input_eq (mem_insert_of_mem hu) (mem_insert_self _ E) ▸ hu))
    simp only [contains_insert, ← and_assoc]
    rw [sum_insert new, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hE'.card_le]
    have combine {c S p p₁ p₂ d M : ℝ} (hc : 0 ≤ c) (hS : 0 ≤ S) (hp : 0 ≤ p) (hp₂ : 0 ≤ p₂) (hd : 0 ≤ d) (hM : 0 ≤ M)
        (old : (1 - S) * p ≤ d * p₁) (step : (1 - c) * p₁ ≤ M * p₂) : (1 - (c + S)) * p ≤ M * d * p₂ := by
      obtain big | small := le_total 1 c
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hp).trans (by positivity)
      · linarith [mul_le_mul_of_nonneg_left old (sub_nonneg.2 small), mul_le_mul_of_nonneg_left step hd,
          mul_nonneg (mul_nonneg hc hS) hp]
    exact combine (joinCost_nonneg ..) (sum_nonneg fun _ _ => joinCost_nonneg ..) (Law.pr_nonneg _ _) (Law.pr_nonneg _ _)
      (Nat.cast_nonneg _) (sub_nonneg.2 (Nat.cast_le.2 hE'.card_le)) (ih hE' half') step

end OneKey
