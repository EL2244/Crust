import SatTimeSpace.HidingTheInput.Constructions
import SatTimeSpace.HidingTheInput.Restriction.UnionBound
import SatTimeSpace.HidingTheInput.Restriction.Family
/-!
# The restriction lemma for a machine

A segment with a given first configuration is a decision tree. So Lemma 8.1, in the form
`exists_seed`, gives one function h for which all segments read few hidden bits.
-/
namespace SatTimeSpace.Hiding
open Complexity (DecisionTree)
open HiddenBits (queries)
open Finset

variable {σ : Type} (addr : σ → ℕ) (step : σ → Bool → σ)

/-- The decision tree of `t` steps from the configuration `C`. -/
def unroll : ℕ → σ → DecisionTree ℕ σ
  | 0, C => .leaf C
  | t + 1, C => .query (addr C) fun b => unroll t (step C b)

theorem depth_unroll (t : ℕ) (C : σ) : (unroll addr step t C).depth = t := by
  induction t generalizing C <;> simp [unroll, DecisionTree.depth, *]

/-- The blocks that `countingStep` lists are distinct, and the tree reads their hidden bits. -/
theorem listed_are_read (hidden X : ℕ → Bool) (u S t : ℕ) (z : σ × List ℕ) (distinct : z.2.Nodup) :
    ((countingStep addr step hidden u S X)^[t] z).2.Nodup ∧
      ∀ i ∈ ((countingStep addr step hidden u S X)^[t] z).2, i ∈ z.2 ∨
        ∃ q ∈ queries (unroll addr step t z.1) fun q => hidden q && X (q / 2 ^ u),
          hidden q = true ∧ q / 2 ^ u = i := by
  induction t generalizing z with
  | zero => exact ⟨distinct, fun _ => .inl⟩
  | succ t ih =>
    by_cases full : S ≤ z.2.length
    · have stays : countingStep addr step hidden u S X z = z := ite_eq_left full
      rw [Function.iterate_fixed stays]
      exact ⟨distinct, fun _ => .inl⟩
    rw [Function.iterate_succ_apply]
    obtain ⟨l, first, distinct, new⟩ : ∃ l : List ℕ, countingStep addr step hidden u S X z =
        (step z.1 (hidden (addr z.1) && X (addr z.1 / 2 ^ u)), l) ∧ l.Nodup ∧
        ∀ i ∈ l, i ∈ z.2 ∨ hidden (addr z.1) = true ∧ addr z.1 / 2 ^ u = i := by
      refine ⟨(countingStep addr step hidden u S X z).2, ?_⟩
      clear ih
      unfold countingStep
      generalize addr z.1 / 2 ^ u = block
      grind
    rw [first]
    refine (ih _ distinct).imp_right fun rest i mem => ?_
    rcases rest i mem with early | ⟨q, read, later⟩
    · exact (new i early).imp_right fun now => ⟨_, List.mem_cons_self, now⟩
    · exact .inr ⟨q, List.mem_cons_of_mem _ read, later⟩

/-- Blocks are at least four times as long as segments. So S given positions are hidden with
probability at most 1/r^S, where r is the length of a segment, as for an independent family. -/
theorem rarely_hides (x r : ℕ) {S : ℕ} (P : Finset ℕ) (size : #P = S) :
    letI Seed := Fin S → ZMod (2 ^ (S * x + (r + 5)))
    Nat.card {a : Seed //
      ∀ q ∈ P, isHidden (List.ofFn fun k => (a k).val) (S * x) (r + 5) x q = true} * (2 ^ r) ^ S ≤
      Nat.card Seed := by
  simp only [isHidden, hiddenPosition, HiddenBits.horner, decide_eq_true_eq]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  generalize hiders : @filter (Fin S → ZMod (2 ^ (S * x + (r + 5)))) _ (_) univ = A
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, mem⟩
  · simp
  subst hiders
  have hides := (mem_filter.1 mem).2
  have distinct : #(P.image (· / 2 ^ (r + 5))) = S := by
    refine (card_image_of_injOn fun p hp q hq (same : p / _ = q / _) => ?_).trans size
    rw [← Nat.div_add_mod p (2 ^ (r + 5)), (hides p hp).2, same, ← (hides q hq).2, Nat.div_add_mod]
  have few := HiddenBits.card_in_windows (S := S) (M := 2 ^ (S * x + (r + 5))) (len := 2 ^ (S * x))
    (X := 2 ^ x) (pow_mul' 2 S x).ge (fun i => (HiddenBits.value a₀ i).val / 2 ^ (S * x)) _
    (forall_mem_image.2 fun q hq => (hides q hq).1) distinct.le
  rw [distinct, mul_comm, Nat.mul_le_mul_left_iff (by positivity)] at few
  calc _ ≤ (4 * 2 ^ (S * x)) ^ S * (2 ^ r) ^ S := by
        refine Nat.mul_le_mul_right _ ((card_le_card fun a mem => ?_).trans few)
        exact mem_filter.2 ⟨mem_univ _, forall_mem_image.2 fun q hq =>
          ((mem_filter.1 mem).2 q hq).2.symm.trans (hides q hq).2⟩
    _ = (2 ^ (S * x + (r + 2))) ^ S := by rw [← mul_pow]; congr 1; ring
    _ ≤ (2 ^ (S * x + (r + 5))) ^ S := by gcongr <;> decide
    _ = _ := by simp

/-- **Lemma 8.1 for segments.** There is a function h in the family such that, for every X, a run of
2^r steps from any of 2^S configurations reads fewer than S hidden bits. -/
theorem segments_read_little (starts : List σ) (x r S : ℕ) (large : 9 ≤ S)
    (few : starts.length ≤ 2 ^ S) :
    ∃ h : List ℕ, h.length = S ∧ (∀ a ∈ h, a < 2 ^ (S * x + (r + 5))) ∧
      ∀ X : ℕ → Bool, ∀ C ∈ starts,
        ((countingStep addr step (isHidden h (S * x) (r + 5) x) (r + 5) S X)^[2 ^ r]
          (C, [])).2.length < S := by
  obtain ⟨a, good⟩ := HiddenBits.exists_seed _ (trees := starts.map (unroll addr step (2 ^ r))) large
    (by simpa using few) (by simp [depth_unroll]) (rarely_hides x r)
  refine ⟨List.ofFn fun k => (a k).val, by simp, by simp [List.mem_ofFn, ZMod.val_lt],
    fun X C start => ?_⟩
  generalize isHidden _ _ _ _ = hidden at good ⊢
  obtain ⟨distinct, read⟩ := listed_are_read addr step hidden X (r + 5) S (2 ^ r) (C, []) .nil
  let Z q := hidden q && X (q / 2 ^ (r + 5))
  let found := {q ∈ (queries (unroll addr step (2 ^ r) C) Z).toFinset | hidden q = true}
  rw [← List.toFinset_card_of_nodup distinct]
  calc _ ≤ #(found.image (· / 2 ^ (r + 5))) :=
        card_le_card fun i mem => by simpa [found, and_assoc] using read i (List.mem_toFinset.1 mem)
    _ ≤ #found := card_image_le
    _ < S := good Z (by simp +contextual [Z]) _ (List.mem_map_of_mem start) _
        (by simp +contextual [found])

end SatTimeSpace.Hiding
