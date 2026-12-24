import DepthHierarchy.UpperBound.ShortArguments
import DepthHierarchy.Formulas.Ordering
/-!
# Resolution refutes the ordering principle quickly (Lemma 11.3(a))

The points are eliminated one at a time. If the point `i` is below `b`, then so is any point below `i`.
-/
namespace DepthHierarchy.Upper
open ProofSystems LK
variable {m : ℕ}

/-- Resolution on the clauses of `OP m`. -/
def resolution (m : ℕ) : System (OP.Var m) where
  clauses := Set.range (OP.lit m)
  Allowed φ := ∃ l, φ = .lit l
  allowed_lit l := ⟨l, rfl⟩
  allowed_neg := by rintro _ ⟨l, rfl⟩; exact ⟨_, Formula.neg_lit l⟩
  breadth := m + 2
  two_le := by omega

/-- Some point that is not among the first `i` precedes `b`. -/
def preceded (i : Fin (m + 1)) (b : Fin m) : Line (OP.Var m) :=
  ((List.finRange m).filter fun a => i.val ≤ a.val).map fun a => .lit (.precedes a b, true)

theorem mem_preceded {i : Fin (m + 1)} {b φ} : φ ∈ preceded i b ↔ ∃ a : Fin m, i.val ≤ a.val ∧ .lit (.precedes a b, true) = φ := by
  simp [preceded]

theorem fits_preceded (i : Fin (m + 1)) (b) : Fits (resolution m) (preceded i b) :=
  .literals ((List.length_filter_le _ _).trans (by simp [resolution])) _

theorem eliminate_point {H} (i : Fin m) (known : ∀ b, preceded i.castSucc b ∈ H) (b : Fin m) :
    Short (resolution m) H (preceded i.succ b) 4 := by
  -- Some point `a ≥ i` precedes `b`, and there is nothing to do unless `a = i`.
  refine .cutAll (fits_preceded _ _) (.earlier (known b)) fun φ hφ => ?_
  obtain ⟨a, ha, rfl⟩ := mem_preceded.1 hφ
  obtain rfl | later : a = i ∨ i < a := by rw [Fin.val_castSucc] at ha; omega
  · -- Some point `c ≥ a` precedes `a`. It is not `a` itself, and it precedes `b`.
    refine .cutAll (fits_preceded _ _) (.earlier (known a)) fun ψ hψ => ?_
    obtain ⟨c, hc, rfl⟩ := mem_preceded.1 hψ
    obtain rfl | later : c = a ∨ a < c := by rw [Fin.val_castSucc] at hc; omega
    · exact .clause ⟨.irreflexive c, rfl⟩ (by simp [OP.lit])
    · exact .clause ⟨.transitive c a b, rfl⟩ (by simp [OP.lit, Fin.forall_fin_succ, mem_preceded, later])
  · exact .excludedMiddle (.precedes a b, true) (.tail _ (mem_preceded.2 ⟨a, later, rfl⟩)) (by simp)

/-- **Lemma 11.3(a).** -/
theorem ordering_outline (hm : 0 < m) : HasOutline (OP m) (Depth 0) ((m + 3) ^ 16) := by
  have few : m < (resolution m).breadth := by simp [resolution]
  have start : ∀ b, Short (resolution m) ∅ (preceded 0 b ++ []) 6 := fun b =>
    .splitCases (e := 0) (aux := .aux b) (ℓ := fun a => (.precedes a b, true)) few (fun piece => ⟨.notMinimal b piece, rfl⟩)
      fun a => .excludedMiddle (.precedes a b, true) (by simp [mem_preceded]) (.head _)
  have none : Short (resolution m) ∅ (preceded (Fin.last m) ⟨0, hm⟩ ++ []) 8 :=
    .rounds preceded few (by simp only [Fintype.card_fin]; nlinarith) fits_preceded start
      (fun i _ _ known b => (eliminate_point i known b).succ.succ.weaken (by simp)) _
  refine ⟨resolution m, rfl, ?_, (none.weaken fun φ hφ => ?_).proves.mono (le_of_eq (pow_mul (m + 3) 2 8).symm)⟩
  · rintro _ ⟨l, rfl⟩
    exact ⟨.lit l, (Formula.size_lit l).trans_le (Nat.pow_pos (by omega))⟩
  · obtain ⟨a, ha, -⟩ := mem_preceded.1 (List.append_nil _ ▸ hφ)
    exact absurd a.isLt (not_lt.2 ha)

end DepthHierarchy.Upper
