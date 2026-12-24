import EvaluationWithoutOT.Learner.Looking
import EvaluationWithoutOT.Learner.Record

/-! # Eve computes her record with few queries -/

namespace EvaluationWithoutOT

variable {Addr Req Ans Obs Msg : Type} {plan : Plan Msg Obs} {s t n : ℕ}

/-- If each observation can be made with a few requests, then Eve computes her record with a few queries. She is given
the public keys `g` of the keys that are known from the start. -/
theorem exists_eve (S : ℕ → Service Addr Req Ans) (known : Finset Key) (g : Key → ℕ) {c : ℕ}
    (observe : Header → Status → (Addr → ℕ) → Obs) (bounded : plan.Bounded s t n)
    (h : ∀ H st, H.κ ≤ s → st.Few (t * n * (t + 1)) → Observable (S H.κ) st.known c (observe H st)) :
    ∃ see : (Query Req → Answer Ans) → List Mark → Sight Obs,
      (∀ l, l.length ≤ t →
        Queryable (cheap S (s + c)) ((t * n + 1) * (t * n * (c + 3))) fun O => record plan (see O) l) ∧
      ∀ O, (∀ k ∈ known, O (.gen k) = g k) → (∀ κ ≤ s, CollisionFree S O κ) → ∀ l, l.length ≤ t →
        record plan (see (oracle S O)) l = record plan (look S known observe O) l := by
  -- She can look with any list of marks that her plan may produce.
  have looks (M : List Mark) : ∃ f, Queryable (cheap S (s + c)) (t * n * (c + 3)) f ∧
      (SmallMarks s t (t * n) M → ∀ O, (∀ k ∈ known, O (.gen k) = g k) → (∀ κ ≤ s, CollisionFree S O κ) →
        f (oracle S O) = look S known observe O M) := by
    by_cases hM : SmallMarks s t (t * n) M
    · obtain ⟨short, small⟩ := hM
      obtain ⟨f, few, correct⟩ := exists_look S known g observe small fun H st small few =>
        h H st small (Few.of_le few (Nat.mul_le_mul_right _ short))
      exact ⟨f, few.of_le (Nat.mul_le_mul_right _ short), fun _ => correct⟩
    · exact ⟨_, .const (look S known observe (fun _ => 0) []), (absurd · hM)⟩
  choose f few correct using looks
  -- Her record is made of few such sights, and depends on no others.
  refine ⟨fun O M => f M O, fun l le => ((bounded.queryable l).through fun M _ => few M).of_le
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.mul_le_mul_right _ le))), fun O given free l le => ?_⟩
  obtain ⟨short, small⟩ := (bounded.marks (look S known observe O) l).mono (Nat.mul_le_mul_right _ le)
  exact record_congr fun M early =>
    correct M ⟨early.length_le.trans short, fun m hm => small m (early.subset hm)⟩ O given free

end EvaluationWithoutOT
