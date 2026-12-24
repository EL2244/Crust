import SharedAccounts.SeveralHosts
import SharedAccounts.AddressPolicy
/-! Two quorums with no common honest place. No hashes. -/
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List
/-- a quorum: t distinct places below n -/
def Quor (n t : Nat) (s : List Nat) : Prop := s.Nodup ∧ (∀ i ∈ s, i < n) ∧ t ≤ s.length
/-- hp = the honest places, f = n - |hp| < t. Two quorums that share no honest place exist iff 2(t - f) <= n - f. -/
theorem split_quorums {n t : Nat} {hp : List Nat} (b : hp.Nodup) (v : ∀ i ∈ hp, i < n) (fair : n - hp.length < t) :
    (∃ s s', Quor n t s ∧ Quor n t s' ∧ ∀ i ∈ hp, i ∈ s → i ∉ s') ↔ 2 * (t - (n - hp.length)) ≤ hp.length := by
  have hl : hp.length ≤ n := by simpa using (subperm_of_subset b fun x m => mem_range.2 (v x m)).length_le
  constructor
  · rintro ⟨s, s', a, a', x⟩
    have u := honest_places a.1 b a.2.1 v
    have u' := honest_places a'.1 b a'.2.1 v
    have nd : (s.filter (· ∈ hp) ++ s'.filter (· ∈ hp)).Nodup := nodup_append.2 ⟨a.1.filter _, a'.1.filter _, fun i m j m' e => by
      subst e; exact x i (by simpa using (mem_filter.1 m).2) (mem_filter.1 m).1 (mem_filter.1 m').1⟩
    have := (subperm_of_subset nd (l₂ := hp) fun i m => (mem_append.1 m).elim (fun q => by simpa using (mem_filter.1 q).2) fun q => by simpa using (mem_filter.1 q).2).length_le
    have := a.2.2; have := a'.2.2
    simp only [length_append] at *; omega
  · intro h
    let cp := (range n).filter fun i => !decide (i ∈ hp)
    have cl : n ≤ cp.length + hp.length := by
      have e := length_eq_length_filter_add (l := range n) (fun i => decide (i ∈ hp))
      have := (subperm_of_subset (nodup_range.filter fun i => decide (i ∈ hp)) (l₂ := hp) fun i (m : i ∈ (range n).filter _) => by simpa using (mem_filter.1 m).2).length_le
      simp only [length_range] at e; show n ≤ ((range n).filter _).length + _; omega
    have q : ∀ l : List Nat, l <+ hp → t - (n - hp.length) ≤ l.length → Quor n t (cp ++ l) := fun l s g =>
      ⟨nodup_append.2 ⟨nodup_range.filter _, b.sublist s, fun i m j m' e => by subst e; simpa [s.subset m'] using (mem_filter.1 m).2⟩,
        fun i m => (mem_append.1 m).elim (fun q => mem_range.1 (mem_filter.1 q).1) fun q => v i (s.subset q), by rw [length_append]; omega⟩
    let k := t - (n - hp.length)
    refine ⟨_, _, q (hp.take k) (take_sublist ..) (by simp; omega), q (hp.drop k) (drop_sublist ..) (by simp; omega), fun i m a a' => ?_⟩
    have nc : i ∉ cp := fun w => by simpa [m] using (mem_filter.1 w).2
    exact (nodup_append.1 (by rw [take_append_drop]; exact b : (hp.take k ++ hp.drop k).Nodup)).2.2 i ((mem_append.1 a).resolve_left nc) i ((mem_append.1 a').resolve_left nc) rfl
/-- 2 of 3: one corrupt member splits the honest two; with none, or 3 of 4 with one, quorums meet -/
theorem split_quorums_ex : (∃ s s', Quor 3 2 s ∧ Quor 3 2 s' ∧ ∀ i ∈ [0, 1], i ∈ s → i ∉ s') ∧ ¬ (∃ s s', Quor 3 2 s ∧ Quor 3 2 s' ∧ ∀ i ∈ [0, 1, 2], i ∈ s → i ∉ s') ∧
    ¬ ∃ s s', Quor 4 3 s ∧ Quor 4 3 s' ∧ ∀ i ∈ [0, 1, 2], i ∈ s → i ∉ s' :=
  ⟨(split_quorums (by decide) (by decide) (by decide)).2 (by decide), fun h => absurd ((split_quorums (by decide) (by decide) (by decide)).1 h) (by decide),
    fun h => absurd ((split_quorums (by decide) (by decide) (by decide)).1 h) (by decide)⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.split_quorums
#print axioms LedgerRules.Safe.split_quorums_ex
