import Vrf.Vole.Proof.Hide.Spots
import Vrf.Vole.Proof.CompleteTrees
/-! # The correlated trees, explained -/
noncomputable section
namespace Vrf.Vole
open Classical Common Finset Function Gadget
variable {Z : Type} {V : Z → Type} (g : (z : Z) → V z)

section One
variable {H : Type} (T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H)) (δ : Bits H)
/-- The first t + 1 turns of an index, and the sum of the first k siblings. -/
def pre {n : ℕ} (j : Idx n) (t : Fin n) : Idx t := fun k => j (k.castLE (Nat.succ_le_succ t.2.le))
def firstSum {n : ℕ} (o : Fin n → Bits H) (k : ℕ) : Bits H := ∑ t with t.val < k, o t
theorem firstSum_init {n k : ℕ} (o : Fin (n + 1) → Bits H) (h : k ≤ n) : firstSum (Fin.init o) k = firstSum o k := by
  simp [firstSum, sum_filter, Fin.sum_univ_castSucc, Fin.init, h]
theorem firstSum_last {n : ℕ} (o : Fin (n + 1) → Bits H) : firstSum o (n + 1) = firstSum o n + o (Fin.last n) := by
  simp [firstSum, sum_filter, Fin.sum_univ_castSucc, Nat.lt_succ_of_lt]
theorem smul_flip (b : F2) (x s : Bits H) : x + (b + 1) • s + (b + 1) • s = x ∧ x + (b + 1) • s + b • s = s + x := by
  refine ⟨by rw [add_assoc, add_self2, add_zero], ?_⟩
  rw [add_smul, one_smul, show x + (b • s + s) + b • s = s + x + (b • s + b • s) by abel, add_self2, add_zero]
theorem reveal_explained (n : ℕ) (j : Idx n) (o : Fin (n + 1) → Bits H)
    (h : ∀ t : Fin n, val g (T t (pre j t) (δ + firstSum o (t + 1))) = o t.succ + (j t.succ + 1) • (δ + firstSum o (t + 1))) :
    val g (revealTree T (o 0 + (j 0 + 1) • δ) δ n j) = (o, δ + firstSum o (n + 1)) ∧
    ∀ z, called g (revealTree T (o 0 + (j 0 + 1) • δ) δ n j) z ↔ ∃ t : Fin n, called g (T t (pre j t) (δ + firstSum o (t + 1))) z := by
  induction n with
  | zero =>
    refine ⟨Prod.ext (funext fun t => ?_) ?_, by simp [revealTree]⟩
    · rw [Fin.fin_one_eq_zero t]; exact (smul_flip ..).1
    · exact (smul_flip ..).2.trans (by simp [firstSum])
  | succ n ih =>
    obtain ⟨e, c⟩ := ih (Fin.init j) (Fin.init o) fun t => by
      rw [firstSum_init o (by omega)]; exact h t.castSucc
    have l := h (Fin.last n)
    change val g (T n (Fin.init j) (δ + firstSum o (n + 1))) = o (Fin.last _) + (j (Fin.last _) + 1) • (δ + firstSum o (n + 1)) at l
    change val g (revealTree T (o 0 + (j 0 + 1) • δ) δ n (Fin.init j)) = _ at e
    rw [firstSum_init o le_rfl] at e
    refine ⟨?_, fun z => ?_⟩
    · simp only [revealTree, val_bind, e, l, val_pure, (smul_flip ..).1, (smul_flip ..).2, Fin.snoc_init_self]
      rw [firstSum_last o, add_assoc δ]
    · have c := c z
      change called g (revealTree T (o 0 + (j 0 + 1) • δ) δ n (Fin.init j)) z ↔ _ at c
      simp only [revealTree, called_bind, e, c, called_pure, or_false]
      rw [Fin.exists_fin_succ']
      refine or_congr (exists_congr fun t => ?_) Iff.rfl
      rw [firstSum_init o (by omega)]; rfl
variable {T} {A : Z → Prop}
theorem only_growTree (h : ∀ n p s, Only A (T n p s)) (a) : ∀ n, Only A (growTree T a δ n)
  | 0 => trivial
  | n + 1 => only_bind (only_growTree h a n) fun _ => only_bind (only_all fun _ => only_ite (fun _ => trivial) fun _ => h ..) fun _ => trivial
theorem only_regrowTree : ∀ n (j : Idx n) (o), (∀ (t : Fin n) p s, p ≠ pre j t → Only A (T t p s)) → Only A (regrowTree T n j o)
  | 0, _, _, _ => trivial
  | n + 1, j, _, h => only_bind (only_bind (only_regrowTree n _ _ fun t => h t.castSucc) fun _ => only_bind (only_all fun p =>
      only_ite (fun _ => trivial) fun e => h (Fin.last n) p _ fun e' => e (congrArg some e')) fun _ => trivial) fun _ => trivial
variable {I : Type} {ok : Z → Prop} {uses : Z → Set I}
theorem spots_revealTree (a) : ∀ n (j : Idx n) (C : ℕ → Set I), (∀ (t : Fin n) s, Spots ok uses (T t (pre j t) s) (C t)) →
    (∀ t t', t ≠ t' → Disjoint (C t) (C t')) → Spots ok uses (revealTree T a δ n j) (⋃ t < n, C t)
  | 0, _, _, _, _ => trivial
  | n + 1, j, C, h, d => by
    refine (spots_bind (spots_revealTree a n (Fin.init j) C (fun t => h t.castSucc) d) (fun y => spots_map _ (h (Fin.last n) y.2)) ?_).mono ?_
    · simp only [Set.disjoint_iUnion_left]; exact fun t ht => d _ _ ht.ne
    · exact Set.union_subset (Set.biUnion_subset_biUnion_left fun t (ht : t < n) => Nat.lt_succ_of_lt ht)
        (Set.subset_biUnion_of_mem (u := C) (Nat.lt_succ_self n))
theorem spots_regrowTree (C : (t : ℕ) → Idx t → Set I) (d : ∀ x y : Σ t, Idx t, x ≠ y → Disjoint (C x.1 x.2) (C y.1 y.2)) :
    ∀ n (j : Idx n) (o), (∀ (t : Fin n) p s, Spots ok uses (T t p s) (C t p)) →
      Spots ok uses (regrowTree T n j o) (⋃ t < n, ⋃ p, C t p)
  | 0, _, _, _ => trivial
  | n + 1, j, o, h => by
    refine spots_map _ ((spots_bind (spots_regrowTree C d n _ _ fun t => h t.castSucc) (fun x => spots_map _ (spots_all (C := C n)
      (fun p => ?_) fun p q e => d ⟨n, p⟩ ⟨n, q⟩ (by simpa using e))) ?_).mono ?_)
    · split
      · trivial
      · exact h (Fin.last n) ..
    · simp only [Set.disjoint_iUnion_left, Set.disjoint_iUnion_right]
      exact fun q t ht p => d ⟨t, p⟩ ⟨n, q⟩ fun e => ht.ne (congrArg Sigma.fst e)
    · exact Set.union_subset (Set.biUnion_subset_biUnion_left fun t (ht : t < n) => Nat.lt_succ_of_lt ht)
        (Set.subset_biUnion_of_mem (u := fun t => ⋃ p, C t p) (Nat.lt_succ_self n))
end One

variable (G : Gadget) {Head : Type} [Fintype Head]
theorem leanHidden_bijective (δ : Bits Head) (c : G.Chal) : Bijective (leanHidden G δ c) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun o o' e => ?_, ?_⟩
  · have : ∀ i k (t : Fin (G.n i + 1)), t.val = k → o ⟨i, t⟩ = o' ⟨i, t⟩ := fun i k => by
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro t ht
        cases t using Fin.cases with
        | zero => exact add_right_cancel (congrFun (congrArg Prod.fst e) i)
        | succ t =>
          have s : above G o i (t + 1) = above G o' i (t + 1) :=
            sum_congr rfl fun t' h' => ih _ (by simp at h' ht; omega) t' rfl
          have := congrFun (congrArg Prod.snd e) ⟨i, t⟩
          simp only [leanHidden, s] at this
          exact add_right_cancel this
    exact funext fun p => this p.1 _ p.2 rfl
  · simp [Gadget.Pos, Gadget.Inner, sum_add_distrib, pow_add, mul_comm]
theorem leanOpens : LeanOpens := by
  intro G Head Tail Pad Com Z Salt V _ _ _ _ _ dm ln T δ c
  refine ⟨leanHidden_bijective G δ c, fun g σ o => ?_⟩
  intro Y h a s'
  have e (i) := (reveal_explained g (T σ i) δ _ (part c i) (fun t => o ⟨i, t⟩) fun t => h ⟨i, t⟩).1
  change ∀ i, val g (revealTree (T σ i) (a i) δ _ (part c i)) = _ at e
  refine ⟨by simp [Y, leanTrees, e], ⟨_, by simp only [Y, leanTrees, val_map, val_allD]; rfl, fun i j hj => ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · have := val_regrowTree g (T σ i) (a i) δ _ _ _ hj
    rw [e] at this
    simpa [s', Y, leanTrees] using this.symm
  · have := val_revealTree g (T σ i) (a i) δ _ (part c i)
    rw [e] at this
    simp only [s', Y, leanTrees, val_allD]; exact this.symm
  · simpa [s', Y, leanTrees] using sum_growTree g (T σ i) (a i) δ _
end Vrf.Vole
