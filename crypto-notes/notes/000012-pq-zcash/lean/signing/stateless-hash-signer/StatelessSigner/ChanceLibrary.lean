import HashSignerSecurity.Base
/-! Chances, oracle programs, table filling, adaptive mixing. -/
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
section pr
variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']
theorem pr_card (E : Ω → Prop) : pr E = ((univ.filter E).card : ℝ) / Fintype.card Ω := by
  simp [pr, Finset.expect_eq_sum_div_card]
theorem pr_nonneg (E : Ω → Prop) : 0 ≤ pr E := by rw [pr_card]; positivity
theorem pr_le_card {E F : Ω → Prop} (h : (univ.filter E).card ≤ (univ.filter F).card) : pr E ≤ pr F := by
  rw [pr_card, pr_card]; gcongr
theorem pr_mono {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) : pr E ≤ pr F :=
  pr_le_card (card_le_card fun ω => by simpa using h ω)
theorem pr_congr {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) : pr E = pr F := by
  congr 1; funext ω; exact propext (h ω)
theorem pr_or (E F : Ω → Prop) : pr (fun ω => E ω ∨ F ω) ≤ pr E + pr F := by
  simp only [pr]; rw [← expect_add_distrib]
  apply expect_le_expect; intro ω _
  by_cases a : E ω <;> by_cases b : F ω <;> simp [a, b]
theorem pr_exists {ι : Type} [Fintype ι] (E : ι → Ω → Prop) : pr (fun ω => ∃ i, E i ω) ≤ ∑ i, pr (E i) := by
  simp only [pr]; rw [← expect_sum_comm]
  apply expect_le_expect; intro ω _
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    refine le_trans ?_ (single_le_sum (f := fun i => if E i ω then (1:ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) (mem_univ i))
    simp [hi]
  · exact sum_nonneg fun i _ => by split_ifs <;> norm_num
theorem pr_equiv (e : Ω ≃ Ω') (E : Ω' → Prop) : pr (fun ω => E (e ω)) = pr E := by
  simp only [pr]; exact Fintype.expect_equiv e _ _ fun _ => by congr
theorem pr_inj (Φ : Ω → Ω) (h : Function.Injective Φ) (E : Ω → Prop) : pr (fun ω => E (Φ ω)) = pr E :=
  pr_equiv (Equiv.ofBijective Φ (Finite.injective_iff_bijective.1 h)) E
theorem pr_prod (E : Ω × Ω' → Prop) : pr E = 𝔼 a, pr fun b => E (a, b) := by
  simp only [pr]; rw [← univ_product_univ, expect_product]
theorem pr_fst [Nonempty Ω'] (E : Ω → Prop) : pr (fun x : Ω × Ω' => E x.1) = pr E := by
  rw [pr_prod]; simp only [pr]; congr 1; funext a; exact expect_const univ_nonempty (if E a then (1:ℝ) else 0)
theorem pr_snd [Nonempty Ω] (E : Ω' → Prop) : pr (fun x : Ω × Ω' => E x.2) = pr E := by
  rw [pr_prod]; exact expect_const univ_nonempty (pr E)
theorem pr_le_injOn {E F : Ω → Prop} (Φ Ψ : Ω → Ω) (h : ∀ ω, E ω → F (Φ ω) ∧ Ψ (Φ ω) = ω) :
    pr E ≤ pr F := by
  apply pr_le_card
  apply card_le_card_of_injOn Φ
  · intro ω hω; simp at hω ⊢; exact (h ω hω).1
  · intro a ha b hb hab; simp at ha hb
    rw [← (h a ha).2, hab, (h b hb).2]
end pr

/-- Adaptive mixing: taking some cells from a second uniform table, at places that can be read off
the result, leaves the law uniform. -/
theorem pr_mix {C ι κ V : Type} [Fintype C] [Fintype ι] [Fintype κ] [Fintype V] [Nonempty V]
    (f : C → (ι → V) → ι → Option κ) (m : C → (ι → V) → (κ → V) → ι → V)
    (hm : ∀ c s x i, m c s x i = (f c (m c s x) i).elim (s i) x)
    (hf : ∀ c s i j k, f c s i = some k → f c s j = some k → i = j) (E : C → (ι → V) → Prop) :
    pr (fun ω : (C × (ι → V)) × (κ → V) => E ω.1.1 (m ω.1.1 ω.1.2 ω.2)) =
      pr (fun ω : C × (ι → V) => E ω.1 ω.2) := by
  rw [← pr_fst (Ω' := κ → V) (fun ω : C × (ι → V) => E ω.1 ω.2)]
  refine pr_inj (fun ω : (C × (ι → V)) × (κ → V) => ((ω.1.1, m ω.1.1 ω.1.2 ω.2), fun k =>
    if h : ∃ i, f ω.1.1 (m ω.1.1 ω.1.2 ω.2) i = some k then ω.1.2 h.choose else ω.2 k)) ?_
    (fun x => E x.1.1 x.1.2)
  rintro ⟨⟨c, s⟩, x⟩ ⟨⟨c', s'⟩, x'⟩ h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨⟨rfl, h1⟩, h2⟩ := h
  have e := fun i => (hm c s x i).symm.trans ((congrFun h1 i).trans (hm c s' x' i))
  rw [← h1] at h2 e
  refine ⟨⟨rfl, funext fun i => ?_⟩, funext fun k => ?_⟩
  · cases hi : f c (m c s x) i with
    | none => simpa [hi] using e i
    | some k =>
      have hk : ∃ i, f c (m c s x) i = some k := ⟨i, hi⟩
      have := congrFun h2 k
      simp only [dite_eq_left hk] at this
      rwa [hf _ _ _ _ _ hk.choose_spec hi] at this
  · by_cases hk : ∃ i, f c (m c s x) i = some k
    · obtain ⟨i, hi⟩ := hk; simpa [hi] using e i
    · simpa only [dite_eq_right hk] using congrFun h2 k

theorem asked_cons {Q A : Type} {θ : List (Q × A)} {q q' : Q} {a : A} :
    asked ((q', a) :: θ) q ↔ q = q' ∨ asked θ q := by
  simp only [asked, List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro ⟨b, ⟨h, _⟩ | h⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, h⟩
  · rintro (h | ⟨b, h⟩)
    · exact ⟨a, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨b, Or.inr h⟩
theorem run_congr {Q A : Type} (adv : List (Q × A) → Q) (f g : Q → A) (n : ℕ)
    (h : ∀ q, asked (run adv (fun _ => f) n) q → g q = f q) :
    run adv (fun _ => g) n = run adv (fun _ => f) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run] at h ⊢
    rw [ih fun q hq => h q (asked_cons.2 (Or.inr hq)), h _ (asked_cons.2 (Or.inl rfl))]

/-- A classical adaptive program with one oracle. -/
inductive Prog (Q A α : Type)
  | ret (a : α) | ask (q : Q) (k : A → Prog Q A α)
namespace Prog
variable {Q A α : Type}
def eval (o : Q → A) : Prog Q A α → α
  | ret a => a | ask q k => (k (o q)).eval o
def qs (o : Q → A) : Prog Q A α → List Q
  | ret _ => [] | ask q k => q :: (k (o q)).qs o
end Prog

section fill
variable {ι Q A : Type}
/-- Fill a table in the order of a list; each entry is an oracle answer or a local value. -/
noncomputable def fill (st : (ι → A) → ι → Q ⊕ A) : List ι → (ι → A) → Prog Q A (ι → A)
  | [], W => .ret W
  | i :: l, W => match st W i with
    | .inl q => .ask q fun a => fill st l (Function.update W i a)
    | .inr a => fill st l (Function.update W i a)

theorem fill_spec (st : (ι → A) → ι → Q ⊕ A) (o : Q → A) (r : ι → ℕ)
    (dep : ∀ W W' i, (∀ j, r j < r i → W j = W' j) → st W i = st W' i)
    (l : List ι) (hn : l.Nodup) (hs : l.Pairwise fun i j => r i ≤ r j) (W : ι → A) :
    (∀ j, j ∉ l → (fill st l W).eval o j = W j) ∧
    (∀ i ∈ l, (fill st l W).eval o i = (st ((fill st l W).eval o) i).elim o id) ∧
    (fill st l W).qs o = l.filterMap fun i => (st ((fill st l W).eval o) i).getLeft? := by
  induction l generalizing W with
  | nil => simp [fill, Prog.eval, Prog.qs]
  | cons i l ih =>
    rw [List.nodup_cons] at hn; rw [List.pairwise_cons] at hs
    obtain ⟨a, b, c⟩ := ih hn.2 hs.2 (Function.update W i ((st W i).elim o id))
    have e1 : (fill st (i :: l) W).eval o = (fill st l (Function.update W i ((st W i).elim o id))).eval o := by
      rw [fill]; cases st W i <;> rfl
    have e2 : (fill st (i :: l) W).qs o = (st W i).getLeft?.toList ++
        (fill st l (Function.update W i ((st W i).elim o id))).qs o := by
      rw [fill]; cases st W i <;> rfl
    rw [e2, e1]
    have e3 : st ((fill st l (Function.update W i ((st W i).elim o id))).eval o) i = st W i := by
      apply dep; intro j hj
      rw [a j fun h => by have := hs.1 j h; omega, Function.update_of_ne (by rintro rfl; omega)]
    refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
    · simp only [List.mem_cons, not_or] at hj
      rw [a j hj.2, Function.update_of_ne hj.1]
    · rcases List.mem_cons.1 hj with rfl | hj
      · rw [e3, a j hn.1, Function.update_self]
      · exact b j hj
    · rw [List.filterMap_cons, e3, ← c]; cases st W i <;> rfl

/-- All elements, by rising rank. -/
noncomputable def ord [Fintype ι] (r : ι → ℕ) : List ι :=
  (univ : Finset ι).toList.mergeSort fun i j => decide (r i ≤ r j)
theorem ord_nodup [Fintype ι] (r : ι → ℕ) : (ord r).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (nodup_toList _)
theorem ord_mem [Fintype ι] (r : ι → ℕ) (i : ι) : i ∈ ord r := by simp [ord]
theorem ord_length [Fintype ι] (r : ι → ℕ) : (ord r).length = Fintype.card ι := by simp [ord]
theorem ord_sorted [Fintype ι] (r : ι → ℕ) : (ord r).Pairwise fun i j => r i ≤ r j := by
  have := List.pairwise_mergeSort (le := fun i j => decide (r i ≤ r j))
    (by intro a b c; simp only [decide_eq_true_eq]; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (univ : Finset ι).toList
  simpa [ord] using this
end fill
end HashSigs.MarkingChances
