-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldExpectationTools
/-! Readers and the learner, over an abstract finite space. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors.CellLearner
variable {X Y M S : Type}

def tabf (f : X → Y) (A : Finset X) : X → Option Y := fun x => if x ∈ A then some (f x) else none
lemma tabf_none {f : X → Y} {A : Finset X} {x : X} : tabf f A x = none ↔ x ∉ A := by
  simp [tabf]
lemma tabf_some {f : X → Y} {A : Finset X} {x : X} {y : Y} :
    tabf f A x = some y ↔ x ∈ A ∧ f x = y := by
  simp [tabf]
lemma tabf_congr {f g : X → Y} {A : Finset X} (h : ∀ x ∈ A, g x = f x) : tabf g A = tabf f A := by
  funext x; simp only [tabf]; split_ifs with hx
  · rw [h x hx]
  · rfl

section tree
variable {α : Type}
/-- run a tree by Query -/
def qL : Q X Y α → (α → Late X Y M S) → Late X Y M S
  | .ret a, k => k a
  | .ask x k', k => .query x fun y => qL (k' y) k
lemma qL_calls {b : ℕ} {k : α → Late X Y M S} (hk : ∀ r, (k r).Calls b) :
    ∀ {t : Q X Y α} {a : ℕ}, t.Depth a → (qL t k).Calls (a + b)
  | .ret _, _, _ => (hk _).mono (by omega)
  | .ask _ _, _, h => ⟨by have := h.1; omega, fun y =>
      (qL_calls hk (h.2 y)).mono (by have := h.1; omega)⟩
lemma qL_plain {k : α → Late X Y M S} (hk : ∀ r, (k r).Plain) : ∀ t : Q X Y α, (qL t k).Plain
  | .ret _ => hk _
  | .ask _ k' => fun y => qL_plain hk (k' y)
lemma qE_plain : ∀ (t : Q X Y α) {k : List (X × Y) → Early X Y M S}, (∀ r, (k r).Plain) →
    (qE t k).Plain
  | .ret _, _, hk => hk _
  | .ask _ k', _, hk => fun y => qE_plain (k' y) fun _ => hk _

/-- answer from the table c where it is defined -/
def cache (c : X → Option Y) : Q X Y α → Q X Y α
  | .ret a => .ret a
  | .ask x k => match c x with
    | some y => cache c (k y)
    | none => .ask x fun y => cache c (k y)
lemma cache_run (c : X → Option Y) (f : X → Y) : ∀ t : Q X Y α, (cache c t).run f = t.run (over c f)
  | .ret _ => rfl
  | .ask x k => by
      unfold cache
      split
      · rename_i y hy
        simp [Q.run, over, hy, cache_run c f (k y)]
      · rename_i hy
        simp [Q.run, over, hy, cache_run c f (k (f x))]
lemma cache_depth (c : X → Option Y) : ∀ {t : Q X Y α} {a : ℕ}, t.Depth a → (cache c t).Depth a
  | .ret _, _, _ => trivial
  | .ask x k, a, h => by
      unfold cache
      split
      · exact (cache_depth c (h.2 _)).mono (by omega)
      · exact ⟨h.1, fun y => cache_depth c (h.2 y)⟩

def rd (nx : (X → Option Y) → Option X) : ℕ → (X → Option Y) → Q X Y (X → Option Y)
  | 0, tb => .ret tb
  | n + 1, tb => match nx tb with
    | none => rd nx n tb
    | some x => .ask x fun y => rd nx n (Function.update tb x (some y))
def stepS (nx : (X → Option Y) → Option X) (f : X → Y) (A : Finset X) : Finset X :=
  match nx (tabf f A) with
  | none => A
  | some x => insert x A
lemma rd_depth (nx : (X → Option Y) → Option X) : ∀ n tb, (rd nx n tb).Depth n
  | 0, _ => trivial
  | n + 1, tb => by
      unfold rd
      split
      · exact (rd_depth nx n tb).mono (by omega)
      · exact ⟨by omega, fun y => rd_depth nx n _⟩
lemma rd_run (nx : (X → Option Y) → Option X) (f : X → Y) : ∀ n A,
    (rd nx n (tabf f A)).run f = tabf f ((stepS nx f)^[n] A)
  | 0, _ => rfl
  | n + 1, A => by
      rw [Function.iterate_succ_apply, ← rd_run nx f n, rd, stepS]
      split
      · rfl
      · rename_i x _
        have : Function.update (tabf f A) x (some (f x)) = tabf f (insert x A) := by
          funext z
          by_cases hz : z = x
          · subst hz; simp [tabf]
          · simp [tabf, hz]
        simp only [Q.run, this]
lemma stepS_sub (nx : (X → Option Y) → Option X) (f : X → Y) (A : Finset X) : A ⊆ stepS nx f A := by
  unfold stepS; split
  · exact Subset.refl _
  · exact subset_insert _ _
end tree

section abs
variable {Ω β : Type} (f : Ω → X → Y) (I : Ω → β)

def Stop (A : Ω → Finset X) : Prop :=
  ∀ ω ω', I ω' = I ω → (∀ x ∈ A ω, f ω' x = f ω x) → A ω' = A ω
def Readable (A : Ω → Finset X) (n : ℕ) : Prop :=
  ∃ t : β → Q X Y (X → Option Y), (∀ i, (t i).Depth n) ∧ ∀ ω, (t (I ω)).run (f ω) = tabf (f ω) (A ω)
def Cons (i : β) (tb : X → Option Y) (ω : Ω) : Prop := I ω = i ∧ ∀ x y, tb x = some y → f ω x = y
def It (nx : β → (X → Option Y) → Option X) (A : Ω → Finset X) (n : ℕ) (ω : Ω) : Finset X :=
  (stepS (nx (I ω)) (f ω))^[n] (A ω)

variable {f I}
lemma It_succ (nx A n ω) : It f I nx A (n + 1) ω = stepS (nx (I ω)) (f ω) (It f I nx A n ω) :=
  Function.iterate_succ_apply' ..
lemma Readable.it {A a} (h : Readable f I A a) (nx n) : Readable f I (It f I nx A n) (a + n) := by
  obtain ⟨t, h1, h2⟩ := h
  exact ⟨fun i => (t i).bind (rd (nx i) n), fun i => Q.Depth.bind (rd_depth _ n) (h1 i),
    fun ω => by rw [Q.run_bind, h2, rd_run]; rfl⟩
lemma Stop.it {A} (h : Stop f I A) (nx) : ∀ n, Stop f I (It f I nx A n)
  | 0 => h
  | n + 1 => fun ω ω' h1 h2 => by
      rw [It_succ] at h2
      have h3 := fun x hx => h2 x (stepS_sub _ _ _ hx)
      have h4 := Stop.it h nx n ω ω' h1 h3
      simp only [It_succ, stepS, h1, h4, tabf_congr h3]
lemma It_sub (nx A ω) : ∀ n, A ω ⊆ It f I nx A n ω
  | 0 => Subset.refl _
  | n + 1 => by rw [It_succ]; exact (It_sub nx A ω n).trans (stepS_sub _ _ _)
lemma cons_iff {A : Finset X} {ω ω' : Ω} :
    Cons f I (I ω) (tabf (f ω) A) ω' ↔ I ω' = I ω ∧ ∀ x ∈ A, f ω' x = f ω x :=
  ⟨fun h => ⟨h.1, fun x hx => h.2 x _ (tabf_some.2 ⟨hx, rfl⟩)⟩,
   fun h => ⟨h.1, fun x _ hy => (h.2 x (tabf_some.1 hy).1).trans (tabf_some.1 hy).2⟩⟩
lemma Stop.cls {A} (h : Stop f I A) {ω ω' : Ω} :
    (I ω', tabf (f ω') (A ω')) = (I ω, tabf (f ω) (A ω)) ↔ Cons f I (I ω) (tabf (f ω) (A ω)) ω' := by
  constructor
  · intro e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact ⟨e1, fun x y hy => (tabf_some.1 (e2 ▸ hy)).2⟩
  · intro c
    obtain ⟨c1, c2⟩ := cons_iff.1 c
    rw [c1, h ω ω' c1 c2, tabf_congr c2]

def pickX (p : X → Prop) : Option X := if h : ∃ x, p x then some h.choose else none
lemma pickX_some {p : X → Prop} {x} (h : pickX p = some x) : p x := by
  unfold pickX at h; split_ifs at h with h'
  exact Option.some.inj h ▸ h'.choose_spec
lemma pickX_none {p : X → Prop} : pickX p = none ↔ ∀ x, ¬ p x := by
  unfold pickX; split_ifs with h' <;> simpa using h'

/-- A chain of sets, each fixed by I and the values on the one before, can be read. -/
theorem chain_read (L : ℕ → Ω → Finset X) (n T : ℕ) (h0 : ∀ ω ω', I ω' = I ω → L 0 ω' = L 0 ω)
    (hs : ∀ j < n, ∀ ω ω', I ω' = I ω → (∀ x ∈ L j ω, f ω' x = f ω x) → L (j + 1) ω' = L (j + 1) ω)
    (hm : ∀ j ≤ n, ∀ ω, L j ω ⊆ L n ω) (hT : ∀ ω, (L n ω).card ≤ T) :
    Stop f I (L n) ∧ Readable f I (L n) T := by
  let nx : β → (X → Option Y) → Option X := fun i tb =>
    pickX fun x => tb x = none ∧ ∀ ω', Cons f I i tb ω' → x ∈ L n ω'
  have key : ∀ ω r, It f I nx (fun _ => ∅) r ω ⊆ L n ω ∧
      (L n ω ⊆ It f I nx (fun _ => ∅) r ω ∨ r ≤ (It f I nx (fun _ => ∅) r ω).card) := by
    intro ω r
    induction r with
    | zero => exact ⟨empty_subset _, Or.inr (Nat.zero_le _)⟩
    | succ r ih =>
      rw [It_succ]
      set A := It f I nx (fun _ => ∅) r ω
      unfold stepS
      split
      · rename_i hn
        refine ⟨ih.1, Or.inl ?_⟩
        have hn := pickX_none.1 hn
        have cl : ∀ j ≤ n, (∀ ω', Cons f I (I ω) (tabf (f ω) A) ω' → L j ω' = L j ω) → L j ω ⊆ A :=
          fun j hj H x hx => by
            by_contra hA
            exact hn x ⟨tabf_none.2 hA, fun ω' c => hm j hj ω' (H ω' c ▸ hx)⟩
        have : ∀ j ≤ n, L j ω ⊆ A := by
          intro j
          induction j with
          | zero => exact fun hj => cl 0 hj fun ω' c => h0 _ _ c.1
          | succ j ihj => exact fun hj => cl _ hj fun ω' c => hs j hj _ _ c.1 fun x hx =>
              (cons_iff.1 c).2 x (ihj (by omega) hx)
        exact this n le_rfl
      · rename_i x hx
        obtain ⟨h1, h2⟩ := pickX_some hx
        refine ⟨insert_subset (h2 ω (cons_iff.2 ⟨rfl, fun _ _ => rfl⟩)) ih.1, ?_⟩
        rcases ih.2 with h | h
        · exact Or.inl (h.trans (subset_insert _ _))
        · right; rw [card_insert_of_notMem (tabf_none.1 h1)]; omega
  have e : It f I nx (fun _ => ∅) T = L n := by
    funext ω
    rcases (key ω T).2 with h | h
    · exact Subset.antisymm (key ω T).1 h
    · exact eq_of_subset_of_card_le (key ω T).1 ((hT ω).trans h)
  have s0 : Stop f I fun _ => (∅ : Finset X) := fun _ _ _ _ => rfl
  have r0 : Readable f I (fun _ => (∅ : Finset X)) 0 :=
    ⟨fun _ => .ret fun _ => none, fun _ => trivial, fun ω => by funext x; simp [Q.run, tabf]⟩
  have := r0.it nx T
  rw [zero_add] at this
  exact e ▸ ⟨s0.it nx T, this⟩

variable [Fintype Ω] (P : Law Ω) (D : Ω → Finset X) (f I)
/-- no unread cell is heavy -/
def Closed (e : ℝ) (i : β) (tb : X → Option Y) : Prop := ∀ y, tb y = none →
  (P.E fun ω => ind (y ∈ D ω) * ind (Cons f I i tb ω)) < e * P.E fun ω => ind (Cons f I i tb ω)
variable {f I}

/-- The capped learner. -/
theorem learn {A : Ω → Finset X} {T d : ℕ} (hs : Stop f I A) (hr : Readable f I A T)
    (hd : ∀ ω, (D ω).card ≤ d) {e : ℝ} (he : 0 ≤ e) (Cap : ℕ) :
    ∃ B : Ω → Finset X, Stop f I B ∧ Readable f I B (T + Cap) ∧ (∀ ω, A ω ⊆ B ω) ∧
      Cap * e * (P.E fun ω => ind (¬ Closed f I P D e (I ω) (tabf (f ω) (B ω)))) ≤ d := by
  let nx : β → (X → Option Y) → Option X := fun i tb => pickX fun y => tb y = none ∧
    e * (P.E fun ω => ind (Cons f I i tb ω)) ≤ P.E fun ω => ind (y ∈ D ω) * ind (Cons f I i tb ω)
  have hcl : ∀ i tb, nx i tb = none ↔ Closed f I P D e i tb := fun i tb => by
    simp only [nx, pickX_none, Closed, not_and, not_le]
  refine ⟨It f I nx A Cap, hs.it nx Cap, hr.it nx Cap, fun ω => It_sub nx A ω Cap, ?_⟩
  refine le_trans (b := P.E fun ω => ((It f I nx A Cap ω ∩ D ω).card : ℝ)) ?_
    (P.E_le fun ω => by exact_mod_cast (card_le_card inter_subset_right).trans (hd ω))
  induction Cap with
  | zero => simpa using P.E_nonneg fun ω => by positivity
  | succ n ih =>
    set B := It f I nx A n with hB
    have h1 : (P.E fun ω => ind (¬ Closed f I P D e (I ω) (tabf (f ω) (It f I nx A (n + 1) ω))))
        ≤ P.E fun ω => ind (¬ Closed f I P D e (I ω) (tabf (f ω) (B ω))) :=
      P.E_mono fun ω => ind_mono fun h c => h (by
        rw [It_succ, stepS, (hcl _ _).2 c]; exact c)
    have h2 : (P.E fun ω => e * ind (¬ Closed f I P D e (I ω) (tabf (f ω) (B ω))))
        ≤ P.E fun ω => ((It f I nx A (n + 1) ω ∩ D ω).card : ℝ) - ((B ω ∩ D ω).card : ℝ) := by
      refine P.E_mono_cls (fun ω => (I ω, tabf (f ω) (B ω))) fun ω0 => ?_
      cases hx : nx (I ω0) (tabf (f ω0) (B ω0)) with
      | none =>
        refine P.E_mono fun ω => ?_
        by_cases hc : (I ω, tabf (f ω) (B ω)) = (I ω0, tabf (f ω0) (B ω0))
        · obtain ⟨e1, e2⟩ := Prod.mk.inj hc
          rw [It_succ, stepS, ← hB, e1, e2, hx, ind_neg (not_not.2 ((hcl _ _).1 hx))]; simp
        · rw [ind_neg hc]; simp
      | some x =>
        obtain ⟨p1, p2⟩ := pickX_some hx
        rw [← Law.E_mul] at p2
        refine le_trans (P.E_mono fun ω => ?_) (p2.trans (P.E_mono fun ω => ?_))
        · rw [(hs.it nx n).cls]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right he (ind_le_one _)) (ind_nonneg _)
        · rw [← (hs.it nx n).cls]
          by_cases hc : (I ω, tabf (f ω) (B ω)) = (I ω0, tabf (f ω0) (B ω0))
          · obtain ⟨e1, e2⟩ := Prod.mk.inj hc
            have hxB : x ∉ B ω := tabf_none.1 (e2 ▸ p1)
            rw [It_succ, stepS, ← hB, e1, e2, hx]
            by_cases hxD : x ∈ D ω
            · simp [ind, hxD, insert_inter_of_mem, hxB]
            · simp [ind, hxD, insert_inter_of_notMem]
          · rw [← hB, ind_neg hc]; simp
    rw [Law.E_mul, Law.E_sub] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ((n : ℝ) + 1) * e by positivity)
    push_cast; nlinarith

/-- few light cells named by the class miss D -/
lemma avoid {γ : Type} (F : Ω → γ) (ψ : γ → ℝ) (Ys : γ → Finset X) (q : ℕ) {e : ℝ} (he : 0 ≤ e)
    (ψ0 : ∀ b, 0 ≤ ψ b) (hq : ∀ b, (Ys b).card ≤ q)
    (hl : ∀ b, ψ b ≠ 0 → ∀ y ∈ Ys b, (∃ ω0, F ω0 = b) →
      (P.E fun ω => ind (y ∈ D ω) * ind (F ω = b)) ≤ e * P.E fun ω => ind (F ω = b)) :
    (1 - q * e) * (P.E fun ω => ψ (F ω)) ≤ P.E fun ω => ψ (F ω) * ind (∀ y ∈ Ys (F ω), y ∉ D ω) := by
  rw [← Law.E_mul]
  refine P.E_mono_cls F fun ω0 => ?_
  rw [P.E_pull F (fun ω => ψ (F ω)) _ fun _ _ h => by rw [h]]
  simp only [mul_comm (1 - q * e)]
  rw [P.E_pull F (fun ω => ψ (F ω)) _ fun _ _ h => by rw [h]]
  by_cases h0 : ψ (F ω0) = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_left ?_ (ψ0 _)
  have hp : 0 ≤ P.E fun ω => ind (F ω = F ω0) := P.E_nonneg fun _ => ind_nonneg _
  have h1 := sum_le_card_nsmul _ _ _ fun y hy => hl _ h0 y hy ⟨ω0, rfl⟩
  rw [nsmul_eq_mul, ← Law.E_sum] at h1
  have h2 : ((Ys (F ω0)).card : ℝ) ≤ q := by exact_mod_cast hq _
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg he hp)
  rw [Law.E_mul]
  refine le_trans (b := P.E fun ω => ind (F ω = F ω0) -
    ∑ y ∈ Ys (F ω0), ind (y ∈ D ω) * ind (F ω = F ω0)) (by rw [Law.E_sub]; nlinarith)
    (P.E_mono fun ω => ?_)
  by_cases hc : F ω = F ω0
  · simp only [hc, ind_pos trivial, mul_one]
    have hn : ∀ y ∈ Ys (F ω0), 0 ≤ ind (y ∈ D ω) := fun _ _ => ind_nonneg _
    by_cases ha : ∀ y ∈ Ys (F ω0), y ∉ D ω
    · rw [ind_pos ha]; linarith [sum_nonneg hn]
    · rw [ind_neg ha]; push Not at ha
      obtain ⟨y, hy, hyD⟩ := ha
      have := single_le_sum hn hy
      rw [ind_pos hyD] at this; linarith
  · simp [ind_neg hc]
end abs
end PlainSigFloors.CellLearner
