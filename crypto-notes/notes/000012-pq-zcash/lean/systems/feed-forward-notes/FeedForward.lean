import QueryTrace
open Finset QueryDatabase
namespace FeedForward
variable {Y X : Type*} [DecidableEq Y]
section Rec
variable {H A B : Type*}
/-- Candidate lists that are frozen once (and do not depend on the answer when) the point q h is asked. -/
def Stable (q : H → Y) (C : List (Y × X) → H → B) : Prop :=
  ∀ p l h, (lg (p :: l) (q h)).isSome → C (p :: l) h = C l h

open Classical in
/-- Rule: run an arbitrary extractor on the trace before the first query whose input contains h. -/
noncomputable def first (occ : Y → H → Prop) (Ext : List (Y × X) → H → B) : List (Y × X) → H → B
  | [], h => Ext [] h
  | p :: l, h => if ∃ r ∈ p :: l, occ r.1 h then first occ Ext l h else Ext (p :: l) h

theorem lg_mem {l : List (Y × X)} {y x} (h : lg l y = some x) : (y, x) ∈ l := by
  induction l with
  | nil => simp [lg] at h
  | cons p l ih =>
    by_cases e : y = p.1
    · subst e; simp [lg] at h; simp [← h]
    · simp only [lg, Function.update_of_ne e] at h; simp [ih h]

theorem first_stable (q : H → Y) (occ : Y → H → Prop) (Ext : List (Y × X) → H → B) (ho : ∀ h, occ (q h) h) :
    Stable q (first occ Ext) := by
  intro p l h hs
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  rw [first, ite_eq_left ⟨_, lg_mem hx, ho h⟩]

omit [DecidableEq Y] in
theorem first_keeps (occ : Y → H → Prop) (Ext : List (Y × X) → H → B) (P : B → Prop)
    (hP : ∀ l h, P (Ext l h)) : ∀ l h, P (first occ Ext l h) := by
  intro l h
  induction l with
  | nil => exact hP _ _
  | cons p l ih => rw [first]; split_ifs; exacts [ih, hP _ _]

/-- q h was answered x and a is a candidate of h. -/
def Rec (q : H → Y) (C : List (Y × X) → H → Finset A) (l : List (Y × X)) (h : H) (x : X) (a : A) : Prop :=
  lg l (q h) = some x ∧ a ∈ C l h

variable {q : H → Y} {C : List (Y × X) → H → Finset A}
theorem Rec.step (hC : Stable q C) {l y x0 h x a} (r : Rec q C ((y, x0) :: l) h x a) :
    Rec q C l h x a ∧ q h ≠ y ∨ q h = y ∧ x = x0 ∧ a ∈ C l h := by
  obtain ⟨r1, r2⟩ := r
  rw [hC _ _ _ (by simp [r1])] at r2
  by_cases e : q h = y
  · subst e; simp [lg] at r1; exact .inr ⟨rfl, r1.symm, r2⟩
  · simp only [lg, Function.update_of_ne e] at r1; exact .inl ⟨⟨r1, r2⟩, e⟩

theorem Rec.rep (hC : Stable q C) {l y x0 h x a} (hy : lg l y = some x0) (r : Rec q C ((y, x0) :: l) h x a) :
    Rec q C l h x a := by
  replace r := r.step hC; rcases r with r | ⟨e, rfl, r⟩
  exacts [r.1, ⟨e ▸ hy, r⟩]

open Classical in
/-- The number of entries at points q h. -/
noncomputable def count (q : H → Y) (l : List (Y × X)) : ℕ := l.countP fun p => decide (∃ h, q h = p.1)

theorem rec_set (hq : q.Injective) (hC : Stable q C) {g : ℕ} (hg : ∀ l h, (C l h).card ≤ g) (l : List (Y × X)) :
    ∃ S : Finset (X × A), (S.card : ℝ) ≤ count q l * g ∧ ∀ h x a, Rec q C l h x a → (x, a) ∈ S := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp [count], fun h x a r => by simp [Rec, lg] at r⟩
  | cons p l ih =>
    obtain ⟨y, x0⟩ := p
    obtain ⟨S, h1, h2⟩ := ih
    by_cases e : ∃ h0, q h0 = y
    · have hc : count q ((y, x0) :: l) = count q l + 1 := by simp [count, List.countP_cons, e]
      obtain ⟨h0, e⟩ := e
      refine ⟨S ∪ (C l h0).image (fun a => (x0, a)), ?_, fun h x a r => ?_⟩
      · have := (Nat.cast_le (α := ℝ)).mpr ((card_union_le S ((C l h0).image fun a => (x0, a))).trans
          (Nat.add_le_add_left (card_image_le.trans (hg l h0)) _))
        rw [hc]; push_cast at this ⊢; linarith
      · replace r := r.step hC; rcases r with r | ⟨e', rfl, r⟩
        · exact mem_union_left _ (h2 _ _ _ r.1)
        · obtain rfl := hq (e'.trans e.symm)
          exact mem_union_right _ (mem_image_of_mem _ r)
    · have hc : count q ((y, x0) :: l) = count q l := by simp [count, List.countP_cons, e]
      refine ⟨S, hc ▸ h1, fun h x a r => ?_⟩
      replace r := r.step hC; rcases r with r | ⟨e', -⟩
      exacts [h2 _ _ _ r.1, absurd ⟨h, e'⟩ e]

omit [DecidableEq Y] in
theorem count_add {H' : Type*} (q : H → Y) (q' : H' → Y) (sep : ∀ h h', q h ≠ q' h') (l : List (Y × X)) :
    count q l + count q' l ≤ l.length := by
  induction l with
  | nil => simp [count]
  | cons p l ih =>
    simp only [count, List.countP_cons, List.length_cons, decide_eq_true_eq] at ih ⊢
    have : ¬ ((∃ h, q h = p.1) ∧ ∃ h, q' h = p.1) := fun ⟨⟨_, a⟩, _, b⟩ => sep _ _ (a.trans b.symm)
    by_cases a : ∃ h, q h = p.1 <;> by_cases b : ∃ h, q' h = p.1 <;> simp_all <;> omega
end Rec

variable [Fintype X]
theorem Dens.prod {Z W : Type*} (S : Finset Z) (T : Finset W) (R : Z → W → X → Prop) {e a b : ℝ} (he : 0 ≤ e)
    (hS : (S.card : ℝ) ≤ a) (hT : (T.card : ℝ) ≤ b) (h : ∀ z w, Dens (R z w) e) :
    Dens (fun x => ∃ z ∈ S, ∃ w ∈ T, R z w x) (a * b * e) := by
  refine (Dens.union S _ fun z _ => Dens.union T (R z) fun w _ => h z w).mono (fun _ h => h) ?_
  have : (0 : ℝ) ≤ a := le_trans (Nat.cast_nonneg _) hS
  rw [mul_assoc]; gcongr

open Classical in
/-- The setting of Section B. X(h) is xF of the answer at qX h, and the challenge χ is the answer at q1 ξ. A line
(α, u) takes the value α + φ u χ. C h has at most gL pairs (μ, u) with at most g values of μ, and C' ξ has at
most g' lines. The number e stands for 1/|F|. -/
structure Setting (Y X H Dg F U : Type*) [DecidableEq Y] [Fintype X] [AddCommGroup F] where
  (qX : H → Y) (q1 : Dg → Y) (xF : X → F) (φ : U → X → F)
  (C : List (Y × X) → H → Finset (F × U)) (C' : List (Y × X) → Dg → Finset (F × U))
  (g gL g' : ℕ) (e : ℝ) (he : 0 ≤ e)
  (iX : qX.Injective) (i1 : q1.Injective) (sep : ∀ h d, qX h ≠ q1 d)
  (sC : Stable qX C) (sC' : Stable q1 C')
  (cμ : ∀ l h, ((C l h).image Prod.fst).card ≤ g) (cC : ∀ l h, (C l h).card ≤ gL) (cC' : ∀ l d, (C' l d).card ≤ g')
  (uX : ∀ c, Dens (fun x => xF x = c) e)
  (u1 : ∀ u u' α α', u ≠ u' → Dens (fun x => α + φ u x = α' + φ u' x) e)

variable {H Dg F U : Type*} [AddCommGroup F] (s : Setting Y X H Dg F U)
namespace Setting
def γ : ℝ := max ((s.g : ℝ) * s.g) (s.gL * s.g')
/-- 0 is a point -/
def Pad (l : List (Y × X)) : Prop := ∃ h x a, Rec s.qX s.C l h x a ∧ a.1 + s.xF x = 0
/-- two different h have a common point -/
def Share (l : List (Y × X)) : Prop :=
  ∃ h h' x x' a a', h ≠ h' ∧ Rec s.qX s.C l h x a ∧ Rec s.qX s.C l h' x' a' ∧ a.1 + s.xF x = a'.1 + s.xF x'
/-- a line of some h and a different line of d agree at the challenge of d -/
def Meet (l : List (Y × X)) : Prop :=
  ∃ h d x z a b, Rec s.qX s.C l h x a ∧ Rec s.q1 s.C' l d z b ∧ (a.1 + s.xF x, a.2) ≠ b ∧
    a.1 + s.xF x + s.φ a.2 z = b.1 + s.φ b.2 z
def Coincidence (l : List (Y × X)) : Prop := s.Pad l ∨ s.Share l ∨ s.Meet l

theorem uX' (a c : F) : Dens (fun x => a + s.xF x = c) s.e :=
  (s.uX (c - a)).mono (fun x h => by rw [← h]; abel) le_rfl
theorem u1' (a b : F × U) : Dens (fun x => a ≠ b ∧ a.1 + s.φ a.2 x = b.1 + s.φ b.2 x) s.e := by
  by_cases e : a.2 = b.2
  · exact Dens.none (fun x h => h.1 (Prod.ext (by simpa [e] using h.2) e)) s.he
  · exact (s.u1 _ _ a.1 b.1 e).mono (fun x h => h.2) le_rfl

open Classical in
/-- A new answer X(h). -/
theorem step_X (l h) (hP : ¬ s.Coincidence l) : Dens (fun x => s.Coincidence ((s.qX h, x) :: l))
    (s.g * s.e + (count s.qX l * s.g * s.g * s.e + count s.q1 l * s.g' * s.gL * s.e)) := by
  simp only [Coincidence, not_or] at hP
  have he := s.he
  obtain ⟨S, h1, h2⟩ := rec_set (C := fun l h => (s.C l h).image Prod.fst) s.iX
    (fun p l h k => by simp only [s.sC p l h k]) s.cμ l
  obtain ⟨S', h1', h2'⟩ := rec_set s.i1 s.sC' s.cC' l
  have cμ : (((s.C l h).image Prod.fst).card : ℝ) ≤ s.g := Nat.cast_le.mpr (s.cμ l h)
  refine Dens.or ((Dens.union ((s.C l h).image Prod.fst) _ fun m _ => s.uX' m 0).mono ?_ (by gcongr)) (Dens.or
    ((Dens.prod S _ (fun z m x => m + s.xF x = z.2 + s.xF z.1) he h1 cμ fun _ _ => s.uX' _ _).mono ?_ le_rfl)
    ((Dens.prod S' (s.C l h) (fun z a x => a.1 + s.φ a.2 z.1 + s.xF x = z.2.1 + s.φ z.2.2 z.1) he h1'
      (Nat.cast_le.mpr (s.cC l h)) fun _ _ => s.uX' _ _).mono ?_ le_rfl))
  · rintro x0 ⟨h', x, a, r, m⟩
    replace r := r.step s.sC
    rcases r with r | ⟨e, rfl, r⟩
    · exact absurd ⟨h', x, a, r.1, m⟩ hP.1
    · obtain rfl := s.iX e
      exact ⟨a.1, mem_image_of_mem _ r, m⟩
  · rintro x0 ⟨h₁, h₂, x, x', a, a', n, r, r', m⟩
    replace r := r.step s.sC; replace r' := r'.step s.sC
    rcases r with r | ⟨e, rfl, r⟩ <;> rcases r' with r' | ⟨e', rfl, r'⟩
    · exact absurd ⟨h₁, h₂, x, x', a, a', n, r.1, r'.1, m⟩ hP.2.1
    · obtain rfl := s.iX e'
      exact ⟨(x, a.1), h2 _ _ _ ⟨r.1.1, mem_image_of_mem _ r.1.2⟩, a'.1, mem_image_of_mem _ r', m.symm⟩
    · obtain rfl := s.iX e
      exact ⟨(x', a'.1), h2 _ _ _ ⟨r'.1.1, mem_image_of_mem _ r'.1.2⟩, a.1, mem_image_of_mem _ r, m⟩
    · exact absurd (s.iX (e.trans e'.symm)) n
  · rintro x0 ⟨h', d, x, z, a, b, r, r', n, m⟩
    replace r := r.step s.sC; replace r' := r'.step s.sC'
    rcases r' with r' | ⟨e, -⟩
    · rcases r with r | ⟨e, rfl, r⟩
      · exact absurd ⟨h', d, x, z, a, b, r.1, r'.1, n, m⟩ hP.2.2
      · obtain rfl := s.iX e
        exact ⟨(z, b), h2' _ _ _ r'.1, a, r, by rw [← m]; abel⟩
    · exact absurd e.symm (s.sep _ _)

/-- Any other answer can only cause Meet, at a point q1 d. -/
theorem step_other {l y x0} (hP : ¬ s.Coincidence l) (hy : ¬ ∃ h, s.qX h = y) (m : s.Coincidence ((y, x0) :: l)) :
    ∃ d, s.q1 d = y ∧ ∃ b ∈ s.C' l d, ∃ h x a, Rec s.qX s.C l h x a ∧ (a.1 + s.xF x, a.2) ≠ b ∧
      a.1 + s.xF x + s.φ a.2 x0 = b.1 + s.φ b.2 x0 := by
  have old : ∀ {h x a}, Rec s.qX s.C ((y, x0) :: l) h x a → Rec s.qX s.C l h x a := fun r =>
    (r.step s.sC).elim (·.1) fun e => absurd ⟨_, e.1⟩ hy
  rcases m with ⟨h, x, a, r, m⟩ | ⟨h, h', x, x', a, a', n, r, r', m⟩ | ⟨h', d, x, z, a, b, r, r', n, m⟩
  · exact absurd (.inl ⟨h, x, a, old r, m⟩) hP
  · exact absurd (.inr (.inl ⟨h, h', x, x', a, a', n, old r, old r', m⟩)) hP
  · replace r' := r'.step s.sC'
    rcases r' with r' | ⟨e, rfl, r'⟩
    · exact absurd (.inr (.inr ⟨h', d, x, z, a, b, old r, r'.1, n, m⟩)) hP
    · exact ⟨d, e, b, r', h', x, a, old r, n, m⟩

theorem γ_nonneg : 0 ≤ s.γ := le_max_of_le_left (by positivity)

/-- Lemma 2. -/
theorem feed_forward (l y) (hP : ¬ s.Coincidence l) :
    Dens (fun x => s.Coincidence ((y, x) :: l)) (s.γ * (l.length + 1) * s.e) := by
  have he := s.he
  have hγ := s.γ_nonneg
  have a : (s.g : ℝ) * s.g ≤ s.γ := le_max_left _ _
  have b : (s.gL : ℝ) * s.g' ≤ s.γ := le_max_right _ _
  have c : (s.g : ℝ) ≤ s.γ := le_trans (by exact_mod_cast Nat.le_mul_self s.g) a
  have n : (count s.qX l : ℝ) + count s.q1 l ≤ l.length := by exact_mod_cast count_add s.qX s.q1 s.sep l
  have n0 : (0 : ℝ) ≤ count s.qX l := Nat.cast_nonneg _
  have n1 : (0 : ℝ) ≤ count s.q1 l := Nat.cast_nonneg _
  by_cases e : ∃ h, s.qX h = y
  · obtain ⟨h, rfl⟩ := e
    refine (s.step_X l h hP).mono (fun _ h => h) ?_
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left a n0, mul_le_mul_of_nonneg_left b n1]) he
  by_cases e' : ∃ d, s.q1 d = y
  · obtain ⟨d, rfl⟩ := e'
    obtain ⟨S, h1, h2⟩ := rec_set s.iX s.sC s.cC l
    refine (Dens.prod S (s.C' l d) _ he h1 (Nat.cast_le.mpr (s.cC' l d))
      fun z b => s.u1' (z.2.1 + s.xF z.1, z.2.2) b).mono (fun x0 hx => ?_) ?_
    · obtain ⟨d', e, b, hb, h, x, a, r, n, m⟩ := s.step_other hP e hx
      obtain rfl := s.i1 e
      exact ⟨(x, a), h2 _ _ _ r, b, hb, n, m⟩
    · exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left b n0]) he
  · exact Dens.none (fun x hx => e' ((s.step_other hP e hx).imp fun _ h => h.1)) (by positivity)

/-- Lemma 2, summed over Q queries. -/
theorem coincidence_bound [Fintype Y] (Q : ℕ) (t : DT Y X) (hQ : t.depthLE Q) :
    PrLe t s.Coincidence (s.γ * Q * (Q + 1) / 2 * s.e) := by
  have he := s.he
  have hγ := s.γ_nonneg
  have sum : ∀ Q : ℕ, ∑ k ∈ range Q, s.γ * (k + 1) * s.e = s.γ * Q * (Q + 1) / 2 * s.e := fun Q => by
    induction Q with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [← sum]
  refine tr_lemma _ _ (fun k => by positivity) Q (by simp [Coincidence, Pad, Share, Meet, Rec, lg])
    (fun l y hP _ => s.feed_forward l y hP) ?_ t hQ
  rintro l y x0 hP hy (⟨h, x, a, r, m⟩ | ⟨h, h', x, x', a, a', n, r, r', m⟩ | ⟨h, d, x, z, a, b, r, r', n, m⟩)
  · exact hP (.inl ⟨h, x, a, r.rep s.sC hy, m⟩)
  · exact hP (.inr (.inl ⟨h, h', x, x', a, a', n, r.rep s.sC hy, r'.rep s.sC hy, m⟩))
  · exact hP (.inr (.inr ⟨h, d, x, z, a, b, r.rep s.sC hy, r'.rep s.sC' hy, n, m⟩))
end Setting
end FeedForward
#print axioms FeedForward.first_stable
#print axioms FeedForward.Setting.feed_forward
#print axioms FeedForward.Setting.coincidence_bound
