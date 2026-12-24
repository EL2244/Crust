import Vrf.Vole.Rounds.Proof.Poly
import Vrf.Vole.Rounds.Proof.Replay
/-! # The line check, and a run with no luck -/
noncomputable section
namespace Vrf.Vole
open Classical Common Gadget Shape Polynomial CharTwo
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {s : R.St} {m : R.M0}

theorem cancel_three {a b c : Point S} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (y : Point S → S.K) : cancel {a, b, c} y =
    (S.lift b.1 + S.lift c.1) * y a + (S.lift a.1 + S.lift c.1) * y b + (S.lift a.1 + S.lift b.1) * y c := by
  have k (p) (hp : p ∈ ({a, b, c} : Finset (Point S))) : ∑ p' ∈ ({a, b, c} : Finset _).erase p, S.lift p'.1 =
      S.lift a.1 + (S.lift b.1 + S.lift c.1) - S.lift p.1 := by
    rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ hp, Finset.sum_insert (by simp [ab, ac]), Finset.sum_pair bc]
  rw [cancel, Finset.sum_insert (by simp [ab, ac]), Finset.sum_pair bc, k a (by simp), k b (by simp), k c (by simp)]
  ring
theorem lines_eq (M : R.Mat) (p : Point S) (r) : ∑ k, M r k * R.column s m p k + p.2.2 (.inr r) =
    R.lines M p.2 (fun k => homog 2 (R.quad s m k) p.2.1 (S.lift p.1)) r := rfl
variable (R s m) in
/-- The points that pass the line check, for a verifier that takes the challenges in ok. -/
def Rel.passOn (ok : S.Chal → Prop) (P : Set (Point S)) (M : R.Mat) (α β : Fin S.ln → S.K) : Set (Point S) :=
  {p ∈ P | ok p.1 ∧ R.beta s m M α p.2 (S.lift p.1) = β}
variable {ok : S.Chal → Prop}
/-- With no luck in the matrix, Q is a line on the points that pass, if they have two challenges. -/
theorem column_line (inj : Function.Injective S.lift) {P M α β} (n : ¬ R.LuckyLine s m P M) {a b} (ha : a ∈ R.passOn s m ok P M α β)
    (hb : b ∈ R.passOn s m ok P M α β) (ab : a.1 ≠ b.1) :
    ∃ U W : R.Col → S.K, ∀ p ∈ R.passOn s m ok P M α β, ∀ k, R.column s m p k = S.lift p.1 * U k + W k := by
  have d : S.lift a.1 - S.lift b.1 ≠ 0 := sub_ne_zero.2 (inj.ne ab)
  refine ⟨fun k => (R.column s m a k - R.column s m b k) / (S.lift a.1 - S.lift b.1),
    fun k => (S.lift a.1 * R.column s m b k - S.lift b.1 * R.column s m a k) / (S.lift a.1 - S.lift b.1), fun p hp k => ?_⟩
  by_cases e1 : p = a
  · subst e1; field_simp; ring
  by_cases e2 : p = b
  · subst e2; field_simp; ring
  have ab' : a ≠ b := fun e => ab (e ▸ rfl)
  have img (x) (hx : x ∈ R.passOn s m ok P M α β) (r) : ∑ k, M r k * R.column s m x k + x.2.2 (.inr r) = β r - α r * S.lift x.1 := by
    rw [lines_eq, ← hx.2.2, Rel.beta, add_sub_cancel_right]
  have : cancel {p, a, b} (R.column s m · k) = 0 := by
    by_contra ne
    refine n ⟨{p, a, b}, Finset.card_eq_three.2 ⟨p, a, b, e1, e2, ab', rfl⟩, ?_, ⟨k, ne⟩, fun r => ?_⟩
    · intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      exacts [hp.1, ha.1, hb.1]
    · rw [cancel_three e1 e2 ab', img p hp, img a ha, img b hb]
      have t : (2 : S.K) = 0 := two_eq_zero
      linear_combination (β r * (S.lift p.1 + S.lift a.1 + S.lift b.1) -
        α r * (S.lift p.1 * S.lift a.1 + S.lift p.1 * S.lift b.1 + S.lift a.1 * S.lift b.1)) * t
  rw [cancel_three e1 e2 ab'] at this
  have t : (2 : S.K) = 0 := two_eq_zero
  field_simp
  linear_combination this - (S.lift b.1 * R.column s m p k + S.lift p.1 * R.column s m a k + S.lift a.1 * R.column s m b k) * t
theorem onLine_of_column {A : Set (Point S)} {U W : R.Col → S.K} (h : ∀ p ∈ A, ∀ k, R.column s m p k = S.lift p.1 * U k + W k) :
    ∃ u v, OnLine A u v :=
  ⟨(fun k => U (.inl k), Sum.elim (fun k => U (.inr (.inl k))) 0), (fun k => W (.inl k), Sum.elim (fun k => W (.inr (.inl k))) 0),
    fun p hp => ⟨funext fun k => h p hp (.inl k), fun k => h p hp (.inr (.inl k))⟩⟩
/-- A quadratic constraint that is a line at three challenges holds at the slope. -/
theorem quad_zero (inj : Function.Injective S.lift) {A : Set (Point S)} {u v} (hA : OnLine A u v) (h0 : ∀ p ∈ A, S.Wide p.1)
    {φ} (hφ : LineDeg 2 φ) {U W : S.K} (h : ∀ p ∈ A, homog 2 φ p.2.1 (S.lift p.1) = S.lift p.1 * U + W)
    (big : 2 < (Prod.fst '' A).ncard) : φ u.1 = 0 := by
  by_contra ne
  obtain ⟨p, hp, top, e⟩ := homog_line' hφ u.1 v.1
  have hr : (X * C U + C W : S.K[X]).natDegree ≤ 1 := by compute_degree
  refine big.not_ge (ncard_le_of_roots inj (p := p - (X * C U + C W)) ((natDegree_sub_le _ _).trans (by omega)) ?_ ?_)
  · rwa [coeff_sub, top, coeff_eq_zero_of_natDegree_lt (p := X * C U + C W) (by omega), sub_zero]
  · rintro _ ⟨x, hx, rfl⟩
    have n := (h0 _ hx).two
    have := h x hx
    rw [(hA x hx).1, e _ n] at this
    simp only [eval_sub, eval_add, eval_mul, eval_X, eval_C, this, sub_self]

variable {Z Salt F : Type} {V : Z → Type} {C : Chain R V Salt F} {g : (z : Z) → V z} {σ : Salt} {f : F} {q : S.Tags} {π : C.Later}
  {ε : ℝ} {D : R.Doom ε} {P : Set (Point S)}
variable (C g s σ f q π P ok) in
def Chain.passedOn : Set (Point S) := R.passOn s π.m0 ok P (C.c₁ g s σ f π).1 π.α (C.β g s σ f q π)
variable (C g s σ f q π P D ok) in
/-- Some challenge of the run is lucky, for a verifier that takes the challenges in ok. -/
def Chain.LuckyOn : Prop := let A := C.passedOn s ok g σ f q π P
  R.LuckyLine s π.m0 P (C.c₁ g s σ f π).1 ∨
  (∃ r < R.more, let y := C.stage g s σ f q π r; D.LuckyAsk s π.m0 A y.2 (val g (C.ask (R.more - 1 - r) y.1))) ∨
  R.LuckyChi s π.m0 A (C.stage g s σ f q π R.more).2 (C.χ g s σ f q π) ∨
  LuckyLast A (C.φ g s σ f q π) π.a (C.a₀ g s σ f q π) π.c
theorem Chain.not_luckyOn (inj : Function.Injective S.lift) (gr : R.Graded (S.dm + 1)) (wide : ∀ c, ok c → S.Wide c)
    (hP : (π.c, q) ∈ P) (h0 : ok π.c) (n : ¬ C.LuckyOn s ok g σ f q π D P) : let A := C.passedOn s ok g σ f q π P
    (∃ u v, OnLine A u v ∧ u.1 = slope A) ∧ (∃ p ∈ A, ∃ p' ∈ A, p.1 ≠ p'.1) ∧
    (∀ k, R.quad s π.m0 k (slope A) = 0) ∧ (∀ k, R.high s π.m0 (C.stage g s σ f q π R.more).2 k (slope A) = 0) ∧
    ¬ D.Fails s π.m0 (C.c₁ g s σ f π).2 π.m1 (slope A) := by
  intro A
  simp only [Chain.LuckyOn, not_or, not_exists, not_and] at n
  obtain ⟨n1, n2, n3, n4⟩ := n
  have nz : ∀ p ∈ A, S.Wide p.1 := fun p hp => wide _ hp.2.1
  have mem : π.c ∈ passLast A (C.φ g s σ f q π) π.a (C.a₀ g s σ f q π) := ⟨q, ⟨hP, h0, rfl⟩, rfl⟩
  have big : 2 < (Prod.fst '' A).ncard := by
    have : max 2 (S.dm + 1) < _ := not_le.1 fun h => n4 ⟨mem, h⟩
    exact ((le_max_left _ _).trans_lt this).trans_le
      (Set.ncard_le_ncard (fun c ⟨x, hx, _⟩ => ⟨_, hx, rfl⟩) (Set.toFinite _))
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, ab⟩ := (Set.one_lt_ncard (Set.toFinite _)).1 (show 1 < _ by omega : 1 < (Prod.fst '' A).ncard)
  obtain ⟨U, W, col⟩ := column_line inj n1 ha hb ab
  have line := onLine_of_column col
  obtain ⟨u, v, uv, e⟩ := slope_spec line
  have hq k : R.quad s π.m0 k (slope A) = 0 :=
    e ▸ quad_zero inj uv nz (gr.quad s π.m0 k) (fun p hp => col p hp (.inr (.inr k))) big
  have hh := high_zero' inj gr line nz mem n3 n4
  refine ⟨⟨u, v, uv, e⟩, ⟨a, ha, b, hb, ab⟩, hq, hh, ?_⟩
  rintro (⟨k, ne⟩ | d)
  · exact ne (hq k)
  have all r (hr : r ≤ R.more) : D.doomed s π.m0 (slope A) (C.stage g s σ f q π r).2 := by
    induction r with
    | zero => exact d
    | succ r ih =>
      have l := C.stage_length g s σ f q π (r := r) (by omega)
      rw [C.stage_succ (h := hr)]
      by_contra ne
      exact n2 r hr ⟨by omega, by omega, ih (by omega), _, ne⟩
  obtain ⟨k, ne⟩ := D.last _ _ _ _ (all _ le_rfl) (C.stage_length g s σ f q π le_rfl)
  exact ne (hh k)
theorem Chain.not_lucky (inj : Function.Injective S.lift) (gr : R.Graded (S.dm + 1)) (hP : (π.c, q) ∈ P) (h0 : π.c ≠ 0)
    (n : ¬ C.Lucky g s σ f q π P D) : let A := C.passed g s σ f q π P
    (∃ u v, OnLine A u v ∧ u.1 = slope A) ∧ (∃ p ∈ A, ∃ p' ∈ A, p.1 ≠ p'.1) ∧
    (∀ k, R.quad s π.m0 k (slope A) = 0) ∧ (∀ k, R.high s π.m0 (C.stage g s σ f q π R.more).2 k (slope A) = 0) ∧
    ¬ D.Fails s π.m0 (C.c₁ g s σ f π).2 π.m1 (slope A) :=
  Chain.not_luckyOn (ok := (· ≠ 0)) inj gr (fun _ => .of_ne inj) hP h0 n
end Vrf.Vole
