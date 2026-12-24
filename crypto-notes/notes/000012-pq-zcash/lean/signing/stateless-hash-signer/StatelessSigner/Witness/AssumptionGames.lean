import StatelessSigner.HitStep
/-! The games on the right of Theorem A are no easier than the standard ones: each is lost against a suitable function,
and the rules of the first stage refuse what they should. -/
open Finset BigOperators Classical
namespace HashSigs.MarkingChances
variable {C P Tw Msg Val St : Type} [Fintype C] [Fintype P] [Fintype Tw] [Fintype Val] (Th : P → Tw → Msg → Val)
theorem pr_none {Ω : Type} [Fintype Ω] {E : Ω → Prop} (h : ∀ ω, ¬ E ω) : pr E = 0 := by simp [pr, h]

/-- SM-TCR is lost if no target has a second preimage among the allowed messages, whatever else collides. -/
theorem tcr_lost (dom : Tw → Msg → Prop) (B : Two C P Tw Msg Msg Val St (Tw × Msg))
    (h : ∀ c p τ M M', .chal τ M ∈ (B.b1 c).qs (orc (Th p) (Th p)) → dom τ M' → Th p τ M' = Th p τ M → M' = M) :
    tcr Th dom B = 0 :=
  pr_none fun ω ⟨M, a, _, b, d, e⟩ => d (h _ _ _ M _ a b e)
/-- SM-PRE: against an injective member, a second stage that ignores the first can only guess. -/
theorem pre_guess [Nonempty P] [Nonempty C] (emb : Val → Msg) (B : Two C P Tw Unit Msg Val St (Tw × Val))
    (h : ∀ p τ, Function.Injective fun x => Th p τ (emb x)) (g : ∀ c p s s', B.b2 c p s = B.b2 c p s') :
    pre Th emb B ≤ 1 / crd Val := by
  unfold pre
  rw [pr_prod]
  refine expect_le univ_nonempty fun a _ => ?_
  cases isEmpty_or_nonempty St with
  | inl _ =>
    rw [pr_none fun x _ => IsEmpty.false ((B.b1 a.2).eval (orc (fun τ _ => x τ) (Th a.1)))]; positivity
  | inr s =>
    let r := B.b2 a.2 a.1 (Classical.arbitrary St)
    have : Nonempty Val := ⟨r.2⟩
    refine (pr_mono (F := fun x : Tw → Val => x r.1 = r.2) fun x k => ?_).trans (le_of_eq ?_)
    · have := h _ _ k.2
      rw [g _ _ _ (Classical.arbitrary St)] at this
      exact this.symm
    · rw [← pr_equiv (Equiv.piSplitAt r.1 fun _ => Val).symm]
      simp only [Equiv.piSplitAt_symm_apply, dite_true]
      rw [pr_fst fun y : Val => y = r.2, pr_card]
      rw [show (univ.filter fun y : Val => y = r.2) = {r.2} by ext; simp]; simp
/-- SM-PRE is lost by naming a tweak that was not asked. -/
theorem pre_lost (emb : Val → Msg) (B : Two C P Tw Unit Msg Val St (Tw × Val))
    (h : ∀ c o τ, .chal τ () ∉ (B.b1 c).qs o) : pre Th emb B = 0 := pr_none fun _ k => h _ _ _ k.1
/-- SM-UD is lost against permutations. -/
theorem ud_lost (emb : Val → Msg) (B : Two C P Tw Unit Msg Val St Prop)
    (h : ∀ p τ, Function.Injective fun x => Th p τ (emb x)) : ud Th emb B = 0 := by
  unfold ud
  rw [← pr_inj (fun ω : (P × C) × (Tw → Val) => (ω.1, fun τ => Th ω.1.1 τ (emb (ω.2 τ)))) ?_
    fun ω => B.b2 ω.1.2 ω.1.1 ((B.b1 ω.1.2).eval (orc (fun τ _ => ω.2 τ) (Th ω.1.1))), sub_self, abs_zero]
  rintro ⟨a, x⟩ ⟨b, y⟩ e
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  exact Prod.ext rfl (funext fun τ => h _ τ (congrFun e τ))
/-- SM-DSPR is lost if every input has a second preimage. -/
theorem dspr_lost (emb : Val → Msg) (B : Two C P Tw Msg Msg Val St ((Tw × Val) × Prop))
    (h : ∀ p τ x, ∃ x', x' ≠ x ∧ Th p τ (emb x') = Th p τ (emb x)) : dspr Th emb B = 0 :=
  max_eq_left (sub_nonpos.2 (pr_mono fun _ _ => h _ _ _))
/-- ITSR is lost if each pair has an element that no other pair has. -/
theorem itsr_lost {L R M S : Type} [Fintype L] [Fintype R] (G : P → R → M → Set S) (B : C → P → Prog (L × M) R (R × M))
    (h : ∀ p r m, ∃ s ∈ G p r m, ∀ r' m', s ∈ G p r' m' → (r, m) = (r', m')) : itsr G B = 0 :=
  pr_none fun ω ⟨a, b⟩ =>
    let ⟨s, x, y⟩ := h ω.1.1 _ _; let ⟨q, u, v⟩ := b s x; a q u (y _ _ v)
/-- PRF is lost if the table is uniform. -/
theorem prf_lost {K Y : Type} [Fintype K] [Fintype Y] (F : K ≃ Y) (D : C → Y → Prop) : prf F D = 0 := by
  unfold prf
  rw [← pr_equiv ((Equiv.refl C).prodCongr F) fun ω => D ω.1 ω.2]
  exact abs_eq_zero.2 (sub_self _)
theorem cr_lost {X Y : Type} {h : X → Y} (i : Function.Injective h) (B : C → X × X) : cr h B = 0 :=
  pr_none fun _ k => k.1 (i k.2)
/-- A first stage may not use a challenge tweak twice, nor at the collection oracle, nor exceed its count. -/
theorem rules_refuse {X : Type} (n : ℕ) (τ : Tw) (x y : X) (M : Msg) (a b c : List (SQ Tw X Msg)) :
    ¬ valid n (a ++ .chal τ x :: b ++ .chal τ y :: c) ∧ ¬ valid n (a ++ .chal τ x :: b ++ .coll τ M :: c) ∧
    ¬ valid n (a ++ .coll τ M :: b ++ .chal τ x :: c) ∧ (n < a.length → ¬ valid n a) := by
  refine ⟨fun h => ?_, fun h => h.2.1 τ M (by simp) ?_, fun h => h.2.1 τ M (by simp) ?_, fun l h => l.not_ge h.2.2⟩
  · have := h.1
    simp [List.filterMap_append, SQ.ctw, List.nodup_append] at this
  all_goals exact List.mem_filterMap.2 ⟨.chal τ x, by simp, rfl⟩
/-- In ITSR a label serves once, and the queries are counted. -/
theorem itsr_rules_refuse {L R M : Type} [Nonempty C] [Nonempty P] [Nonempty R] (l l' : L) (m m' : M) (r : R × M) (Q : ℕ) :
    itsrValid (fun (_ : C) (_ : P) => .ask (l, m) fun _ => .ask (l', m') fun _ => .ret r) Q ↔ l ≠ l' ∧ 2 ≤ Q := by
  simp [itsrValid, Prog.qs]
/-- The swapped collection is the collection after a renumbering of counters. -/
theorem Setup.swap_renumbers {t Γ Sig C} (Z : Setup t Tw Γ Sig C) (p τ M) :
    ∃ e : Equiv.Perm Γ, (¬ Z.X.is4 τ → e = 1) ∧ ∀ γ, Z.ThS p τ (M, γ) = Z.A.tr (Z.H p (Z.X.adr τ (e γ)) M) := by
  by_cases h : Z.X.is4 τ
  · exact ⟨Z.tau p τ M, fun k => absurd h k, fun γ => if_pos h⟩
  · exact ⟨1, fun _ => rfl, fun γ => if_neg h⟩
end HashSigs.MarkingChances
