import Hiding.Proofs.JoinInterface
/-! Two refusals in one round are rare. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator
open _root_.ByteValidator.Core
theorem Pr_fresh {ι X C : Type} [Fintype ι] [Fintype X] [Inhabited X] (n : ι) (f : (ι → X) → C) (d : ∀ A A', (∀ i ≠ n, A i = A' i) → f A = f A')
    {E : C → X → Prop} {ε : ℝ} (e0 : 0 ≤ ε) (h : ∀ c, PolyMultLevels.Pr (E c) ≤ ε) : PolyMultLevels.Pr (fun A => E (f A) (A n)) ≤ ε := by
  rw [← PolyMultLevels.Pr_equiv (Equiv.funSplitAt n X).symm, PolyMultLevels.Pr_swap]
  refine PolyMultLevels.Pr_prod_le' e0 fun r => (PolyMultLevels.Pr_mono fun x y => ?_).trans (h (f ((Equiv.funSplitAt n X).symm (default, r))))
  rw [d _ ((Equiv.funSplitAt n X).symm (x, r)) fun i u => by simp [u]]
  simpa using y
theorem two_rare {X S : Type} [Fintype X] [Inhabited X] (rd : X → S) (p : List S → Bool) (h : ∀ cs, PolyMultLevels.Pr (fun a => ¬ p (cs ++ [rd a])) ≤ 1 / 2 ^ 110)
    {i : Fintype (Fin 7 → Fin 2 → X)} : PolyMultLevels.Pr (fun A : Fin 7 → Fin 2 → X => ¬ ∀ n < 7, p (((List.finRange 7).take (n + 1)).foldl
      (fun l i => l ++ [rd (A i (if p (l ++ [rd (A i 0)]) then 0 else 1))]) [])) ≤ 1 / 2 ^ 201 := by
  have k := fun n : Fin 7 => Pr_fresh n (fun A : Fin 7 → Fin 2 → X => ((List.finRange 7).take n).foldl (fun l i => l ++ [rd (A i (if p (l ++ [rd (A i 0)]) then 0 else 1))]) [])
    (fun A A' e => List.foldl_ext _ _ _ fun l i m => by rw [e i ((by decide : ∀ n : Fin 7, ∀ i ∈ (List.finRange 7).take n, i ≠ n) n i m)])
    (E := fun l x => ¬ p (l ++ [rd (x 0)]) ∧ ¬ p (l ++ [rd (x 1)])) (ε := 1 / 2 ^ 110 * (1 / 2 ^ 110)) (by norm_num) fun l =>
      ((Pr_inst _ _ _).trans (PolyMultLevels.Pr_equiv (finTwoArrowEquiv X) fun w => ¬ p (l ++ [rd w.1]) ∧ ¬ p (l ++ [rd w.2]))).trans_le
        ((PolyMultLevels.Pr_both (E := fun a => ¬ p (l ++ [rd a])) (E' := fun a => ¬ p (l ++ [rd a]))).trans (mul_le_mul (h l) (h l) (PolyMultLevels.Pr_nonneg _) (by norm_num)))
  have o := fun {E E' : (Fin 7 → Fin 2 → X) → Prop} {a b : ℝ} (u : PolyMultLevels.Pr E ≤ a) (v : PolyMultLevels.Pr E' ≤ b) => (PolyMultLevels.Pr_or_le E E').trans (add_le_add u v)
  have k := fun n => (Pr_inst i _ _).trans_le (k n)
  refine (PolyMultLevels.Pr_mono fun A x => ?_).trans ((o (k 0) (o (k 1) (o (k 2) (o (k 3) (o (k 4) (o (k 5) (k 6))))))).trans (by norm_num))
  obtain ⟨n, x⟩ := not_forall.1 x
  obtain ⟨l, x⟩ := Classical.not_imp.1 x
  rw [(by decide : ∀ n : Fin 7, (List.finRange 7).take (n + 1) = (List.finRange 7).take n ++ [n]) ⟨n, l⟩, List.foldl_append, List.foldl_cons, List.foldl_nil] at x
  split at x
  · exact absurd ‹_› x
  · rename_i u
    have := And.intro u x
    interval_cases n
    exacts [.inl this, .inr (.inl this), .inr (.inr (.inl this)), .inr (.inr (.inr (.inl this))), .inr (.inr (.inr (.inr (.inl this)))),
      .inr (.inr (.inr (.inr (.inr (.inl this))))), .inr (.inr (.inr (.inr (.inr (.inr this)))))]
theorem Pr_field {A X : Type} [Fintype A] [Fintype X] [Inhabited X] (get : A → X) (set : A → X → A) (a : ∀ l x, get (set l x) = x) (b : ∀ l, set l (get l) = l)
    (c : ∀ l x y, set (set l x) y = set l y) {E : X → Prop} {ε : ℝ} (h : PolyMultLevels.Pr E ≤ ε) : PolyMultLevels.Pr (fun l => E (get l)) ≤ ε := by
  let e : {l // get l = default} × X ≃ A := ⟨fun z => set z.1.1 z.2, fun l => (⟨set l default, a ..⟩, get l),
    fun z => Prod.ext (Subtype.ext ((c ..).trans ((congrArg _ z.1.2.symm).trans (b _)))) (a ..), fun l => (c ..).trans (b l)⟩
  rw [← PolyMultLevels.Pr_equiv e]
  exact PolyMultLevels.Pr_prod_le' ((PolyMultLevels.Pr_nonneg _).trans h) fun _ => (PolyMultLevels.Pr_mono fun x y => a _ x ▸ y).trans h
attribute [local irreducible] Ans.out List.finRange in
theorem rare_of {W : Warden} {B : Prover W.Files} (h : ∀ c fl J, Formed B c fl J → ∀ cs,
    PolyMultLevels.Pr (fun a : Ans => ¬ B.plain fl ((J.map (·.x)).headD default) (cs ++ [a.out 32704 1])) ≤ 1 / 2 ^ 110) : RareZ B := fun c fl J f => by
  have h := h c fl J f
  rw [P_unif]
  unfold Lot.Plain
  generalize B.plain fl ((J.map (·.x)).headD default) = p at h ⊢
  obtain ⟨rd, e⟩ : ∃ rd : Ans → Str, ∀ a, a.out 32704 1 = rd a := ⟨_, fun _ => rfl⟩
  simp only [e] at h ⊢
  let _ : Fintype (Fin 2 → Ans) := inferInstance
  exact Pr_field Lot.ans (fun L a => {L with ans := a}) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (two_rare rd p h)
end ByteValidator
#print axioms ByteValidator.rare_of
