import RowLevels.FoldClaimSoundness
import RowLevels.EncodingSwitch
import RowLevels.DescentStepDefs
/-! The step from one level of the block proof to the next. -/
open Polynomial Finset Module
open scoped Classical NNReal
namespace BlockRowFolds.BlockRowProofs
open PolyMultLevels FoldTowerTests
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

lemma round_bad (l : Lvl B F) {h : ℕ} (w : Dual F (Tab (h + 1) l.c.Row)) (cl : F) (f) (m : F × F) :
    Pr (fun y => w f ≠ cl ∧ foldW l.c.lag y w (FoldTowerTests.fold l.c.lag y f) = l.nextVal m cl y) ≤ 2 / Fintype.card F := by
  by_cases hf : w f = cl
  · exact (Pr_false fun _ h => h.1 hf).trans_le (by positivity)
  obtain ⟨m', hm⟩ := Inner.true_round (lag := l.c.lag) w f
  simp only [hm, Lvl.nextVal]
  generalize l.c.lag = lag
  let p : F[X] := C (m'.2 - m.2) * X ^ 2 + C ((if lag then w f - 2 * m'.1 - m'.2 else w f) -
    (if lag then cl - 2 * m.1 - m.2 else cl)) * X + C (m'.1 - m.1)
  have hp : p ≠ 0 := fun h0 => hf (by
    have h1 := congrArg (coeff · 0) h0
    have h2 := congrArg (coeff · 1) h0
    have h3 := congrArg (coeff · 2) h0
    simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h1 h2 h3
    cases lag <;> simp at h1 h2 h3
    · linear_combination h2
    · linear_combination h2 + 2 * h1 + h3)
  refine (Pr_mono fun y e => ?_).trans ((Pr_eval hp natDegree_quadratic_le).trans (by simp))
  simp only [p, eval_add, eval_mul, eval_C, eval_pow, eval_X]; linear_combination e.2

lemma tail_rbr (l : Lvl B F) {τ : ℕ} (ε₈ : ℝ≥0) (z : Fin τ → Fin l.c.ν → F) (v cl χ) {good : l.End → Prop}
    (h : (l.tail ε₈ z v cl χ).RBR good) : (l.tail ε₈ z v cl χ).RBR fun o => o.claim = cl ∧ good o :=
  fun p => (h p).imp fun _ h => ⟨h.1, fun γ hγ => (Proto.rbr_bind _ _).2 (((Proto.rbr_bind _ _).1
    (h.2 γ hγ)).mono fun _ h g => (h g).imp fun _ h => ⟨h.1, fun a ha => ⟨rfl, h.2 a ha⟩⟩)⟩

lemma Pr_fst {α : Type} (β : Type) [Fintype α] [Fintype β] (E : α → Prop) : Pr (fun a : α × β => E a.1) ≤ Pr E := by
  simpa using Pr_prod_le (E := fun a : α × β => E a.1) (Bad := E) zero_le_one le_rfl (fun _ _ => Pr_le_one _)
    fun y hy => (Pr_false fun _ => hy).le

lemma run_of_folds (l : Lvl B F) {τ : ℕ} {εf εχ ε₈ : ℝ≥0} (h : ℕ) : ∀ (z : l.c.Pts τ (h + 1)) (v s : Fin τ → F)
    (w : Dual F (Tab (h + 1) l.c.Row)) (cl : F) (φ : Tab (h + 1) l.c.Row)
    (good : (Fin (h + 1) → F) × l.End → Prop), (l.folds εf εχ ε₈ z v s).RBR good →
    (l.run εf εχ ε₈ z v s w cl).RBR fun o => good o ∧
      (o.2.claim.1 (foldAll l.c.lag o.1 φ) = o.2.claim.2 → w φ = cl) := by
  induction h with
  | zero =>
    intro z v s w cl φ good H
    simp only [Lvl.folds, Lvl.run, Proto.RBR, Proto.rbr_bind] at H ⊢
    intro m
    obtain ⟨b, b1, b2⟩ := H fun y =>
      ((foldW l.c.lag y w).comp (LinearMap.pi fun _ => LinearMap.id), l.nextVal m cl y)
    have b3 := (Pr_fst (Fin l.τ' → l.Z) _).trans (round_bad l w cl φ m)
    refine ⟨_, (Pr_or_le _ _).trans ((add_le_add b1 b3).trans (by simp)), fun a ha => ?_⟩
    refine Proto.RBR.mono (fun o ho => ⟨ho.2, fun e => by_contra fun hn => ha (.inr ⟨hn, ?_⟩)⟩)
      (tail_rbr l _ _ _ _ _ (b2 a fun e => ha (.inl e)))
    simp only [ho.1] at e
    rw [← e]
    exact congrArg _ (funext fun b => congrArg (FoldTowerTests.fold l.c.lag a.1 φ) (Subsingleton.elim _ _))
  | succ h ih =>
    intro z v s w cl φ good H
    simp only [Lvl.folds, Lvl.run, Proto.RBR, Proto.rbr_bind, foldAll_cons] at H ⊢
    obtain ⟨b, b1, b2⟩ := H
    refine fun m => ⟨_, (Pr_or_le _ _).trans ((add_le_add b1 (round_bad l w cl φ m)).trans (by simp)),
      fun y hy s' => ?_⟩
    exact Proto.RBR.mono (fun o ho => ⟨ho.1, fun e => by_contra fun hn => hy (.inr ⟨hn, ho.2 e⟩)⟩)
      (ih _ _ s' _ _ (FoldTowerTests.fold l.c.lag y φ) _ (b2 y (fun e => hy (.inl e)) s'))

lemma the_one {α : Type} [Nonempty α] {S : Set α} (h : S.Subsingleton) : ∃ a, ∀ b ∈ S, b = a := by
  rcases h.eq_empty_or_singleton with rfl | ⟨a, rfl⟩
  · exact ⟨Classical.arbitrary _, fun _ h => h.elim⟩
  · exact ⟨a, fun _ h => h⟩

theorem level_claim (l : Lvl B F) {Ξ : Type} [Fintype Ξ] {τ r ℓ nZ As a j j₁ D : ℕ} {κ ε' ε'' : ℝ≥0}
    (z : Ξ → l.c.Pts τ (r + 1)) (hκ : l.c.Kills z κ) (hn : l.c.n ≤ ℓ) (h0 : 0 < nZ) (hZ : nZ ≤ #l.Z)
    (h' : 0 < ε') (h'' : 0 < ε'')
    (h : Cond (Fintype.card B) (Fintype.card F) (finrank B F) ℓ l.c.k l.μ l.e (r + 1) As a j j₁ D)
    (U : l.c.Oracle (r + 1)) :
    ∃ bad : Ξ → Prop, Pr bad ≤ errS (Fintype.card F) ℓ l.c.k (r + 1) a D κ ∧ ∀ ξ, ¬ bad ξ → ∀ v s,
      (l.Lam0 a U (z ξ) v s).Subsingleton ∧ ∀ w cl, (l.run (errF (Fintype.card F) ℓ l.c.k (r + 1) a j D κ)
        (errX (Fintype.card F) (finrank B F) nZ ℓ l.c.k l.μ l.e l.τ' As j₁ ε' ε'')
        (errRounds (Fintype.card F) (finrank B F) nZ l.H l.τ' ε' ε'') (z ξ) v s w cl).RBR fun o =>
        o.2.Test → ∀ G, o.2.Eqs G →
        let S := o.2.pass (fun x => foldAll l.c.lag o.1 (U x)) G
        As ≤ #S → ∃ φ ∈ l.Lam0 a U (z ξ) v s, #(S \ l.c.fit φ U) ≤ j₁ + (r + 1) * j ∧ w φ = cl := by
  refine (inner_level_sound l z hκ hn h0 hZ h' h'' h U).imp fun _ H => ⟨H.1, fun ξ hξ v s =>
    ⟨(H.2 ξ hξ v s).1, fun w cl => ?_⟩⟩
  obtain ⟨φ₀, hφ⟩ := the_one (H.2 ξ hξ v s).1
  refine (run_of_folds l r _ v s w cl φ₀ _ (H.2 ξ hξ v s).2).mono fun o ho t G hG hS => ?_
  obtain ⟨φ, p1, p2, p3, -⟩ := ho.1 t G hG hS
  obtain rfl := hφ φ p1
  exact ⟨φ, p1, p2, ho.2 p3⟩

noncomputable def leftL {l : Lvl B F} {t : ℕ} (o : l.End) (x : Fin t → B) (γ : Fin l.τ' ⊕ Fin t → F) :
    B[X] →ₗ[B] F where
  toFun := o.left x γ
  map_add' p q := by
    simp only [Lvl.End.left, cmp_add, map_add, eval_add, mul_add, sum_add_distrib]; ring
  map_smul' c p := by
    have : ∀ u, l.σ.cmp (C c * p) u = C c * l.σ.cmp p u := fun u => by simpa using cmp_semi l (C c) p u
    simp only [Lvl.End.left, smul_eq_C_mul, this, map_mul, aeval_C, eval_mul, eval_C, RingHom.id_apply,
      Algebra.smul_def c (_ : F), mul_add, mul_sum, mul_left_comm (algebraMap B F c)]

theorem hand_on {l : Lvl B F} {X : Type} [Fintype X] {J Q : Type} [Fintype J] [Fintype Q] {t m As : ℕ} {εq : ℝ≥0} (o : l.End) (W : B → F)
    (pts : Q → Fin t → B) (hq : ∀ T : Finset B, #T < As → Pr (fun q => ∀ i, pts q i ∈ T) ≤ εq)
    (hm : finrank B F = 2 ^ m) (e : Basis J B F) (es : J → F)
    (hes : ∀ j j', Algebra.trace B F (es j * e j') = if j' = j then 1 else 0)
    (bas : J → X → B[X]) (hb : ∀ j x, (bas j x).degree < l.N₁) (φ : X → F)
    (hG : ¬ (o.Eqs (readG e bas φ) ∧ As ≤ #(o.pass (fun x => W x.1) (readG e bas φ)))) :
    (handOn o W εq pts m es bas).RBR fun c => (∀ i, pts c.1 i ∈ l.c.Dom) → c.2.1 φ ≠ c.2.2 := by
  set G := readG e bas φ
  have dG : G.degree < l.N₁ := deg_sum_lt _ fun j _ => deg_sum_lt _ fun x _ =>
    (degree_smul_le _ _).trans_lt (hb j x)
  refine (two_coins (bad := fun q => #(o.pass (fun x => W x.1) G) < As ∧
      ∀ i, pts q i ∈ (o.pass (fun x => W x.1) G).map (Function.Embedding.subtype _)) (e₁ := εq)
    (e₂ := 1 / Fintype.card F) ?_ (by positivity)
    (P := fun q γ => (∀ i, pts q i ∈ l.c.Dom) → o.right (pts q) γ W ≠ o.left (pts q) γ G) fun q hb => ?_).imp
    fun _ H => ⟨H.1.trans (by simp), fun a ha => (Proto.rbr_bind _ _).2 ?_⟩
  · by_cases hc : #(o.pass (fun x => W x.1) G) < As
    · exact (Pr_mono fun _ h => h.2).trans (hq _ (by rwa [card_map]))
    · exact (Pr_false fun _ h => hc h.1).trans_le εq.2
  · by_cases hf : ∀ i, pts q i ∈ l.c.Dom
    swap
    · exact ⟨fun _ => False, (Pr_false fun _ => id).trans_le (by positivity), fun _ _ h => absurd h hf⟩
    refine ⟨_, (merge_uniform (F := F) (I := Fin l.τ' ⊕ Fin t)
      (∑ u, eqw o.out.1 u * aeval o.ζ (l.σ.cmp G u) - o.h.eval o.ζ)
      (Sum.elim (fun j => aeval (o.χ j) G - ∑ i ∈ range (finrank B F),
        conj B (finrank B F - i) ((l.Lam o.ζ o.Z).eval (conj B i (o.χ j)) * o.p j i))
        fun i => algebraMap B F (G.eval (pts q i)) - algebraMap B F (Algebra.trace B F
          ((l.Lam o.ζ o.Z).eval (algebraMap B F (pts q i)) * W (pts q i)))) ?_).trans_eq (by simp),
      fun γ hγ _ e => hγ ?_⟩
    · by_contra hn
      rw [not_or, not_not, not_not] at hn
      refine hb ⟨not_le.1 fun hc => hG ⟨⟨dG, sub_eq_zero.1 hn.1, fun j => sub_eq_zero.1
        (congrFun hn.2 (.inl j))⟩, hc⟩, fun i => mem_map.2 ⟨⟨_, hf i⟩, mem_filter.2 ⟨mem_univ _,
          (algebraMap B F).injective (sub_eq_zero.1 (congrFun hn.2 (.inr i)))⟩, rfl⟩⟩
    · simp only [Lvl.End.left, Lvl.End.right] at e
      simp only [id, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_sub, sum_sub_distrib]
      linear_combination -e
  by_cases hf : ∀ i, pts a.1 i ∈ l.c.Dom
  swap
  · exact Proto.rbr_of_forall (fun _ h => absurd h hf) _
  refine Proto.RBR.mono (fun c h => ?_) (switch_sound hm _ _ φ fun e' => H.2 a ha hf (e'.trans ?_))
  · exact fun _ => h
  have := switch_identity e es hes (fun j x => o.left (pts a.1) a.2 (bas j x)) fun j x => e.repr (φ x) j
  simp only [Basis.sum_repr] at this
  rw [← hm, ← this]
  refine Eq.symm ((map_sum (leftL o (pts a.1) a.2) _ _).trans (sum_congr rfl fun j _ =>
    (map_sum _ _ _).trans (sum_congr rfl fun x _ => ?_)))
  rw [map_smul, Algebra.smul_def, mul_comm]; rfl

theorem descent_step (l : Lvl B F) {Ξ : Type} [Fintype Ξ] {τ r ℓ nZ As a j j₁ D : ℕ} {κ ε' ε'' : ℝ≥0}
    (z : Ξ → l.c.Pts τ (r + 1)) (hκ : l.c.Kills z κ) (hn : l.c.n ≤ ℓ) (h0 : 0 < nZ) (hZ : nZ ≤ #l.Z)
    (h' : 0 < ε') (h'' : 0 < ε'')
    (h : Cond (Fintype.card B) (Fintype.card F) (finrank B F) ℓ l.c.k l.μ l.e (r + 1) As a j j₁ D)
    (U : l.c.Oracle (r + 1))
    {l₀ : Lvl B F} {J Q : Type} [Fintype J] [Fintype Q] {t m A₀ : ℕ} {εq : ℝ≥0} (o : l₀.End) (W : B → F)
    (pts : Q → Fin t → B) (hq : ∀ T : Finset B, #T < A₀ → Pr (fun q => ∀ i, pts q i ∈ T) ≤ εq)
    (hm : finrank B F = 2 ^ m) (e : Basis J B F) (es : J → F)
    (hes : ∀ j j', Algebra.trace B F (es j * e j') = if j' = j then 1 else 0)
    (bas : J → (Fin (r + 1) → Bool) × Fin l.c.k → B[X]) (hb : ∀ j x, (bas j x).degree < l₀.N₁) :
    ∃ bad : Ξ → Prop, Pr bad ≤ errS (Fintype.card F) ℓ l.c.k (r + 1) a D κ ∧ ∀ ξ, ¬ bad ξ → ∀ v s,
      ((handOn o W εq pts m es bas).bind fun c => (l.run (errF (Fintype.card F) ℓ l.c.k (r + 1) a j D κ)
        (errX (Fintype.card F) (finrank B F) nZ ℓ l.c.k l.μ l.e l.τ' As j₁ ε' ε'')
        (errRounds (Fintype.card F) (finrank B F) nZ l.H l.τ' ε' ε'') (z ξ) v s (c.2.1.comp words) c.2.2).bind
        fun o' => .done (c.1, o')).RBR fun p =>
        (∀ i, pts p.1 i ∈ l₀.c.Dom) → p.2.2.Test → ∀ G, p.2.2.Eqs G →
        let S := p.2.2.pass (fun x => foldAll l.c.lag p.2.1 (U x)) G
        As ≤ #S → ∃ φ ∈ l.Lam0 a U (z ξ) v s, #(S \ l.c.fit φ U) ≤ j₁ + (r + 1) * j ∧
          o.Eqs (readG e bas (words φ)) ∧ A₀ ≤ #(o.pass (fun x => W x.1) (readG e bas (words φ))) := by
  refine (level_claim l z hκ hn h0 hZ h' h'' h U).imp fun _ H => ⟨H.1, fun ξ hξ v s => (Proto.rbr_bind _ _).2 ?_⟩
  obtain ⟨φ₀, hφ⟩ := the_one (H.2 ξ hξ v s).1
  have : (handOn o W εq pts m es bas).RBR fun c => (∀ i, pts c.1 i ∈ l₀.c.Dom) → c.2.1 (words φ₀) = c.2.2 →
      o.Eqs (readG e bas (words φ₀)) ∧ A₀ ≤ #(o.pass (fun x => W x.1) (readG e bas (words φ₀))) := by
    by_cases hG : o.Eqs (readG e bas (words φ₀)) ∧ A₀ ≤ #(o.pass (fun x => W x.1) (readG e bas (words φ₀)))
    · exact Proto.rbr_of_forall (fun _ _ _ => hG) _
    · exact (hand_on o W pts hq hm e es hes bas hb _ hG).mono fun _ h a b => absurd b (h a)
  refine this.mono fun c hc => (Proto.rbr_bind _ _).2 (((H.2 ξ hξ v s).2 _ _).mono fun o' ho hf t G hG hS => ?_)
  obtain ⟨φ, p1, p2, p3⟩ := ho t G hG hS
  obtain rfl := hφ φ p1
  exact ⟨φ, p1, p2, hc hf p3⟩
end BlockRowFolds.BlockRowProofs
