import TowerStatements
import DescentStepStatements
open Polynomial Finset Module
open scoped Classical NNReal
namespace StageTowerChecks
open PolyMultLevels FoldTowerTests BlockRowFolds BlockRowFolds.BlockRowProofs
variable {B F : Type} [Field B] [Field F] [Algebra B F] [Fintype B] [Fintype F]

theorem run_complete (l : Lvl B F) (he : 0 < l.e) {τ r : ℕ} (εf εχ ε₈ : ℝ≥0) (z : l.c.Pts τ (r + 1))
    (φ : Tab (r + 1) l.c.Row) (w : Dual F (Tab (r + 1) l.c.Row)) :
    (l.run εf εχ ε₈ z (fun t => l.c.val (z t) φ) (fun t => l.c.val (l.c.rest z t) (slope l.c.lag φ)) w (w φ)).Complete
      fun o => o.2.Test ∧ ∃ G, o.2.Eqs G ∧ o.2.pass (fun x => foldAll l.c.lag o.1 (l.c.col φ x)) G = univ := by
  induction r with
  | zero =>
    obtain ⟨m, hm⟩ := Inner.true_round (lag := l.c.lag) w φ
    refine ⟨m, fun a => (Proto.complete_bind _ _).2 ?_⟩
    rw [BlockRowFolds.BlockRowProofs.moved]
    have e : l.nextVal m (w φ) a.1 = ((foldW l.c.lag a.1 w).comp (LinearMap.pi fun _ => LinearMap.id))
        (foldAll l.c.lag ![a.1] φ) := by
      rw [Lvl.nextVal, ← hm]
      exact congrArg _ (funext fun b => congrArg (FoldTowerTests.fold l.c.lag a.1 φ) (Subsingleton.elim _ _))
    rw [e]
    refine (BlockRowFolds.tail_complete l he ε₈ (fun t => (z t).2) (foldAll l.c.lag ![a.1] φ) _ a.2).mono
      fun o ho => ⟨ho.1, _, ho.2.1, ?_⟩
    simpa only [l.c.ev_foldAll] using ho.2.2
  | succ r ih =>
    obtain ⟨m, hm⟩ := Inner.true_round (lag := l.c.lag) w φ
    refine ⟨m, fun y => ?_⟩
    dsimp only
    rw [BlockRowFolds.BlockRowProofs.moved, Lvl.nextVal, ← hm]
    refine ⟨_, (Proto.complete_bind _ _).2 ((ih (l.c.rest z) (FoldTowerTests.fold l.c.lag y φ) _).mono fun o ho => ?_)⟩
    simpa only [Proto.Complete, foldAll_cons, l.c.col_fold] using ho

theorem hand_complete {l : Lvl B F} {X J Q : Type} [Fintype X] [Fintype J] [Fintype Q] {t m : ℕ} (εq : ℝ≥0)
    (o : l.End) (W : B → F) (pts : Q → Fin t → B) (hp : ∀ q i, pts q i ∈ l.c.Dom) (hm : finrank B F = 2 ^ m)
    (e : Basis J B F) (es : J → F) (hes : ∀ j j', Algebra.trace B F (es j * e j') = if j' = j then 1 else 0)
    (bas : J → X → B[X]) (φ : X → F) (h1 : o.Eqs (readG e bas φ))
    (h2 : o.pass (fun x => W x.1) (readG e bas φ) = univ) :
    (handOn o W εq pts m es bas).Complete fun c => c.2.1 φ = c.2.2 := by
  refine fun a => (Proto.complete_bind _ _).2 ?_
  have k : o.right (pts a.1) a.2 W = o.left (pts a.1) a.2 (readG e bas φ) := by
    have p : ∀ i, (readG e bas φ).eval (pts a.1 i) = Algebra.trace B F
        ((l.Lam o.ζ o.Z).eval (algebraMap B F (pts a.1 i)) * W (pts a.1 i)) := fun i =>
      (mem_filter.1 (h2 ▸ mem_univ (⟨_, hp a.1 i⟩ : l.c.Dom) :
        (⟨_, hp a.1 i⟩ : l.c.Dom) ∈ o.pass (fun x => W x.1) (readG e bas φ))).2
    simp only [Lvl.End.left, Lvl.End.right, h1.2.1, h1.2.2, p]
  have s := BlockRowFolds.switch_identity e es hes (fun j x => o.left (pts a.1) a.2 (bas j x)) fun j x => e.repr (φ x) j
  simp only [Basis.sum_repr] at s
  have k2 : o.left (pts a.1) a.2 (readG e bas φ) = tot (Fintype.card B) (2 ^ m) fun i =>
      firstW (Fintype.card B) (finrank B F) es (fun j x => o.left (pts a.1) a.2 (bas j x)) i φ := by
    rw [← hm, ← s]
    refine ((map_sum (leftL o (pts a.1) a.2) _ _).trans (sum_congr rfl fun j _ =>
      (map_sum _ _ _).trans (sum_congr rfl fun x _ => ?_)))
    rw [map_smul, Algebra.smul_def, mul_comm]; rfl
  rw [k, k2]
  exact BlockRowFolds.switch_complete hm _ φ

def Comp {X : Type} (s : Stage F X) (Hon : (X → F) → Prop) : Prop :=
  ∀ cl φ, Hon φ → Proto.Complete (fun c => c.1 ∧ c.2.1 φ = c.2.2) cl → (s cl).Complete fun o => o.1

/-- An inner stage accepts every table after a true claim, if honest tables above hold every G. -/
theorem inner_complete (l : Lvl B F) (he : 0 < l.e) {Ξ Q J X : Type} [Fintype Ξ] [Fintype Q] [Fintype J] [Fintype X]
    {τ r t a m : ℕ} (z : Ξ → l.c.Pts τ (r + 1)) (εs εf εχ ε₈ εq : ℝ≥0) (pts : Q → Fin t → B)
    (hp : ∀ q i, pts q i ∈ l.c.Dom) (hm : finrank B F = 2 ^ m) (e : Basis J B F) (es : J → F)
    (hes : ∀ j j', Algebra.trace B F (es j * e j') = if j' = j then 1 else 0) (bas : J → X → B[X])
    {up : Stage F X} {Hon : (X → F) → Prop} (hup : Comp up Hon)
    (span : ∀ G : B[X], G.degree < l.N₁ → ∃ φ, Hon φ ∧ readG e bas φ = G) :
    Comp (l.stage a m z εs εf εχ ε₈ εq pts es bas up) fun _ => True := by
  intro cl T _ hcl
  let φ : Tab (r + 1) l.c.Row := fun b I => T (b, I)
  refine ⟨(⟨l.c.Dom, Subset.rfl, l.c.lt⟩, fun x b => (l.c.poly (φ b)).eval (algebraMap B F x)), fun ξ =>
    ⟨(fun t => l.c.val (z ξ t) φ, fun t => l.c.val (l.c.rest (z ξ) t) (slope l.c.lag φ)),
      (Proto.complete_bind _ _).2 (hcl.mono fun c hc => (Proto.complete_bind _ _).2 ?_)⟩⟩
  have k := run_complete l he εf εχ ε₈ (z ξ) φ (c.2.1.comp words)
  rw [show (c.2.1.comp words) φ = c.2.2 from hc.2] at k
  refine k.mono fun o ho => (Proto.complete_bind _ _).2 ?_
  obtain ⟨t1, G, g1, g2⟩ := ho
  obtain ⟨ψ, p1, rfl⟩ := span G g1.1
  refine (hup _ ψ p1 ((Proto.complete_bind _ _).2 ((hand_complete εq o.2 _ pts hp hm e es hes bas ψ g1 g2).mono
    fun c' h => ⟨hp _, h⟩))).mono fun e' h => ⟨hc.1, t1, h⟩

/-- Cells exist when the places P hold N cells. -/
theorem bas_exists {X J : Type} [Fintype X] [Fintype J] (e : Basis J B F) {N : ℕ} (P : X → Prop)
    (ι : Fin N ↪ J × X) (hι : ∀ i, P (ι i).2) : ∃ bas : J → X → B[X], (∀ j x, (bas j x).degree < N) ∧
      ∀ G : B[X], G.degree < N → ∃ φ : X → F, (∀ x, ¬ P x → φ x = 0) ∧ readG e bas φ = G := by
  refine ⟨fun j x => ∑ i, if ι i = (j, x) then Polynomial.X ^ (i : ℕ) else 0, fun j x => deg_sum_lt _ fun i _ => ?_,
    fun G hG => ⟨fun x => e.equivFun.symm fun j => ∑ i, if ι i = (j, x) then G.coeff i else 0, fun x hx => ?_, ?_⟩⟩
  · split_ifs
    · rw [degree_X_pow]; exact_mod_cast i.2
    · simp
  · have : (fun j => ∑ i, if ι i = (j, x) then G.coeff i else 0) = 0 := funext fun j => sum_eq_zero fun i _ =>
      if_neg fun h => hx (by simpa [h] using hι i)
    simp only [this, map_zero]
  · have a : ∀ (c : J → B) j, e.repr (e.equivFun.symm c) j = c j := fun c j => by
      rw [← e.equivFun_apply, LinearEquiv.apply_symm_apply]
    simp only [readG, a]
    rw [← Fintype.sum_prod_type', ← sum_subset (subset_univ (univ.map ι)) fun p _ hp => by
      rw [sum_eq_zero fun i _ => if_neg fun h => hp (mem_map.2 ⟨i, mem_univ _, h⟩), zero_smul], sum_map]
    simp only [Prod.mk.eta, EmbeddingLike.apply_eq_iff_eq, sum_ite_eq', mem_univ, if_true]
    by_cases h0 : G = 0
    · simp [h0]
    rw [Fin.sum_univ_eq_sum_range (fun i => G.coeff i • (Polynomial.X : B[X]) ^ i)]
    simp only [smul_eq_C_mul]
    exact (G.as_sum_range_C_mul_X_pow' ((natDegree_lt_iff_degree_lt h0).2 hG)).symm

theorem last_comp (L : Last B F) (h2 : 2 ≤ L.c) (he : ∀ j g, L.ent j g = g.coeff j) (Dom₀ : Finset B) (As m : ℕ)
    (ε₁ εζ εγ εq : ℝ≥0) {Q : Type} [Fintype Q] {t : ℕ} (pts : Q → Fin t → B) (hp : ∀ q i, pts q i ∈ Dom₀) :
    Comp (L.stage Dom₀ As m ε₁ εζ εγ εq pts) fun φ => ∀ y : L.Words, ¬ (y.1.1 ∈ Set.range L.idx) → φ y = 0 := by
  intro cl T hT hcl
  let f : L.W × (Fin L.ν → Bool) → B[X] := fun i =>
    ∑ j : Fin L.H, monomial j (L.θ.repr (T ((L.idx i.1.1, i.2), j)) i.1.2)
  refine BlockRowFolds.last_stage_complete L h2 Dom₀ As m _ _ _ _ pts hp f (fun i => deg_sum_lt _ fun j _ =>
    (degree_monomial_le _ _).trans_lt (by exact_mod_cast j.2)) cl ?_
  have : L.words (∑ r, Pi.single (L.idx r) fun u => PolyMultLevels.fold L.θ fun a => f ((r, a), u)) = T := by
    funext ⟨⟨b, u⟩, j⟩
    show L.ent j _ = _
    rw [he, Finset.sum_apply]
    by_cases hb : b ∈ Set.range L.idx
    · obtain ⟨r, rfl⟩ := hb
      rw [sum_eq_single r (fun r' _ h => Pi.single_eq_of_ne (fun e => h (L.idx.injective e).symm) _) (by simp),
        Pi.single_eq_same, PolyMultLevels.fold, finsetSum_coeff, ← L.θ.sum_repr (T _)]
      refine sum_congr rfl fun a _ => ?_
      simp [f, coeff_monomial, Fin.val_inj, Algebra.smul_def, mul_comm]
    · rw [hT _ hb, sum_eq_zero fun r _ => Pi.single_eq_of_ne (fun e => hb ⟨r, e.symm⟩) _]; simp
  rwa [this]

#print axioms run_complete
#print axioms hand_complete
#print axioms inner_complete
end StageTowerChecks
