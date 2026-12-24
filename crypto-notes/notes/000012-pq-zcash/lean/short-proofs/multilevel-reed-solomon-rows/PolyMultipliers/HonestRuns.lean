import PolyMultipliers.OneRowTest
import PolyMultipliers.PinnedTower
import PolyMultipliers.LongNameFreshKey
/-! Honest runs of the levels. -/
open Polynomial Finset Module
open scoped Classical NNReal
set_option linter.unusedSectionVars false
namespace PolyMultLevels
variable {B K F L I W M Ch Uu Ξ Y Y' St O Msg : Type} [Field B] [Field K] [Field F] [Field L]
  [Algebra B K] [Algebra B F] [Algebra B L] [Fintype I] [Fintype W] [Fintype M] [Fintype Ch]
  [Fintype Uu] [Fintype Ξ] {Dom : Finset B} {s N k μ : ℕ}

lemma complete_scale {good : O → Prop} (ℓ : ℕ) (π : Proto O) (h : π.Complete good) :
    (π.times ℓ).Complete good := by
  induction π with
  | done o => exact h
  | send _ _ ih => exact h.imp fun m hm => ih m hm
  | coin _ _ _ ih => exact fun c => ih c (h c)

lemma honest_row {σ : Split B B I μ} {H d : ℕ} {ζ : F} {y : W × I → F} {Φ : B[X] → F} {ψ : W → B[X]}
    (hR : Realises σ ζ y d Φ ψ) (f : Table B (W × I) H) (Dom : Finset B) :
    (∑ i, ψ i * σ.asm fun u => f (i, u)).degree < (μ * H + d : ℕ) ∧
      Φ (∑ i, ψ i * σ.asm fun u => f (i, u)) = (fold y fun j => (f j : B[X])).eval ζ ∧
      passing (univ : Finset Dom) (fun i x => ev (σ.asm fun u => f (i, u)) x) ψ
        (∑ i, ψ i * σ.asm fun u => f (i, u)) = univ :=
  ⟨deg_sum_lt _ fun i _ => deg_mul_lt (hR.deg i) (σ.asm_deg fun u => mem_degreeLT.1 (f (i, u)).2) le_rfl,
    hR.apply_asm fun j => (f j : B[X]), filter_true_of_mem fun x _ => by simp only [ev_sum, ev_mul]⟩

theorem late_complete [FiniteDimensional B F] (σ : Split B B I μ) {H t ℒ : ℕ} {ε' : ℝ≥0}
    {z : Ch → W → B[X]} (hz : ∀ χ i, (z χ i).natDegree ≤ t) {Z : Finset F} {π : St → Proto O}
    {y : O → W × I → F} {Adm : O → Set F[X]} {Φ : O → F → B[X] → F} {Mu : O → F → W → B[X]}
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) (finrank B F * μ + t) (Φ o ζ) (Mu o ζ)) (st : St)
    (f : Table B (W × I) H) (hπ : (π st).Complete fun o => fold (y o) (fun j => (f j : B[X])) ∈ Adm o) :
    (late W Dom (fun st => (π st).times ℒ) H ε' Z Ch).Complete fun p => p.st = st ∧
      (p.U = fun i x => ev (σ.asm fun u => f (i, u)) x) ∧
      ∃ G : B[X], G.degree < (μ * H + finrank B F * μ + t : ℕ) ∧ p.h ∈ Adm p.out ∧
        Φ p.out p.ζ G = p.h.eval p.ζ ∧
        passing univ p.U (fun i => Mu p.out p.ζ i + aeval σ.sg (minpoly B p.ζ) * z p.χ i) G = univ := by
  refine ⟨fun i x => ev (σ.asm fun u => f (i, u)) x, st, (Proto.complete_bind _ _).2
    ((complete_scale ℒ _ hπ).mono fun o ho => ?_)⟩
  refine ⟨⟨_, mem_degreeLT.2 (fold_deg (y o) fun j => mem_degreeLT.1 (f j).2)⟩, fun c => ?_⟩
  obtain ⟨a, b, e⟩ := honest_row ((hR o c.1 c.1.2).late (hz c.2)) f Dom
  exact ⟨rfl, rfl, _, (add_assoc (μ * H) _ t).symm ▸ a, ho, b, e⟩

theorem projection_complete [Fintype B] [FiniteDimensional B F] (σ : Split B B I μ) {w e τ H : ℕ}
    {ε₁ ε₂ ε₃ : ℝ≥0} {Z : Finset F} {π : Proto O} {y : O → Fin w × I → F} {Adm : O → Set F[X]}
    {Φ : O → F → B[X] → F} {Mu : F → Fin w → B[X]} {δ N₁ : ℕ} (hδ : δ = finrank B F * μ) (he : 0 < e)
    (hN₁ : N₁ = μ * H + δ + e - 1)
    (hR : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) (δ + (e - 1)) (Φ o ζ) (Mu ζ)) (f : Table B (Fin w × I) H)
    (hπ : π.Complete fun o => fold (y o) (fun j => (f j : B[X])) ∈ Adm o) :
    (projection B w e τ H Z ε₁ π ε₂ ε₃).Complete fun p =>
      ∃ G, Survives (fun a (x : Dom) => ev (σ.asm fun u => f (a, u)) x) N₁ #Dom p.χ p.υ
          (lateMult (Mu p.ζ) (aeval σ.sg (minpoly B p.ζ)) p.z) G ∧
        p.h ∈ Adm p.out ∧ Φ p.out p.ζ G = p.h.eval p.ζ := by
  subst hδ
  refine fun χ => ⟨fun a j => aeval (χ j).1 (σ.asm fun u => f (a, u)), (Proto.complete_bind _ _).2
    (hπ.mono fun o ho => ?_)⟩
  refine ⟨⟨_, mem_degreeLT.2 (fold_deg (y o) fun j => mem_degreeLT.1 (f j).2)⟩, fun ζ z => ?_⟩
  obtain ⟨a, b, e⟩ := honest_row ((hR o ζ ζ.2).late fun i => natDegree_le_pred (poly_degree (z i))) f Dom
  refine ⟨_, ⟨deg_lt_mono a (by omega), fun j => ?_, ?_⟩, ho, b⟩
  · simp only [map_sum, map_mul (aeval (χ j).1) (_ + _), lateMult]
  · exact ((congrArg card e).trans (Fintype.card_coe _)).ge

theorem level_honest {e : ℕ} {Off : Set (Fin s → M → Dom → K)} {z : Ch → Fin s → W → K[X]}
    {ε₁ ε₂ : ℝ≥0} {name : Uu → Resp K M s N → Y} {name' : Ξ → Resp K M s N → Y'} {π : St → Proto O}
    {fin : O → Msg → Final (W × M) L} (hz : ∀ χ a i, (z χ a i).natDegree ≤ e) (hN : k + e ≤ N)
    (hOff : 0 ∈ Off) (f : W × M → B[X]) (hf : ∀ i, (f i).degree < k) (st : St)
    (hπ : ((π st).bind fun o => .send Msg fun m => .done (fin o m)).Complete fun o =>
      o.ok ∧ ∀ E ∈ o.eqs, ∀ x : Dom, atPoint E x (fun i => ev (f i) x) = 0) :
    (level Off ε₁ z name ε₂ name' π).Complete fun p => p.st = st ∧
      p.U₀ = 0 ∧ (p.U = fun i c => ev (f (i, c))) ∧
      ∃ f', p.named f'.1 ∧ (p.state fin f').accepts Set.univ := by
  refine ⟨(⟨0, hOff⟩, fun i c => ev (f (i, c))), fun c => ?_⟩
  let g : Resp K M s N := fun a m => ⟨∑ i, z c.1 a i * (f (i, m)).map (algebraMap B K), mem_degreeLT.2
    (deg_sum_lt _ fun i _ => deg_mul_lt (hz _ a i) (by rw [degree_map]; exact hf _) hN)⟩
  refine ⟨name c.2 g, fun ξ => ⟨name' ξ g, st, (Proto.complete_bind _ _).2
    (((Proto.complete_bind _ _).1 hπ).mono fun o ⟨m, hm⟩ => ⟨rfl, rfl, rfl, (g, m), ⟨rfl, rfl⟩, hm.1,
      fun x _ => ⟨mem_agree.2 fun a m => ?_, fun E hE => hm.2 E hE x⟩⟩)⟩⟩
  simp [g, ev_sum, ev_map]

theorem long_complete {R Ky : Type} [Fintype R] [Fintype Ky] {e kt : ℕ} {Dom' : Finset B}
    {Off : Set (Fin s → M → Dom → K)} {z : Ch → Fin s → W → K[X]} {ε₁ ε₂ ε₃ : ℝ≥0}
    {name : Uu → Resp K M s N → Resp B R 1 kt} {hash : Ky → Resp B R 1 kt → Y}
    {name' : Ξ → Resp K M s N → Y'} {π : St → Proto O} {fin : O → Msg → Final (W × M) L}
    (hz : ∀ χ a i, (z χ a i).natDegree ≤ e) (hN : k + e ≤ N) (hOff : 0 ∈ Off) (f : W × M → B[X])
    (hf : ∀ i, (f i).degree < k) (st : St)
    (hπ : ((π st).bind fun o => .send Msg fun m => .done (fin o m)).Complete fun o =>
      o.ok ∧ ∀ E ∈ o.eqs, ∀ x : Dom, atPoint E x (fun i => ev (f i) x) = 0) :
    (longLevel' Off Dom' ε₁ z name ε₂ hash ε₃ name' π).Complete fun p => p.1.st = st ∧
      p.1.U₀ = 0 ∧ (p.1.U = fun i c => ev (f (i, c))) ∧
      ∃ f', p.1.named f'.1 ∧ (p.1.state fin f').accepts Set.univ ∧ p.2 f'.1 = univ := by
  refine ⟨(⟨0, hOff⟩, fun i c => ev (f (i, c))), fun c => ?_⟩
  let g : Resp K M s N := fun a m => ⟨∑ i, z c.1 a i * (f (i, m)).map (algebraMap B K), mem_degreeLT.2
    (deg_sum_lt _ fun i _ => deg_mul_lt (hz _ a i) (by rw [degree_map]; exact hf _) hN)⟩
  refine ⟨fun a i x => ev (name c.2 g a i).1 x, fun κ => ⟨hash κ (name c.2 g), fun ξ => ⟨name' ξ g, st,
    (Proto.complete_bind _ _).2 (((Proto.complete_bind _ _).1 hπ).mono fun o ⟨m, hm⟩ =>
      ⟨rfl, rfl, rfl, (g, m), ⟨rfl, rfl⟩, ⟨hm.1, fun x _ => ⟨mem_agree.2 fun a m => ?_, fun E hE => hm.2 E hE x⟩⟩,
        by simp⟩)⟩⟩⟩
  simp [g, ev_sum, ev_map]

lemma folds_aux [Fintype F] {V T : Type} [AddCommGroup V] [Module F V]
    (val : ∀ R : ℕ, T → ((Fin R → Bool) → V) →ₗ[F] F) (pt : ℕ → T → F) (ε : ℝ≥0) : ∀ (R : ℕ),
    (∀ R' < R, ∀ t f, val (R' + 1) t f = val R' t (fun b => f (Fin.cons false b)) +
      pt R' t * val R' t fun b => f (Fin.cons true b) - f (Fin.cons false b)) →
    ∀ (w : (Fin R → Bool) → Dual F V) (c : F) (f : (Fin R → Bool) → V) (good : _ → Prop),
      (cubeRounds R w c).Complete good → (foldRounds pt ε R w c fun t => val R t f).Complete fun o =>
        good o.1 ∧ ∀ t, val 0 t (fun _ => ∑ b, eqw o.1.1 b • f b) = o.2 t
  | 0, _, w, c, f, good, h => ⟨h, fun t => congrArg _ (_root_.funext fun b => by
      simp [eqw, Fintype.sum_subsingleton _ b, - univ_unique])⟩
  | R + 1, hc, w, c, f, good, h => by
    obtain ⟨q, hq⟩ := h
    refine ⟨(fun t => val R t fun b => f (Fin.cons true b) - f (Fin.cons false b), q), fun α =>
      (Proto.complete_bind _ _).2 ?_⟩
    have := folds_aux val pt ε R (fun R' h => hc R' (by omega)) _ _ ((fun b => f (Fin.cons false b)) +
      α • fun b => f (Fin.cons true b) - f (Fin.cons false b)) _ ((Proto.complete_bind _ _).1 (hq α))
    simp only [fold_cons] at this
    have e : (fun t => val (R + 1) t f - pt R t * val R t (fun b => f (Fin.cons true b) -
        f (Fin.cons false b)) + α * val R t fun b => f (Fin.cons true b) - f (Fin.cons false b)) =
        fun t => val R t ((fun b => f (Fin.cons false b)) +
          α • fun b => f (Fin.cons true b) - f (Fin.cons false b)) := _root_.funext fun t => by
      rw [hc R (Nat.lt_succ_self _), map_add, map_smul, smul_eq_mul]; ring
    rw [← e] at this
    exact this

theorem folds_complete [Fintype F] {V T : Type} [AddCommGroup V] [Module F V] {R : ℕ}
    (val : ∀ R : ℕ, T → ((Fin R → Bool) → V) →ₗ[F] F) (pt : ℕ → T → F)
    (hc : ∀ R' < R, ∀ t f, val (R' + 1) t f = val R' t (fun b => f (Fin.cons false b)) +
      pt R' t * val R' t fun b => f (Fin.cons true b) - f (Fin.cons false b)) (ε : ℝ≥0)
    (w : (Fin R → Bool) → Dual F V) (f : (Fin R → Bool) → V) :
    (foldRounds pt ε R w (∑ b, w b (f b)) fun t => val R t f).Complete fun o =>
      o.1.2.1 (∑ b, eqw o.1.1 b • f b) = o.1.2.2 ∧
        ∀ t, val 0 t (fun _ => ∑ b, eqw o.1.1 b • f b) = o.2 t :=
  folds_aux val pt ε R hc w _ f _ (cube_complete R w f)

lemma word_onto (σ : Split B B I μ) {H c : ℕ} (θ : Basis (Fin c) B F) (g : degreeLT F (μ * H))
    (Dom : Finset B) : ∃ f : Table B (Fin c × I) H, g.1 = σ.word θ f ∧
      ∀ a (x : Dom), ev (σ.asm fun u => f (a, u)) x = θ.repr (ev g.1 x) a := by
  refine ⟨fun j => ⟨σ.cmp (desc (θ.coord j.1) g.1) j.2, mem_degreeLT.2
    (σ.cmp_deg ((desc_deg _ _).trans_lt (mem_degreeLT.1 g.2)) _)⟩, ?_, fun a x => ?_⟩
  · ext n
    simp only [Split.word, σ.asm_cmp, finsetSum_coeff, coeff_C_mul, coeff_map, desc_coeff,
      Basis.coord_apply]
    conv_lhs => rw [← θ.sum_repr (g.1.coeff n)]
    exact sum_congr rfl fun a _ => by rw [Algebra.smul_def, mul_comm]
  · simp only [σ.asm_cmp, desc_ev, Basis.coord_apply]

theorem tower_complete {O' : Type} [Fintype B] [Fintype F] {H c e τ' δ N₁ l R τ : ℕ}
    (σ : Split B B I μ) (θ : Basis (Fin c) B F)
    {cells : degreeLT F (μ * H) →ₗ[F] (Fin l → Bool) → F} (hc : Function.Injective cells)
    {ε₁ ε ε₂ ε₃ ε₄ : ℝ≥0} (f : (Fin R → Bool) → degreeLT F (μ * H))
    {π₀ : (Fin τ → (Fin R → F) × (Fin l → F)) → (Fin τ → F) → Proto O}
    {ω : O → (Fin R → Bool) → Dual F (degreeLT F (μ * H))} {cl : O → F}
    (h₀ : ∀ χ v, (π₀ χ v).Complete fun o => ∑ b, ω o b (f b) = cl o) {Z : Finset F}
    {Adm : O' → Set F[X]} {π : (Fin τ → (Fin R → F) × (Fin l → F)) →
      ((Fin R → F) × Dual F (degreeLT F (μ * H)) × F) × (Fin τ → F) → Proto O'}
    {Φ : O' → F → B[X] → F} {Mu : F → Fin c → B[X]} {y : O' → Fin c × I → F}
    (hπ : ∀ χ o (f' : Table B (Fin c × I) H) (g : degreeLT F (μ * H)), g.1 = σ.word θ f' →
      o.1.2.1 g = o.1.2.2 → (∀ t, tableExt cells ![] (χ t).2 (fun _ => g) = o.2 t) →
      (π χ o).Complete fun o' => fold (y o') (fun j => (f' j : B[X])) ∈ Adm o')
    (hδ : δ = c * μ) (he : 0 < e) (hN₁ : N₁ = μ * H + δ + e - 1)
    (hM : ∀ o, ∀ ζ ∈ Z, Realises σ ζ (y o) (δ + (e - 1)) (Φ o ζ) (Mu ζ)) :
    let U := fun (ξ : Fin R → F) a (x : Dom) => θ.repr (∑ b, eqw ξ b • ev (f b).1 x) a
    let ψ := fun p : Proj B F O' c e τ' => lateMult (Mu p.ζ) (aeval σ.sg (minpoly B p.ζ)) p.z
    (Proto.coin ε₁ (Fin τ → (Fin R → F) × (Fin l → F)) fun χ => .send (Fin τ → F) fun v =>
      (π₀ χ v).bind fun o₀ =>
      (foldRounds (fun i t => if h : i < R then (χ t).1 (Fin.rev ⟨i, h⟩) else 0) ε R (ω o₀) (cl o₀)
        v).bind fun o =>
      (projection B c e τ' H Z ε₂ (π χ o) ε₃ ε₄).bind fun p => .done ((χ, v, o₀), o.1.1, p)).Complete
      fun (_, ξ, p) => ∃ G, Survives (U ξ) N₁ #Dom p.χ p.υ (ψ p) G ∧
        p.h ∈ Adm p.out ∧ Φ p.out p.ζ G = p.h.eval p.ζ := by
  intro U ψ χ
  have := Module.Finite.of_basis θ
  obtain ⟨col, val, -, -, v0, vs, -⟩ := pinned_hyps (Dom := Dom) hc le_rfl R
  refine ⟨fun t => val R (χ t) f, (Proto.complete_bind _ _).2 ((h₀ χ _).mono fun o₀ ho => ?_)⟩
  have h1 := folds_complete (fun R t => val R (χ t))
    (fun i t => if h : i < R then (χ t).1 (Fin.rev ⟨i, h⟩) else 0) (fun R' h t => vs R' h (χ t)) ε
    (ω o₀) f
  rw [ho] at h1
  refine (Proto.complete_bind _ _).2 (h1.mono fun o ho => (Proto.complete_bind _ _).2 ?_)
  obtain ⟨f', a, b⟩ := word_onto σ θ (∑ b, eqw o.1.1 b • f b) Dom
  have e1 : (fun a (x : Dom) => ev (σ.asm fun u => f' (a, u)) x) = U o.1.1 := by
    funext a x
    simp [b, U, ev_sum]
  have h2 := projection_complete (Dom := Dom) (τ := τ') (ε₁ := ε₂) (ε₂ := ε₃) (ε₃ := ε₄) σ
    (by rw [finrank_eq_card_basis θ, Fintype.card_fin, hδ]) he hN₁ hM f'
    (hπ χ o f' _ a ho.1 fun t => (v0 _ _).symm.trans (ho.2 t))
  rw [e1] at h2
  exact h2

theorem tower_rounds_complete [Fintype F] {H w l n : ℕ} (θ : Fin w → F)
    (ω : (Fin l → Bool) → (Fin n → Bool) → Dual F F[X]) (v : (Fin l → Bool) → F)
    (f : Table B (Fin w × (Fin n → Bool)) H)
    (h : ∀ c, ∑ u, ω c u (fold θ fun a => (f (a, u) : B[X])) = v c) :
    (handDown 0 (fun _ : Unit => ω) fun _ => v).Complete fun o =>
      o.2.1 (fold (fun j => θ j.1 * eqw o.1 j.2) fun j => (f j : B[X])) = o.2.2 := by
  intro c
  have := cube_complete n (fun b => ∑ a, eqw c.2 a • ω a b) fun u => fold θ fun a => (f (a, u) : B[X])
  have e : ∑ b, (∑ a, eqw c.2 a • ω a b) (fold θ fun a => (f (a, b) : B[X])) = ∑ a, eqw c.2 a * v a := by
    simp only [← h, mul_sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact sum_comm
  rw [e] at this
  refine this.mono fun o ho => Eq.trans ?_ ho
  simp only [fold, Fintype.sum_prod_type_right, C_mul', smul_sum, smul_smul, mul_comm]
end PolyMultLevels
