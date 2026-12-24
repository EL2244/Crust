import PolyMultipliers.GeneralTestBound
import PolyMultipliers.GeneratorDeltas
/-! Bounds on `𝗉(ν)` for the challenge generators: any law, lines, blocks, powers, fields and seeded bits. -/
open Polynomial Finset Module Submodule
open scoped Classical
namespace PolyMultLevels
variable {B K : Type} [Field B] [Field K] [Algebra B K] {Dom : Finset B} {M W Ch Γ V I Blk : Type}
  [Fintype W] [Fintype M] [Fintype Ch] [Fintype I] [Fintype Blk] [AddCommGroup V] [Module K V]
  {s e ν ς As k r : ℕ} {Y : Finset K} {Xb : Fin e → K[X]} {cls : Fin e → Γ}

/-- the image of the coordinate `((a, j), i)` -/
noncomputable def img (L : (W → K[X]) →ₗ[K] V) (Xb : Fin e → K[X]) (p : (Fin s × Fin e) × W) :
    Fin s → V := Pi.single p.1.1 (L (Pi.single p.2 (Xb p.1.2)))

variable (L : (W → K[X]) →ₗ[K] V)
lemma img_sum (c : Fin s × Fin e → W → K) (a : Fin s) :
    L (mult Xb c a) = (∑ p : (Fin s × Fin e) × W, c p.1 p.2 • img L Xb p) a := by
  have : mult Xb c a = ∑ j, ∑ i, c (a, j) i • Pi.single i (Xb j) := by
    funext i; simp [mult, Pi.single_apply, smul_eq_C_mul]
  simp [this, img, Fintype.sum_prod_type, Pi.single_apply]

lemma place_sum (pos : I → (Fin s × Fin e) × W) (c : I → K) (v : (Fin s × Fin e) × W → V) :
    ∑ p : (Fin s × Fin e) × W, place pos c p.1 p.2 • v p = ∑ x, c x • v (pos x) := by
  rw [← sum_fiberwise univ pos]
  refine sum_congr rfl fun p _ => ?_
  rw [place, sum_smul]
  exact sum_congr (by congr) fun x hx => by rw [(mem_filter.1 hx).2]

lemma img_span {pos : I → (Fin s × Fin e) × W} {a : Fin s} {γ : Γ} (h : Covers pos cls a γ)
    {ψ : W → K[X]} (hψ : ∀ i, ψ i ∈ grp Xb cls γ) :
    Pi.single a (L ψ) ∈ span K (Set.range fun x => img L Xb (pos x)) := by
  rw [← univ_sum_single ψ, map_sum, ← LinearMap.single_apply K, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have := hψ i
  generalize ψ i = p at this
  induction this using span_induction with
  | mem p hp =>
    obtain ⟨j, hj, rfl⟩ := hp
    obtain ⟨x, hx⟩ := h j i hj
    exact subset_span ⟨x, by simp only [hx]; rfl⟩
  | zero => simp
  | add x y _ _ a b => rw [Pi.single_add, map_add, map_add]; exact add_mem a b
  | smul a x _ b => rw [Pi.single_smul, map_smul, map_smul]; exact smul_mem _ _ b

lemma single_indep {ψ : Fin ν → V} (h : LinearIndependent K ψ) (c : Fin s × Fin ν → K)
    (hc : ∑ q, c q • (Pi.single q.1 (ψ q.2) : Fin s → V) ∈ (⊥ : Submodule K _)) : c = 0 :=
  funext fun q => Fintype.linearIndependent_iff.1 h (fun t => c (q.1, t)) (by
    simpa [Fintype.sum_prod_type, Pi.single_apply] using congrFun ((mem_bot K).1 hc) q.1) q.2

section
variable {I : Blk → Type} [∀ l, Fintype (I l)] (hY : Y.Nonempty) (γ : ∀ l, Gen K (I l))
  (pos : ∀ l, I l → (Fin s × Fin e) × W) {ψ : Fin ν → W → K[X]} {g : Fin ν → Γ}
  (hψ : ∀ ι i, ψ ι i ∈ grp Xb cls (g ι)) (hL : LinearIndependent K fun ι => L (ψ ι))
include hY hψ hL

theorem cover_coin_bound (asg : Fin s × Fin ν → Blk) (hc : ∀ q, Covers (pos (asg q)) cls q.1 (g q.2))
    (η : Blk → ℝ) (h0 : ∀ l, 0 ≤ η l) (hη : ∀ l, (γ l).Eta Y (Nat.card {q // asg q = l}) (η l))
    (v : Fin s → V) : Pr (fun χ : ∀ l, (γ l).Coins Y =>
      ∀ a, L (mult Xb (∑ l, place (pos l) ((γ l).vec (χ l))) a) = v a) ≤ ∏ l, η l := by
  refine (Pr_mono fun χ h => ?_).trans (seed' hY γ asg η h0 hη (fun l x => img L Xb (pos l x)) _
    (fun q => img_span L (hc q) (hψ q.2)) ⊥ (-v) (single_indep hL))
  simp only [img_sum] at h
  rw [mem_bot, neg_add_eq_zero, ← funext h]
  simp only [Finset.sum_apply, sum_smul]
  rw [sum_comm]
  simp only [place_sum]

theorem cover_coin_bound_free {Z I₀ : Type} [Fintype Z] [Fintype I₀] (c₀ : Z → I₀ → K)
    (pos₀ : I₀ → (Fin s × Fin e) × W) (asg : Fin s × Fin ν → Option Blk)
    (hc : ∀ q l, asg q = some l → Covers (pos l) cls q.1 (g q.2))
    (hc₀ : ∀ q, asg q = none → Covers pos₀ cls q.1 (g q.2)) (η : Blk → ℝ) (h0 : ∀ l, 0 ≤ η l)
    (hη : ∀ l, (γ l).Eta Y (Nat.card {q // asg q = some l}) (η l)) {η₀ : ℝ} (h0' : 0 ≤ η₀)
    (hη₀ : Hit c₀ (Nat.card {q // asg q = none}) η₀) (v : Fin s → V) :
    Pr (fun χ : (∀ l, (γ l).Coins Y) × Z => ∀ a,
      L (mult Xb (∑ l, place (pos l) ((γ l).vec (χ.1 l)) + place pos₀ (c₀ χ.2)) a) = v a) ≤
      (∏ l, η l) * η₀ := by
  refine (Pr_mono fun χ h => ?_).trans (seed_free hY γ asg η h0 hη c₀ h0' hη₀
    (fun l x => img L Xb (pos l x)) (fun x => img L Xb (pos₀ x)) _
    (fun q l h => img_span L (hc q l h) (hψ q.2)) (fun q h => img_span L (hc₀ q h) (hψ q.2)) ⊥ (-v)
    (single_indep hL))
  simp only [img_sum] at h
  rw [mem_bot, neg_add_eq_zero, ← funext h]
  simp only [Pi.add_apply, Finset.sum_apply, add_smul, sum_smul, sum_add_distrib]
  rw [sum_comm]
  simp only [place_sum]
end

lemma Pr_le_equiv {α β : Type} {_ : Fintype α} {_ : Fintype β} (e : α ≃ β) {E : α → Prop}
    {F : β → Prop} (h : ∀ a, E a → F (e a)) : Pr E ≤ Pr F := (Pr_mono h).trans_eq (Pr_equiv e F)

/-- any law -/
theorem bound_hit {Ch : Type} {_ : Fintype Ch} {c : Ch → (Fin s × Fin e) × W → K} {p : ℝ}
    (hp : 0 ≤ p) (h : Hit c (s * ν) p) :
    SpreadBound B (fun χ => mult Xb fun q i => c χ (q, i)) Xb cls ς ν p := by
  refine ⟨hp, fun R L ⟨ψ, g, hψ, _, hL⟩ v => ?_⟩
  have := cover_coin_bound_free (actL K L) (Y := {0}) (Blk := Empty) (I := fun _ => Empty) (by simp) (·.elim)
    (·.elim) hψ hL c id (fun _ => none) (fun _ l => l.elim) (fun _ _ _ _ _ => ⟨_, rfl⟩) (·.elim)
    (·.elim) (·.elim) hp (by simpa using h) v
  rw [Fintype.prod_empty, one_mul] at this
  refine (Pr_le_equiv (Equiv.uniqueProd _ _).symm fun χ h a => ?_).trans this
  refine (congrArg (fun c => act L (mult Xb c a)) ?_).trans (h a)
  funext q i
  simp [place, filter_eq']

theorem Gen.Eta.hit {γ : Gen K I} {d : ℕ} {η : ℝ} (hY : Y.Nonempty) (h : γ.Eta Y d η) :
    Hit (γ.vec (Y := Y)) d η := fun π hπ v => by
  rw [Pr_prod]
  refine le_trans ?_ (h π hπ)
  unfold Ex
  gcongr with σ
  have := mslice (Z := Unit) hY (0 : K →ₗ[K] Fin d → K) (fun _ => True) 0 zero_le_one
    (fun _ _ _ => Pr_le_one _) (π * γ.G σ).col LinearMap.id (π.mulVec (γ.shift σ) - v)
    (π * γ.G σ).rank ⊥ ⊥ (fun _ _ => trivial) (by simp) (by
      rw [finrank_bot, zero_add, bot_sup_eq]; exact (Matrix.rank_eq_finrank_span_cols _).le)
  rw [mul_one] at this
  refine (Pr_le_equiv (Equiv.prodUnique _ Unit).symm fun y hy => ?_).trans this
  rw [mem_bot, ← hy, Gen.vec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  funext x
  simp [Matrix.mulVec, dotProduct, mul_comm]

theorem bound_uniform (hY : Y.Nonempty) : SpreadBound B
    (fun y : (Fin s × Fin e) × W → Y => mult Xb fun q i => y (q, i)) Xb cls ς ν ((1 / #Y) ^ (s * ν)) :=
  bound_hit (c := fun (y : _ → Y) p => (y p : K)) (by positivity) fun π hπ v =>
    (Pr_le_equiv (Equiv.uniqueProd _ Unit).symm fun y hy => by simpa [Gen.vec] using hy).trans
      ((eta_uniform _).hit hY π hπ v)

lemma quota_inj {g : Fin ν → Γ} (h : ∀ γ, #{ι | g ι = γ} ≤ ς * #{j | cls j = γ}) :
    ∃ σ : Fin ν → Fin e × Fin ς, σ.Injective ∧ ∀ ι, cls (σ ι).1 = g ι := by
  have : ∀ γ, Nonempty ({ι // g ι = γ} ↪ {j // cls j = γ} × Fin ς) := fun γ =>
    Function.Embedding.nonempty_of_card_le (by
      simpa [Fintype.card_subtype, mul_comm] using h γ)
  have f := fun γ => (this γ).some
  refine ⟨fun ι => ((f _ ⟨ι, rfl⟩).1, (f _ ⟨ι, rfl⟩).2), fun ι ι' e => ?_, fun ι => (f _ _).1.2⟩
  have key : ∀ γ γ' (x : {ι // g ι = γ}) (y : {ι // g ι = γ'}), (f γ x).1.1 = (f γ' y).1.1 →
      (f γ x).2 = (f γ' y).2 → x.1 = y.1 := fun γ γ' x y h1 h2 => by
    obtain rfl : γ = γ' := by rw [← (f γ x).1.2, h1, (f γ' y).1.2]
    rw [(f γ).injective (Prod.ext (Subtype.ext h1) h2)]
  exact key _ _ _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)

/-- `ς` blocks on each line -/
theorem bound_lines (hY : Y.Nonempty) (γ : (Fin s × Fin e) × Fin ς → Gen K W) {η : ℝ} (h0 : 0 ≤ η)
    (hη : ∀ l, (γ l).Eta Y 1 η) : SpreadBound B (fun χ : ∀ l, (γ l).Coins Y =>
      mult Xb fun q => ∑ σ, (γ (q, σ)).vec (χ (q, σ))) Xb id ς ν (η ^ (s * ν)) := by
  refine ⟨pow_nonneg h0 _, fun R L ⟨ψ, g, hψ, hq, hL⟩ v => ?_⟩
  obtain ⟨σ, hσ, hg⟩ := quota_inj hq
  have := cover_coin_bound (actL K L) hY γ (fun l i => (l.1, i)) hψ hL (fun q => ((q.1, (σ q.2).1), (σ q.2).2))
    (fun q j i hj => ⟨i, by rw [show (σ q.2).1 = j from (hg _).trans hj.symm]⟩)
    (fun l => η ^ Nat.card {q : Fin s × Fin ν // ((q.1, (σ q.2).1), (σ q.2).2) = l})
    (fun _ => pow_nonneg h0 _) (fun l => by
      have : Nat.card {q : Fin s × Fin ν // ((q.1, (σ q.2).1), (σ q.2).2) = l} ≤ 1 :=
        Finite.card_le_one_iff_subsingleton.2 ⟨fun x y => by
          have := x.2.trans y.2.symm
          simp only [Prod.mk.injEq] at this
          exact Subtype.ext (Prod.ext this.1.1 (hσ (Prod.ext this.1.2 this.2)))⟩
      generalize Nat.card _ = d at this
      interval_cases d
      · simpa using eta_zero hY 0
      · simpa using hη l) v
  rw [prod_pow_eq_pow_sum, ← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv _),
    Nat.card_prod, Nat.card_fin, Nat.card_fin] at this
  refine (Pr_le_equiv (Equiv.refl _) fun χ h a => ?_).trans this
  refine (congrArg (fun c => act L (mult Xb c a)) ?_).trans (h a)
  funext q i
  simp [place, sum_filter, Fintype.sum_prod_type_right (α₁ := Fin s × Fin e), ite_and]

/-- blocks that partition the indices `(a, j)` and respect the groups -/
theorem bound_blocks (hY : Y.Nonempty) (blk : Fin s × Fin e → Blk)
    (hb : ∀ a j j', cls j = cls j' → blk (a, j) = blk (a, j')) (γ : ∀ l, Gen K (Block blk l × W))
    (η : Blk → ℝ) (h0 : ∀ l, 0 ≤ η l) (hη : ∀ l, (γ l).Eta Y (Nat.card (Block blk l)) (η l)) :
    SpreadBound B (fun χ : ∀ l, (γ l).Coins Y => mult Xb (coeffs γ χ)) Xb cls 1 e (∏ l, η l) := by
  refine ⟨prod_nonneg fun l _ => h0 l, fun R L ⟨ψ, g, hψ, hq, hL⟩ v => ?_⟩
  obtain ⟨σ, hσ, hg⟩ := quota_inj hq
  have inj : Function.Injective fun ι => (σ ι).1 := fun _ _ e =>
    hσ (Prod.ext e (Subsingleton.elim _ _))
  refine (Pr_mono fun χ h a => ?_).trans (cover_coin_bound (actL K L) hY γ (fun l x => (x.1.1, x.2)) hψ hL
    (fun q => blk (q.1, (σ q.2).1)) (fun q j i hj =>
      ⟨(⟨(q.1, j), hb _ _ _ (hj.trans (hg _).symm)⟩, i), rfl⟩) η h0 (fun l => ?_) v)
  · refine (congrArg (fun c => act L (mult Xb c a)) ?_).trans (h a)
    funext q i
    rw [Finset.sum_apply, Finset.sum_apply, sum_eq_single (blk q) _ (by simp), place,
      sum_eq_single (⟨q, rfl⟩, i) _ (by simp)]
    · rfl
    · rintro ⟨⟨q', _⟩, i'⟩ hx hne
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact absurd rfl hne
    · refine fun l _ hl => sum_eq_zero ?_
      rintro ⟨⟨q', rfl⟩, i'⟩ hx
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact absurd rfl hl
  · convert hη l using 1
    exact Nat.card_congr (((Equiv.refl _).prodCongr (Equiv.ofBijective _
      inj.bijective_of_finite)).subtypeEquiv fun q => Iff.rfl)

/-- independent sets of whole repetitions multiply -/
theorem bound_append {Ch' : Type} [Fintype Ch'] {s' : ℕ} {z : Ch → Fin s → W → K[X]}
    {z' : Ch' → Fin s' → W → K[X]} {p p' : ℝ} (h : SpreadBound B z Xb cls ς ν p)
    (h' : SpreadBound B z' Xb cls ς ν p') :
    SpreadBound B (fun χ : Ch × Ch' => Fin.append (z χ.1) (z' χ.2)) Xb cls ς ν (p * p') := by
  refine ⟨mul_nonneg h.1 h'.1, fun R L hL v => (Pr_prod_le h'.1 le_rfl
    (Bad := fun χ => ∀ a, act L (z χ a) = v (Fin.castAdd s' a)) (fun χ _ => (Pr_mono fun χ' h a => ?_).trans
      (h'.2 R L hL fun a => v (Fin.natAdd s a))) fun χ hχ => (Pr_false fun χ' h => hχ fun a => ?_).le).trans ?_⟩
  · simpa using h (Fin.natAdd s a)
  · simpa using h (Fin.castAdd s' a)
  · rw [add_zero]; exact mul_le_mul_of_nonneg_right (h.2 R L hL _) h'.1

theorem bound_pi {z : Ch → W → K[X]} {p : ℝ}
    (h : SpreadBound B (fun χ (_ : Fin 1) => z χ) Xb cls ς ν p) :
    SpreadBound B (fun (χ : Fin s → Ch) a => z (χ a)) Xb cls ς ν (p ^ s) := by
  refine ⟨pow_nonneg h.1 _, fun R L hL v => (Pr_le_equiv (Equiv.refl _) fun _ => id).trans
    ((Pr_pi fun a χ => act L (z χ) = v a).trans_le ((prod_le_prod₀ (fun _ _ => Pr_nonneg _)
      fun a _ => (Pr_mono fun χ h _ => h).trans (h.2 R L hL fun _ => v a)).trans_eq (by simp)))⟩

lemma SpreadBound.of_equiv {Ch' : Type} {_ : Fintype Ch'} (ε : Ch ≃ Ch') {z : Ch → Fin s → W → K[X]}
    {z' : Ch' → Fin s → W → K[X]} {p p' : ℝ} (h : SpreadBound B z' Xb cls ς ν p')
    (hz : ∀ χ, z χ = z' (ε χ)) (hp : p' ≤ p) : SpreadBound B z Xb cls ς ν p :=
  ⟨h.1.trans hp, fun R L hL v =>
    (Pr_le_equiv ε fun χ h => hz χ ▸ h).trans ((h.2 R L hL v).trans hp)⟩

/-- powers with seeds from any set `Sd` of field elements -/
theorem bound_powers {Sd : Type} [Fintype Sd] [Nonempty Sd] {ι : Sd → K} (hι : ι.Injective) {w : ℕ}
    (hw : 1 ≤ w) : SpreadBound B (fun χ : Fin s × Fin e → Sd × Sd => mult Xb
      fun q (i : Fin w) => ι (χ q).1 * ι (χ q).2 ^ (i : ℕ)) Xb id 1 ν
      ((w / Fintype.card Sd) ^ (s * ν)) := by
  let Al : Finset K := univ.image ι
  have hAl : #Al = Fintype.card Sd := card_image_of_injective _ hι
  let ε : Sd ≃ Al := (Equiv.ofInjective _ hι).trans (Equiv.subtypeEquivRight fun x => by simp [Al])
  have : Nonempty Al := ε.symm.nonempty
  have hc : (0 : ℝ) < Fintype.card Sd := by exact_mod_cast Fintype.card_pos
  refine (bound_lines (Y := Al) (Finset.nonempty_coe_sort.1 this) (fun _ => Gen.powers w Al)
    (by positivity) fun _ π hπ => (eta_one (Finset.nonempty_coe_sort.1 this) (delta_powers w)
      π hπ).trans ?_).of_equiv
    ⟨fun χ l => (ε (χ l.1).2, fun _ => ε (χ l.1).1),
      fun χ q => (ε.symm ((χ (q, 0)).2 ()), ε.symm (χ (q, 0)).1), fun χ => by simp,
      fun χ => by funext ⟨q, σ⟩; simp [Subsingleton.elim 0 σ]⟩ (fun χ => ?_) le_rfl
  · rw [hAl, ← add_div, Nat.cast_pred hw]
    have : (0 : ℝ) ≤ (w - 1) / Fintype.card Sd := div_nonneg (sub_nonneg.2 (by exact_mod_cast hw)) hc.le
    gcongr
    linarith
  · congr
    funext q i
    simp [Gen.vec, Matrix.mulVec, dotProduct, ε, mul_comm]

/-- one block: a generator over a large field `F`, mapped onto all coordinates `(a, j)` -/
theorem bound_field [Fintype K] {F : Type} [Field F] [Fintype F] [Algebra K F] {γ : Gen F W} {δ : ℝ}
    (h0 : 0 ≤ δ) (h : γ.Delta δ) {pr : F →ₗ[K] Fin s × Fin e → K} (hpr : Function.Surjective pr) :
    SpreadBound B (fun χ : γ.Coins univ => mult Xb fun q i => pr (γ.vec χ i) q) Xb cls ς ν
      ((1 / Fintype.card K) ^ (s * ν) + δ) := by
  let b := Module.finBasis K F
  let Φ : γ.Coins univ ≃ (γ.restrict b pr).Coins univ :=
    ⟨fun χ => (χ.1, fun q => ⟨b.repr (χ.2 q.2) q.1, mem_univ _⟩),
      fun χ => (χ.1, fun t => ⟨∑ x, (χ.2 (x, t) : K) • b x, mem_univ _⟩), fun χ => by simp,
      fun χ => Prod.ext rfl (funext fun q => Subtype.ext (by simp [Finsupp.single_apply]))⟩
  have := bound_hit (B := B) (Xb := Xb) (cls := cls) (ς := ς) (by positivity)
    ((eta_univ (delta_restrict b hpr h) h0 (s * ν)).hit univ_nonempty)
  refine SpreadBound.of_equiv Φ this (fun χ => ?_) le_rfl
  congr
  funext q i
  rw [vec_restrict]
  simp [Φ, Gen.vec, Matrix.mulVec, dotProduct]

lemma mult_deg (hX : IsBasis Xb) (c : Fin s × Fin e → W → K) (a : Fin s) (i : W) :
    (mult Xb c a i).degree < e :=
  deg_sum_lt _ fun j _ => deg_mul_lt (natDegree_C _).le (hX.2 j) le_rfl

variable [Nonempty W] {U₀ : Fin s → M → Dom → K} {U : W → M → Dom → B}
/-- the main case `e = ρ`, `ς = 1` -/
theorem main_case' (E : Type) [Field E] [Algebra K E] [Algebra B E] [IsScalarTower B K E]
    [Infinite E] (hk : 1 ≤ k) {Xb : Fin (r + 1) → K[X]} (hX : IsBasis Xb) {cls : Fin (r + 1) → Γ}
    {c : Ch → Fin s × Fin (r + 1) → W → K} {p : ℝ}
    (hp : SpreadBound B (fun χ => mult Xb (c χ)) Xb cls 1 (r + 1) p) (hA : k + 2 * r + 1 ≤ As) :
    Pr (fun χ => ¬ ForAllResponses (k + r) As U₀ U (mult Xb (c χ)) fun S => EachDenom E k r U S ∧
      (Nested Xb cls ∨ k + 3 * r ≤ #S → CommonDenom k r U S ∧ UniqueFrac k r U S)) ≤
      p * bin #Dom As (k + r) (r + 1) := by
  have := test_bound E (U₀ := U₀) (U := U) (r := r) (As := As) hk (by omega) le_rfl hX
    cls (fun χ => mult_deg hX (c χ)) (fun _ => p) (fun ν hν => by
      obtain rfl : ν = r + 1 := by omega
      exact hp) (by omega) (by omega) fun h => by omega
  rwa [Nat.sub_self, range_zero, sum_empty, add_zero, mul_comm _ p] at this

theorem main_case (hk : 1 ≤ k) {Xb : Fin (r + 1) → K[X]} (hX : IsBasis Xb) {cls : Fin (r + 1) → Γ}
    {c : Ch → Fin s × Fin (r + 1) → W → K} {p : ℝ}
    (hp : SpreadBound B (fun χ => mult Xb (c χ)) Xb cls 1 (r + 1) p) (hA : k + 2 * r + 1 ≤ As)
    (h : Nested Xb cls ∨ k + 3 * r ≤ As) :
    Pr (fun χ => ¬ ForAllResponses (k + r) As U₀ U (mult Xb (c χ)) fun S =>
      CommonDenom k r U S ∧ UniqueFrac k r U S) ≤ p * bin #Dom As (k + r) (r + 1) := by
  refine le_trans (Pr_mono fun _ => mt fun q g hg S hS hA => ?_)
    (main_case' (U₀ := U₀) (U := U) (AlgebraicClosure K) hk hX hp hA)
  exact (q g hg S hS hA).2 (h.imp_right (·.trans hA))

lemma Pr_comp_inj {A P Z : Type} [Fintype A] [Fintype P] [Fintype Z] [Nonempty Z] {g : A → P}
    (hg : g.Injective) (E : (A → Z) → Prop) : Pr (fun x : P → Z => E (x ∘ g)) = Pr E := by
  let ε : A ⊕ ↥(Set.range g)ᶜ ≃ P :=
    ((Equiv.ofInjective g hg).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  have := Pr_equiv (((ε.symm.arrowCongr (Equiv.refl Z)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans (Equiv.prodComm _ _)) fun q => E q.2
  rw [Pr_prod fun q : (↥(Set.range g)ᶜ → Z) × (A → Z) => E q.2] at this
  simp only [sum_const, card_univ, nsmul_eq_mul] at this
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)] at this
  exact this

omit [Nonempty W] [Fintype W] in
/-- seeds cut out of one uniform bit string -/
theorem seeded_bits [Algebra (ZMod 2) K] {w b : ℕ} (hw : 1 ≤ w) (hk : 1 ≤ k) {θ : Fin b → K}
    (hθ : LinearIndependent (ZMod 2) θ) {Pos : Type} [Fintype Pos]
    {pos : (Fin s × Fin (r + 1)) × Bool × Fin b → Pos} (hpos : pos.Injective) {Xb : ℕ → B[X]}
    (hX : ∀ j, (Xb j).degree = j) {U : Fin w → M → Dom → B} (hA : max (k + 3 * r) (k + 1) ≤ As) :
    Pr (fun ans : Pos → ZMod 2 => ¬ ForAllResponses (k + r) As U₀ U
      (fun a i => ∑ j : Fin (r + 1), C ((∑ l, ans (pos ((a, j), false, l)) • θ l) *
        (∑ l, ans (pos ((a, j), true, l)) • θ l) ^ (i : ℕ)) * (Xb j).map (algebraMap B K))
      fun S => CommonDenom k r U S ∧ UniqueFrac k r U S) ≤
      (w / 2 ^ b) ^ (s * (r + 1)) * bin #Dom As (k + r) (r + 1) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  have := main_case (U₀ := U₀) (U := U) (As := As) hk (isBasis_graded
    (Xb := fun j => (Xb j).map (algebraMap B K)) (fun j => by rw [degree_map, hX]) (r + 1))
    (bound_powers (ι := fun v : Fin b → ZMod 2 => ∑ l, v l • θ l) ((injective_iff_map_eq_zero
      (Fintype.linearCombination (ZMod 2) θ)).2 fun c hc =>
        funext (Fintype.linearIndependent_iff.1 hθ c hc)) hw) (by omega) (Or.inr (by omega))
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_two] at this
  let Φ : ((Fin s × Fin (r + 1)) × Bool × Fin b → ZMod 2) ≃
      (Fin s × Fin (r + 1) → (Fin b → ZMod 2) × (Fin b → ZMod 2)) :=
    ⟨fun x q => (fun l => x (q, false, l), fun l => x (q, true, l)),
      fun χ p => (if p.2.1 then (χ p.1).2 else (χ p.1).1) p.2.2,
      fun x => by funext ⟨q, h, l⟩; cases h <;> rfl, fun χ => rfl⟩
  refine (Pr_mono fun ans h => ?_).trans ((Pr_comp_inj hpos _).le.trans
    ((Pr_le_equiv Φ fun _ => id).trans this))
  exact h
end PolyMultLevels
