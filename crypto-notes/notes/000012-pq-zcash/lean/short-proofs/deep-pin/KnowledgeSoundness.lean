import StateRestoration
import BlockFold

/-! Round-by-round knowledge soundness of the deep pin. -/
open Polynomial Finset
namespace DeepPinKnowledge
open StateRestoration Fold DeepPin
open ComposedSoundness (Pr Pr_mono Pr_false Pr_nonneg)
set_option linter.unusedSectionVars false

section Uniq
variable {F ι R : Type} [Field F] [Fintype ι] [DecidableEq ι] [Fintype R]

lemma red_dvd {π π' : PG F R} (h : Red π) (hc : cross π π' = 0) : π.1 ∣ π'.1 := by
  obtain ⟨-, a, b, e⟩ := h
  refine ⟨a * π'.1 + ∑ i, b i * π'.2 i, ?_⟩
  have : ∀ i, π.1 * (b i * π'.2 i) = b i * π.2 i * π'.1 := fun i => by
    have : π.2 i * π'.1 - π'.2 i * π.1 = 0 := congrFun hc i
    linear_combination (-b i) * this
  rw [mul_add, mul_sum]; simp only [this]; rw [← sum_mul]
  linear_combination (-π'.1) * e

lemma red_eq {π π' : PG F R} (h : Red π) (h' : Red π') (hc : cross π π' = 0) : π = π' := by
  have c : ∀ i, π.2 i * π'.1 - π'.2 i * π.1 = 0 := congrFun hc
  have e : π.1 = π'.1 := eq_of_monic_of_associated h.1 h'.1 (associated_of_dvd_dvd (red_dvd h hc)
    (red_dvd h' (funext fun i => by
      show π'.2 i * π.1 - π.2 i * π'.1 = 0
      linear_combination -c i)))
  refine Prod.ext e (funext fun i => mul_right_cancel₀ h'.1.ne_zero ?_)
  have := c i; rw [e] at this; exact sub_eq_zero.1 this

/-- the linear-algebra extractor has a unique output -/
theorem ker_unique {A : Type} [AddCommGroup A] [Module F A] {x : ι → F} {v : ι → R → F} {κ : ℕ}
    {W : ι → A} {E : Finset ι} (hE : Tr x E) {π π' : PG F R} (h : Red π) (h' : Red π')
    (k : Ker x v κ W E π) (k' : Ker x v κ W E π') : π = π' := by
  obtain ⟨l, hl, l0, hk⟩ := k.1
  obtain ⟨s, hs⟩ := Function.ne_iff.1 l0
  have sE : s ∈ E := by_contra fun n => hs (hl.1 s n)
  have hp : (pg x v E l).1 ≠ 0 := fun e => by
    have := congrArg (eval (x s)) e
    simp only [pg, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X, eval_zero] at this
    rw [sum_eq_single_of_mem s sE fun s' _ n => by
      rw [prod_eq_zero (mem_erase.2 ⟨n.symm, sE⟩) (sub_self _), mul_zero]] at this
    refine mul_ne_zero hs (prod_ne_zero_iff.2 fun s' h => sub_ne_zero.2 fun e => ?_) this
    exact (mem_erase.1 h).1 (hE (mem_erase.1 h).2 sE e.symm)
  refine red_eq h h' (funext fun i => mul_right_cancel₀ hp ?_)
  have a := congrFun (k.2 l hl hk) i
  have b := congrFun (k'.2 l hl hk) i
  simp only [cross, Pi.zero_apply] at a b ⊢
  linear_combination π'.1 * a - π.1 * b

/-- Extraction succeeds with property Pw: the points passing the column check contain a transversal
a-set, and on EVERY such set the kernel extractor outputs a reduced π with Pw π. -/
def Good {A : Type} [AddCommGroup A] [Module F A] (x : ι → F) (v : ι → R → F) (κ a : ℕ) (W : ι → A)
    (ok : ι → Prop) (Pw : PG F R → Prop) : Prop :=
  (∃ E, Tr x E ∧ E.card = a ∧ ∀ s ∈ E, ok s) ∧
  ∀ E, Tr x E → E.card = a → (∀ s ∈ E, ok s) → ∃ π, Red π ∧ Ker x v κ W E π ∧ Pw π

open Classical in
lemma few {x : ι → F} {a : ℕ} {ok : ι → Prop} (h : ¬ ∃ E, Tr x E ∧ E.card = a ∧ ∀ s ∈ E, ok s) :
    ((univ.filter ok).image x).card < a := by
  by_contra hc
  obtain ⟨A, h1, h2⟩ := exists_subset_card_eq (not_lt.1 hc)
  obtain ⟨E, e1, e2, e3⟩ := exists_subset_injOn_image_eq_of_surjOn (f := x) {s | ok s} A fun a ha => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 (h1 ha)
    exact ⟨s, ComposedSoundness.mf hs, rfl⟩
  exact h ⟨E, e2, by rw [← card_image_of_injOn e2, e3, h2], fun s hs => e1 hs⟩

lemma quo_poly {B : Type} [CommRing B] [Algebra F B] {κ : ℕ} (hκ : 1 ≤ κ) (θ : B) (hθ : Gen F θ 2)
    (ψ : R → B) (f : R → F[X]) (hf : ∀ i, (f i).natDegree ≤ κ) : ∃ c : Fin κ → B, ∀ a : F,
    quo θ ψ (∑ i, ψ i * aeval θ (f i)) a (fun i => (f i).eval a) = ∑ t : Fin κ, a ^ (t : ℕ) • c t := by
  nontriviality B using exists_const
  set P : B[X] := ∑ i, C (ψ i) * (f i).map (algebraMap F B) with hP
  have hd : P.natDegree ≤ κ := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hf i))
  have hq : (P /ₘ (X - C θ)).natDegree < κ := by
    rw [natDegree_divByMonic _ (monic_X_sub_C θ), natDegree_X_sub_C]; omega
  refine ⟨fun t => (P /ₘ (X - C θ)).coeff t, fun a => ?_⟩
  have ev : ∀ u, P.eval u = ∑ i, ψ i * aeval u (f i) := fun u => by
    simp [hP, eval_finsetSum, eval_map_algebraMap]
  have hu : IsUnit (algebraMap F B a - θ) := by
    have := (hθ (X - C a) (X_sub_C_ne_zero a) (by simp)).neg
    simpa using this
  have e := congrArg (eval (algebraMap F B a)) (modByMonic_add_div P (X - C θ))
  rw [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_C, eval_mul, eval_eq_sum_range' hq, Finset.sum_range,
    ev, ev] at e
  simp only [aeval_algebraMap_apply_eq_algebraMap_eval, eval_sub, eval_X, eval_C] at e
  simp only [quo, Algebra.smul_def, map_pow, mul_comm (algebraMap F B _) (ψ _), ← e,
    mul_comm (algebraMap F B a ^ _)]
  rw [add_sub_cancel_left, mul_right_comm, Ring.mul_inverse_cancel _ hu, one_mul]
end Uniq

variable {F0 F K K' K0 S G R X ι Ω Qs : Type} [Field F0] [Field F] [Field K] [Fintype K]
  [Field K'] [Finite K'] [Algebra F K'] [Field K0] [Finite K0] [Algebra F K0]
  [CommRing S] [Nontrivial S] [Algebra F S] [Module K S] [Module F0 S] [Algebra F0 K]
  [AddCommGroup G] [Module F G] [Fintype G] [Fintype R] [Fintype ι] [DecidableEq ι]
  [Fintype Ω] [Fintype Qs]

/-- public data of the block fold; witness space R → Fin b → S, k1 = m+1 -/
structure FPar (F K K' S R Qs : Type) [Field F] [Field K] [Field K'] [Algebra F K'] [CommRing S]
    [Algebra F S] [Module K S] [Fintype R] (b m : ℕ) where
  T : F[X]
  hT : Blk T b
  t0 : S
  tr : S → K
  Bh : ((R → Fin b → S) →ₗ[K] K) → R → Fin b → F[X]
  hB : ∀ l i c, (Bh l i c).natDegree ≤ m
  hrep : ∀ l s, l s = tr (∑ i, ∑ c, aeval t0 (Bh l i c) * s i c)
  Zs : Finset K'
  ψ : ((R → Fin b → S) →ₗ[K] K) → (ζ : K') → R → Rt T ζ
  hψ : ∀ l ζ i (c : Fin b), co hT ζ (b - 1) (ψ l ζ i * th T ζ ^ (c : ℕ)) = aeval ζ (Bh l i c)
  pos : Qs → Finset F

variable {b m : ℕ} (pp : FPar F K K' S R Qs b m)

instance (ζ : K') : Finite (Rt pp.T ζ) :=
  have := (pp.hT.mon' ζ).finite_adjoinRoot
  Module.finite_of_finite K'

/-- the ζ round -/
lemma fold_bad {κ σ : ℕ} (hk : κ + 1 = b * (m + 1)) (π : PG F R) (hp : π.1 ≠ 0) (hn : nrm κ π ≤ σ)
    (hu : IsUnit (aeval pp.t0 (nu pp.T π.1))) (l y) (hy : l (sstar pp.hT pp.t0 π) ≠ y) (h : F[X]) :
    Pr (fun ζ : pp.Zs => h.natDegree ≤ 2 * m ∧ pp.tr (aeval pp.t0 h) = y ∧ ∃ y',
      co pp.hT ζ.1 (b - 1) y' = aeval ζ.1 h ∧ Fit (th pp.T ζ.1) (pp.ψ l ζ.1) y' π)
      ≤ ((2 * m + σ : ℕ) : ℚ) / pp.Zs.card := by
  by_cases H : h.natDegree ≤ 2 * m ∧ pp.tr (aeval pp.t0 h) = y
  · obtain ⟨Q, q0, q1, q2⟩ := fold_step pp.hT hk pp.t0 π hp hn hu pp.tr (pp.Bh l) (pp.hB l) h H.1
      (by rw [H.2, ← pp.hrep]; exact hy)
    refine le_trans (Pr_mono ?_) (Pr_root pp.Zs q0 q1)
    rintro ζ ⟨-, -, y', a1, a2⟩
    exact q2 K' ζ.1 _ _ _ (pp.hψ l ζ.1) a1 a2
  · rw [Pr_false fun _ h => H ⟨h.1, h.2.1⟩]; positivity

variable (G ι) in
/-- The deep-pin tree. Grinding: g1 pin, P.g the middle step (g2 in its instances; g3 and g4 its later rounds), g4 descent, g5 ζ, g6 γ, g7 queries.
A leaf is true iff all checks pass and cl(statement, Good ..) holds. -/
noncomputable def dp (ξ : Ω → K0) (φ : Ω → R → K0) (κ a : ℕ) (P : Mid F0 K (R → Fin b → S) X)
    (D : Desc K (R → Fin b → S) F0) (g1 g4 g5 g6 g7 : ℕ)
    (cl : X → ((PG F R → Prop) → Prop) → Prop) : Tree :=
  .round g1 (X × (ι → F) × (ι → R → F)) Ω inferInstance fun ⟨st, x, v⟩ ω =>
  .round P.g K0 P.C1 P.fin fun y0 τ =>
  P.rest st τ fun lam y => D.tree g4 lam y fun l y1 =>
  .round g5 F[X] pp.Zs inferInstance fun h ζ =>
  .round g6 (Rt pp.T ζ.1) ((K0 × Rt pp.T ζ.1) →ₗ[F] G) inferInstance fun y' γ =>
  .round g7 (Fin κ → G) Qs inferInstance fun z q =>
  let W := Wd x v (ξ ω) (φ ω) y0 (th pp.T ζ.1) (pp.ψ l ζ.1) y'
  .done (cl st (Good x v κ a W (Chk x W γ z)) ∧ h.natDegree ≤ 2 * m ∧ pp.tr (aeval pp.t0 h) = y1 ∧
    co pp.hT ζ.1 (b - 1) y' = aeval ζ.1 h ∧ ∀ u ∈ pp.pos q, ∃ s, x s = u ∧ Chk x W γ z s)

variable (ξ : Ω → K0) (φ : Ω → R → K0) (κ a : ℕ)

/-- **Corollary of deep_pin_sound: round-by-round knowledge soundness.** -/
theorem dp_doomed (P : Mid F0 K (R → Fin b → S) X) (D : Desc K (R → Fin b → S) F0)
    (Wit : X → (R → Fin b → S) → Prop) {ε εp εg εQ : ℚ} (hP : P.Sound Wit ε)
    (D1 D' σ0 g1 g4 g5 g6 g7 : ℕ) (hk : κ + 1 = b * (m + 1))
    (ht : Gen F pp.t0 D1) (hσ : σ0 < D1) (hZ : ∀ ζ ∈ pp.Zs, Gen F ζ D')
    (hpin : ∀ (x : ι → F) v, PinOK G ξ φ x v κ a D' σ0 εp εg)
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => pp.pos q ⊆ A) ≤ εQ)
    (h1 : εp / 2 ^ g1 ≤ ε) (h4 : 1 / (Fintype.card K : ℚ) / 2 ^ g4 ≤ ε)
    (h5 : ((2 * m + σ0 : ℕ) : ℚ) / pp.Zs.card / 2 ^ g5 ≤ ε) (h6 : εg / 2 ^ g6 ≤ ε)
    (h7 : εQ / 2 ^ g7 ≤ ε) :
    Doomed ε (dp G ι pp ξ φ κ a P D g1 g4 g5 g6 g7
      fun st good => ¬ good fun π => Wit st (sstar pp.hT pp.t0 π)) := by
  classical
  have hε : 0 ≤ ε := le_trans (by positivity) h4
  choose bad hbad H using hpin
  refine .round (fun mm => bad mm.2.1 mm.2.2) (fun mm => gle (hbad _ _) h1) ?_
  rintro ⟨st, x, v⟩ ω hω
  choose π hr hn hγ using H x v ω hω
  have H : ∀ y0, ∃ bad : P.C1 → Prop, @Pr _ P.fin bad / 2 ^ P.g ≤ ε ∧
      ∀ τ, ¬ bad τ → ¬ Wit st (sstar pp.hT pp.t0 (π y0)) → ∀ cont,
        (∀ l y, l (sstar pp.hT pp.t0 (π y0)) ≠ y → Doomed ε (cont l y)) →
          Doomed ε (P.rest st τ cont) := by
    intro z
    by_cases hw : Wit st (sstar pp.hT pp.t0 (π z))
    · exact ⟨fun _ => False, by rw [@Pr_false _ P.fin _ (by simp)]; simpa using hε,
        fun _ _ h => absurd hw h⟩
    · obtain ⟨bad, a, b⟩ := hP.doomed st _ hw
      exact ⟨bad, a, fun τ h _ => b τ h⟩
  choose bad hb1 hb2 using H
  refine .round bad hb1 fun y0 τ hτ => ?_
  have last : ∀ (ok : ι → Prop) (p : Qs → Prop),
      (∀ q, p q → (¬ ∃ E, Tr x E ∧ E.card = a ∧ ∀ s ∈ E, ok s) ∧ ∀ u ∈ pp.pos q, ∃ s, x s = u ∧ ok s) →
      Pr p / 2 ^ g7 ≤ ε := fun ok p hp => by
    by_cases hE : ∃ E, Tr x E ∧ E.card = a ∧ ∀ s ∈ E, ok s
    · rw [Pr_false fun q h => (hp q h).1 hE]; simpa using hε
    refine gle (le_trans (Pr_mono fun q h u hu => ?_) (hQ _ (few hE))) h7
    obtain ⟨s, e, hs⟩ := (hp q h).2 u hu
    exact mem_image.2 ⟨s, mem_filter.2 ⟨mem_univ _, hs⟩, e⟩
  by_cases hw : Wit st (sstar pp.hT pp.t0 (π y0))
  · refine hP.triv _ _ _ fun _ _ => D.triv _ _ _ _ _ hε fun l y1 => .all hε fun h ζ =>
      .round _ (fun y' => gle (hγ y0 _ _ (pp.ψ l ζ.1) y' (gen_th pp.T (hZ _ ζ.2))) h6) fun y' γ hg =>
      .round _ (fun z => last _ _ fun q hq => ⟨fun hE => hq.1 ⟨hE, fun E e1 e2 e3 => ?_⟩, hq.2.2.2.2⟩)
        fun _ _ h => .done h
    exact ⟨π y0, hr y0, by_contra fun n => hg ⟨z, E, e1, e2, e3, fun k => n k.2.2⟩, hw⟩
  refine hb2 y0 τ hτ hw _ fun lam y hy => D.doomed _ _ _ _ _ _ h4 hy fun l y1 hy1 =>
    .round _ (fun h => gle (fold_bad pp hk (π y0) (hr y0).1.ne_zero (hn y0) (unit_of_gen ht
      (hr y0).1.ne_zero (((le_max_left _ _).trans (hn y0)).trans_lt hσ)) l y1 hy1 h) h5) fun h ζ hζ =>
    .round _ (fun y' => gle (hγ y0 _ _ (pp.ψ l ζ.1) y' (gen_th pp.T (hZ _ ζ.2))) h6) fun y' γ hg =>
    .round _ (fun z => last _ _ fun q hq => ⟨fun ⟨E, e1, e2, e3⟩ => ?_, hq.2.2.2.2⟩)
        fun _ _ h => .done h
  exact hg ⟨z, E, e1, e2, e3, fun k => hζ ⟨hq.2.1, hq.2.2.1, y', hq.2.2.2.1, k.1⟩⟩

lemma honest_h (l) (f : R → Fin b → F[X]) (hf : ∀ i c, (f i c).natDegree ≤ m) :
    (∑ i, ∑ c, pp.Bh l i c * f i c).natDegree ≤ 2 * m ∧
    pp.tr (aeval pp.t0 (∑ i, ∑ c, pp.Bh l i c * f i c)) = l fun i c => aeval pp.t0 (f i c) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_sum_le_of_forall_le _ _ fun c _ =>
    natDegree_mul_le.trans ?_, by rw [pp.hrep]; simp⟩
  have := pp.hB l i c; have := hf i c; omega

/-- **Completeness** of the DP tree. -/
theorem dp_wins (P : Mid F0 K (R → Fin b → S) X) (D : Desc K (R → Fin b → S) F0)
    (Wit : X → (R → Fin b → S) → Prop) (hP : P.Complete Wit) (g1 g4 g5 g6 g7 : ℕ)
    (hk : κ + 1 = b * (m + 1)) (hκ : 1 ≤ κ) (hξ : ∀ ω, Gen F (ξ ω) 2) (hZ : ∀ ζ ∈ pp.Zs, Gen F ζ 2)
    (henc : ∀ s : S, ∃ f : F[X], f.natDegree ≤ m ∧ aeval pp.t0 f = s)
    (x : ι → F) (hpos : ∀ q, ∀ u ∈ pp.pos q, ∃ s, x s = u) (st0 : X) (w) (hw : Wit st0 w) :
    Wins (dp G ι pp ξ φ κ a P D g1 g4 g5 g6 g7 fun st _ => st = st0) := by
  choose e e1 e2 using henc
  set f : R → F[X] := fun i => asm pp.T fun c => e (w i c)
  have hf : ∀ i, (f i).natDegree ≤ κ := fun i => by
    have := asm_deg pp.hT.deg pp.hT.pos fun c => e1 (w i c)
    exact Nat.le_of_succ_le_succ (this.trans hk.ge)
  refine .round (st0, x, fun s i => (f i).eval (x s)) fun ω => .round (∑ i, φ ω i * aeval (ξ ω) (f i))
    fun τ => hP st0 w hw τ _ fun lam => D.wins _ _ _ _ fun l =>
    .round (∑ i, ∑ c, pp.Bh l i c * e (w i c)) fun ζ =>
    .round (∑ i, pp.ψ l ζ.1 i * aeval (th pp.T ζ.1) (f i)) fun γ => ?_
  obtain ⟨c1, hc1⟩ := quo_poly hκ (ξ ω) (hξ ω) (φ ω) f hf
  obtain ⟨c2, hc2⟩ := quo_poly hκ _ (gen_th pp.T (hZ _ ζ.2)) (pp.ψ l ζ.1) f hf
  obtain ⟨a1, a2⟩ := honest_h pp l (fun i c => e (w i c)) fun _ _ => e1 _
  refine .round (fun t => γ (c1 t, c2 t)) fun q => .done ⟨rfl, a1, by simpa only [e2] using a2,
    fold_complete _ _ _ (pp.hψ l ζ.1), fun u hu => ?_⟩
  obtain ⟨s, hs⟩ := hpos q u hu
  refine ⟨s, hs, ?_⟩
  simp only [Chk, Wd, hc1, hc2, ← map_smul, ← map_sum]
  congr 1
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-- **DP for affine R1CS: state-restoration knowledge error t·ε.** -/
theorem dp_r1cs_sr (D : Desc K (R → Fin b → S) F0) {ε εp εg εQ : ℚ} {ν : ℕ}
    (A B C : (R → Fin b → S) →ₗ[F0] ((Fin ν → Bool) → K)) (a0 b0 c0 : X → (Fin ν → Bool) → K)
    (D1 D' σ0 g1 g2 g3 g4 g5 g6 g7 : ℕ) (hk : κ + 1 = b * (m + 1))
    (ht : Gen F pp.t0 D1) (hσ : σ0 < D1) (hZ : ∀ ζ ∈ pp.Zs, Gen F ζ D')
    (hpin : ∀ (x : ι → F) v, PinOK G ξ φ x v κ a D' σ0 εp εg)
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => pp.pos q ⊆ A) ≤ εQ)
    (h1 : εp / 2 ^ g1 ≤ ε) (h4 : 1 / (Fintype.card K : ℚ) / 2 ^ g4 ≤ ε)
    (h5 : ((2 * m + σ0 : ℕ) : ℚ) / pp.Zs.card / 2 ^ g5 ≤ ε) (h6 : εg / 2 ^ g6 ≤ ε)
    (h7 : εQ / 2 ^ g7 ≤ ε)
    (h2 : ν / (Fintype.card K : ℚ) / 2 ^ g2 ≤ ε) (h3 : 2 / (Fintype.card K : ℚ) / 2 ^ g3 ≤ ε) (t : ℕ)
    (Ad : Adv [dp G ι pp ξ φ κ a (zero A B C a0 b0 c0 g2 g3 g4) D g1 g4 g5 g6 g7
      fun st good => ¬ good fun π => R1CS A B C a0 b0 c0 st (sstar pp.hT pp.t0 π)] t) :
    win Ad ≤ t * ε :=
  sr_sound (le_trans (by positivity) h4) Ad fun T hT => by
    rw [List.mem_singleton.1 hT]
    exact dp_doomed pp ξ φ κ a _ D _ (zero_sound A B C a0 b0 c0 h2 h3 h4) D1 D' σ0 g1 g4 g5 g6 g7
      hk ht hσ hZ hpin hQ h1 h4 h5 h6 h7

/-- **The deep pin as last layer after GKR over F1 (re-randomise, descend, fold, trace down).** -/
theorem dp_gkr_sr (D : Desc K (R → Fin b → S) F0) {ε εp εg εQ : ℚ} {F1 I : Type} [Fintype F0]
    [Field F1] [Fintype F1] [Algebra F0 F1] [Fintype I] {n q E : ℕ} (bs : Module.Basis I F0 F1)
    (m1 : ℕ) (hm : Module.finrank F0 F1 ≤ 2 ^ m1) (Ck : LayeredSumcheck.AndLayerRounds.Circ F0 I n q)
    (pr : (R → Fin b → S) →ₗ[F0] (Fin n → F0))
    (Λ : X → Fin E → (Fin q → F0) →ₗ[F0] F0) (d : X → Fin E → F0)
    (D1 D' σ0 g1 g2 g3 g4 g5 g6 g7 : ℕ) (hk : κ + 1 = b * (m + 1))
    (ht : Gen F pp.t0 D1) (hσ : σ0 < D1) (hZ : ∀ ζ ∈ pp.Zs, Gen F ζ D')
    (hpin : ∀ (x : ι → F) v, PinOK G ξ φ x v κ a D' σ0 εp εg)
    (hQ : ∀ A : Finset F, A.card < a → Pr (fun q => pp.pos q ⊆ A) ≤ εQ)
    (h1 : εp / 2 ^ g1 ≤ ε) (h4 : 1 / (Fintype.card K : ℚ) / 2 ^ g4 ≤ ε)
    (h5 : ((2 * m + σ0 : ℕ) : ℚ) / pp.Zs.card / 2 ^ g5 ≤ ε) (h6 : εg / 2 ^ g6 ≤ ε)
    (h7 : εQ / 2 ^ g7 ≤ ε)
    (h2 : 1 / (Fintype.card F1 : ℚ) / 2 ^ g2 ≤ ε) (h3 : 2 / (Fintype.card F1 : ℚ) / 2 ^ g3 ≤ ε) (t : ℕ)
    (Ad : Adv [dp G ι pp ξ φ κ a (gkr bs m1 Ck pr Λ d g2 g3 g4) D g1 g4 g5 g6 g7
      fun st good => ¬ good fun π => CircWit Ck pr Λ d st (sstar pp.hT pp.t0 π)] t) :
    win Ad ≤ t * ε :=
  sr_sound (le_trans (by positivity) h4) Ad fun T hT => by
    rw [List.mem_singleton.1 hT]
    exact dp_doomed pp ξ φ κ a _ D _ (gkr_sound bs m1 Ck pr Λ d hm h2 h3 h4) D1 D' σ0 g1 g4 g5 g6 g7
      hk ht hσ hZ hpin hQ h1 h4 h5 h6 h7

section Inst
lemma blk_pow (hb : 1 ≤ b) : Blk (Polynomial.X ^ b : F[X]) b := ⟨monic_X_pow b, natDegree_X_pow b, hb⟩

/-- q distinct queries: εQ = C(a-1,q)/C(n,q) -/
lemma hQ_lt [Fintype F] (Dom : Finset F) (q a : ℕ) (A : Finset F) (hA : A.card < a) :
    Pr (fun Q : powersetCard q Dom => Q.1 ⊆ A) ≤ ((a - 1).choose q : ℚ) / Dom.card.choose q :=
  ComposedSoundness.hQ_distinct Dom q _ A (by omega)

/-- generic construction of the fold data -/
theorem fpar_exists {T : F[X]} (hT : Blk T b) (t0 : S) (tr : S →ₗ[K] K)
    (henc : ∀ s : S, ∃ f : F[X], f.natDegree ≤ m ∧ aeval t0 f = s)
    (hnd : ∀ l : S →ₗ[K] K, ∃ B : S, ∀ s, l s = tr (B * s)) (Zs : Finset K') (pos : Qs → Finset F) :
    ∃ pp : FPar F K K' S R Qs b m, pp.T = T ∧ pp.t0 = t0 ∧ pp.tr = tr ∧ pp.Zs = Zs ∧ pp.pos = pos := by
  classical
  choose e e1 e2 using henc
  choose B hB using hnd
  choose ψ hψ using fun ζ : K' => psi_exists hT ζ
  refine ⟨⟨T, hT, t0, tr, fun l i c => e (B (l ∘ₗ LinearMap.single K (fun _ => Fin b → S) i ∘ₗ
    LinearMap.single K (fun _ => S) c)),
    fun _ _ _ => e1 _, fun l s => ?_, Zs, fun l ζ i => ψ ζ _, fun l ζ i c => hψ ζ (fun c => _) c, pos⟩,
    rfl, rfl, rfl, rfl, rfl⟩
  simp only [e2, map_sum, ← hB, LinearMap.comp_apply]
  simp only [← map_sum]
  simp only [LinearMap.single_apply, univ_sum_single]

/-- The deep pin's packing: S = K^J, t0 = (ζ_j) non-conjugate of degree D = [K:F], |J| D = k1, tr = Σ_j -/
theorem inst_dp {J : Type} [Fintype J] [Algebra F K] [FiniteDimensional F K] (ζ : J → K)
    (hD : ∀ j, (minpoly F (ζ j)).natDegree = Module.finrank F K)
    (hinj : Function.Injective fun j => minpoly F (ζ j))
    (hk : Fintype.card J * Module.finrank F K = m + 1) :
    Gen F ζ (Module.finrank F K) ∧ (∀ s : J → K, ∃ f : F[X], f.natDegree ≤ m ∧ aeval ζ f = s) ∧
    ∀ l : (J → K) →ₗ[K] K, ∃ B, ∀ s, l s = (∑ j, LinearMap.proj j : (J → K) →ₗ[K] K) (B * s) := by
  classical
  obtain ⟨hat, h1, h2⟩ := RationalOpening.hat_exists (R := Unit) ζ hD hinj hk
  refine ⟨gen_pi fun j => gen_of_minpoly (hD j).ge, fun s => ⟨hat (fun _ => s) (), h1 _ _, funext fun j => ?_⟩,
    fun l => ⟨fun j => l (Pi.single j 1), fun s => ?_⟩⟩
  · rw [aeval_pi', h2]
  · rw [LinearMap.pi_apply_eq_sum_univ]
    simp only [LinearMap.sum_apply, LinearMap.proj_apply, Pi.mul_apply, smul_eq_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_comm]; congr 2; ext; simp [Pi.single_apply, eq_comm]
end Inst
end DeepPinKnowledge
#print axioms DeepPinKnowledge.ker_unique
#print axioms DeepPinKnowledge.dp_doomed
#print axioms DeepPinKnowledge.dp_wins
#print axioms DeepPinKnowledge.dp_r1cs_sr
#print axioms DeepPinKnowledge.dp_gkr_sr
#print axioms DeepPinKnowledge.fpar_exists
#print axioms DeepPinKnowledge.inst_dp
