import FlatLedger.GridDegrees
/-! Column knowledge of the payment proof. -/
open Finset BigOperators Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace FlatLedger.PaymentProof
open TapeTheorems

section
variable {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
theorem E_uprod (f : α × β → ℝ) :
    (Law.uniform (α × β)).E f = (Law.uniform α).E fun a => (Law.uniform β).E fun b => f (a, b) := by
  rw [← Law.E_prod]
  exact sum_congr rfl fun x _ => by simp [Law.uniform, Law.prod, mul_comm]
theorem P_fst (E : α → Prop) : (Law.uniform (α × β)).P (fun x => E x.1) = (Law.uniform α).P E := by
  simp only [Law.P, E_uprod, Law.E_const]
theorem P_snd (E : β → Prop) : (Law.uniform (α × β)).P (fun x => E x.2) = (Law.uniform β).P E := by
  simp only [Law.P, E_uprod, Law.E_const]
theorem P_le_card (E : α → Prop) {n : ℕ} (h : #{a | E a} ≤ n) : (Law.uniform α).P E ≤ n / Fintype.card α := by
  rw [P_uniform]; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)
end

theorem roots_sub {K : Type} [Field K] (G : K → Prop) [Fintype {r // G r}] {p : K[X]} (h : p ≠ 0) :
    #{a : {r // G r} | p.eval (a : K) = 0} ≤ p.natDegree :=
  (card_le_card_of_injOn (t := p.roots.toFinset) Subtype.val (fun a ha => by simpa [h] using ha)
    Subtype.val_injective.injOn).trans ((Multiset.toFinset_card_le _).trans (card_roots' p))

namespace Par
variable {k B K F Inst : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] (P : Par k B K F Inst)

theorem kA : P.kk ≤ P.A := (Nat.le_add_right _ _).trans P.big
theorem near_unique (half : P.Half) {f : ℕ → P.Col} {φ φ' : P.Tup} (h : P.Near f φ) (h' : P.Near f φ') : φ = φ' := by
  obtain ⟨T, s, c, e⟩ := h
  obtain ⟨T', s', c', e'⟩ := h'
  exact funext fun i => unique P.x_inj (by rw [card_range]; exact half) s s' c c' (e i).1 (e' i).1 (e i).2 (e' i).2
theorem one {X f e1} {Q : P.Tup → P.Chal → Prop} {e : ℝ} (e0 : 0 ≤ e)
    (h : ∀ φ, (Law.uniform P.Chal).P (Q φ) ≤ e) : (Law.uniform P.Chal).P (fun ρ => ∃ φ, P.Lie X f e1 φ ∧ Q φ ρ) ≤ e := by
  by_cases ex : ∃ φ, P.Lie X f e1 φ
  · obtain ⟨φ, l⟩ := ex
    refine (Law.P_mono _ ?_).trans (h φ)
    rintro ρ ⟨φ', l', q⟩
    rwa [show φ = φ' from funext fun i => poly_eq P.x_inj (filter_subset _ _) (P.kA.trans l.1.1) (l.1.2 i).1 (l'.1.2 i).1
      fun p hp => ((l.1.2 i).2 p hp).trans ((l'.1.2 i).2 p hp).symm]
  · exact (Law.P_mono _ fun ρ ⟨φ, l, _⟩ => ex ⟨φ, l⟩).trans ((Law.P_false _).trans_le e0)

theorem Pα (E) : (Law.uniform P.Chal).P (fun ρ => E ρ.α) = (Law.uniform _).P E :=
  (P_fst fun z : _ × _ => E z.1).trans (P_fst E)
theorem Pu (E) : (Law.uniform P.Chal).P (fun ρ => E ρ.u) = (Law.uniform _).P E :=
  (P_fst fun z : _ × _ => E z.2).trans (P_snd E)
theorem Pr (E : P.Off 0 × P.Off 1 × P.Off 2 → Prop) : (Law.uniform P.Chal).P (fun ρ => E ρ.2.1) = (Law.uniform _).P E :=
  (P_snd fun z : _ × _ => E z.1).trans (P_fst E)
theorem Pr0 (E : K → Prop) : (Law.uniform P.Chal).P (fun ρ => E ρ.r0) = (Law.uniform (P.Off 0)).P fun r => E r :=
  (P.Pr fun z => E z.1).trans (P_fst fun r : P.Off 0 => E r)
theorem Pr1 (E : K → Prop) : (Law.uniform P.Chal).P (fun ρ => E ρ.r1) = (Law.uniform (P.Off 1)).P fun r => E r :=
  (P.Pr fun z => E z.2.1).trans ((P_snd fun z : P.Off 1 × P.Off 2 => E z.1).trans (P_fst fun r : P.Off 1 => E r))
theorem Pr2 (E : K → Prop) : (Law.uniform P.Chal).P (fun ρ => E ρ.r2) = (Law.uniform (P.Off 2)).P fun r => E r :=
  (P.Pr fun z => E z.2.2).trans ((P_snd fun z : P.Off 1 × P.Off 2 => E z.2).trans (P_snd fun r : P.Off 2 => E r))
theorem Pθ (E : K → K → Prop) :
    (Law.uniform P.Chal).P (fun ρ => E ρ.θ ρ.ξ) = (Law.uniform (P.Th × K)).P fun z => E z.1 z.2 :=
  (P_snd fun z : _ × (P.Th × K) × _ => E z.2.1.1 z.2.1.2).trans ((P_snd fun z : (P.Th × K) × _ => E z.1.1 z.1.2).trans
    (P_fst fun z : P.Th × K => E z.1 z.2))
theorem card_off (i) : (Fintype.card (P.Off i) : ℝ) = Fintype.card K - #(P.D i) := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.cast_sub (card_le_univ _)]
theorem ε0 (i) : 0 ≤ P.ε i := by
  have : (1 : ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have : (0 : ℝ) ≤ Fintype.card F - 1 := by linarith
  unfold ε
  split <;> first | positivity | (rw [← card_off]; positivity)
theorem hit_le (i) (p : K[X]) {T : K → K} (h : PD (P.d i) T) :
    (Law.uniform (P.Off i)).P (fun r => Hit (P.d i) p T r) ≤ P.d i / (Fintype.card K - #(P.D i)) := by
  obtain ⟨p', d, e⟩ := h
  rw [← card_off]
  refine P_le_card _ ?_
  by_cases h : p.natDegree ≤ P.d i ∧ ∃ a, p.eval a ≠ T a
  · obtain ⟨d', a, n⟩ := h
    refine (card_le_card fun r hr => ?_).trans ((roots_sub _ (p := p - p') fun z => n (by
      rw [← e, sub_eq_zero.1 z])).trans ((natDegree_sub_le _ _).trans (max_le d' d)))
    simpa [e, sub_eq_zero] using (mem_filter.1 hr).2.2.2
  · rw [filter_false_of_mem fun r _ b => h ⟨b.1, b.2.1⟩]; simp

/-- Schwartz-Zippel for the batching polynomial. -/
theorem batch_le (err : P.Eq → K) (h : ∃ ι, err ι ≠ 0) (c : K) :
    (Law.uniform (Fin P.nv → K)).P (fun u => ∑ ι, P.lam u ι * err ι + c = 0) ≤ P.dl / Fintype.card K := by
  obtain ⟨ι, hι⟩ := h
  let p : MvPolynomial (Fin P.nv) K := ∑ ι, MvPolynomial.monomial (P.mon ι) (err ι) + MvPolynomial.C c
  have ne : p ≠ 0 := fun z => hι (by
    have := congrArg (fun q : MvPolynomial (Fin P.nv) K => q.coeff (P.mon ι)) z
    simpa [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, P.mon_inj.eq_iff, MvPolynomial.coeff_C,
      (P.mon_ne ι).symm] using this)
  have dg : p.totalDegree ≤ P.dl := (MvPolynomial.totalDegree_add _ _).trans (max_le
    (MvPolynomial.totalDegree_finsetSum_le fun ι _ => (MvPolynomial.totalDegree_monomial_le _ _).trans (P.mon_deg ι))
    (by simp))
  have sz := (NNRat.cast_le (K := ℝ)).2 (MvPolynomial.schwartz_zippel_totalDegree ne univ)
  rw [P_uniform]
  push_cast at sz
  refine le_trans (le_of_eq ?_) (sz.trans (div_le_div_of_nonneg_right (by exact_mod_cast dg) (Nat.cast_nonneg _)))
  simp [p, MvPolynomial.eval_monomial, lam, mul_comm]

theorem val_le {v : Fin P.k0 → K} (h : v ≠ 0) :
    (Law.uniform P.Th).P (fun θ => P.valAt θ v = 0) ≤ (P.k0 - 1 : ℕ) / Fintype.card P.Th := by
  let S : Polynomial.Sequence K := ⟨fun j => (P.xb j).map (algebraMap k K), fun j => by rw [degree_map]; exact P.xb.degree_eq j⟩
  have ne : ∑ j, v j • S j ≠ 0 := fun z => h (funext (Fintype.linearIndependent_iff.1
    (S.linearIndependent.comp (fun j : Fin P.k0 => (j : ℕ)) Fin.val_injective) v z))
  refine P_le_card _ ((card_le_card fun θ hθ => ?_).trans ((roots_sub _ ne).trans
    (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_smul_le _ _).trans (by
      rw [S.natDegree_eq]; have := j.2; omega))))
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rw [← (mem_filter.1 hθ).2, eval_finset_sum]
  exact sum_congr rfl fun j _ => by rw [eval_smul, smul_eq_mul, ← eval_map_algebraMap]
theorem valAt_zero (θ : K) : P.valAt θ 0 = 0 := by simp [valAt]
theorem theta_le {v v0 : Fin P.k0 → K} (h : ¬ (v = 0 ∧ v0 = 0)) :
    (Law.uniform (P.Th × K)).P (fun z => P.valAt z.1 v + z.2 * P.valAt z.1 v0 = 0) ≤ P.ε 4 := by
  have q0 : (0 : ℝ) ≤ 1 / Fintype.card K := by positivity
  by_cases h0 : v0 = 0
  · subst h0
    simp only [valAt_zero, mul_zero, add_zero]
    exact ((P_fst fun θ : P.Th => P.valAt θ v = 0).trans_le (P.val_le fun z => h ⟨z, rfl⟩)).trans (le_add_of_nonneg_right q0)
  · refine le_trans ?_ (add_le_add (P.val_le h0) le_rfl)
    rw [Law.P, E_uprod, Law.P, ← Law.E_const (Law.uniform P.Th) (1 / _), ← Law.E_add]
    refine Law.E_mono _ fun θ => ?_
    by_cases z : P.valAt θ v0 = 0
    · rw [ind_pos z]; exact (Law.P_le_one _ _).trans (le_add_of_nonneg_right q0)
    · rw [ind_neg z, zero_add, ← Law.P_uniform_eq (-P.valAt θ v / P.valAt θ v0)]
      exact Law.P_mono _ fun ξ e => by rw [eq_div_iff z]; linear_combination e

/-- AM-GM over the strata. -/
theorem cov_le {G : Finset ℕ} (h : #G < P.A) :
    (Law.uniform (Fin P.t → Fin P.n)).P (fun s => ∀ q, P.pt q (s q) ∈ G) ≤ P.ε 5 := by
  have n0 : (0 : ℝ) < P.n := by exact_mod_cast P.n0
  have t0 : (0 : ℝ) < P.t := by exact_mod_cast P.t0
  have e : ({s | ∀ q, P.pt q (s q) ∈ G} : Finset (Fin P.t → Fin P.n)) = Fintype.piFinset fun q => {j | P.pt q j ∈ G} := by
    ext s; simp
  have le : ∑ q, #{j | P.pt q j ∈ G} ≤ P.A - 1 := by
    have : #{z : Fin P.t × Fin P.n | P.pt z.1 z.2 ∈ G} ≤ #G :=
      card_le_card_of_injOn _ (fun z hz => by simpa using hz) P.pt_inj.injOn
    rw [card_filter, Fintype.sum_prod_type] at this
    simp only [card_filter]
    exact this.trans (by omega)
  have := strata (fun q : Fin P.t => (#{j | P.pt q j ∈ G} : ℝ)) (fun _ => P.n) (fun _ => Nat.cast_nonneg _) fun _ => n0
  rw [P_uniform]
  convert this.trans (?_ : _ ≤ P.ε 5) using 1
  · rw [prod_div_distrib]
    congr 1
    · rw [← Nat.cast_prod, ← Fintype.card_piFinset, ← e]; congr
    · simp
  · simp only [Fintype.card_fin, prod_const, card_univ, ε, ← div_pow, div_div]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    push_cast [ℓ]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)

/-- The first bad set, from a count E of bad values on lines and a bound L on the tuples that fit A columns. -/
theorem B0 {E : ℝ} {L : ℕ} (X f)
    (hE : ∀ u u', (#{y | BadLine (range P.ℓ) (fun p => algebraMap B F (P.x p)) P.kk P.A u u' y} : ℝ) ≤ E)
    (hL : ∃ s : Finset P.Tup, #s ≤ L ∧ ∀ φ, P.Near f φ → φ ∈ s) :
    (Law.uniform P.Chal).P (P.Bset X f []) ≤ E / (Fintype.card F - 1) + L * (P.dl / Fintype.card K) := by
  obtain ⟨s, hs, all⟩ := hL
  refine (Law.P_or _ _ _).trans (add_le_add ((P.Pα _).trans_le (spaces' hE _ _)) ?_)
  refine (Law.P_mono _ fun ρ ⟨φ, a, b⟩ => ⟨φ, all φ a, b⟩).trans ((Law.P_exists _ s fun φ (ρ : P.Chal) => ¬ P.Rel X (P.wit φ) ∧
    ∑ a ∈ P.D 0, P.T0 X ρ.u (P.tab φ) a = ∑ ι, P.lam ρ.u ι * P.y X ι).trans
    ((sum_le_card_nsmul _ _ (P.dl / Fintype.card K : ℝ) fun φ _ => ?_).trans ?_))
  · by_cases ex : ∃ ι, P.lhs X (P.wit φ) ι - P.y X ι ≠ 0
    · refine le_trans (Law.P_mono _ fun ρ ⟨_, h⟩ => ?_) ((P.Pu _).trans_le (P.batch_le _ ex (P.pad (P.tab φ))))
      rw [P.total] at h
      simp only [mul_sub, sum_sub_distrib]
      exact (by linear_combination h : ∑ ι, P.lam ρ.u ι * P.lhs X (fun a => P.tab φ (.inl (.inl a))) ι -
        ∑ ι, P.lam ρ.u ι * P.y X ι + P.pad (P.tab φ) = 0)
    · push Not at ex
      exact (Law.P_mono _ fun ρ b => b.1 ⟨fun a ha => by simp [wit, tab, ha], fun ι => sub_eq_zero.1 (ex ι)⟩).trans
        ((Law.P_false _).trans_le (by positivity))
  · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

theorem B_small (X f e c) (h : List.length (e :: c) < 5) :
    (Law.uniform P.Chal).P (P.Bset X f (e :: c)) ≤ P.ε (c.length + 1) := by
  rcases c with _ | ⟨e', _ | ⟨e'', _ | ⟨e''', _ | _⟩⟩⟩
  · exact P.one (P.ε0 1) fun φ => (P.Pr0 (Hit _ _ _)).trans_le (P.hit_le 0 _ (P.T0_pd _ _ _))
  · exact P.one (P.ε0 2) fun φ => (P.Pr1 (Hit _ _ _)).trans_le
      (P.hit_le 1 _ (P.T1_pd _ _ _ _))
  · exact P.one (P.ε0 3) fun φ => (P.Pr2 (Hit _ _ _)).trans_le
      (P.hit_le 2 _ (P.T2_pd _ _ _ _ _))
  · refine P.one (P.ε0 4) fun φ => ?_
    by_cases h : e.2.v = P.w (P.tab φ) ![e''.1.r0, e'.1.r1, e.1.r2] ∧ e.2.v0 = P.w0 (P.tab φ) ![e''.1.r0, e'.1.r1, e.1.r2]
    · exact (Law.P_mono _ fun ρ b => b.1 h).trans ((Law.P_false _).trans_le (P.ε0 4))
    · exact (Law.P_mono _ fun ρ b => b.2).trans ((P.Pθ fun θ ξ => P.valAt θ _ + ξ * P.valAt θ _ = 0).trans_le
        (P.theta_le fun z => h ⟨sub_eq_zero.1 z.1, sub_eq_zero.1 z.2⟩))
  · simp at h; omega

theorem descend {T : Finset ℕ} (s : T ⊆ range P.ℓ) (c : P.kk ≤ #T) {u : ℕ → B}
    (h : Fit (fun p => algebraMap B F (P.x p)) P.kk T fun p => algebraMap B F (u p)) : Fit P.x P.kk T u := by
  obtain ⟨g, d, e⟩ := h
  have inj := P.x_inj.mono (coe_subset.mpr s)
  have ev := fun p (hp : p ∈ T) => Lagrange.eval_interpolate_at_node u inj hp
  refine ⟨Lagrange.interpolate T P.x u, ?_, ev⟩
  have : (Lagrange.interpolate T P.x u).map (algebraMap B F) = g := poly_eq (x := fun p => algebraMap B F (P.x p))
    (((algebraMap B F).injective.injOn (s := Set.univ)).comp inj fun _ _ => trivial) Subset.rfl le_rfl
    (by rw [degree_map]; exact Lagrange.degree_interpolate_lt _ inj) (PolyMultLevels.deg_lt_mono d c) fun p hp => by
      rw [e p hp, eval_map, eval₂_hom, ev p hp]
  rwa [← this, degree_map] at d

theorem not_hit {n : ℕ} {p : K[X]} {T : K → K} {r : K} (h : ¬ Hit n p T r) (d : p.natDegree ≤ n) (e : p.eval r = T r) (a) :
    p.eval a = T a := by_contra fun z => h ⟨d, ⟨a, z⟩, e⟩

theorem CK (X f c) (hl : List.length c = 5) (hg : Good (P.Bset X f) c) (G0 : Finset ℕ) (hA : G0 ⊆ range P.ℓ)
    (h : P.ε 5 < (Law.uniform P.Chal).P fun ρ => P.pos ρ ⊆ G0 ∧ P.V X c ρ f) :
    P.Rel X (P.Dec c fun p => if p ∈ G0 then some (f p) else none) := by
  rcases c with _ | ⟨e5, _ | ⟨e4, _ | ⟨e3, _ | ⟨e2, _ | ⟨e1, _ | _⟩⟩⟩⟩⟩ <;> simp only [List.length_cons, List.length_nil] at hl
  any_goals omega
  obtain ⟨n5, n4, n3, n2, n1, -⟩ := hg
  obtain ⟨ρ, -, ck, -⟩ : ∃ ρ, P.pos ρ ⊆ G0 ∧ P.V X [e5, e4, e3, e2, e1] ρ f := by
    by_contra hn
    exact absurd ((Law.P_mono _ fun ρ h => hn ⟨ρ, h⟩).trans ((Law.P_false _).trans_le (P.ε0 5))) (not_le.mpr h)
  simp only [Dec]
  set r : Pt K := ![e2.1.r0, e3.1.r1, e4.1.r2] with hr
  generalize hG : ({p ∈ range P.ℓ | ∃ col, (if p ∈ G0 then some (f p) else none) = some col ∧
    P.FitG e1.1.α e1.2.g p col ∧ P.FitZ r e5.1.θ e5.1.ξ e5.2.z p col} : Finset ℕ) = G
  have mem : ∀ p, p ∈ G ↔ p ∈ G0 ∧ P.FitG e1.1.α e1.2.g p (f p) ∧ P.FitZ r e5.1.θ e5.1.ξ e5.2.z p (f p) := fun p => by
    rw [← hG, mem_filter]
    by_cases hp : p ∈ G0
    · simp [hp, mem_range.mp (hA hp)]
    · simp [hp]
  have sub : G ⊆ range P.ℓ := fun p hp => hA ((mem p).mp hp).1
  have big : P.A ≤ #G := by
    by_contra hs
    refine absurd ((Law.P_mono _ ?_).trans (((P_snd _).trans ((P_snd _).trans (P_snd _))).trans_le
      (P.cov_le (not_le.mp hs)))) (not_le.mpr h)
    exact fun ρ v q => have hp := mem_image_of_mem _ (mem_univ q); (mem _).mpr ⟨v.1 hp, v.2.2 _ hp⟩
  have kA : P.kk ≤ #G := P.kA.trans big
  have ag : G ⊆ {p ∈ range P.ℓ | P.FitG e1.1.α e1.2.g p (f p)} := fun p hp => mem_filter.2 ⟨sub hp, ((mem p).mp hp).2.1⟩
  have big' := big.trans (card_le_card ag)
  have : ∀ i, Fit P.x P.kk _ fun p => (f p).1 i := fun i => P.descend (filter_subset _ _) (P.kA.trans big') (by
    by_contra hn
    exact n1 (Or.inl ⟨_, filter_subset _ _, big', ⟨e1.2.g, ck.dg, fun p hp => (mem_filter.1 hp).2⟩, Or.inr ⟨i, hn⟩⟩))
  choose φ dφ eφ' using this
  have eφ := fun i p (hp : p ∈ G) => eφ' i p (ag hp)
  have rel : P.Rel X (P.wit φ) := by
    by_contra hn
    have lie : P.Lie X f e1 φ := ⟨⟨big', fun i => ⟨dφ i, eφ' i⟩⟩, hn⟩
    have hθ : (minpoly k e5.1.θ).natDegree = Module.finrank k K := e5.1.2.2.1.1.2
    have ez : e5.2.z = P.zz r e5.1.θ e5.1.ξ φ := poly_eq P.x_inj sub (P.big.trans big) ck.dz (P.zz_deg hθ _ _ dφ)
      fun p hp => by
        rw [((mem p).mp hp).2.2, zz, eval_finset_sum]
        exact sum_congr rfl fun i _ => by rw [eval_mul, eφ i p hp]
    have c4 := ck.c4
    rw [ez, P.read hθ _ _ dφ] at c4
    obtain ⟨v, v0⟩ : e4.2.v = P.w (P.tab φ) r ∧ e4.2.v0 = P.w0 (P.tab φ) r := by
      by_contra hv
      refine n5 ⟨φ, lie, hv, ?_⟩
      simp only [valAt, Pi.sub_apply, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum] at c4 ⊢
      linear_combination -c4
    have t2 := not_hit (fun b => n4 ⟨φ, lie, b⟩) (ck.dp 2) (ck.c3.trans (by rw [v, v0]; rfl))
    have t1 := not_hit (fun b => n3 ⟨φ, lie, b⟩) (ck.dp 1) (ck.c2'.symm.trans (sum_congr rfl fun a _ => t2 a))
    have t0 := not_hit (fun b => n2 ⟨φ, lie, b⟩) (ck.dp 0) (ck.c2.symm.trans (sum_congr rfl fun a _ => t1 a))
    exact n1 (Or.inr ⟨φ, ⟨_, filter_subset _ _, lie.1⟩, hn, (sum_congr rfl fun a _ => (t0 a).symm).trans ck.c1⟩)
  refine (congrArg (fun φ => P.Rel X (P.wit φ)) (funext fun i => ?_)).mpr rel
  obtain ⟨k1, k2⟩ := P.keep_spec G
  refine (Lagrange.eq_interpolate_of_eval_eq _ (P.x_inj.mono (coe_subset.mpr (k1.trans sub)))
    (PolyMultLevels.deg_lt_mono (dφ i) (k2 kA)) fun p hp => ?_).symm
  simp [((mem p).mp (k1 hp)).1, eφ i p (k1 hp)]

/-- The IOP, for any bound on the first bad set. -/
noncomputable def iopGen (ε' : ℕ → ℝ) (h0 : ∀ X f, (Law.uniform P.Chal).P (P.Bset X f []) ≤ ε' 0) (p0 : 0 ≤ ε' 0)
    (hs : ∀ i, ε' (i + 1) = P.ε (i + 1)) : IOP Inst P.Msg P.Col P.Chal P.Wit where
  last := 5
  ℓ := P.ℓ
  law _ := Law.uniform P.Chal
  pos := P.pos
  pos_ne _ := univ_nonempty.image _
  pos_sub ρ p hp := by obtain ⟨q, -, rfl⟩ := mem_image.1 hp; exact mem_range.2 (P.pt_lt _ _)
  V := P.V
  V_local X c ρ f f' h := by
    rcases c with _ | ⟨e5, _ | ⟨e4, _ | ⟨e3, _ | ⟨e2, _ | ⟨e1, _ | _⟩⟩⟩⟩⟩
    any_goals exact id
    exact fun v => ⟨v.1, fun p hp => h p hp ▸ v.2 p hp⟩
  R := P.Rel
  ε := ε'
  ε0 i := by cases i; exacts [p0, hs _ ▸ P.ε0 _]
  B := P.Bset
  B_small X f c h := by cases c; exacts [h0 X f, (P.B_small X f _ _ h).trans_eq (hs _).symm]
  Dec _ := P.Dec
  CK X f c hl hg G hG h := P.CK X f c hl hg G hG (hs 4 ▸ h)
/-- **Column knowledge**, given the step on lines (LineGap): the payment proof is an IOP with column knowledge,
six rounds, errors P.ε. -/
noncomputable def iopOf (hP : LineGap F) (half : P.Half) : IOP Inst P.Msg P.Col P.Chal P.Wit :=
  P.iopGen P.ε (fun X f => (P.B0 (E := P.ℓ) (L := 1) X f (fun u u' => by
      exact_mod_cast (lines hP (((algebraMap B F).injective.injOn (s := Set.univ)).comp P.x_inj fun _ _ => trivial)
        (by rw [card_range]; exact half) u u').trans_eq (card_range _)) (by
      by_cases ex : ∃ φ, P.Near f φ
      exacts [⟨{ex.choose}, by simp, fun φ h => mem_singleton.2 (P.near_unique half h ex.choose_spec)⟩,
        ⟨∅, by simp, fun φ h => absurd ⟨φ, h⟩ ex⟩])).trans_eq (by simp [ε])) (P.ε0 0) fun _ => rfl
/-- The same without the hypothesis LineGap, which line_gap proves; it still assumes P.Half. -/
noncomputable def iop (half : P.Half) : IOP Inst P.Msg P.Col P.Chal P.Wit := P.iopOf line_gap half
end Par
end FlatLedger.PaymentProof
