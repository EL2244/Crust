import Mathlib
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open Finset Polynomial
namespace HiddenCallLemmas
open Classical

section Params
variable {F : Type} [Field F] [Fintype F] {ι : Type} [Fintype ι]

/-- words agreeing on T with a polynomial of degree < m -/
def RS (m : ℕ) (T : Finset F) : Submodule F (F → F) where
  carrier := {v | ∃ p : F[X], p.degree < m ∧ ∀ x ∈ T, p.eval x = v x}
  add_mem' := by
    rintro a b ⟨p, hp, h⟩ ⟨q, hq, h'⟩
    exact ⟨p + q, lt_of_le_of_lt (degree_add_le _ _) (max_lt hp hq),
      fun x hx => by simp [h x hx, h' x hx]⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro c a ⟨p, hp, h⟩
    exact ⟨c • p, lt_of_le_of_lt (degree_smul_le _ _) hp, fun x hx => by simp [h x hx]⟩

theorem RS_anti {m : ℕ} {T S : Finset F} (h : T ⊆ S) {v : F → F} (hv : v ∈ RS m S) : v ∈ RS m T := by
  obtain ⟨p, hp, h'⟩ := hv
  exact ⟨p, hp, fun x hx => h' x (h hx)⟩

theorem RS_glue {m : ℕ} {T S B : Finset F} (hB : m ≤ B.card) (h1 : B ⊆ T) (h2 : B ⊆ S) {v : F → F}
    (hv : v ∈ RS m T) (hw : v ∈ RS m S) : v ∈ RS m (T ∪ S) := by
  obtain ⟨p, hp, h⟩ := hv
  obtain ⟨q, hq, h'⟩ := hw
  have hm : (m : WithBot ℕ) ≤ B.card := by exact_mod_cast hB
  have : p = q := eq_of_degrees_lt_of_eval_finset_eq B (lt_of_lt_of_le hp hm) (lt_of_lt_of_le hq hm)
    (fun x hx => by rw [h x (h1 hx), h' x (h2 hx)])
  subst this
  refine ⟨p, hp, fun x hx => ?_⟩
  rcases mem_union.1 hx with hx | hx
  · exact h x hx
  · exact h' x hx

/-- the functional v ↦ sum_x v(x)/prod(x-x') = top coefficient of the interpolant -/
noncomputable def tau (T : Finset F) : (F → F) →ₗ[F] F :=
  (lcoeff F (T.card - 1)).comp (Lagrange.interpolate T id)

theorem tau_eq (T : Finset F) (p : F[X]) (hp : p.degree < T.card) (v : F → F)
    (h : ∀ x ∈ T, p.eval x = v x) : tau T v = p.coeff (T.card - 1) := by
  have := Lagrange.eq_interpolate_of_eval_eq (s := T) (v := id) (f := p) v (Set.injOn_id _) hp h
  simp only [tau, LinearMap.comp_apply, lcoeff_apply]
  rw [← this]

theorem dual (m ρ : ℕ) (T : Finset F) (hT : T.card = m + ρ) (v : F → F) :
    v ∈ RS m T ↔ ∀ l : Fin ρ, tau T (fun x => x ^ (l : ℕ) * v x) = 0 := by
  constructor
  · rintro ⟨p, hp, h⟩ l
    have hl := l.2
    by_cases h0 : p = 0
    · rw [tau_eq T 0 (by simp) _ (fun x hx => by rw [← h x hx, h0]; simp)]; simp
    have hn : p.natDegree < m := (natDegree_lt_iff_degree_lt h0).2 hp
    have hd : (X ^ (l : ℕ) * p).natDegree = p.natDegree + l := natDegree_X_pow_mul _ h0
    rw [tau_eq T (X ^ (l : ℕ) * p) (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega))) _
      (fun x hx => by simp [h x hx])]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · intro H
    set p := Lagrange.interpolate T id v with hpdef
    have hp : p.degree < T.card := Lagrange.degree_interpolate_lt (s := T) (v := id) v (Set.injOn_id _)
    have h : ∀ x ∈ T, p.eval x = v x := fun x hx =>
      Lagrange.eval_interpolate_at_node (v := id) v (Set.injOn_id _) hx
    refine ⟨p, ?_, h⟩
    by_cases h0 : p = 0
    · rw [h0]; simp
    have hn : p.natDegree < T.card := (natDegree_lt_iff_degree_lt h0).2 hp
    rw [← natDegree_lt_iff_degree_lt h0]
    by_contra hc
    have hl : T.card - 1 - p.natDegree < ρ := by omega
    have H1 := H ⟨_, hl⟩
    have hd : (X ^ (T.card - 1 - p.natDegree) * p).natDegree = p.natDegree + (T.card - 1 - p.natDegree) :=
      natDegree_X_pow_mul _ h0
    rw [tau_eq T (X ^ (T.card - 1 - p.natDegree) * p)
      (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega))) _
      (fun x hx => by simp [h x hx])] at H1
    have e : T.card - 1 = p.natDegree + (T.card - 1 - p.natDegree) := by omega
    have H2 : (X ^ (T.card - 1 - p.natDegree) * p).coeff (p.natDegree + (T.card - 1 - p.natDegree)) = 0 := by
      rw [← e]; exact H1
    rw [coeff_X_pow_mul] at H2
    exact h0 (leadingCoeff_eq_zero.1 H2)

/-- value at x of the polynomial with coefficient vector d (degree < ρ) -/
def ev {ρ : ℕ} (d : Fin ρ → F) (x : F) : F := ∑ l, d l * x ^ (l : ℕ)

/-- T is rigid: no D ≠ 0 of degree < ρ has every D·U_i in RS_m on T (m = k+r, ρ = r+1) -/
def Rigid (m ρ : ℕ) (U : ι → F → F) (T : Finset F) : Prop :=
  ∀ d : Fin ρ → F, (∀ i, (fun x => ev d x * U i x) ∈ RS m T) → d = 0

noncomputable def comb {ρ : ℕ} (U : ι → F → F) : (ι → Fin ρ → F) →ₗ[F] (F → F) where
  toFun z := fun x => ∑ i, ev (z i) x * U i x
  map_add' a b := by ext x; simp [ev, add_mul, sum_add_distrib]
  map_smul' c a := by ext x; simp [ev, mul_sum, sum_mul, mul_assoc]

noncomputable def syn (ρ : ℕ) (T : Finset F) : (F → F) →ₗ[F] (Fin ρ → F) where
  toFun v := fun l => tau T (fun x => x ^ (l : ℕ) * v x)
  map_add' a b := by
    ext l; simp only [Pi.add_apply]; rw [← map_add]; congr 1; ext x; simp [mul_add]
  map_smul' c a := by
    ext l; simp only [Pi.smul_apply, RingHom.id_apply]; rw [← map_smul]; congr 1; ext x
    simp; ring

theorem onto (m ρ : ℕ) (U : ι → F → F) (T : Finset F) (hT : T.card = m + ρ) (hR : Rigid m ρ U T) :
    Function.Surjective ((syn ρ T).comp (comb (ρ := ρ) U)) := by
  rw [← LinearMap.range_eq_top]
  by_contra hc
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hc)
  set d : Fin ρ → F := fun l => f (fun j => if l = j then 1 else 0) with hd
  have hfd : ∀ w, f w = ∑ l, w l * d l := fun w => by
    rw [LinearMap.pi_apply_eq_sum_univ f w]; simp [hd]
  have : d = 0 := by
    apply hR
    intro i
    rw [dual m ρ T hT]
    intro j
    have h1 := hle (LinearMap.mem_range_self _ (Pi.single i (Pi.single j 1)))
    rw [LinearMap.mem_ker, hfd] at h1
    have hc : comb (ρ := ρ) U (Pi.single i (Pi.single j 1)) = fun x => x ^ (j : ℕ) * U i x := by
      ext x
      show ∑ i', ev ((Pi.single i (Pi.single j 1) : ι → Fin ρ → F) i') x * U i' x = _
      rw [sum_eq_single i]
      · simp [ev, Pi.single_apply]
      · intro b _ hb; simp [ev, Pi.single_eq_of_ne hb]
      · simp
    simp only [LinearMap.comp_apply, hc] at h1
    rw [← h1]
    have : (fun x => x ^ (j : ℕ) * (ev d x * U i x))
        = ∑ l : Fin ρ, d l • (fun x : F => x ^ (l : ℕ) * (x ^ (j : ℕ) * U i x)) := by
      ext x; simp only [ev, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum]
      exact sum_congr rfl (fun l _ => by ring)
    rw [this, map_sum]
    exact sum_congr rfl (fun l _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl)
  apply hf
  apply LinearMap.ext
  intro w
  rw [hfd, this]; simp

theorem fib {G H : Type} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H] [DecidableEq H] (f : G →+ H)
    (hf : Function.Surjective f) (b : H) :
    (univ.filter (fun z => f z = b)).card * Fintype.card H = Fintype.card G := by
  have h1 : (univ : Finset G).card = ∑ c ∈ (univ : Finset H), (univ.filter (fun z => f z = c)).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [← card_univ (α := G), h1, sum_congr rfl (fun c _ =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (x := c) (y := b) (hf c) (hf b))]
  simp [mul_comm]

/-- a rigid set of size m+ρ passes one mask row for exactly a q^(-ρ) fraction of z -/
theorem rigid_pass (m ρ : ℕ) (U : ι → F → F) (U0 : F → F) (T : Finset F) (hT : T.card = m + ρ)
    (hR : Rigid m ρ U T) :
    (univ.filter (fun z : ι → Fin ρ → F => U0 + comb U z ∈ RS m T)).card * Fintype.card F ^ ρ
      = Fintype.card (ι → Fin ρ → F) := by
  have := fib ((syn ρ T).comp (comb (ρ := ρ) U)).toAddMonoidHom (onto m ρ U T hT hR) (- syn ρ T U0)
  rw [← this]
  congr 1
  · congr 1
    ext z
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    change _ ↔ syn ρ T (comb U z) = - syn ρ T U0
    rw [dual m ρ T hT, eq_neg_iff_add_eq_zero, ← map_add, add_comm (comb U z), funext_iff]
    rfl
  · simp

theorem rigid_pass_rows (m ρ s : ℕ) (U : ι → F → F) (U0 : Fin s → F → F) (T : Finset F)
    (hT : T.card = m + ρ) (hR : Rigid m ρ U T) :
    (univ.filter (fun z : Fin s → ι → Fin ρ → F => ∀ a, U0 a + comb U (z a) ∈ RS m T)).card
      * Fintype.card F ^ (s * ρ) = Fintype.card (Fin s → ι → Fin ρ → F) := by
  have e : (univ.filter (fun z : Fin s → ι → Fin ρ → F => ∀ a, U0 a + comb U (z a) ∈ RS m T))
      = Fintype.piFinset (fun a => univ.filter (fun z : ι → Fin ρ → F => U0 a + comb U z ∈ RS m T)) := by
    ext z; simp
  rw [e, Fintype.card_piFinset, Fintype.card_pi, mul_comm s, pow_mul,
    ← Finset.prod_congr rfl (fun a _ => rigid_pass m ρ U (U0 a) T hT hR), prod_mul_distrib]
  simp

/-- at most ρ points of a rigid S with |S| > m+ρ lie in all rigid subsets -/
theorem core (m ρ : ℕ) (U : ι → F → F) (S : Finset F) (hS : m + ρ < S.card) (hR : Rigid m ρ U S) :
    (S.filter (fun x => ¬ Rigid m ρ U (S.erase x))).card ≤ ρ := by
  by_contra hc
  obtain ⟨C, hC, hCc⟩ := exists_subset_card_eq (n := ρ + 1) (not_le.1 hc)
  have hCS : C ⊆ S := hC.trans (filter_subset _ _)
  have : ∀ x : C, ∃ d : Fin ρ → F, (∀ i, (fun y => ev d y * U i y) ∈ RS m (S.erase x)) ∧ d ≠ 0 := by
    intro x
    have := (mem_filter.1 (hC x.2)).2
    unfold Rigid at this
    push Not at this
    exact this
  choose D hD hD0 using this
  have li : LinearIndependent F D := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    by_contra hx
    apply hD0 x
    apply hR
    intro i
    have hB : m ≤ (S \ C).card := by rw [card_sdiff_of_subset hCS]; omega
    have h1 : (fun y => ev (D x) y * U i y) ∈ RS m (insert x.1 (S \ C)) := by
      have e : (fun y => ev (D x) y * U i y)
          = ∑ x' ∈ univ.erase x, (- (g x)⁻¹ * g x') • (fun y => ev (D x') y * U i y) := by
        have e1 : D x = ∑ x' ∈ univ.erase x, (- (g x)⁻¹ * g x') • D x' := by
          rw [← add_sum_erase _ _ (mem_univ x)] at hg
          have : g x • D x = - ∑ x' ∈ univ.erase x, g x' • D x' := eq_neg_of_add_eq_zero_left hg
          calc D x = (g x)⁻¹ • (g x • D x) := by rw [smul_smul, inv_mul_cancel₀ hx, one_smul]
            _ = _ := by rw [this, smul_neg, ← neg_smul, smul_sum]; simp [smul_smul]
        ext y
        conv_lhs => rw [e1]
        simp only [ev, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
      rw [e]
      refine Submodule.sum_mem _ (fun x' hx' => Submodule.smul_mem _ _ (RS_anti ?_ (hD x' i)))
      intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · exact mem_erase.2 ⟨fun h => (mem_erase.1 hx').1 (Subtype.ext h.symm), hCS x.2⟩
      · exact mem_erase.2 ⟨fun h => (mem_sdiff.1 hy).2 (h ▸ x'.2), (mem_sdiff.1 hy).1⟩
    have h2 := RS_glue hB (subset_insert _ _) (S := S.erase x) (fun y hy =>
      mem_erase.2 ⟨fun h => (mem_sdiff.1 hy).2 (h ▸ x.2), (mem_sdiff.1 hy).1⟩) h1 (hD x i)
    refine RS_anti (fun y hy => ?_) h2
    by_cases h : y = x
    · exact mem_union_left _ (h ▸ mem_insert_self _ _)
    · exact mem_union_right _ (mem_erase.2 ⟨h, hy⟩)
  have := li.fintype_card_le_finrank
  simp [hCc] at this

/-- a rigid set of size m+ρ+e has at least C(m+e, m) rigid subsets of size m+ρ -/
theorem count (m ρ : ℕ) (U : ι → F → F) (e : ℕ) : ∀ S : Finset F, S.card = m + ρ + e → Rigid m ρ U S →
    (m + e).choose m ≤ ((S.powersetCard (m + ρ)).filter (Rigid m ρ U)).card := by
  induction e with
  | zero =>
    intro S hS hR
    simp only [add_zero, Nat.choose_self]
    exact card_pos.2 ⟨S, mem_filter.2 ⟨mem_powersetCard.2 ⟨Subset.refl _, hS⟩, hR⟩⟩
  | succ e ih =>
    intro S hS hR
    set W := (S.powersetCard (m + ρ)).filter (Rigid m ρ U) with hW
    have dc : ∑ x ∈ S, (W.filter (fun T => x ∉ T)).card = W.card * (e + 1) := by
      simp only [card_filter]
      rw [sum_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl (fun T hT => ?_)
      have hT' := mem_powersetCard.1 (mem_filter.1 hT).1
      rw [← card_filter, ← sdiff_eq_filter, card_sdiff_of_subset hT'.1]; omega
    have hc := core m ρ U S (by omega) hR
    have hsplit := card_filter_add_card_filter_not (s := S) (fun x => Rigid m ρ U (S.erase x))
    have low : (S.filter (fun x => Rigid m ρ U (S.erase x))).card * (m + e).choose m
        ≤ ∑ x ∈ S, (W.filter (fun T => x ∉ T)).card := by
      refine le_trans ?_ (sum_le_sum_of_subset (filter_subset (fun x => Rigid m ρ U (S.erase x)) S))
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ (fun x hx => ?_)
      have hx' := mem_filter.1 hx
      refine (ih (S.erase x) (by rw [card_erase_of_mem hx'.1]; omega) hx'.2).trans (card_le_card ?_)
      intro T hT
      have h1 := mem_filter.1 hT
      have h2 := mem_powersetCard.1 h1.1
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨h2.1.trans (erase_subset _ _), h2.2⟩, h1.2⟩,
        fun h => (mem_erase.1 (h2.1 h)).1 rfl⟩
    have id := Nat.choose_mul_succ_eq (m + e) m
    have e1 : m + e + 1 - m = e + 1 := by omega
    rw [e1] at id
    have : (m + e + 1).choose m * (e + 1) ≤ W.card * (e + 1) := by
      rw [← id, ← dc]
      refine le_trans ?_ low
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_right this (by omega)

/-- #bad z / #z ≤ q^(-sρ) C(|L|, m+ρ) / C(As-ρ, m) -/
theorem rigid_line_count (m ρ s As : ℕ) (hA : m + ρ ≤ As) (L : Finset F) (U : ι → F → F) (U0 : Fin s → F → F) :
    (univ.filter (fun z : Fin s → ι → Fin ρ → F => ∃ S ⊆ L, As ≤ S.card ∧
        (∀ a, U0 a + comb U (z a) ∈ RS m S) ∧ Rigid m ρ U S)).card
      * (As - ρ).choose m * Fintype.card F ^ (s * ρ)
      ≤ L.card.choose (m + ρ) * Fintype.card (Fin s → ι → Fin ρ → F) := by
  set W := (L.powersetCard (m + ρ)).filter (Rigid m ρ U) with hW
  set Bad := (univ.filter (fun z : Fin s → ι → Fin ρ → F => ∃ S ⊆ L, As ≤ S.card ∧
        (∀ a, U0 a + comb U (z a) ∈ RS m S) ∧ Rigid m ρ U S)) with hBad
  have h1 : Bad.card * (As - ρ).choose m ≤ ∑ z : Fin s → ι → Fin ρ → F,
      (W.filter (fun T => ∀ a, U0 a + comb U (z a) ∈ RS m T)).card := by
    refine le_trans ?_ (sum_le_sum_of_subset (subset_univ Bad))
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ (fun z hz => ?_)
    obtain ⟨S, hSL, hSc, hp, hR⟩ := (mem_filter.1 hz).2
    have := count m ρ U (S.card - (m + ρ)) S (by omega) hR
    refine (Nat.choose_le_choose m (by omega)).trans (this.trans (card_le_card ?_))
    intro T hT
    have h1 := mem_filter.1 hT
    have h2 := mem_powersetCard.1 h1.1
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨h2.1.trans hSL, h2.2⟩, h1.2⟩,
      fun a => RS_anti h2.1 (hp a)⟩
  have h2 : ∑ z : Fin s → ι → Fin ρ → F, (W.filter (fun T => ∀ a, U0 a + comb U (z a) ∈ RS m T)).card
      = ∑ T ∈ W, (univ.filter (fun z : Fin s → ι → Fin ρ → F =>
          ∀ a, U0 a + comb U (z a) ∈ RS m T)).card := by
    simp only [card_filter]
    exact sum_comm
  calc _ ≤ (∑ T ∈ W, (univ.filter (fun z : Fin s → ι → Fin ρ → F =>
          ∀ a, U0 a + comb U (z a) ∈ RS m T)).card) * Fintype.card F ^ (s * ρ) :=
        Nat.mul_le_mul_right _ (h2 ▸ h1)
    _ = ∑ T ∈ W, Fintype.card (Fin s → ι → Fin ρ → F) := by
        rw [sum_mul]
        exact sum_congr rfl (fun T hT => rigid_pass_rows m ρ s U U0 T
          (mem_powersetCard.1 (mem_filter.1 hT).1).2 (mem_filter.1 hT).2)
    _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_powersetCard _ _).le)

theorem not_rigid (m r : ℕ) (U : ι → F → F) (S : Finset F) (h : ¬ Rigid m (r + 1) U S) :
    ∃ D : F[X], D ≠ 0 ∧ D.natDegree ≤ r ∧
      ∀ i, ∃ P : F[X], P.degree < m ∧ ∀ x ∈ S, P.eval x = D.eval x * U i x := by
  unfold Rigid at h
  push Not at h
  obtain ⟨d, hd, h0⟩ := h
  refine ⟨∑ l : Fin (r + 1), monomial (l : ℕ) (d l), ?_, ?_, fun i => ?_⟩
  · intro e
    apply h0
    ext l
    have := congrArg (fun p => p.coeff l) e
    simp only [finset_sum_coeff, coeff_monomial, coeff_zero] at this
    rw [sum_eq_single l] at this
    · simpa using this
    · intro b _ hb; rw [if_neg (fun e => hb (Fin.ext e))]
    · simp
  · exact natDegree_sum_le_of_forall_le _ _ (fun l _ => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 l.2))
  · obtain ⟨P, hP, h⟩ := hd i
    exact ⟨P, hP, fun x hx => by rw [h x hx]; simp [ev, eval_finset_sum]⟩

/-- the bound with ρ = r+1 and k+2r+1 ≤ As; z a i holds the coefficients of a polynomial of degree < ρ -/
theorem rigid_line_bound (k r s As : ℕ) (hA : k + 2 * r + 1 ≤ As) (L : Finset F) (U : ι → F → F) (U0 : Fin s → F → F) :
    (univ.filter (fun z : Fin s → ι → Fin (r + 1) → F => ¬ ∀ S ⊆ L, As ≤ S.card →
        (∀ a, ∃ g : F[X], g.degree < (k + r : ℕ) ∧
          ∀ x ∈ S, g.eval x = U0 a x + ∑ i, (∑ j, z a i j * x ^ (j : ℕ)) * U i x) →
        ∃ D : F[X], D ≠ 0 ∧ D.natDegree ≤ r ∧
          ∀ i, ∃ P : F[X], P.degree < (k + r : ℕ) ∧ ∀ x ∈ S, P.eval x = D.eval x * U i x)).card
      * (As - (r + 1)).choose (k + r) * Fintype.card F ^ (s * (r + 1))
      ≤ L.card.choose (k + 2 * r + 1) * Fintype.card (Fin s → ι → Fin (r + 1) → F) := by
  have := rigid_line_count (k + r) (r + 1) s As (by omega) L U U0
  rw [show k + r + (r + 1) = k + 2 * r + 1 by omega] at this
  refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_le_card (fun z hz => ?_)))) this
  rw [mem_filter] at hz ⊢
  refine ⟨mem_univ _, ?_⟩
  by_contra hc
  refine hz.2 (fun S hS hc' hg => not_rigid (k + r) r U S (fun hR => hc ⟨S, hS, hc', fun a => hg a, hR⟩))

/-- P_i/D depends on (U,S) only; k+2r points suffice -/
theorem rigid_line_unique (k r : ℕ) (S : Finset F) (hS : k + 2 * r ≤ S.card) (u : F → F) (D D' P P' : F[X])
    (hD : D.natDegree ≤ r) (hD' : D'.natDegree ≤ r) (hP : P.degree < (k + r : ℕ)) (hP' : P'.degree < (k + r : ℕ))
    (h : ∀ x ∈ S, P.eval x = D.eval x * u x) (h' : ∀ x ∈ S, P'.eval x = D'.eval x * u x) :
    P * D' = P' * D := by
  have key : ∀ P D : F[X], D.natDegree ≤ r → P.degree < (k + r : ℕ) → (P * D).degree < S.card := by
    intro P D hD hP
    by_cases h0 : P = 0
    · simp [h0]
    have := (natDegree_lt_iff_degree_lt h0).2 hP
    have h2 : (P * D).natDegree ≤ P.natDegree + D.natDegree := natDegree_mul_le
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (by omega))
  exact eq_of_degrees_lt_of_eval_finset_eq S (key _ _ hD' hP) (key _ _ hD hP')
    (fun x hx => by simp only [eval_mul, h x hx, h' x hx]; ring)
/-- the multipliers that rigid_line_bound counts as bad -/
def PinFails (k r s As : ℕ) (L : Finset F) (U : ι → F → F) (U0 : Fin s → F → F) (z : Fin s → ι → Fin (r + 1) → F) : Prop :=
  ¬ ∀ S ⊆ L, As ≤ S.card →
    (∀ a, ∃ g : F[X], g.degree < (k + r : ℕ) ∧
      ∀ x ∈ S, g.eval x = U0 a x + ∑ i, (∑ j, z a i j * x ^ (j : ℕ)) * U i x) →
    ∃ D : F[X], D ≠ 0 ∧ D.natDegree ≤ r ∧
      ∀ i, ∃ P : F[X], P.degree < (k + r : ℕ) ∧ ∀ x ∈ S, P.eval x = D.eval x * U i x

theorem pin_bits (k r s As n b : ℕ) (hA : k + 2 * r + 1 ≤ As) (hq : Fintype.card F = 2 ^ 16) (L : Finset F) (hL : L.card = n)
    (h : n.descFactorial (k + 2 * r + 1) * (k + r).factorial * 2 ^ b
      ≤ (As - (r + 1)).descFactorial (k + r) * (k + 2 * r + 1).factorial * (2 ^ 16) ^ (s * (r + 1)))
    (U : ι → F → F) (U0 : Fin s → F → F) :
    (univ.filter (PinFails k r s As L U U0)).card * 2 ^ b ≤ Fintype.card (Fin s → ι → Fin (r + 1) → F) := by
  have h1 : (univ.filter (PinFails k r s As L U U0)).card * (As - (r + 1)).choose (k + r)
      * Fintype.card F ^ (s * (r + 1)) ≤ L.card.choose (k + 2 * r + 1) * Fintype.card (Fin s → ι → Fin (r + 1) → F) := by
    convert rigid_line_bound k r s As hA L U U0 using 5
    rfl
  rw [hq, hL] at h1
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  have h2 : n.choose (k + 2 * r + 1) * 2 ^ b ≤ (As - (r + 1)).choose (k + r) * (2 ^ 16) ^ (s * (r + 1)) :=
    Nat.le_of_mul_le_mul_left (c := (k + 2 * r + 1).factorial * (k + r).factorial)
      (by convert h using 1 <;> ring) (by positivity)
  have hp : 0 < (As - (r + 1)).choose (k + r) * (2 ^ 16) ^ (s * (r + 1)) :=
    Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
  refine Nat.le_of_mul_le_mul_right ?_ hp
  calc _ = ((univ.filter (PinFails k r s As L U U0)).card * (As - (r + 1)).choose (k + r) * (2 ^ 16) ^ (s * (r + 1))) * 2 ^ b := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h1
    _ = Fintype.card (Fin s → ι → Fin (r + 1) → F) * (n.choose (k + 2 * r + 1) * 2 ^ b) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h2

/-- the proof of hidden hash calls: n = 2560, k = 752, ρ = 79, s = 2, As = 909 give at most 2^-131 -/
theorem pin_hidden_calls (hq : Fintype.card F = 2 ^ 16) (L : Finset F) (hL : L.card = 2560)
    (U : ι → F → F) (U0 : Fin 2 → F → F) :
    (univ.filter (PinFails 752 78 2 909 L U U0)).card * 2 ^ 131 ≤ Fintype.card (Fin 2 → ι → Fin (78 + 1) → F) :=
  pin_bits 752 78 2 909 2560 131 (by norm_num) hq L hL (by decide +kernel) U U0

/-- the short batch proof: all 2^16 points, k = 1024, r = 325, s = 2, As = 1898 give at most 2^-113 -/
theorem pin_short_batch (hq : Fintype.card F = 2 ^ 16) (U : ι → F → F) (U0 : Fin 2 → F → F) :
    (univ.filter (PinFails 1024 325 2 1898 univ U U0)).card * 2 ^ 113 ≤ Fintype.card (Fin 2 → ι → Fin (325 + 1) → F) :=
  pin_bits 1024 325 2 1898 65536 113 (by norm_num) hq univ (by rw [card_univ, hq]; norm_num) (by decide +kernel) U U0

/-- the bound is met: on k+2r+1 points the single word x^(k+r) is no fraction, and passes with probability q^(-s(r+1)) -/
theorem pin_tight (k r s : ℕ) (L : Finset F) (hL : L.card = k + 2 * r + 1) (U0 : Fin s → F → F) :
    (univ.filter (PinFails k r s (k + 2 * r + 1) L (fun (_ : Unit) x => x ^ (k + r)) U0)).card
      * Fintype.card F ^ (s * (r + 1)) = Fintype.card (Fin s → Unit → Fin (r + 1) → F) := by
  have no : ¬ ∃ D : F[X], D ≠ 0 ∧ D.natDegree ≤ r ∧
      ∀ i : Unit, ∃ P : F[X], P.degree < (k + r : ℕ) ∧ ∀ x ∈ L, P.eval x = D.eval x * x ^ (k + r) := by
    rintro ⟨D, h0, hD, h⟩
    obtain ⟨P, hP, h⟩ := h ()
    have d1 : (D * X ^ (k + r)).natDegree = D.natDegree + (k + r) := natDegree_mul_X_pow _ h0
    have n1 : D * X ^ (k + r) ≠ 0 := mul_ne_zero h0 (pow_ne_zero _ X_ne_zero)
    have e : P = D * X ^ (k + r) := eq_of_degrees_lt_of_eval_finset_eq L
      (hP.trans (by rw [hL]; exact_mod_cast by omega))
      (by rw [degree_eq_natDegree n1, hL]; exact_mod_cast by omega) (fun x hx => by simp [h x hx])
    rw [e, degree_eq_natDegree n1] at hP
    have : (D * X ^ (k + r)).natDegree < k + r := by exact_mod_cast hP
    omega
  have hR : Rigid (k + r) (r + 1) (fun (_ : Unit) x => x ^ (k + r)) L := by
    by_contra h; exact no (not_rigid _ _ _ _ h)
  convert rigid_pass_rows (k + r) (r + 1) s _ U0 L (by omega) hR using 3
  ext z
  simp only [mem_filter, mem_univ, true_and, PinFails]
  constructor
  · intro h
    by_contra hn
    refine h fun S hS hc hp => absurd (fun a => ?_) hn
    obtain rfl := eq_of_subset_of_card_le hS (by omega)
    exact hp a
  · intro h hn
    exact no (hn L Subset.rfl hL.ge h)
end Params

theorem roots_le {K : Type} [Field K] [Fintype K] (p : K[X]) (hp : p ≠ 0) (d : ℕ) (hd : p.natDegree ≤ d) :
    (univ.filter (fun r => p.eval r = 0)).card ≤ d :=
  calc _ ≤ p.roots.toFinset.card := card_le_card (fun r hr => by
          simp only [mem_filter, mem_univ, true_and] at hr
          simp [hp, hr])
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p
    _ ≤ d := hd

section Groups
variable {K : Type} [Field K] [CharP K 2]

/-- three copies at 0, 1, infinity -/
noncomputable def gf (a0 a1 a2 : K) : K[X] := C a0 * (1 + X) + C a1 * X + C a2 * (X ^ 2 + X)
noncomputable def One : K[X] := X ^ 2 + X + 1
/-- the gate One*lin + prod -/
noncomputable def gate (a0 a1 a2 b0 b1 b2 c0 c1 c2 : K) : K[X] :=
  One * gf c0 c1 c2 + gf a0 a1 a2 * gf b0 b1 b2

theorem One_eq : (One : K[X]) = gf 1 1 1 := by
  have h : (2 : K[X]) = 0 := CharTwo.two_eq_zero
  simp only [One, gf, map_one]; linear_combination (-X) * h

theorem gf_eval (a0 a1 a2 r : K) : (gf a0 a1 a2).eval r = (1 + r) * a0 + r * a1 + (r ^ 2 + r) * a2 := by
  simp [gf]; ring

theorem gf_form (a0 a1 a2 : K) : gf a0 a1 a2 = C a2 * X ^ 2 + C (a0 + a1 + a2) * X + C a0 := by
  simp only [gf, map_add]; ring

theorem gf_mul_form (a0 a1 a2 b0 b1 b2 : K) : gf a0 a1 a2 * gf b0 b1 b2 =
    C (a2 * b2) * X ^ 4 + C (a2 * (b0 + b1 + b2) + (a0 + a1 + a2) * b2) * X ^ 3
    + C (a2 * b0 + (a0 + a1 + a2) * (b0 + b1 + b2) + a0 * b2) * X ^ 2
    + C ((a0 + a1 + a2) * b0 + a0 * (b0 + b1 + b2)) * X + C (a0 * b0) := by
  simp only [gf, map_add, map_mul]; ring

theorem gf_mul_deg (a0 a1 a2 b0 b1 b2 : K) : (gf a0 a1 a2 * gf b0 b1 b2).natDegree ≤ 4 := by
  rw [gf_mul_form]; compute_degree

theorem gf_mul_top (a0 a1 a2 b0 b1 b2 : K) : (gf a0 a1 a2 * gf b0 b1 b2).coeff 4 = a2 * b2 := by
  rw [gf_mul_form]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; simp

theorem gate_data (a0 a1 a2 b0 b1 b2 c0 c1 c2 : K) :
    let h := gate a0 a1 a2 b0 b1 b2 c0 c1 c2
    h.natDegree ≤ 4 ∧ h.eval 0 = c0 + a0 * b0 ∧ h.eval 1 = c1 + a1 * b1 ∧ h.coeff 4 = c2 + a2 * b2 := by
  have h2 : (1 + 1 : K) = 0 := CharTwo.add_self_eq_zero 1
  simp only [gate, One_eq]
  refine ⟨natDegree_add_le_of_degree_le (gf_mul_deg ..) (gf_mul_deg ..), ?_, ?_, ?_⟩
  · simp [gf_eval]
  · simp [gf_eval, h2]
  · rw [coeff_add, gf_mul_top, gf_mul_top, one_mul]

theorem eval4 (h : K[X]) (hd : h.natDegree ≤ 4) (r : K) : h.eval r =
    h.coeff 0 + h.coeff 1 * r + h.coeff 2 * r ^ 2 + h.coeff 3 * r ^ 3 + h.coeff 4 * r ^ 4 := by
  rw [eval_eq_sum_range' (n := 5) (by omega)]; simp [sum_range_succ]

/-- the claim under inherited weights (1+τ, τ, τ²+τ) -/
theorem grid_claim (h : K[X]) (hd : h.natDegree ≤ 4) (τ : K) :
    (1 + τ) * h.eval 0 + τ * h.eval 1 + (τ ^ 2 + τ) * h.coeff 4
      = h.coeff 0 + τ * (h.coeff 1 + h.coeff 2 + h.coeff 3) + τ ^ 2 * h.coeff 4 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  rw [eval4 h hd, eval4 h hd]
  linear_combination (τ * h.coeff 0 + τ * h.coeff 4) * h2

/-- the verifier's update from the four sent elements -/
def upd (τ v m1 m2 m3 m4 r : K) : K :=
  v + (r + τ) * m1 + (r ^ 2 + τ) * m2 + (r ^ 3 + τ) * m3 + (r ^ 4 + τ ^ 2) * m4

theorem grid_complete (h : K[X]) (hd : h.natDegree ≤ 4) (τ r : K) :
    upd τ ((1 + τ) * h.eval 0 + τ * h.eval 1 + (τ ^ 2 + τ) * h.coeff 4)
      (h.coeff 1) (h.coeff 2) (h.coeff 3) (h.coeff 4) r = h.eval r := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  rw [grid_claim h hd, eval4 h hd r, upd]
  linear_combination (τ * (h.coeff 1 + h.coeff 2 + h.coeff 3) + τ ^ 2 * h.coeff 4) * h2

theorem grid_sound [Fintype K] (h : K[X]) (hd : h.natDegree ≤ 4) (τ v m1 m2 m3 m4 : K)
    (hv : v ≠ (1 + τ) * h.eval 0 + τ * h.eval 1 + (τ ^ 2 + τ) * h.coeff 4) :
    (univ.filter (fun r => upd τ v m1 m2 m3 m4 r = h.eval r)).card ≤ 4 := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  set g : K[X] := C m4 * X ^ 4 + C m3 * X ^ 3 + C m2 * X ^ 2 + C m1 * X
    + C (v + τ * (m1 + m2 + m3) + τ ^ 2 * m4) with hg
  have hgd : g.natDegree ≤ 4 := by rw [hg]; compute_degree
  have hne : g - h ≠ 0 := by
    intro e
    have e' : h = g := (sub_eq_zero.1 e).symm
    apply hv
    rw [grid_claim h hd, e', hg]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    simp
    linear_combination (-(τ * (m1 + m2 + m3) + τ ^ 2 * m4)) * h2
  refine le_trans (card_le_card (fun r hr => ?_))
    (roots_le (g - h) hne 4 ((natDegree_sub_le _ _).trans (max_le hgd hd)))
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  rw [eval_sub, ← hr, hg, upd]; simp; ring

/-- Frobenius swaps om, om^2 (indices 2, 3 of Fin 5) and fixes 0, 1, inf; 3^a fixed grid points -/
theorem grid_fixed_count (a : ℕ) :
    (univ.filter (fun x : Fin a → Fin 5 => ∀ i, Equiv.swap (2 : Fin 5) 3 (x i) = x i)).card = 3 ^ a := by
  have e : (univ.filter (fun x : Fin a → Fin 5 => ∀ i, Equiv.swap (2 : Fin 5) 3 (x i) = x i))
      = Fintype.piFinset (fun _ => ({0, 1, 4} : Finset (Fin 5))) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' (fun i => ?_)
    generalize x i = y
    revert y; decide
  rw [e, Fintype.card_piFinset]; simp

/-- one AND at each fixed point and three for each pair of conjugate points: twice the cost is 3·5^a − 3^a -/
theorem grid_and_count (a : ℕ) :
    2 * (univ.filter (fun x : Fin a → Fin 5 => ∀ i, Equiv.swap (2 : Fin 5) 3 (x i) = x i)).card
      + 3 * (univ.filter (fun x : Fin a → Fin 5 => ¬ ∀ i, Equiv.swap (2 : Fin 5) 3 (x i) = x i)).card
      = 3 * 5 ^ a - 3 ^ a := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin a → Fin 5)))
    (fun x => ∀ i, Equiv.swap (2 : Fin 5) 3 (x i) = x i)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  have h1 := grid_fixed_count a
  omega
end Groups

section Structure
variable {K : Type} [Field K] {σ J : Type} [Fintype σ] [Fintype J]
/-- an extra inner-product term added to h -/
noncomputable def glue (L : σ → K[X]) (a : σ → K) (A D : σ → J → K) : K[X] :=
  ∑ s, ∑ s', ((∑ j, A s j * D s' j) / a s) • (L s * L s')

/-- e p = "value at data point p" (evaluation, or top coefficient at infinity) -/
theorem glue_sum (L : σ → K[X]) (e : σ → K[X] →ₗ[K] K)
    (hL : ∀ p s s', e p (L s * L s') = if s = p ∧ s' = p then 1 else 0)
    (a : σ → K) (ha : ∀ s, a s ≠ 0) (A D : σ → J → K) :
    ∑ p, a p * e p (glue L a A D) = ∑ s, ∑ j, A s j * D s j := by
  refine sum_congr rfl (fun p _ => ?_)
  simp only [glue, map_sum, map_smul, hL, smul_eq_mul]
  rw [sum_eq_single p, sum_eq_single p]
  · simp [mul_div_cancel₀ _ (ha p)]
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem glue_eval (L : σ → K[X]) (a : σ → K) (A D : σ → J → K) (r : K) :
    (glue L a A D).eval r
      = ∑ j, (∑ s, (L s).eval r / a s * A s j) * (∑ s, (L s).eval r * D s j) := by
  simp only [glue, eval_finset_sum, eval_smul, eval_mul, smul_eq_mul, sum_mul_sum, div_eq_mul_inv, sum_mul]
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_congr rfl (fun s _ => ?_)
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset J))]
  exact sum_congr rfl (fun s' _ => sum_congr rfl (fun j _ => by ring))

theorem glue_deg (L : σ → K[X]) (a : σ → K) (A D : σ → J → K) (d : ℕ) (hd : ∀ s, (L s).natDegree ≤ d) :
    (glue L a A D).natDegree ≤ 2 * d := by
  refine natDegree_sum_le_of_forall_le _ _ (fun s _ => natDegree_sum_le_of_forall_le _ _ (fun s' _ => ?_))
  refine (natDegree_smul_le _ _).trans (natDegree_mul_le.trans ?_)
  have := hd s; have := hd s'; omega

/-- the ternary grid meets the hypothesis of glue_sum -/
theorem glue_ternary_basis [CharP K 2] (p s s' : Fin 3) :
    (![leval 0, leval 1, lcoeff K 4] : Fin 3 → K[X] →ₗ[K] K) p
      ((![gf 1 0 0, gf 0 1 0, gf 0 0 1] : Fin 3 → K[X]) s * (![gf 1 0 0, gf 0 1 0, gf 0 0 1] : Fin 3 → K[X]) s')
      = if s = p ∧ s' = p then 1 else 0 := by
  have h2 : (1 + 1 : K) = 0 := CharTwo.add_self_eq_zero 1
  fin_cases p <;> fin_cases s <;> fin_cases s' <;> simp [gf_eval, gf_mul_top, h2]

theorem glue_binary_basis [CharP K 2] (p s s' : Fin 2) :
    (![leval 0, leval 1] : Fin 2 → K[X] →ₗ[K] K) p
      ((![1 + X, X] : Fin 2 → K[X]) s * (![1 + X, X] : Fin 2 → K[X]) s')
      = if s = p ∧ s' = p then 1 else 0 := by
  have h2 : (1 + 1 : K) = 0 := CharTwo.add_self_eq_zero 1
  fin_cases p <;> fin_cases s <;> fin_cases s' <;> simp [h2]
end Structure

/-- halving: d0 + r err + r² d1 has at most two roots when err ≠ 0 -/
theorem quad {K : Type} [Field K] [Fintype K] (d0 err d1 : K) (h : err ≠ 0) :
    (univ.filter (fun r => d0 + r * err + r ^ 2 * d1 = 0)).card ≤ 2 := by
  have hne : (C d1 * X ^ 2 + C err * X + C d0 : K[X]) ≠ 0 := by
    intro e
    have := congrArg (fun p => p.coeff 1) e
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at this
    exact h (by simpa using this)
  refine le_trans (card_le_card (fun r hr => ?_)) (roots_le _ hne 2 (by compute_degree))
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination hr

section Defs
variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- coefficient i of the polynomial part of m(X) * sum_n lam(κ t^n) X^(-n-1) -/
noncomputable def cf (lam : K →ₗ[F] F) (t κ : K) (i : ℕ) : F :=
  ∑ n ∈ range ((minpoly F t).natDegree + 1), (minpoly F t).coeff (i + 1 + n) * lam (κ * t ^ n)

noncomputable def Nk (lam : K →ₗ[F] F) (t κ : K) : F[X] :=
  ∑ i ∈ range ((minpoly F t).natDegree + 1), monomial i (cf lam t κ i)

/-- the negative part vanishes: the series is N_κ / m -/
theorem series_vanish (lam : K →ₗ[F] F) (t κ : K) (n : ℕ) :
    ∑ j ∈ range ((minpoly F t).natDegree + 1), (minpoly F t).coeff j * lam (κ * t ^ (n + j)) = 0 := by
  have h := minpoly.aeval F t
  rw [aeval_eq_sum_range] at h
  have : ∑ j ∈ range ((minpoly F t).natDegree + 1), (minpoly F t).coeff j * lam (κ * t ^ (n + j))
      = lam (κ * t ^ n * ∑ j ∈ range ((minpoly F t).natDegree + 1), (minpoly F t).coeff j • t ^ j) := by
    rw [mul_sum, map_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [mul_smul_comm, map_smul, smul_eq_mul, pow_add, mul_assoc]
  rw [this, h]; simp

theorem cf_high (lam : K →ₗ[F] F) (t κ : K) (i : ℕ) (hi : (minpoly F t).natDegree ≤ i) : cf lam t κ i = 0 :=
  sum_eq_zero (fun n _ => by rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul])

theorem Nk_coeff (lam : K →ₗ[F] F) (t κ : K) (i : ℕ) : (Nk lam t κ).coeff i = cf lam t κ i := by
  simp only [Nk, finset_sum_coeff, coeff_monomial]
  rw [sum_eq_single i]
  · simp
  · intro b _ hb; rw [if_neg hb]
  · intro h; rw [if_pos rfl]; exact cf_high _ _ _ _ (by simp at h; omega)

theorem cf_step (lam : K →ₗ[F] F) (t κ : K) (i : ℕ) :
    cf lam t κ i = (minpoly F t).coeff (i + 1) * lam κ + cf lam t (κ * t) (i + 1) := by
  unfold cf
  rw [sum_range_succ', sum_range_succ,
    coeff_eq_zero_of_natDegree_lt (n := i + 1 + 1 + (minpoly F t).natDegree) (by omega)]
  simp only [zero_mul, add_zero, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  refine sum_congr rfl (fun n _ => ?_)
  rw [show i + 1 + (n + 1) = i + 1 + 1 + n by omega, pow_succ', mul_assoc]

/-- shift = times X modulo m -/
theorem series_shift (lam : K →ₗ[F] F) (t κ : K) :
    X * Nk lam t κ = C (lam κ) * minpoly F t + Nk lam t (κ * t) := by
  ext i
  cases i with
  | zero =>
    have h := series_vanish lam t κ 0
    rw [sum_range_succ'] at h
    rw [coeff_X_mul_zero, coeff_add, coeff_C_mul, Nk_coeff, cf, sum_range_succ,
      coeff_eq_zero_of_natDegree_lt (n := 0 + 1 + (minpoly F t).natDegree) (by omega)]
    simp only [zero_mul, add_zero, pow_zero, mul_one, zero_add] at h ⊢
    refine h.symm.trans ?_
    rw [add_comm, mul_comm (lam κ)]
    congr 1
    refine sum_congr rfl (fun n _ => ?_)
    rw [add_comm 1 n, pow_succ', mul_assoc]
  | succ i => rw [coeff_X_mul, coeff_add, coeff_C_mul, Nk_coeff, Nk_coeff, cf_step, mul_comm]

theorem Nk_add (lam : K →ₗ[F] F) (t a b : K) : Nk lam t (a + b) = Nk lam t a + Nk lam t b := by
  ext i; simp [Nk_coeff, cf, add_mul, mul_add, sum_add_distrib]

theorem Nk_smul (lam : K →ₗ[F] F) (t a : K) (c : F) : Nk lam t (c • a) = C c * Nk lam t a := by
  ext i; simp only [Nk_coeff, cf, coeff_C_mul, smul_mul_assoc, map_smul, smul_eq_mul, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem series_poly_mul (lam : K →ₗ[F] F) (t : K) (p : F[X]) :
    aeval t (Nk lam t (aeval t p)) = aeval t p * aeval t (Nk lam t 1) := by
  have pw : ∀ n : ℕ, aeval t (Nk lam t (t ^ n)) = t ^ n * aeval t (Nk lam t 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := congrArg (aeval t) (series_shift lam t (t ^ n))
      simp only [map_mul, map_add, aeval_X, minpoly.aeval, mul_zero, zero_add] at this
      rw [pow_succ, ← this, ih]; ring
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Nk_add, map_add, hp, hq, add_mul]
  | monomial n a =>
    rw [aeval_monomial, ← Algebra.smul_def, Nk_smul, map_mul, pw, aeval_C, Algebra.smul_def, mul_assoc]

theorem Nk_deg (lam : K →ₗ[F] F) (t κ : K) (ht : IsIntegral F t) :
    (Nk lam t κ).degree < (minpoly F t).degree := by
  rw [degree_eq_natDegree (minpoly.ne_zero ht), degree_lt_iff_coeff_zero]
  intro m hm
  rw [Nk_coeff]; exact cf_high _ _ _ _ hm

/-- K = F(t), lam ≠ 0. -/
theorem dual_poly_identity (lam : K →ₗ[F] F) (hl : lam ≠ 0) (t : K) (ht : IsIntegral F t)
    (hK : ∀ κ : K, ∃ p : F[X], aeval t p = κ) :
    (∀ κ, aeval t (Nk lam t κ) = κ * aeval t (Nk lam t 1)) ∧ aeval t (Nk lam t 1) ≠ 0 ∧
    (∀ p : F[X], minpoly F t ∣ Nk lam t (aeval t p) - p * Nk lam t 1) ∧
    (∀ u, aeval t (Nk lam t (u / aeval t (Nk lam t 1))) = u ∧
      (Nk lam t (u / aeval t (Nk lam t 1))).degree < (minpoly F t).degree) := by
  have h1 : ∀ κ, aeval t (Nk lam t κ) = κ * aeval t (Nk lam t 1) := fun κ => by
    obtain ⟨p, rfl⟩ := hK κ; exact series_poly_mul lam t p
  have h2 : aeval t (Nk lam t 1) ≠ 0 := by
    intro h0
    apply hl
    ext κ
    have hz : Nk lam t κ = 0 := by
      by_contra hne
      exact absurd (minpoly.degree_le_of_ne_zero F t hne (by rw [h1, h0, mul_zero])) (not_le.2 (Nk_deg lam t κ ht))
    have hp := minpoly.natDegree_pos ht
    have := cf_step lam t κ ((minpoly F t).natDegree - 1)
    rw [← Nk_coeff, hz, coeff_zero, cf_high _ _ _ _ (by omega),
      show (minpoly F t).natDegree - 1 + 1 = (minpoly F t).natDegree by omega,
      (minpoly.monic ht).coeff_natDegree] at this
    simpa using this.symm
  refine ⟨h1, h2, fun p => minpoly.dvd F t ?_, fun u => ⟨?_, Nk_deg _ _ _ ht⟩⟩
  · rw [map_sub, map_mul, series_poly_mul, sub_self]
  · rw [h1, div_mul_cancel₀ _ h2]

end Defs

section Twist
variable {K : Type} [Field K] {I R Cb J : Type} [Fintype I] [Fintype R] [Fintype Cb] [Fintype J]

/-- φ j plays x ↦ x^(2^j); sum_j φ j is the trace on the symbol field; (be, du) dual bases -/
theorem twist_identity (φ : J → K ≃+* K) (be du : Cb → K)
    (hdual : ∀ c c', ∑ j, φ j (be c' * du c) = if c' = c then 1 else 0)
    (w : I → K) (U : R → Cb → K) (S : I → R → Cb → K) :
    ∑ i, w i * ∑ ρ, ∑ c, U ρ c * S i ρ c
      = ∑ j, ∑ ρ, (∑ c, U ρ c * φ j (du c)) * (∑ c, φ j (be c) * ∑ i, w i * S i ρ c) := by
  rw [sum_comm (s := (univ : Finset J))]
  have e0 : ∀ i, w i * ∑ ρ, ∑ c, U ρ c * S i ρ c = ∑ ρ, ∑ c, w i * (U ρ c * S i ρ c) := by
    intro i; simp only [mul_sum]
  simp only [e0]
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_congr rfl (fun ρ _ => ?_)
  have : ∑ j, (∑ c, U ρ c * φ j (du c)) * (∑ c, φ j (be c) * ∑ i, w i * S i ρ c)
      = ∑ c, ∑ c', U ρ c * (∑ i, w i * S i ρ c') * ∑ j, φ j (be c' * du c) := by
    simp only [sum_mul_sum]
    rw [sum_comm (s := (univ : Finset J))]
    refine sum_congr rfl (fun c _ => ?_)
    rw [sum_comm (s := (univ : Finset J))]
    refine sum_congr rfl (fun c' _ => ?_)
    rw [mul_sum (s := (univ : Finset J))]
    exact sum_congr rfl (fun j _ => by rw [map_mul]; ring)
  rw [this, sum_comm (s := (univ : Finset I))]
  refine sum_congr rfl (fun c _ => ?_)
  simp only [hdual, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

theorem twist_bits (φ : K ≃+* K) (be : Cb → K) (w : I → K) (S : I → Cb → K) (hS : ∀ i c, S i c = 0 ∨ S i c = 1) :
    ∑ c, φ (be c) * ∑ i, w i * S i c = ∑ i, w i * φ (∑ c, S i c * be c) := by
  simp only [map_sum, map_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun c _ => ?_))
  rcases hS i c with h | h <;> simp [h, mul_comm]

/-- after untwisting the claim is linear in the symbols x -/
theorem untwist_linear (φ : K ≃+* K) (la : K) (Ut : R → K) (w : I → K) (x : I → R → K) :
    φ.symm (la * ∑ ρ, Ut ρ * ∑ i, w i * φ (x i ρ)) = ∑ ρ, ∑ i, φ.symm (la * Ut ρ * w i) * x i ρ := by
  simp only [mul_sum, map_sum, map_mul, RingEquiv.symm_apply_apply]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

/-- the verifier's value and the linear form on committed data -/
def Fval (φ : J → K ≃+* K) (v : K) (m la : J → K) : K := v + ∑ j, m j + ∑ j, (φ j).symm (la j * m j)
def Flin (φ : J → K ≃+* K) (Q0 : K) (Q p : J → K) (del ga : K) (la : J → K) : K :=
  Q0 + ∑ j, (φ j).symm (la j * Q j) + ga * del + ∑ j, (φ j).symm (la j * ga) * p j

theorem twist_err [CharP K 2] (φ : J → K ≃+* K) (Q0 : K) (Q p : J → K) (err dl ga : K) (d la : J → K) :
    Fval φ (Q0 + ∑ j, Q j + err) (fun j => Q j + ga * φ j (p j) + d j) la
      - Flin φ Q0 Q p (∑ j, φ j (p j) + dl) ga la
      = (err + ga * dl) + ∑ j, d j + ∑ j, (φ j).symm (la j * d j) := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have e : ∀ j, (φ j).symm (la j * (Q j + ga * φ j (p j) + d j))
      = (φ j).symm (la j * Q j) + (φ j).symm (la j * ga) * p j + (φ j).symm (la j * d j) := by
    intro j; simp only [mul_add, map_add, map_mul, RingEquiv.symm_apply_apply]; ring
  simp only [Fval, Flin, e, sum_add_distrib, ← mul_sum]
  linear_combination (∑ j, Q j - ga * dl) * h2

theorem twist_complete [CharP K 2] (φ : J → K ≃+* K) (Q0 : K) (Q p : J → K) (ga : K) (la : J → K) :
    Fval φ (Q0 + ∑ j, Q j) (fun j => Q j + ga * φ j (p j)) la = Flin φ Q0 Q p (∑ j, φ j (p j)) ga la := by
  have := twist_err φ Q0 Q p 0 0 ga 0 la
  simpa [sub_eq_zero] using this

theorem twist_ga_roots [Fintype K] (err dl : K) (h : err ≠ 0) :
    (univ.filter (fun ga => err + ga * dl = 0)).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  have hd : dl ≠ 0 := by rintro rfl; exact h (by simpa using ha)
  exact mul_right_cancel₀ hd (by linear_combination ha - hb)

theorem twist_la_count [Fintype K] (φ : J → K ≃+* K) (E : K) (hE : E ≠ 0) (d : J → K) :
    (univ.filter (fun la : J → K => E + ∑ j, d j + ∑ j, (φ j).symm (la j * d j) = 0)).card * Fintype.card K
      ≤ Fintype.card (J → K) := by
  by_cases hd : d = 0
  · subst hd; simp [hE]
  obtain ⟨j0, hj⟩ := Function.ne_iff.1 hd
  let f : (J → K) →+ K :=
    { toFun := fun la => ∑ j, (φ j).symm (la j * d j)
      map_zero' := by simp
      map_add' := fun a b => by simp [add_mul, sum_add_distrib] }
  have hf : Function.Surjective f := by
    intro y
    refine ⟨Pi.single j0 (φ j0 y / d j0), ?_⟩
    show ∑ j, (φ j).symm ((Pi.single j0 (φ j0 y / d j0) : J → K) j * d j) = y
    rw [sum_eq_single j0]
    · rw [Pi.single_eq_same, div_mul_cancel₀ _ hj]; simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · simp
  rw [← fib f hf (-(E + ∑ j, d j))]
  refine Nat.mul_le_mul_right _ (card_le_card (fun la h => ?_))
  rw [mem_filter] at h ⊢
  exact ⟨mem_univ _, eq_neg_of_add_eq_zero_right h.2⟩

/-- ga, del and the messages fixed, err + ga·δ* ≠ 0: error ≤ 1/|K| over the la -/
theorem twist_switch [Fintype K] [CharP K 2] (φ : J → K ≃+* K) (Q0 : K) (Q p m : J → K) (v del ga : K)
    (h0 : v - (Q0 + ∑ j, Q j) + ga * (del - ∑ j, φ j (p j)) ≠ 0) :
    (univ.filter (fun la : J → K => Fval φ v m la = Flin φ Q0 Q p del ga la)).card * Fintype.card K
      ≤ Fintype.card (J → K) := by
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card (fun la h => ?_)))
    (twist_la_count φ _ h0 (fun j => m j - (Q j + ga * φ j (p j))))
  rw [mem_filter] at h ⊢
  refine ⟨mem_univ _, ?_⟩
  rw [← twist_err φ Q0 Q p _ _ ga _ la, sub_eq_zero]
  convert h.2 using 2
  · ring
  · funext j; ring
  · ring

/-- both challenges, messages chosen after ga, any committed del: error ≤ 2/|K| -/
theorem twist_sound [Fintype K] [CharP K 2] (φ : J → K ≃+* K) (Q0 : K) (Q p : J → K) (v del : K)
    (hv : v ≠ Q0 + ∑ j, Q j) (m : K → J → K) :
    (univ.filter (fun c : K × (J → K) => Fval φ v (m c.1) c.2 = Flin φ Q0 Q p del c.1 c.2)).card
      * Fintype.card K ≤ 2 * Fintype.card (K × (J → K)) := by
  set err := v - (Q0 + ∑ j, Q j) with he
  set dl := del - ∑ j, φ j (p j) with hdl
  have h0 : err ≠ 0 := sub_ne_zero.2 hv
  have key : ∀ ga, (univ.filter (fun la => Fval φ v (m ga) la = Flin φ Q0 Q p del ga la)).card * Fintype.card K
      ≤ (if err + ga * dl = 0 then 1 else 0) * (Fintype.card (J → K) * Fintype.card K) + Fintype.card (J → K) := by
    intro ga
    by_cases hb : err + ga * dl = 0
    · rw [if_pos hb, one_mul]
      exact le_add_right (Nat.mul_le_mul_right _ (card_le_univ _))
    · rw [if_neg hb, zero_mul, zero_add]
      exact twist_switch φ Q0 Q p (m ga) v del ga hb
  have e : (univ.filter (fun c : K × (J → K) => Fval φ v (m c.1) c.2 = Flin φ Q0 Q p del c.1 c.2)).card
      = ∑ ga, (univ.filter (fun la => Fval φ v (m ga) la = Flin φ Q0 Q p del ga la)).card := by
    simp only [card_filter]; rw [Fintype.sum_prod_type]
  rw [e, sum_mul]
  refine (sum_le_sum (fun ga _ => key ga)).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← card_filter, sum_const, card_univ, smul_eq_mul, Fintype.card_prod]
  have := Nat.mul_le_mul_right (Fintype.card (J → K) * Fintype.card K) (twist_ga_roots err dl h0)
  nlinarith

/-- pads: p_j ↦ m_j is a bijection for ga ≠ 0 -/
theorem twist_pad (φ : K ≃+* K) (Q ga : K) (h : ga ≠ 0) : Function.Bijective (fun p => Q + ga * φ p) :=
  ⟨fun a b e => φ.injective (mul_left_cancel₀ h (add_left_cancel e)),
   fun y => ⟨φ.symm ((y - Q) / ga), by simp [mul_div_cancel₀ _ h]⟩⟩

/-- the Frobenius powers are such automorphisms -/
theorem frob_exists [Fintype K] [CharP K 2] (j : ℕ) : ∃ φ : K ≃+* K, ∀ x, φ x = x ^ 2 ^ j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨iterateFrobeniusEquiv K 2 j, fun x => iterateFrobeniusEquiv_def K 2 j x⟩

/-- step 3(c): sum t^z d_z + t^w (err + <U,d>) has ≤ w roots -/
theorem conv_roots [Fintype K] (w : ℕ) (U d : Fin w → K) (err : K) (h : err ≠ 0) :
    (univ.filter (fun t : K => ∑ z : Fin w, t ^ (z : ℕ) * d z + t ^ w * (err + ∑ z, U z * d z) = 0)).card ≤ w := by
  set g : K[X] := ∑ z : Fin w, monomial (z : ℕ) (d z) + monomial w (err + ∑ z, U z * d z) with hg
  have hne : g ≠ 0 := by
    intro e
    have hd : ∀ z, d z = 0 := by
      intro z
      have := congrArg (fun p => p.coeff z) e
      simp only [hg, coeff_add, finset_sum_coeff, coeff_monomial, coeff_zero] at this
      rw [sum_eq_single z, if_pos rfl, if_neg (ne_of_gt z.2), add_zero] at this
      · exact this
      · intro b _ hb; rw [if_neg (fun e => hb (Fin.ext e))]
      · simp
    simp [hg, hd, h] at e
  refine le_trans (card_le_card (fun t ht => ?_)) (roots_le g hne w ?_)
  · simp only [mem_filter, mem_univ, true_and] at ht ⊢
    rw [← ht, hg, eval_add, eval_finset_sum]; simp only [eval_monomial, mul_comm]
  · exact natDegree_add_le_of_degree_le (natDegree_sum_le_of_forall_le _ _
      (fun z _ => (natDegree_monomial_le _).trans z.2.le)) (natDegree_monomial_le _)

/-- step 5: <l + b a, G + b p + b² m> = e0 + b T + b² e2 + b³ e3 -/
theorem last_expand (l a G p m : R → K) (b : K) :
    ∑ c, (l c + b * a c) * (G c + b * p c + b ^ 2 * m c)
      = ∑ c, l c * G c + b * (∑ c, a c * G c + ∑ c, l c * p c)
        + b ^ 2 * (∑ c, a c * p c + ∑ c, l c * m c) + b ^ 3 * ∑ c, a c * m c := by
  simp only [mul_sum, mul_add, ← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)
end Twist

section RoundErrors
variable {K : Type} [Field K]

/-- step 3(b): err + sum d_i (ς^(i+1) + w_i) has ≤ m roots -/
theorem tail_roots_one [Fintype K] (m : ℕ) (d w : Fin m → K) (err : K) (h : err ≠ 0) :
    (univ.filter (fun ρ : K => err + ∑ i : Fin m, d i * (ρ ^ ((i : ℕ) + 1) + w i) = 0)).card ≤ m := by
  set g : K[X] := ∑ i : Fin m, monomial ((i : ℕ) + 1) (d i) + C (err + ∑ i, d i * w i) with hg
  have hne : g ≠ 0 := by
    intro e
    have hd : ∀ z, d z = 0 := by
      intro z
      have := congrArg (fun p => p.coeff ((z : ℕ) + 1)) e
      simp only [hg, coeff_add, finset_sum_coeff, coeff_monomial, coeff_zero, coeff_C_succ] at this
      rw [sum_eq_single z, if_pos rfl, add_zero] at this
      · exact this
      · intro b _ hb; rw [if_neg (fun e => hb (Fin.ext (by omega)))]
      · simp
    simp [hg, hd, h] at e
  refine le_trans (card_le_card (fun t ht => ?_)) (roots_le g hne m ?_)
  · simp only [mem_filter, mem_univ, true_and] at ht ⊢
    rw [← ht, hg, eval_add, eval_finset_sum]
    simp only [eval_monomial, eval_C, mul_add, sum_add_distrib]; ring
  · exact natDegree_add_le_of_degree_le (natDegree_sum_le_of_forall_le _ _
      (fun z _ => (natDegree_monomial_le _).trans z.2)) (by rw [natDegree_C]; omega)

/-- step 3(b) in layer 0, ga drawn together with ς: error ≤ m/|K| (m ≥ 1), no extra term for ga -/
theorem tail_roots [Fintype K] (m : ℕ) (hm : 1 ≤ m) (d w : Fin m → K) (err dl : K) (h : err ≠ 0) :
    (univ.filter (fun c : K × K =>
      err + ∑ i : Fin m, d i * (c.1 ^ ((i : ℕ) + 1) + w i) + c.2 * dl = 0)).card ≤ m * Fintype.card K := by
  by_cases hd : dl = 0
  · have e : (univ.filter (fun c : K × K =>
        err + ∑ i : Fin m, d i * (c.1 ^ ((i : ℕ) + 1) + w i) + c.2 * dl = 0))
        = (univ.filter (fun ρ : K => err + ∑ i : Fin m, d i * (ρ ^ ((i : ℕ) + 1) + w i) = 0)) ×ˢ univ := by
      ext c; simp [hd]
    rw [e, card_product, card_univ]
    exact Nat.mul_le_mul_right _ (tail_roots_one m d w err h)
  · refine le_trans (card_le_card_of_injOn (t := univ) (fun c => c.1) (fun _ _ => mem_coe.2 (mem_univ _)) ?_) ?_
    · intro a ha b hb e
      have ha' := (mem_filter.1 (mem_coe.1 ha)).2
      have hb' := (mem_filter.1 (mem_coe.1 hb)).2
      have e' : a.1 = b.1 := e
      rw [e'] at ha'
      exact Prod.ext e' (mul_right_cancel₀ hd (by linear_combination ha' - hb'))
    · rw [card_univ]; exact Nat.le_mul_of_pos_left _ hm

theorem last_roots [Fintype K] (d2 err d1 d3 : K) (h : err ≠ 0) :
    (univ.filter (fun b => d2 + b * err + b ^ 2 * d1 + b ^ 3 * d3 = 0)).card ≤ 3 := by
  have hne : (C d3 * X ^ 3 + C d1 * X ^ 2 + C err * X + C d2 : K[X]) ≠ 0 := by
    intro e
    have := congrArg (fun p => p.coeff 1) e
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at this
    exact h (by simpa using this)
  refine le_trans (card_le_card (fun r hr => ?_)) (roots_le _ hne 3 (by compute_degree))
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination hr

variable {F : Type} [Field F] [Fintype F] [Fintype K] [Algebra F K]

/-- a hyperplane ker f contains xV with probability exactly q^(-dim V) -/
theorem span_one (V : Submodule F K) (f : Module.Dual F K) (hf : f ≠ 0) :
    (univ.filter (fun x : K => ∀ v ∈ V, f (x * v) = 0)).card * Fintype.card F ^ Module.finrank F V
      = Fintype.card K := by
  let B : K →ₗ[F] Module.Dual F K := (LinearMap.mul F K).compr₂ f
  have hB : ∀ x y, B x y = f (x * y) := fun _ _ => rfl
  have inj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra h0
    apply hf
    ext y
    have := hB x (y / x)
    rw [hx, mul_div_cancel₀ _ h0] at this
    exact this.symm
  have sur : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1 inj
  have fin : Finite (Module.Dual F V) := Module.finite_of_finite F
  have ft : Fintype (Module.Dual F V) := Fintype.ofFinite _
  have := fib (V.dualRestrict.comp B).toAddMonoidHom (Subspace.dualRestrict_surjective.comp sur) 0
  rw [← this, Module.card_eq_pow_finrank (K := F) (V := Module.Dual F V), Subspace.dual_finrank_eq]
  congr 2
  ext x
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and]
  change _ ↔ V.dualRestrict (B x) = 0
  constructor
  · intro h; ext v; exact h v.1 v.2
  · intro h v hv; exact congrArg (fun g : Module.Dual F V => g ⟨v, hv⟩) h

/-- span step: V + x_1 V + ... + x_n V ≠ K with probability
    ≤ (q^(D-d) - 1)/(q-1) * q^(-n d), d = dim V, D = [K:F] -/
theorem span_many (V : Submodule F K) (n : ℕ) :
    (univ.filter (fun x : Fin n → K => V ⊔ ⨆ i, V.map (LinearMap.mulLeft F (x i)) ≠ ⊤)).card
      * (Fintype.card F - 1) * Fintype.card F ^ (Module.finrank F V * n)
      ≤ (Fintype.card F ^ (Module.finrank F K - Module.finrank F V) - 1) * Fintype.card K ^ n := by
  have fin : Finite V.dualAnnihilator := Module.finite_of_finite F
  have ft : Fintype V.dualAnnihilator := Fintype.ofFinite _
  set Z : V.dualAnnihilator → (Fin n → K) → Prop :=
    fun f x => ∀ i, ∀ v ∈ V, (f : Module.Dual F K) (x i * v) = 0 with hZ
  set Bad := univ.filter (fun x : Fin n → K => V ⊔ ⨆ i, V.map (LinearMap.mulLeft F (x i)) ≠ ⊤)
  set W : Finset V.dualAnnihilator := univ.erase 0 with hW
  have h1 : Bad.card * (Fintype.card F - 1) ≤ ∑ x : Fin n → K, (W.filter (fun f => Z f x)).card := by
    refine le_trans ?_ (sum_le_sum_of_subset (subset_univ Bad))
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ (fun x hx => ?_)
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 (mem_filter.1 hx).2)
    have hm : f ∈ V.dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      exact fun w hw => hle (Submodule.mem_sup_left hw)
    have hc0 : (⟨f, hm⟩ : V.dualAnnihilator) ≠ 0 := fun e => hf (congrArg Subtype.val e)
    rw [← card_univ, ← card_erase_of_mem (mem_univ (0 : F))]
    refine card_le_card_of_injOn (fun a => a • (⟨f, hm⟩ : V.dualAnnihilator)) (fun a ha => ?_)
      (fun a _ b _ e => smul_left_injective F (M := Module.Dual F K) hf (congrArg Subtype.val e))
    have ha' : a ≠ 0 := (mem_erase.1 (mem_coe.1 ha)).1
    refine mem_coe.2 (mem_filter.2 ⟨mem_erase.2 ⟨smul_ne_zero ha' hc0, mem_univ _⟩, fun i v hv => ?_⟩)
    have : f (x i * v) = 0 := hle (Submodule.mem_sup_right
      (Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem (f := LinearMap.mulLeft F (x i)) hv)))
    show a • f (x i * v) = 0
    rw [this, smul_zero]
  have h2 : ∑ x : Fin n → K, (W.filter (fun f => Z f x)).card
      = ∑ f ∈ W, (univ.filter (fun x => Z f x)).card := by
    simp only [card_filter]; exact sum_comm
  have h3 : ∀ f ∈ W, (univ.filter (fun x => Z f x)).card * Fintype.card F ^ (Module.finrank F V * n)
      = Fintype.card K ^ n := by
    intro f hf
    have hf0 : (f : Module.Dual F K) ≠ 0 := fun e => (mem_erase.1 hf).1 (Subtype.ext e)
    have e : (univ.filter (fun x => Z f x)) = Fintype.piFinset (fun _ : Fin n =>
        univ.filter (fun x : K => ∀ v ∈ V, (f : Module.Dual F K) (x * v) = 0)) := by
      ext x; simp [hZ]
    rw [e, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, pow_mul, ← mul_pow, span_one V _ hf0]
  have hr := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  calc _ ≤ (∑ f ∈ W, (univ.filter (fun x => Z f x)).card) * Fintype.card F ^ (Module.finrank F V * n) :=
        Nat.mul_le_mul_right _ (h2 ▸ h1)
    _ = ∑ f ∈ W, Fintype.card K ^ n := by rw [sum_mul]; exact sum_congr rfl h3
    _ = _ := by
      rw [sum_const, smul_eq_mul, hW, card_erase_of_mem (mem_univ _), card_univ,
        Module.card_eq_pow_finrank (K := F) (V := V.dualAnnihilator),
        show Module.finrank F K - Module.finrank F V = Module.finrank F V.dualAnnihilator by omega]

end RoundErrors

section Gadget
variable {K : Type} [Field K]

/-- s(X) - Y over K[Y] -/
noncomputable def SY (s : K[X]) : K[X][X] := s.map C - C X
/-- top coefficient g_(μ-1)(Y) of g = sum_j X^j g_j(s), μ = n+1 -/
noncomputable def Lam (n : ℕ) (s g : K[X]) : K[X] := ((g.map C) %ₘ SY s).coeff n

theorem SY_facts {n : ℕ} {s : K[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) :
    (SY s).Monic ∧ (SY s).natDegree = n + 1 := by
  have h1 : (s.map (C : K →+* K[X])).natDegree = n + 1 := by rw [hs.natDegree_map, hn]
  refine ⟨(hs.map C).sub_of_left (lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.1 (by omega))), ?_⟩
  rw [SY, natDegree_sub_C, h1]

theorem Lam_add (n : ℕ) (s a b : K[X]) : Lam n s (a + b) = Lam n s a + Lam n s b := by
  simp [Lam, add_modByMonic]

theorem Lam_zero (n : ℕ) (s : K[X]) : Lam n s 0 = 0 := by simp [Lam]

theorem Lam_sum {J : Type} (t : Finset J) (n : ℕ) (s : K[X]) (a : J → K[X]) :
    Lam n s (∑ j ∈ t, a j) = ∑ j ∈ t, Lam n s (a j) := by
  induction t using Finset.induction_on with
  | empty => simp [Lam_zero]
  | insert j t hj ih => rw [sum_insert hj, sum_insert hj, Lam_add, ih]

theorem Lam_C (n : ℕ) (s a : K[X]) (c : K) : Lam n s (C c * a) = C c * Lam n s a := by
  rw [Lam, Polynomial.map_mul, map_C, ← smul_eq_C_mul, smul_modByMonic, coeff_smul, smul_eq_mul, Lam]

theorem Lam_s {n : ℕ} {s : K[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (a : K[X]) :
    Lam n s (s * a) = X * Lam n s a := by
  have : (s * a).map C %ₘ SY s = ((X : K[X]) • a.map C) %ₘ SY s :=
    modByMonic_eq_of_dvd_sub (SY_facts hs hn).1 ⟨a.map C, by rw [Polynomial.map_mul, smul_eq_C_mul, SY]; ring⟩
  rw [Lam, this, smul_modByMonic, coeff_smul, smul_eq_mul, Lam]

theorem Lam_pow {n : ℕ} {s : K[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (a : K[X]) (m : ℕ) :
    Lam n s (s ^ m * a) = X ^ m * Lam n s a := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_assoc, Lam_s hs hn, ih]; ring

/-- Lam is K[Y]-linear -/
theorem Lam_comp {n : ℕ} {s : K[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (p a : K[X]) :
    Lam n s (p.comp s * a) = p * Lam n s a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, add_mul, Lam_add, hp, hq, add_mul]
  | monomial m c => rw [monomial_comp, mul_assoc, Lam_C, Lam_pow hs hn, ← C_mul_X_pow_eq_monomial, mul_assoc]

theorem Lam_low {n : ℕ} {s : K[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (a : K[X]) (ha : a.natDegree ≤ n) :
    Lam n s a = C (a.coeff n) := by
  have h := SY_facts hs hn
  rw [Lam, (modByMonic_eq_self_iff h.1).2 (degree_lt_degree (by
    rw [h.2]; exact lt_of_le_of_lt natDegree_map_le (by omega))), coeff_map]

theorem Lam_deg {n : ℕ} {s : K[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (m : ℕ) :
    ∀ a : K[X], a.natDegree < (n + 1) * (m + 1) + n → (Lam n s a).natDegree ≤ m := by
  have h1 : s ≠ 1 := by rintro rfl; simp at hn
  have split : ∀ a : K[X], Lam n s a = C ((a %ₘ s).coeff n) + X * Lam n s (a /ₘ s) := by
    intro a
    conv_lhs => rw [← modByMonic_add_div a s]
    have := natDegree_modByMonic_lt a hs h1
    rw [Lam_add, Lam_s hs hn, Lam_low hs hn _ (by omega)]
  induction m with
  | zero =>
    intro a ha
    by_cases h0 : a.natDegree ≤ n
    · rw [Lam_low hs hn a h0, natDegree_C]
    · have hd := natDegree_divByMonic a hs
      rw [split, Lam_low hs hn (a /ₘ s) (by omega), coeff_eq_zero_of_natDegree_lt (p := a /ₘ s) (by omega)]
      simp
  | succ m ih =>
    intro a ha
    have hd := natDegree_divByMonic a hs
    have e : (n + 1) * (m + 1 + 1) = (n + 1) * (m + 1) + (n + 1) := by ring
    have e' : 0 < (n + 1) * (m + 1) := by positivity
    have := ih (a /ₘ s) (by omega)
    rw [split]
    refine natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans ?_)
    rw [natDegree_X]; omega

/-- Y-free Gram matrix and the Gram dual û, for ANY monic s and any basis with deg X_j = j -/
theorem gram_dual {n : ℕ} {s : K[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (Xb : Fin (n + 1) → K[X])
    (h0 : ∀ j, Xb j ≠ 0) (hX : ∀ j, (Xb j).natDegree = j) (u : Fin (n + 1) → K) :
    ∃ uh : K[X], uh.natDegree ≤ n ∧ ∀ j, Lam n s (uh * Xb j) = C (u j) := by
  let Γ : degreeLT K (n + 1) →ₗ[K] (Fin (n + 1) → K) :=
    { toFun := fun a j => (Lam n s (a.1 * Xb j)).coeff 0
      map_add' := fun a b => by ext j; simp [add_mul, Lam_add]
      map_smul' := fun c a => by ext j; simp [smul_eq_C_mul, mul_assoc, Lam_C] }
  have nd : ∀ a : degreeLT K (n + 1), a.1.natDegree ≤ n := fun a =>
    natDegree_le_iff_degree_le.2 (Order.lt_succ_iff.1 (by exact_mod_cast mem_degreeLT.1 a.2))
  have inj : Function.Injective Γ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hne
    have a0 : a.1 ≠ 0 := fun e => hne (Subtype.ext e)
    have hd := nd a
    have h1 : (Lam n s (a.1 * Xb ⟨n - a.1.natDegree, by omega⟩)).coeff 0 = 0 := congrFun ha _
    have h2 : (a.1 * Xb ⟨n - a.1.natDegree, by omega⟩).natDegree = n := by
      rw [natDegree_mul a0 (h0 _), hX]; simp; omega
    rw [Lam_low hs hn _ h2.le, coeff_C_zero] at h1
    exact mul_ne_zero a0 (h0 _) (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, h2]; exact h1))
  have fd : FiniteDimensional K (degreeLT K (n + 1)) := (degreeLTEquiv K (n + 1)).symm.finiteDimensional
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (degreeLTEquiv K (n + 1)).finrank_eq).1 inj u
  refine ⟨a.1, nd a, fun j => ?_⟩
  have h3 : (a.1 * Xb j).natDegree ≤ a.1.natDegree + (Xb j).natDegree := natDegree_mul_le
  have := nd a; have := hX j; have := j.2
  rw [eq_C_of_natDegree_le_zero (Lam_deg hs hn 0 (a.1 * Xb j) (by omega)), ← ha]
  rfl

/-- Lam(û y) = h = sum u_j y_j -/
theorem gadget_h {n : ℕ} {s : K[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (Xb y : Fin (n + 1) → K[X])
    (u : Fin (n + 1) → K) (uh : K[X]) (hu : ∀ j, Lam n s (uh * Xb j) = C (u j)) :
    Lam n s (uh * ∑ j, Xb j * (y j).comp s) = ∑ j, C (u j) * y j := by
  rw [mul_sum, Lam_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [← mul_assoc, mul_comm, Lam_comp hs hn, hu, mul_comm]

/-- nondegeneracy (freeness over K[Y]) -/
theorem Lam_nondeg {n : ℕ} {s : K[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (g : K[X])
    (h : ∀ i ≤ n, Lam n s (X ^ i * g) = 0) : g = 0 := by
  have hS := SY_facts hs hn
  have h1 : SY s ≠ 1 := by intro e; rw [e] at hS; simp at hS
  set R := g.map C %ₘ SY s with hR
  have hRd : R.natDegree < n + 1 := hS.2 ▸ natDegree_modByMonic_lt _ hS.1 h1
  have hR0 : R = 0 := by
    by_contra h0
    have h2 := h (n - R.natDegree) (by omega)
    have hd : (X ^ (n - R.natDegree) * R).natDegree = n := by rw [natDegree_X_pow_mul _ h0]; omega
    have e : (X ^ (n - R.natDegree) * g).map C %ₘ SY s = X ^ (n - R.natDegree) * R := by
      rw [← (modByMonic_eq_self_iff hS.1).2 (degree_lt_degree (p := X ^ (n - R.natDegree) * R) (by omega))]
      refine modByMonic_eq_of_dvd_sub hS.1 ⟨X ^ (n - R.natDegree) * (g.map C /ₘ SY s), ?_⟩
      have := modByMonic_add_div (g.map C) (SY s)
      rw [Polynomial.map_mul, Polynomial.map_pow, map_X]
      linear_combination (-X ^ (n - R.natDegree)) * this
    rw [Lam, e] at h2
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) h0 (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, hd]; exact h2))
  obtain ⟨c, hc⟩ := (modByMonic_eq_zero_iff_dvd hS.1).1 hR0
  have ev : ∀ p : K[X], eval₂ (compRingHom s) X (p.map C) = p := by
    intro p
    rw [eval₂_map]
    have : (compRingHom s).comp C = C := by ext x : 1; simp
    rw [this, eval₂_C_X]
  have := congrArg (eval₂ (compRingHom s) X) hc
  rw [ev, eval₂_mul, SY, eval₂_sub, ev, eval₂_C] at this
  simpa using this

variable {F : Type} [Field F] [Algebra F K]

/-- a multiple N(s) of D with N ≠ 0, deg N ≤ deg D -/
theorem norm_exists (s D : F[X]) (hD : D ≠ 0) :
    ∃ N D' : F[X], N ≠ 0 ∧ N.natDegree ≤ D.natDegree ∧ D * D' = N.comp s := by
  have fd : Module.Finite F (AdjoinRoot D) := (AdjoinRoot.powerBasis hD).finite
  have hi : IsIntegral F (AdjoinRoot.mk D s) := IsIntegral.of_finite F _
  have h := minpoly.aeval F (AdjoinRoot.mk D s)
  have h' : AdjoinRoot.mk D ((minpoly F (AdjoinRoot.mk D s)).comp s) = 0 := by
    rw [← AdjoinRoot.aeval_eq, aeval_comp, AdjoinRoot.aeval_eq]; exact h
  obtain ⟨D', hD'⟩ := AdjoinRoot.mk_eq_zero.1 h'
  refine ⟨_, D', minpoly.ne_zero hi, ?_, hD'.symm⟩
  exact (minpoly.natDegree_le _).trans (AdjoinRoot.powerBasis hD).finrank.le

/-- Lam(Phi f)(ζ) = Lam(f)(ζ) for f = sum ζ^a f_a, Phi f = sum Y^a f_a -/
theorem Lam_Phi {n d : ℕ} {s : F[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (ζ : K) (fa : Fin d → F[X]) :
    (Lam n (s.map (algebraMap F K)) ((∑ a : Fin d, s ^ (a : ℕ) * fa a).map (algebraMap F K))).eval ζ
      = (Lam n (s.map (algebraMap F K)) (∑ a : Fin d, C (ζ ^ (a : ℕ)) * (fa a).map (algebraMap F K))).eval ζ := by
  rw [Polynomial.map_sum, Lam_sum, Lam_sum, eval_finset_sum, eval_finset_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [Polynomial.map_mul, Polynomial.map_pow, Lam_pow (hs.map _) (by rw [hs.natDegree_map, hn]), Lam_C]
  simp

/-- case D g2 = Phi(ûP): acceptance makes ζ a root of h N - num (also when N(ζ) = 0) -/
theorem gadget_case1 {n d : ℕ} {s : F[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (ζ : K) (fa : Fin d → F[X])
    (uP h : K[X]) (hf : uP = ∑ a : Fin d, C (ζ ^ (a : ℕ)) * (fa a).map (algebraMap F K))
    (D D' N g2 : F[X]) (hN : D * D' = N.comp s) (hg : D * g2 = ∑ a : Fin d, s ^ (a : ℕ) * fa a)
    (acc : (Lam n (s.map (algebraMap F K)) (g2.map (algebraMap F K))).eval ζ = h.eval ζ) :
    (h * N.map (algebraMap F K) - Lam n (s.map (algebraMap F K)) (uP * D'.map (algebraMap F K))).eval ζ = 0 := by
  have h1 := Lam_Phi hs hn ζ (fun a => fa a * D')
  have e1 : ∑ a : Fin d, s ^ (a : ℕ) * (fa a * D') = N.comp s * g2 := by
    rw [← hN]; simp only [← mul_assoc, ← sum_mul, ← hg]; ring
  have e2 : ∑ a : Fin d, C (ζ ^ (a : ℕ)) * (fa a * D').map (algebraMap F K) = uP * D'.map (algebraMap F K) := by
    rw [hf, sum_mul]; simp only [Polynomial.map_mul, mul_assoc]
  rw [e1, e2, Polynomial.map_mul, Polynomial.map_comp,
    Lam_comp (hs.map _) (by rw [hs.natDegree_map, hn]), eval_mul, acc] at h1
  rw [eval_sub, eval_mul, ← h1]; ring

/-- case D g2 ≠ Phi(ûP): the difference vanishes wherever the check on S passes -/
theorem gadget_case2 {d : ℕ} (s : F[X]) (ζ : K) (li : LinearIndependent F (fun a : Fin d => ζ ^ (a : ℕ)))
    (fa : Fin d → F[X]) (uh P : K[X]) (hf : uh * P = ∑ a : Fin d, C (ζ ^ (a : ℕ)) * (fa a).map (algebraMap F K))
    (D g2 : F[X]) (x : F) (yx : K) (hx : P.eval (algebraMap F K x) = algebraMap F K (D.eval x) * yx)
    (c : Fin d → F) (hc : uh.eval (algebraMap F K x) * yx = ∑ a, c a • ζ ^ (a : ℕ))
    (iv : g2.eval x = ∑ a : Fin d, s.eval x ^ (a : ℕ) * c a) :
    (D * g2 - ∑ a : Fin d, s ^ (a : ℕ) * fa a).eval x = 0 := by
  have h1 := congrArg (eval (algebraMap F K x)) hf
  rw [eval_mul, hx, mul_left_comm, hc, eval_finset_sum] at h1
  have h2 := Fintype.linearIndependent_iff.1 li (fun a => D.eval x * c a - (fa a).eval x) (by
    simp only [sub_smul, sum_sub_distrib, mul_smul, ← smul_sum]
    rw [Algebra.smul_def, h1, sub_eq_zero]
    refine sum_congr rfl (fun a _ => ?_)
    rw [eval_mul, eval_C, eval_map_algebraMap, aeval_algebraMap_apply, Algebra.smul_def, mul_comm]; simp)
  rw [eval_sub, eval_mul, iv, eval_finset_sum, mul_sum, ← sum_sub_distrib]
  refine sum_eq_zero (fun a _ => ?_)
  rw [eval_mul, eval_pow]
  linear_combination (s.eval x ^ (a : ℕ)) * h2 a
end Gadget

section GadgetClass
variable {K F : Type} [Field K] [Field F] [Algebra F K]

theorem Phi_exists {d : ℕ} (ζ : K) (sp : ∀ w : K, ∃ c : Fin d → F, ∑ a, c a • ζ ^ (a : ℕ) = w) (f : K[X]) :
    ∃ fa : Fin d → F[X], f = ∑ a : Fin d, C (ζ ^ (a : ℕ)) * (fa a).map (algebraMap F K) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, by simp [mul_add, sum_add_distrib]⟩
  | monomial m w =>
    obtain ⟨c, rfl⟩ := sp w
    refine ⟨fun a => monomial m (c a), ?_⟩
    rw [map_sum]
    exact sum_congr rfl (fun a _ => by rw [map_monomial, C_mul_monomial, Algebra.smul_def, mul_comm])

theorem Phi_deg {d : ℕ} (ζ : K) (li : LinearIndependent F (fun a : Fin d => ζ ^ (a : ℕ))) (fa : Fin d → F[X])
    (f : K[X]) (hf : f = ∑ a : Fin d, C (ζ ^ (a : ℕ)) * (fa a).map (algebraMap F K)) (a : Fin d) :
    (fa a).natDegree ≤ f.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  have h := coeff_eq_zero_of_natDegree_lt hm
  rw [hf, finset_sum_coeff] at h
  refine Fintype.linearIndependent_iff.1 li (fun a => (fa a).coeff m) ?_ a
  rw [← h]
  exact sum_congr rfl (fun a _ => by rw [coeff_C_mul, coeff_map, Algebra.smul_def, mul_comm])

/-- deg(hN - num) ≤ r + H - 1, H = H'+1, k = μH -/
theorem gadget_deg1 {n r H' : ℕ} {s : F[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (uh P h : K[X])
    (hu : uh.natDegree ≤ n) (hP : P.natDegree < (n + 1) * (H' + 1) + r) (hh : h.natDegree ≤ H')
    (D D' N : F[X]) (hD0 : D ≠ 0) (hD : D.natDegree ≤ r) (hNd : N.natDegree ≤ D.natDegree)
    (hN : D * D' = N.comp s) :
    (h * N.map (algebraMap F K)
      - Lam n (s.map (algebraMap F K)) (uh * P * D'.map (algebraMap F K))).natDegree ≤ r + H' := by
  have hD' : D'.natDegree ≤ r * n := by
    by_cases h0 : D' = 0
    · simp [h0]
    have h1 := congrArg natDegree hN
    rw [natDegree_mul hD0 h0, natDegree_comp, hn] at h1
    nlinarith
  have a1 : (N.map (algebraMap F K)).natDegree ≤ N.natDegree := natDegree_map_le
  have a2 : (D'.map (algebraMap F K)).natDegree ≤ D'.natDegree := natDegree_map_le
  have a3 : (h * N.map (algebraMap F K)).natDegree ≤ _ := natDegree_mul_le
  have a4 : (uh * P * D'.map (algebraMap F K)).natDegree ≤ _ := natDegree_mul_le
  have a5 : (uh * P).natDegree ≤ _ := natDegree_mul_le
  refine (natDegree_sub_le _ _).trans (max_le (by omega) ?_)
  refine Lam_deg (hs.map _) (by rw [hs.natDegree_map, hn]) _ _ ?_
  have e : (n + 1) * (r + H' + 1) = (n + 1) * (H' + 1) + r + r * n := by ring
  omega

/-- deg(D g2 - Phi(ûP)) ≤ k + r + dμ - 2, d = d'+1 -/
theorem gadget_deg2 {n r k d' : ℕ} {s : F[X]} (hn : s.natDegree = n + 1) (ζ : K)
    (li : LinearIndependent F (fun a : Fin (d' + 1) => ζ ^ (a : ℕ))) (fa : Fin (d' + 1) → F[X]) (uh P : K[X])
    (hf : uh * P = ∑ a : Fin (d' + 1), C (ζ ^ (a : ℕ)) * (fa a).map (algebraMap F K))
    (hu : uh.natDegree ≤ n) (hP : P.natDegree < k + r) (D g2 : F[X]) (hD : D.natDegree ≤ r)
    (hg : g2.natDegree + 1 < k + (d' + 1) * (n + 1)) :
    (D * g2 - ∑ a : Fin (d' + 1), s ^ (a : ℕ) * fa a).natDegree ≤ k + r + (d' + 1) * (n + 1) - 2 := by
  have a1 : (D * g2).natDegree ≤ _ := natDegree_mul_le
  refine (natDegree_sub_le _ _).trans (max_le (by omega) (natDegree_sum_le_of_forall_le _ _ (fun a _ => ?_)))
  have a2 : (s ^ (a : ℕ) * fa a).natDegree ≤ _ := natDegree_mul_le
  have a3 := Phi_deg ζ li fa _ hf a
  have a5 : (uh * P).natDegree ≤ _ := natDegree_mul_le
  have a4 : (s ^ (a : ℕ)).natDegree ≤ d' * (n + 1) := by
    rw [natDegree_pow, hn]; exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 a.2)
  have e : (d' + 1) * (n + 1) = d' * (n + 1) + n + 1 := by ring
  omega

/-- if num/N is the polynomial sum u_j y_j for every u, then P/D is the polynomial sum X_j y_j(s) -/
theorem gadget_class {n : ℕ} {s : K[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (Xb y : Fin (n + 1) → K[X])
    (hX : ∀ j, (Xb j).natDegree ≤ n) (P D D' N : K[X]) (hD' : D' ≠ 0) (hN : D * D' = N.comp s)
    (h : ∀ (u : Fin (n + 1) → K) (uh : K[X]), uh.natDegree ≤ n → (∀ j, Lam n s (uh * Xb j) = C (u j)) →
      Lam n s (uh * P * D') = (∑ j, C (u j) * y j) * N) :
    P = D * ∑ j, Xb j * (y j).comp s := by
  have key : P * D' + C (-1) * (N.comp s * ∑ j, Xb j * (y j).comp s) = 0 := by
    refine Lam_nondeg hs hn _ (fun i hi => ?_)
    have hd : (X ^ i : K[X]).natDegree ≤ n := by rw [natDegree_X_pow]; exact hi
    have hu : ∀ j, Lam n s (X ^ i * Xb j) = C ((Lam n s (X ^ i * Xb j)).coeff 0) := fun j =>
      eq_C_of_natDegree_le_zero (Lam_deg hs hn 0 _ (by
        have a : (X ^ i * Xb j).natDegree ≤ _ := natDegree_mul_le
        have := hX j
        omega))
    have h1 := h _ _ hd hu
    have h2 := gadget_h hs hn Xb y _ _ hu
    rw [mul_add, Lam_add, ← mul_assoc, h1, mul_left_comm, Lam_C, mul_left_comm (X ^ i), Lam_comp hs hn, h2]
    simp only [map_neg, map_one]; ring
  refine mul_right_cancel₀ hD' ?_
  rw [← hN] at key
  simp only [map_neg, map_one] at key
  linear_combination key

/-- a nonzero class survives a combination of degree m in the challenge, except for m values -/
theorem class_survives [Fintype K] {W : Type} [AddCommGroup W] [Module K W] (M : Submodule K W) (m : ℕ)
    (a : Fin (m + 1) → W) (i : Fin (m + 1)) (hi : a i ∉ M) :
    (univ.filter (fun r : K => ∑ j : Fin (m + 1), r ^ (j : ℕ) • a j ∈ M)).card ≤ m := by
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hi
  have hne : (∑ j : Fin (m + 1), monomial (j : ℕ) (f (a j)) : K[X]) ≠ 0 := by
    intro e
    have := congrArg (fun p => p.coeff i) e
    simp only [finset_sum_coeff, coeff_monomial, coeff_zero] at this
    rw [sum_eq_single i, if_pos rfl] at this
    · exact hf this
    · intro b _ hb; rw [if_neg (fun e => hb (Fin.ext e))]
    · simp
  refine le_trans (card_le_card (fun r hr => ?_)) (roots_le _ hne m (natDegree_sum_le_of_forall_le _ _
    (fun j _ => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 j.2))))
  rw [mem_filter] at hr ⊢
  refine ⟨mem_univ _, ?_⟩
  have := LinearMap.mem_ker.1 (hle hr.2)
  rw [map_sum] at this
  rw [eval_finset_sum, ← this]
  exact sum_congr rfl (fun j _ => by rw [eval_monomial, map_smul, smul_eq_mul, mul_comm])

/-- the hypothesis of twist_identity holds for any F2-basis of the symbol field and its trace dual -/
theorem trace_dual_exists [Fintype F] [Algebra (ZMod 2) F] {Cb : Type} [Fintype Cb] (b : Module.Basis Cb (ZMod 2) F) :
    ∃ du : Cb → F, ∀ c c', ∑ j : Fin (Module.finrank (ZMod 2) F),
      (algebraMap F K (b c') * algebraMap F K (du c)) ^ 2 ^ (j : ℕ) = if c' = c then 1 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨b.traceDual, fun c c' => ?_⟩
  have h := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) F (b c' * b.traceDual c)
  rw [Module.Basis.trace_mul_traceDual, Nat.card_zmod] at h
  have h2 := congrArg (algebraMap F K) h
  rw [map_sum, ← Fin.sum_univ_eq_sum_range (fun i => algebraMap F K ((b c' * b.traceDual c) ^ 2 ^ i))] at h2
  simp only [map_pow, map_mul] at h2
  rw [← h2]
  split_ifs <;> simp
end GadgetClass

section GadgetSoundness
variable {K F : Type} [Field K] [Field F] [Algebra F K]

/-- if h ≠ num/N then, off r+H-1 values of ζ, every accepted g2 passes the check on S
    on at most k+r+dμ-2 points of S (μ = n+1, H = H'+1, k = μH, d = d'+1) -/
theorem gadget_sound [Fintype K] {n r H' d' : ℕ} {s : F[X]} (hs : s.Monic) (hn : s.natDegree = n + 1)
    (uh P h : K[X]) (hu : uh.natDegree ≤ n) (hP : P.natDegree < (n + 1) * (H' + 1) + r) (hh : h.natDegree ≤ H')
    (D D' N : F[X]) (hD0 : D ≠ 0) (hD : D.natDegree ≤ r) (hNd : N.natDegree ≤ D.natDegree)
    (hN : D * D' = N.comp s) (S : Finset F) (y : F → K)
    (hy : ∀ x ∈ S, P.eval (algebraMap F K x) = algebraMap F K (D.eval x) * y x)
    (bad : h * N.map (algebraMap F K) ≠ Lam n (s.map (algebraMap F K)) (uh * P * D'.map (algebraMap F K))) :
    (univ.filter (fun ζ : K => LinearIndependent F (fun a : Fin (d' + 1) => ζ ^ (a : ℕ)) ∧
      (∀ w : K, ∃ c : Fin (d' + 1) → F, ∑ a, c a • ζ ^ (a : ℕ) = w) ∧
      ∃ g2 : F[X], g2.natDegree + 1 < (n + 1) * (H' + 1) + (d' + 1) * (n + 1) ∧
        (Lam n (s.map (algebraMap F K)) (g2.map (algebraMap F K))).eval ζ = h.eval ζ ∧
        (n + 1) * (H' + 1) + r + (d' + 1) * (n + 1) - 2 < (S.filter (fun x => ∃ c : Fin (d' + 1) → F,
          uh.eval (algebraMap F K x) * y x = ∑ a, c a • ζ ^ (a : ℕ) ∧
          g2.eval x = ∑ a : Fin (d' + 1), s.eval x ^ (a : ℕ) * c a)).card)).card ≤ r + H' := by
  refine le_trans (card_le_card (fun ζ hζ => ?_))
    (roots_le _ (sub_ne_zero.2 bad) _ (gadget_deg1 hs hn uh P h hu hP hh D D' N hD0 hD hNd hN))
  rw [mem_filter] at hζ ⊢
  obtain ⟨-, li, sp, g2, hg, acc, many⟩ := hζ
  obtain ⟨fa, hf⟩ := Phi_exists ζ sp (uh * P)
  refine ⟨mem_univ _, gadget_case1 hs hn ζ fa _ h hf D D' N g2 hN (sub_eq_zero.1 ?_) acc⟩
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ _ (fun x hx => ?_)
    (lt_of_le_of_lt (gadget_deg2 hn ζ li fa uh P hf hu hP D g2 hD hg) many)
  obtain ⟨hxS, c, hc, iv⟩ := mem_filter.1 hx
  exact gadget_case2 s ζ li fa uh P hf D g2 x (y x) (hy x hxS) c hc iv

/-- rows: the points 0, 1, ω, ω², ∞; columns: X^0..X^4 -/
def E5 (ω : K) : Matrix (Fin 5) (Fin 5) K :=
  !![1, 0, 0, 0, 0; 1, 1, 1, 1, 1; 1, ω, ω ^ 2, ω ^ 3, ω ^ 4; 1, ω ^ 2, ω ^ 4, ω ^ 6, ω ^ 8; 0, 0, 0, 0, 1]

theorem E5_unit [CharP K 2] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) : IsUnit (E5 ω) := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (E5 ω).mulVecLin).2 (fun v hv => ?_)
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  have e2 := congrFun hv 2
  have e3 := congrFun hv 3
  have e4 := congrFun hv 4
  simp [E5, Matrix.mulVec, dotProduct, Fin.sum_univ_five] at e0 e1 e2 e3 e4
  rw [e0, e4] at e1 e2 e3
  have v3 : v 3 = 0 := by
    linear_combination e1 + e2 + e3 - (v 1 + v 2 * (ω ^ 2 - ω + 1)) * hω - v 3 * (ω ^ 3 + 2) * h3 - v 3 * h2
  have v1 : v 1 = 0 := by
    linear_combination -e2 + ω ^ 2 * e1 + v 1 * hω - ω ^ 2 * v 1 * h2 + (ω ^ 3 - ω ^ 2) * v3
  have v2 : v 2 = 0 := by linear_combination e1 - v1 - v3
  ext i; fin_cases i <;> assumption

/-- a coefficient tensor of degree ≤ 4 per axis is fixed by the 5^a points of P^1(GF(4))^a -/
theorem grid_tensor_zero [CharP K 2] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) (a : ℕ) (t : (Fin a → Fin 5) → K)
    (h : ∀ p : Fin a → Fin 5, ∑ c : Fin a → Fin 5, (∏ i, E5 ω (p i) (c i)) * t c = 0) : t = 0 := by
  obtain ⟨M, hM⟩ := (E5_unit ω hω).exists_left_inv
  funext c'
  have e : ∀ c : Fin a → Fin 5, ∑ p : Fin a → Fin 5, (∏ i, M (c' i) (p i)) * ∏ i, E5 ω (p i) (c i)
      = if c = c' then 1 else 0 := by
    intro c
    have : ∏ i, (M * E5 ω) (c' i) (c i) = ∑ p : Fin a → Fin 5, ∏ i, M (c' i) (p i) * E5 ω (p i) (c i) := by
      simp only [Matrix.mul_apply]
      rw [prod_univ_sum, Fintype.piFinset_univ]
    simp only [← prod_mul_distrib]
    rw [← this, hM]
    split_ifs with hc
    · subst hc; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
      exact prod_eq_zero (mem_univ i) (Matrix.one_apply_ne (Ne.symm hi))
  have : ∑ p : Fin a → Fin 5, (∏ i, M (c' i) (p i)) * ∑ c : Fin a → Fin 5, (∏ i, E5 ω (p i) (c i)) * t c = t c' := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, e]
    simp
  rw [← this]; simp [h]

/-- conjugation on the grid, points at infinity included -/
theorem grid_tensor_conj [CharP K 2] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) (a : ℕ) (t : (Fin a → Fin 5) → K)
    (ht : ∀ c, t c ^ 2 = t c) (p : Fin a → Fin 5) :
    ∑ c : Fin a → Fin 5, (∏ i, E5 ω (Equiv.swap (2 : Fin 5) 3 (p i)) (c i)) * t c
      = (∑ c : Fin a → Fin 5, (∏ i, E5 ω (p i) (c i)) * t c) ^ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  rw [sum_pow_char]
  refine sum_congr rfl (fun c _ => ?_)
  rw [mul_pow, ht, ← prod_pow]
  congr 1
  refine prod_congr rfl (fun i _ => ?_)
  generalize p i = x; generalize c i = y
  fin_cases x <;> fin_cases y <;> simp [E5, Equiv.swap_apply_def] <;> grind

/-- one GF(4) product by three ANDs -/
theorem gf4_mul_ands [CharP K 2] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) (a0 a1 b0 b1 : K) :
    (a0 + a1 * ω) * (b0 + b1 * ω) = (a0 * b0 + a1 * b1) + ((a0 + a1) * (b0 + b1) + a0 * b0) * ω := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  linear_combination (a1 * b1) * hω - (a1 * b1 + a1 * b1 * ω + a0 * b0 * ω) * h2
end GadgetSoundness

section GadgetStart
variable {K : Type} [Field K]

theorem gram_inj {n : ℕ} {s : K[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (Xb : Fin (n + 1) → K[X])
    (h0 : ∀ j, Xb j ≠ 0) (hX : ∀ j, (Xb j).natDegree = j) (a : K[X]) (hd : a.natDegree ≤ n)
    (h : ∀ j, Lam n s (a * Xb j) = 0) : a = 0 := by
  by_contra a0
  have h1 := h ⟨n - a.natDegree, by omega⟩
  have h2 : (a * Xb ⟨n - a.natDegree, by omega⟩).natDegree = n := by
    rw [natDegree_mul a0 (h0 _), hX]; simp; omega
  rw [Lam_low hs hn _ h2.le, C_eq_zero] at h1
  exact mul_ne_zero a0 (h0 _) (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, h2]; exact h1))

/-- the Gram dual is linear in u, so num(u) = sum u_j num(e_j) -/
theorem num_linear {n : ℕ} {s : K[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (Xb e : Fin (n + 1) → K[X])
    (h0 : ∀ j, Xb j ≠ 0) (hX : ∀ j, (Xb j).natDegree = j) (hed : ∀ i, (e i).natDegree ≤ n)
    (he : ∀ i j, Lam n s (e i * Xb j) = C (if j = i then 1 else 0)) (u : Fin (n + 1) → K) (uh : K[X])
    (hu : uh.natDegree ≤ n) (h : ∀ j, Lam n s (uh * Xb j) = C (u j)) (g : K[X]) :
    Lam n s (uh * g) = ∑ i, C (u i) * Lam n s (e i * g) := by
  have key : uh + C (-1) * ∑ i, C (u i) * e i = 0 := by
    refine gram_inj hs hn Xb h0 hX _ (natDegree_add_le_of_degree_le hu ((natDegree_C_mul_le _ _).trans
      (natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_C_mul_le _ _).trans (hed i))))) (fun j => ?_)
    rw [add_mul, Lam_add, h, mul_assoc, Lam_C, sum_mul, Lam_sum]
    simp only [mul_assoc, Lam_C, he]
    rw [sum_eq_single j]
    · simp
    · intro b _ hb; rw [if_neg (Ne.symm hb)]; simp
    · simp
  have e1 : uh = ∑ i, C (u i) * e i := by
    simp only [map_neg, map_one] at key; linear_combination key
  rw [e1, sum_mul, Lam_sum]
  simp only [mul_assoc, Lam_C]

/-- start of the gadget: if every coordinate num(e_j)/N is a polynomial of degree < H
    then P/D is a polynomial of degree < k = μH -/
theorem gadget_start {n H' : ℕ} {s : K[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (Xb e y : Fin (n + 1) → K[X])
    (h0 : ∀ j, Xb j ≠ 0) (hX : ∀ j, (Xb j).natDegree = j) (hed : ∀ i, (e i).natDegree ≤ n)
    (he : ∀ i j, Lam n s (e i * Xb j) = C (if j = i then 1 else 0))
    (P D D' N : K[X]) (hD' : D' ≠ 0) (hN : D * D' = N.comp s) (hy : ∀ j, (y j).natDegree ≤ H')
    (h : ∀ j, Lam n s (e j * (P * D')) = y j * N) :
    P = D * ∑ j, Xb j * (y j).comp s ∧ (∑ j, Xb j * (y j).comp s).natDegree < (n + 1) * (H' + 1) := by
  refine ⟨gadget_class hs hn Xb y (fun j => (hX j).le.trans (Nat.lt_succ_iff.1 j.2)) P D D' N hD' hN
    (fun u uh hu hd => ?_), ?_⟩
  · rw [mul_assoc, num_linear hs hn Xb e h0 hX hed he u uh hu hd, sum_mul]
    simp only [h, mul_assoc]
  · have : (∑ j, Xb j * (y j).comp s).natDegree ≤ n + H' * (n + 1) :=
      natDegree_sum_le_of_forall_le _ _ (fun j _ => natDegree_mul_le.trans (add_le_add
        ((hX j).le.trans (Nat.lt_succ_iff.1 j.2))
        (by rw [natDegree_comp, hn]; exact Nat.mul_le_mul_right _ (hy j))))
    have e1 : (n + 1) * (H' + 1) = n + H' * (n + 1) + 1 := by ring
    omega

/-- end of the halvings: if the folded piece sum u_j num(e_j) is not y·N for a short y that meets the claim,
and h is short and meets it, then h N ≠ num(u), the hypothesis of gadget_sound -/
theorem gadget_link {n H : ℕ} {s : K[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (Xb e : Fin (n + 1) → K[X])
    (h0 : ∀ j, Xb j ≠ 0) (hX : ∀ j, (Xb j).natDegree = j) (hed : ∀ i, (e i).natDegree ≤ n)
    (he : ∀ i j, Lam n s (e i * Xb j) = C (if j = i then 1 else 0)) (u : Fin (n + 1) → K) (uh : K[X])
    (hu : uh.natDegree ≤ n) (hd : ∀ j, Lam n s (uh * Xb j) = C (u j)) (P D' N h : K[X]) (w : K[X] →ₗ[K] K) (v : K)
    (bad : ¬ ∃ y : K[X], y.degree < H ∧ ∑ j, C (u j) * Lam n s (e j * (P * D')) = y * N ∧ w y = v)
    (hh : h.degree < H) (hw : w h = v) : h * N ≠ Lam n s (uh * P * D') := fun c =>
  bad ⟨h, hh, by rw [c, mul_assoc, num_linear hs hn Xb e h0 hX hed he u uh hu hd], hw⟩

/-- every y of degree < μH has the expansion sum X_j y_j(s), deg y_j < H -/
theorem gadget_expand {n H' : ℕ} {s : K[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (Xb : Fin (n + 1) → K[X])
    (h0 : ∀ j, Xb j ≠ 0) (hX : ∀ j, (Xb j).natDegree = j) (P : K[X]) (hP : P.natDegree < (n + 1) * (H' + 1)) :
    ∃ y : Fin (n + 1) → K[X], (∀ j, (y j).natDegree ≤ H') ∧ P = ∑ j, Xb j * (y j).comp s := by
  choose e hed he using fun i => gram_dual hs hn Xb h0 hX (fun j => if j = i then 1 else 0)
  have hy : ∀ j, (Lam n s (e j * P)).natDegree ≤ H' := fun j => Lam_deg hs hn _ _ (by
    have a : (e j * P).natDegree ≤ _ := natDegree_mul_le
    have := hed j
    omega)
  refine ⟨_, hy, ?_⟩
  have := (gadget_start hs hn Xb e _ h0 hX hed he P 1 1 1 one_ne_zero (by simp) hy (fun j => by simp)).1
  rwa [one_mul] at this

theorem last_coin {α : Type} (L S : Finset α) (t A : ℕ) (hS : S.card ≤ A) :
    ((L.powersetCard t).filter (fun T => T ⊆ S)).card ≤ A.choose t := by
  refine le_trans (card_le_card (t := S.powersetCard t) (fun T hT => ?_)) ?_
  · exact mem_powersetCard.2 ⟨(mem_filter.1 hT).2, (mem_powersetCard.1 (mem_filter.1 hT).1).2⟩
  · rw [card_powersetCard]; exact Nat.choose_le_choose t hS

/-- 79 of 2560 points all fall in a set of at most 908 with probability at most 2^-121 -/
theorem opened_points {α : Type} (L S : Finset α) (hL : L.card = 2560) (hS : S.card ≤ 908) :
    ((L.powersetCard 79).filter (fun T => T ⊆ S)).card * 2 ^ 121 ≤ (L.powersetCard 79).card := by
  rw [card_powersetCard, hL]
  refine (Nat.mul_le_mul_right _ (last_coin L S 79 908 hS)).trans ?_
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

end GadgetStart

section Span
set_option exponentiation.threshold 1000
variable {K F : Type} [Field K] [Field F] [Fintype F] [Fintype K] [Algebra F K]

def V4 (F : Type) [Field F] [Algebra F K] (x : K × K) : Submodule F K :=
  Submodule.span F (Set.range ![1, x.1, x.2, x.1 * x.2])
noncomputable def FI (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K] : Finset K :=
  univ.image (fun a : F => a • (1 : K))

theorem FI_card : (FI F K).card ≤ Fintype.card F := card_image_le

theorem V4_mem (x : K × K) (i : Fin 4) : (![1, x.1, x.2, x.1 * x.2] : Fin 4 → K) i ∈ V4 F x :=
  Submodule.subset_span ⟨i, rfl⟩

theorem pair_zero (y : K) (hy : y ∉ FI F K) (a b : F) (h : a • (1 : K) + b • y = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    refine hy (mem_image.2 ⟨-(b⁻¹ * a), mem_univ _, ?_⟩)
    have : b • y = -(a • (1 : K)) := eq_neg_of_add_eq_zero_right h
    rw [neg_smul, mul_smul, ← smul_neg, ← this, inv_smul_smul₀ hb]
  rw [hb, zero_smul, add_zero] at h
  exact ⟨(smul_eq_zero.1 h).resolve_right one_ne_zero, hb⟩

theorem pair_span (V : Submodule F K) (y : K) (hy : y ∉ FI F K) (h1 : (1 : K) ∈ V) (h2 : y ∈ V) :
    Submodule.span F (Set.range ![1, y]) ≤ V ∧ Module.finrank F (Submodule.span F (Set.range ![1, y])) = 2 := by
  refine ⟨Submodule.span_le.2 ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
  · rw [finrank_span_eq_card (LinearIndependent.pair_iff.2 (pair_zero y hy))]; simp

theorem span_d1 : (univ.filter (fun x : K × K => Module.finrank F (V4 F x) ≤ 1)).card ≤ Fintype.card F ^ 2 := by
  refine le_trans (card_le_card (t := FI F K ×ˢ FI F K) (fun x hx => ?_)) ?_
  · have hx' := (mem_filter.1 hx).2
    have key : ∀ y ∈ V4 F x, y ∈ FI F K := fun y hy => by
      by_contra hn
      obtain ⟨h1, h2⟩ := pair_span (V4 F x) y hn (V4_mem x 0) hy
      have := Submodule.finrank_mono h1
      omega
    exact mem_product.2 ⟨key _ (V4_mem x 1), key _ (V4_mem x 2)⟩
  · rw [card_product, sq]; exact Nat.mul_le_mul FI_card FI_card

theorem span_d2 : (univ.filter (fun x : K × K => Module.finrank F (V4 F x) ≤ 2)).card
    ≤ 2 * (Fintype.card F * Fintype.card K) + 2 * Fintype.card F ^ 4 := by
  refine le_trans (card_le_card (t := (FI F K ×ˢ univ ∪ univ ×ˢ FI F K) ∪
    (univ : Finset ((F × F) × (F × F))).biUnion (fun p =>
      (univ.filter (fun y : K => y ^ 2 = p.2.1 • (1 : K) + p.2.2 • y)).image
        (fun y => (y, p.1.1 • (1 : K) + p.1.2 • y)))) (fun x hx => ?_)) ?_
  · have hx' := (mem_filter.1 hx).2
    by_cases n1 : x.1 ∈ FI F K
    · exact mem_union_left _ (mem_union_left _ (mem_product.2 ⟨n1, mem_univ _⟩))
    by_cases n2 : x.2 ∈ FI F K
    · exact mem_union_left _ (mem_union_right _ (mem_product.2 ⟨mem_univ _, n2⟩))
    obtain ⟨h1, h2⟩ := pair_span (V4 F x) x.1 n1 (V4_mem x 0) (V4_mem x 1)
    have e := Submodule.eq_of_le_of_finrank_le h1 (by omega)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (e ▸ V4_mem (F := F) x 2)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (e ▸ V4_mem (F := F) x 3)
    have ha' : a 0 • (1 : K) + a 1 • x.1 = x.2 := by simpa [Fin.sum_univ_two] using ha
    have hc' : c 0 • (1 : K) + c 1 • x.1 = x.1 * x.2 := by simpa [Fin.sum_univ_two] using hc
    have hb : a 1 ≠ 0 := fun h => n2 (mem_image.2 ⟨a 0, mem_univ _, by rw [← ha', h]; simp⟩)
    refine mem_union_right _ (mem_biUnion.2 ⟨((a 0, a 1), (c 0 / a 1, (c 1 - a 0) / a 1)), mem_univ _,
      mem_image.2 ⟨x.1, mem_filter.2 ⟨mem_univ _, ?_⟩, Prod.ext rfl ha'⟩⟩)
    have hb' : algebraMap F K (a 1) ≠ 0 := (_root_.map_ne_zero _).2 hb
    simp only [Algebra.smul_def, map_div₀, map_sub] at ha' hc' ⊢
    field_simp
    linear_combination x.1 * ha' - hc'
  · refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans ?_) (card_biUnion_le.trans ?_))
    · rw [card_product, card_product, card_univ]
      have := Nat.mul_le_mul_right (Fintype.card K) (FI_card (F := F) (K := K))
      nlinarith
    · refine (sum_le_card_nsmul _ _ 2 (fun p _ => card_image_le.trans ?_)).trans ?_
      · have hm : (X ^ 2 - C (p.2.2 • (1 : K)) * X - C (p.2.1 • (1 : K)) : K[X]).Monic := by monicity <;> norm_num
        refine le_trans (card_le_card (fun y hy => ?_)) (roots_le _ hm.ne_zero 2 (by compute_degree))
        rw [mem_filter] at hy ⊢
        refine ⟨mem_univ _, ?_⟩
        simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, hy.2, smul_mul_assoc, one_mul]; ring
      · simp only [card_univ, Fintype.card_prod, smul_eq_mul]; nlinarith

theorem span_d3 : (univ.filter (fun x : K × K => Module.finrank F (V4 F x) ≤ 3)).card
    ≤ (Fintype.card F + Fintype.card F ^ 4) * Fintype.card K := by
  refine le_trans (card_le_card (t := FI F K ×ˢ univ ∪ (univ : Finset ((Fin 4 → F) × K)).image (fun p =>
      (p.2, -(p.1 0 • (1 : K) + p.1 1 • p.2) / (p.1 2 • (1 : K) + p.1 3 • p.2)))) (fun x hx => ?_)) ?_
  · have hx' := (mem_filter.1 hx).2
    by_cases n1 : x.1 ∈ FI F K
    · exact mem_union_left _ (mem_product.2 ⟨n1, mem_univ _⟩)
    have nl : ¬ LinearIndependent F (![1, x.1, x.2, x.1 * x.2] : Fin 4 → K) := fun li => by
      have := finrank_span_eq_card li
      rw [Fintype.card_fin] at this
      unfold V4 at hx'; omega
    rw [Fintype.linearIndependent_iff] at nl
    push Not at nl
    obtain ⟨g, hg, i, hi⟩ := nl
    have hg' : (g 0 • (1 : K) + g 1 • x.1) + x.2 * (g 2 • (1 : K) + g 3 • x.1) = 0 := by
      rw [← hg]; simp [Fin.sum_univ_four, Algebra.smul_def]; ring
    have hd : g 2 • (1 : K) + g 3 • x.1 ≠ 0 := by
      intro h
      rw [h, mul_zero, add_zero] at hg'
      have a := pair_zero _ n1 _ _ h
      have b := pair_zero _ n1 _ _ hg'
      apply hi
      fin_cases i
      exacts [b.1, b.2, a.1, a.2]
    refine mem_union_right _ (mem_image.2 ⟨(g, x.1), mem_univ _, Prod.ext rfl ?_⟩)
    show -(g 0 • (1 : K) + g 1 • x.1) / (g 2 • (1 : K) + g 3 • x.1) = x.2
    rw [div_eq_iff hd]; linear_combination -hg'
  · refine (card_union_le _ _).trans ?_
    rw [add_mul, card_product, card_univ]
    refine add_le_add (Nat.mul_le_mul_right _ FI_card) (card_image_le.trans ?_)
    simp

/-- span event, composed: q = 2^16, [K:F] = 8, seven challenges: probability < 2^-190 -/
theorem span_event (hq : Fintype.card F = 2 ^ 16) (hK : Module.finrank F K = 8) :
    (univ.filter (fun c : (K × K) × (Fin 5 → K) =>
      V4 F c.1 ⊔ ⨆ i, (V4 F c.1).map (LinearMap.mulLeft F (c.2 i)) ≠ ⊤)).card * 2 ^ 190
      < Fintype.card ((K × K) × (Fin 5 → K)) := by
  have hc : Fintype.card K = 2 ^ 128 := by rw [Module.card_eq_pow_finrank (K := F) (V := K), hq, hK]; norm_num
  have key : ∀ x : K × K,
      (univ.filter (fun z : Fin 5 → K => V4 F x ⊔ ⨆ i, (V4 F x).map (LinearMap.mulLeft F (z i)) ≠ ⊤)).card
      ≤ (if Module.finrank F (V4 F x) ≤ 1 then 1 else 0) * 2 ^ 640
        + (if Module.finrank F (V4 F x) ≤ 2 then 1 else 0) * (2 ^ 560 + 2 ^ 550)
        + (if Module.finrank F (V4 F x) ≤ 3 then 1 else 0) * 2 ^ 465 + 2 ^ 369 := by
    intro x
    have h := span_many (V4 F x) 5
    have h4 : Module.finrank F (V4 F x) ≤ 4 := finrank_range_le_card (R := F) _
    have hu := card_le_univ (univ.filter (fun z : Fin 5 → K =>
      V4 F x ⊔ ⨆ i, (V4 F x).map (LinearMap.mulLeft F (z i)) ≠ ⊤))
    rw [Fintype.card_fun, Fintype.card_fin, hc] at hu
    rw [hq, hK, hc] at h
    generalize (univ.filter (fun z : Fin 5 → K =>
      V4 F x ⊔ ⨆ i, (V4 F x).map (LinearMap.mulLeft F (z i)) ≠ ⊤)).card = c at h hu ⊢
    generalize Module.finrank F (V4 F x) = d at h h4 ⊢
    interval_cases d <;> norm_num at h hu ⊢ <;> omega
  have e : (univ.filter (fun c : (K × K) × (Fin 5 → K) =>
      V4 F c.1 ⊔ ⨆ i, (V4 F c.1).map (LinearMap.mulLeft F (c.2 i)) ≠ ⊤)).card
      = ∑ x : K × K, (univ.filter (fun z : Fin 5 → K =>
        V4 F x ⊔ ⨆ i, (V4 F x).map (LinearMap.mulLeft F (z i)) ≠ ⊤)).card := by
    simp only [card_filter]; rw [Fintype.sum_prod_type]
  have h2 := sum_le_sum (s := univ) (fun x _ => key x)
  rw [← e, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul,
    ← card_filter, ← card_filter, ← card_filter, sum_const, card_univ, Fintype.card_prod, smul_eq_mul, hc] at h2
  have d1 := span_d1 (F := F) (K := K)
  have d2 := span_d2 (F := F) (K := K)
  have d3 := span_d3 (F := F) (K := K)
  rw [hq] at d1
  rw [hq, hc] at d2 d3
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hc]
  generalize (univ.filter (fun x : K × K => Module.finrank F (V4 F x) ≤ 1)).card = c1 at d1 h2
  generalize (univ.filter (fun x : K × K => Module.finrank F (V4 F x) ≤ 2)).card = c2 at d2 h2
  generalize (univ.filter (fun x : K × K => Module.finrank F (V4 F x) ≤ 3)).card = c3 at d3 h2
  generalize (univ.filter (fun c : (K × K) × (Fin 5 → K) =>
      V4 F c.1 ⊔ ⨆ i, (V4 F c.1).map (LinearMap.mulLeft F (c.2 i)) ≠ ⊤)).card = c0 at h2 ⊢
  norm_num at d1 d2 d3 h2 ⊢
  omega

/-- the coefficient of row i after halvings with the listed challenges, starting from m rows:
the lower half has ⌈m/2⌉ rows, and a row in the upper half is multiplied by the challenge -/
def foldCoef : List K → ℕ → ℕ → K
  | [], _, _ => 1
  | ξ :: l, m, i => if i < (m + 1) / 2 then foldCoef l ((m + 1) / 2) i else ξ * foldCoef l ((m + 1) / 2) (i - (m + 1) / 2)

/-- the coefficients of 104 rows after seven halvings fail to span K with probability < 2^-190 -/
theorem span_rows (hq : Fintype.card F = 2 ^ 16) (hK : Module.finrank F K = 8) :
    (univ.filter (fun ξ : Fin 7 → K =>
      Submodule.span F (Set.range fun i : Fin 104 => foldCoef (List.ofFn ξ) 104 i) ≠ ⊤)).card * 2 ^ 190
      < Fintype.card (Fin 7 → K) := by
  let e : (Fin 7 → K) → (K × K) × (Fin 5 → K) := fun ξ => ((ξ 0, ξ 1), fun i => ξ i.succ.succ)
  have he : Function.Injective e := fun a b h => by
    simp only [e, Prod.mk.injEq] at h
    funext i
    refine Fin.cases h.1.1 (fun i => Fin.cases h.1.2 (fun i => congrFun h.2 i) i) i
  have hc : Fintype.card ((K × K) × (Fin 5 → K)) = Fintype.card (Fin 7 → K) := by simp; ring
  rw [← hc]
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_le_card_of_injOn e (fun ξ h => ?_) he.injOn)) (span_event hq hK)
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at h ⊢
  intro ht
  apply h
  rw [eq_top_iff, ← ht]
  have mem : ∀ (i : Fin 104) (y : K), foldCoef (List.ofFn ξ) 104 i = y →
      y ∈ Submodule.span F (Set.range fun i : Fin 104 => foldCoef (List.ofFn ξ) 104 i) :=
    fun i y h => Submodule.subset_span ⟨i, h⟩
  refine sup_le (Submodule.span_le.2 ?_) (iSup_le fun i => ?_)
  · rintro _ ⟨j, rfl⟩
    exact mem ((![0, 52, 26, 78] : Fin 4 → Fin 104) j) _ (by fin_cases j <;> simp [foldCoef, e, List.ofFn_succ])
  · rw [V4, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact mem ((![0, 52, 26, 78] : Fin 4 → Fin 104) j + (![13, 7, 4, 2, 1] : Fin 5 → Fin 104) i) _
      (by fin_cases i <;> fin_cases j <;> simp [foldCoef, e, List.ofFn_succ] <;> ring)

/-- fields with these sizes exist -/
theorem fields_exist : ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Fintype F) (_ : Fintype K) (_ : Algebra F K)
    (_ : CharP K 2), Fintype.card F = 2 ^ 16 ∧ Module.finrank F K = 8 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : NeZero 8 := ⟨by norm_num⟩
  refine ⟨GaloisField 2 16, FiniteField.Extension (GaloisField 2 16) 2 8, inferInstance, inferInstance,
    Fintype.ofFinite _, Fintype.ofFinite _, inferInstance,
    charP_of_injective_algebraMap (algebraMap (GaloisField 2 16) _).injective 2, ?_, FiniteField.finrank_extension ..⟩
  rw [@Fintype.card_eq_nat_card _ (Fintype.ofFinite _), GaloisField.card 2 16 (by norm_num)]
end Span

section Round
variable {K J : Type} [Field K] [Fintype K] [Fintype J]

/-- gadget halving step: a non-polynomial coordinate or a false claim survives a halving except for 2 challenges -/
theorem gadget_round (H : ℕ) (N : K[X]) (hN : N ≠ 0) (n0 n1 : J → K[X]) (w0 w1 : J → K[X] →ₗ[K] K) (v c0 c1 : K)
    (bad : ¬ ∃ y0 y1 : J → K[X], (∀ j, (y0 j).degree < H ∧ n0 j = y0 j * N) ∧
      (∀ j, (y1 j).degree < H ∧ n1 j = y1 j * N) ∧ ∑ j, w0 j (y0 j) + ∑ j, w1 j (y1 j) = v) :
    (univ.filter (fun r : K => ∃ y : J → K[X], (∀ j, (y j).degree < H ∧ n0 j + r • n1 j = y j * N) ∧
      ∑ j, (r • w0 j + w1 j) (y j) = c0 + r * v + r ^ 2 * c1)).card ≤ 2 := by
  set M : Submodule K K[X] := (degreeLT K H).map (LinearMap.mulRight K N) with hM
  have mem : ∀ a, a ∈ M ↔ ∃ y : K[X], y.degree < H ∧ a = y * N := fun a =>
    ⟨fun ⟨y, hy, e⟩ => ⟨y, mem_degreeLT.1 hy, e.symm⟩, fun ⟨y, hy, e⟩ => ⟨y, mem_degreeLT.2 hy, e.symm⟩⟩
  by_cases hall : ∀ j (i : Fin 2), (![n0 j, n1 j] : Fin 2 → K[X]) i ∈ M
  · choose y0 h0 using fun j => (mem _).1 (hall j 0)
    choose y1 h1 using fun j => (mem _).1 (hall j 1)
    have e0 : ∀ j, n0 j = y0 j * N := fun j => (h0 j).2
    have e1 : ∀ j, n1 j = y1 j * N := fun j => (h1 j).2
    have hv : v - (∑ j, w0 j (y0 j) + ∑ j, w1 j (y1 j)) ≠ 0 := fun e =>
      bad ⟨y0, y1, h0, h1, (sub_eq_zero.1 e).symm⟩
    refine le_trans (card_le_card (fun r hr => ?_))
      (quad (c0 - ∑ j, w1 j (y0 j)) _ (c1 - ∑ j, w0 j (y1 j)) hv)
    rw [mem_filter] at hr ⊢
    obtain ⟨-, y, hy, hc⟩ := hr
    have ey : ∀ j, y j = y0 j + r • y1 j := fun j => mul_right_cancel₀ hN (by
      rw [← (hy j).2, e0, e1, add_mul, smul_mul_assoc])
    simp only [ey, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, smul_eq_mul, mul_add,
      sum_add_distrib, ← mul_sum] at hc
    exact ⟨mem_univ _, by linear_combination -hc⟩
  · push Not at hall
    obtain ⟨j, i, hi⟩ := hall
    refine le_trans (card_le_card (fun r hr => ?_)) ((class_survives M 1 _ i hi).trans (by norm_num))
    rw [mem_filter] at hr ⊢
    obtain ⟨-, y, hy, -⟩ := hr
    refine ⟨mem_univ _, (mem _).2 ⟨y j, (hy j).1, ?_⟩⟩
    rw [← (hy j).2]; simp [Fin.sum_univ_two]
end Round

section Honest
variable {K F : Type} [Field K] [Field F] [Algebra F K]

/-- completeness of the check on S and the honest degree of g2 = Phi(û y) -/
theorem gadget_honest {n k d' : ℕ} {s : F[X]} (hn : s.natDegree = n + 1) (ζ : K)
    (li : LinearIndependent F (fun a : Fin (d' + 1) => ζ ^ (a : ℕ))) (fa : Fin (d' + 1) → F[X]) (uh y : K[X])
    (hf : uh * y = ∑ a : Fin (d' + 1), C (ζ ^ (a : ℕ)) * (fa a).map (algebraMap F K))
    (hu : uh.natDegree ≤ n) (hy : y.natDegree < k) :
    (∑ a : Fin (d' + 1), s ^ (a : ℕ) * fa a).natDegree + 1 < k + (d' + 1) * (n + 1) ∧
    ∀ x : F, ∃ c : Fin (d' + 1) → F,
      uh.eval (algebraMap F K x) * y.eval (algebraMap F K x) = ∑ a, c a • ζ ^ (a : ℕ) ∧
      (∑ a : Fin (d' + 1), s ^ (a : ℕ) * fa a).eval x = ∑ a : Fin (d' + 1), s.eval x ^ (a : ℕ) * c a := by
  have hp : 0 < (d' + 1) * (n + 1) := by positivity
  constructor
  · have := gadget_deg2 (r := 0) (k := k) hn ζ li fa uh y hf hu hy 0 0 (by simp) (by rw [natDegree_zero]; omega)
    rw [zero_mul, zero_sub, natDegree_neg] at this
    omega
  · intro x
    refine ⟨fun a => (fa a).eval x, ?_, by simp [eval_finset_sum]⟩
    rw [← eval_mul, hf, eval_finset_sum]
    refine sum_congr rfl (fun a _ => ?_)
    rw [eval_mul, eval_C, eval_map_algebraMap, aeval_algebraMap_apply, Algebra.smul_def, mul_comm]; simp

/-- completeness of the check at ζ: the top piece of g2 = Phi(û y) has the value h(ζ), h = sum u_j y_j -/
theorem gadget_complete {n d : ℕ} {s : F[X]} (hs : s.Monic) (hn : s.natDegree = n + 1) (ζ : K) (fa : Fin d → F[X])
    (Xb y : Fin (n + 1) → K[X]) (u : Fin (n + 1) → K) (uh : K[X])
    (hu : ∀ j, Lam n (s.map (algebraMap F K)) (uh * Xb j) = C (u j))
    (hf : uh * ∑ j, Xb j * (y j).comp (s.map (algebraMap F K))
      = ∑ a : Fin d, C (ζ ^ (a : ℕ)) * (fa a).map (algebraMap F K)) :
    (Lam n (s.map (algebraMap F K)) ((∑ a : Fin d, s ^ (a : ℕ) * fa a).map (algebraMap F K))).eval ζ
      = (∑ j, C (u j) * y j).eval ζ := by
  rw [Lam_Phi hs hn, ← hf, gadget_h (hs.map _) (by rw [hs.natDegree_map, hn]) Xb y u uh hu]

/-- from Lemma 1 to the gadget: any K-combination of the rows is P/D on S with the same D and deg P < m -/
theorem rows_link {ι : Type} [Fintype ι] (m : ℕ) (S : Finset F) (U : ι → F → F) (D : F[X])
    (h : ∀ i, ∃ P : F[X], P.degree < m ∧ ∀ x ∈ S, P.eval x = D.eval x * U i x) (w : ι → K) :
    ∃ P : K[X], P.degree < m ∧ ∀ x ∈ S,
      P.eval (algebraMap F K x) = algebraMap F K (D.eval x) * ∑ i, w i * algebraMap F K (U i x) := by
  choose P hP he using h
  refine ⟨∑ i, w i • (P i).map (algebraMap F K), ?_, fun x hx => ?_⟩
  · exact mem_degreeLT.1 (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (mem_degreeLT.2 (lt_of_le_of_lt degree_map_le (hP i)))))
  · rw [eval_finset_sum, mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [eval_smul, eval_map_algebraMap, aeval_algebraMap_apply, smul_eq_mul, coe_aeval_eq_eval, he i x hx, map_mul]
    ring

/-- step 2 on ternary axes: a nonzero table has a zero weighted sum w.p. ≤ 2a/|K| -/
theorem top_grid [Fintype K] [CharP K 2] (a : ℕ) : ∀ (E : (Fin a → Fin 3) → K), E ≠ 0 →
    (univ.filter (fun τ : Fin a → K => ∑ c : Fin a → Fin 3,
      (∏ i, (![1 + τ i, τ i, τ i ^ 2 + τ i] : Fin 3 → K) (c i)) * E c = 0)).card * Fintype.card K
      ≤ 2 * a * Fintype.card K ^ a := by
  induction a with
  | zero =>
    intro E hE
    have : ∀ d, E d ≠ 0 := fun d h => hE (funext fun c => by rw [Subsingleton.elim c d]; exact h)
    simp [this]
  | succ a ih =>
    intro E hE
    set W : (Fin a → K) → Fin 3 → K := fun τ j => ∑ c : Fin a → Fin 3,
      (∏ i, (![1 + τ i, τ i, τ i ^ 2 + τ i] : Fin 3 → K) (c i)) * E (Fin.cons j c) with hW
    obtain ⟨c0, hc0⟩ := Function.ne_iff.1 hE
    have h1 := ih (fun c => E (Fin.cons (c0 0) c)) (fun h => hc0 (by
      have := congrFun h (Fin.tail c0); simpa using this))
    have e : (univ.filter (fun τ : Fin (a + 1) → K => ∑ c : Fin (a + 1) → Fin 3,
        (∏ i, (![1 + τ i, τ i, τ i ^ 2 + τ i] : Fin 3 → K) (c i)) * E c = 0)).card
        = ∑ τ : Fin a → K, (univ.filter (fun t : K => (gf (W τ 0) (W τ 1) (W τ 2)).eval t = 0)).card := by
      simp only [card_filter]
      rw [← (Fin.consEquiv (fun _ : Fin (a + 1) => K)).sum_comp, Fintype.sum_prod_type, sum_comm]
      refine sum_congr rfl (fun τ _ => sum_congr rfl (fun t _ => ?_))
      have : ∑ c : Fin (a + 1) → Fin 3, (∏ i, (![1 + (Fin.cons t τ : Fin (a + 1) → K) i, (Fin.cons t τ : Fin (a + 1) → K) i,
          (Fin.cons t τ : Fin (a + 1) → K) i ^ 2 + (Fin.cons t τ : Fin (a + 1) → K) i] : Fin 3 → K) (c i)) * E c
          = (gf (W τ 0) (W τ 1) (W τ 2)).eval t := by
        rw [← (Fin.consEquiv (fun _ : Fin (a + 1) => Fin 3)).sum_comp, Fintype.sum_prod_type, gf_eval,
          Fin.sum_univ_three]
        simp [hW, Fin.consEquiv, Fin.prod_univ_succ, mul_sum, mul_assoc]
      exact if_congr (by rw [← this]; rfl) rfl rfl
    have key : ∀ τ, (univ.filter (fun t : K => (gf (W τ 0) (W τ 1) (W τ 2)).eval t = 0)).card
        ≤ (if W τ (c0 0) = 0 then 1 else 0) * Fintype.card K + 2 := by
      intro τ
      by_cases h : W τ (c0 0) = 0
      · rw [if_pos h, one_mul]; exact le_add_right (card_le_univ _)
      · rw [if_neg h, zero_mul, zero_add]
        refine roots_le _ (fun e0 => h ?_) 2 (by rw [gf_form]; compute_degree)
        have g := gate_data (0 : K) 0 0 0 0 0 (W τ 0) (W τ 1) (W τ 2)
        have z : gf (0 : K) 0 0 = 0 := by simp [gf]
        simp only [gate, e0, z, mul_zero, add_zero, eval_zero, coeff_zero] at g
        generalize c0 0 = j
        fin_cases j
        exacts [g.2.1.symm, g.2.2.1.symm, g.2.2.2.symm]
    have h2 := sum_le_sum (s := univ) (fun τ _ => key τ)
    rw [← e, sum_add_distrib, ← sum_mul, ← card_filter, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      smul_eq_mul] at h2
    refine (Nat.mul_le_mul_right _ (h2.trans (Nat.add_le_add_right h1 _))).trans (le_of_eq ?_)
    ring

theorem stage [Fintype K] {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) (bad : α → Prop) {x y : ℕ}
    (h1 : (univ.filter bad).card * Fintype.card K ≤ x * Fintype.card α)
    (h2 : ∀ a, ¬ bad a → (univ.filter fun b => p (a, b)).card * Fintype.card K ≤ y * Fintype.card β) :
    (univ.filter p).card * Fintype.card K ≤ (x + y) * Fintype.card (α × β) := by
  have e : (univ.filter p).card = ∑ a, (univ.filter fun b => p (a, b)).card := by
    simp only [card_filter, Fintype.sum_prod_type]
  calc _ = ∑ a, (univ.filter fun b => p (a, b)).card * Fintype.card K := by rw [e, sum_mul]
    _ ≤ ∑ a, ((if bad a then Fintype.card K * Fintype.card β else 0) + y * Fintype.card β) := by
        refine sum_le_sum fun a _ => ?_
        by_cases ha : bad a
        · rw [if_pos ha, mul_comm]
          exact (Nat.mul_le_mul_left _ (card_le_univ _)).trans (Nat.le_add_right _ _)
        · rw [if_neg ha, zero_add]; exact h2 a ha
    _ = (univ.filter bad).card * Fintype.card K * Fintype.card β + y * (Fintype.card α * Fintype.card β) := by
        rw [sum_add_distrib, ← sum_filter]; simp; ring
    _ ≤ _ := by
        rw [Fintype.card_prod]; nlinarith [Nat.mul_le_mul_right (Fintype.card β) h1]

/-- step 2 on binary axes: at most b/|K| -/
theorem top_binary [Fintype K] [CharP K 2] (b : ℕ) : ∀ (E : (Fin b → Fin 2) → K), E ≠ 0 →
    (univ.filter (fun τ : Fin b → K => ∑ c : Fin b → Fin 2,
      (∏ i, (![1 + τ i, τ i] : Fin 2 → K) (c i)) * E c = 0)).card * Fintype.card K ≤ b * Fintype.card K ^ b := by
  induction b with
  | zero =>
    intro E hE
    have : ∀ d, E d ≠ 0 := fun d h => hE (funext fun c => by rw [Subsingleton.elim c d]; exact h)
    simp [this]
  | succ b ih =>
    intro E hE
    set W : (Fin b → K) → Fin 2 → K := fun τ j => ∑ c : Fin b → Fin 2,
      (∏ i, (![1 + τ i, τ i] : Fin 2 → K) (c i)) * E (Fin.cons j c) with hW
    obtain ⟨c0, hc0⟩ := Function.ne_iff.1 hE
    have h1 := ih (fun c => E (Fin.cons (c0 0) c)) (fun h => hc0 (by
      have := congrFun h (Fin.tail c0); simpa using this))
    have h2 := stage (K := K) (fun z : (Fin b → K) × K => W z.1 0 + z.2 * (W z.1 0 + W z.1 1) = 0)
      (fun τ => W τ (c0 0) = 0) (x := b) (y := 1) (by simpa using h1) fun τ h => by
        rw [one_mul]
        refine (Nat.mul_le_mul_right _ (card_le_one.2 fun s hs t ht => ?_)).trans (one_mul _).le
        simp only [mem_filter, mem_univ, true_and] at hs ht
        refine mul_right_cancel₀ (b := W τ 0 + W τ 1) (fun e => h ?_) (by linear_combination hs - ht)
        have z0 : W τ 0 = 0 := by simpa [e] using hs
        have z1 : W τ 1 = 0 := by simpa [z0] using e
        generalize c0 0 = j
        fin_cases j
        exacts [z0, z1]
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_succ] at h2
    refine le_trans (Nat.mul_le_mul_right _ (le_of_eq ?_)) h2
    refine card_equiv ((Fin.consEquiv (fun _ : Fin (b + 1) => K)).symm.trans (Equiv.prodComm _ _)) fun τ => ?_
    simp only [mem_filter, mem_univ, true_and]
    rw [← (Fin.consEquiv (fun _ : Fin (b + 1) => Fin 2)).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    refine Eq.congr_left ?_
    simp [hW, Fin.consEquiv, Fin.prod_univ_succ, mul_sum, mul_assoc, Fin.tail, add_mul, mul_add, sum_add_distrib]
    ring

/-- step 2: if some E(c) is a nonzero linear form in the weights u, the sum over a ternary and b binary axes
vanishes w.p. ≤ (2a + b + 1)/|K| -/
theorem step_two [Fintype K] [CharP K 2] {ι : Type} [Fintype ι] (a b : ℕ)
    (E : (Fin a → Fin 3) → (Fin b → Fin 2) → ι → K) (hE : E ≠ 0) :
    (univ.filter (fun z : (ι → K) × (Fin b → K) × (Fin a → K) => ∑ c : Fin a → Fin 3,
      (∏ i, (![1 + z.2.2 i, z.2.2 i, z.2.2 i ^ 2 + z.2.2 i] : Fin 3 → K) (c i)) * ∑ d : Fin b → Fin 2,
        (∏ i, (![1 + z.2.1 i, z.2.1 i] : Fin 2 → K) (d i)) * ∑ j, z.1 j * E c d j = 0)).card * Fintype.card K
      ≤ (2 * a + b + 1) * Fintype.card ((ι → K) × (Fin b → K) × (Fin a → K)) := by
  obtain ⟨c0, h⟩ := Function.ne_iff.1 hE
  obtain ⟨d0, h⟩ := Function.ne_iff.1 h
  rw [show 2 * a + b + 1 = 1 + (b + 2 * a) by ring]
  refine stage _ (fun u => ∑ j, u j * E c0 d0 j = 0) ?_ fun u hu => ?_
  · obtain ⟨j0, hj⟩ := Function.ne_iff.1 h
    let f : (ι → K) →+ K := ⟨⟨fun u => ∑ j, u j * E c0 d0 j, by simp⟩, fun x y => by simp [add_mul, sum_add_distrib]⟩
    have hf : Function.Surjective f := fun y => ⟨Pi.single j0 (y / E c0 d0 j0), by
      show ∑ j, (Pi.single j0 (y / E c0 d0 j0) : ι → K) j * E c0 d0 j = y
      rw [sum_eq_single j0 (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp), Pi.single_eq_same,
        div_mul_cancel₀ _ hj]⟩
    rw [one_mul]
    convert (fib f hf 0).le
  · refine stage _ (fun σ => ∑ d : Fin b → Fin 2,
      (∏ i, (![1 + σ i, σ i] : Fin 2 → K) (d i)) * ∑ j, u j * E c0 d j = 0) ?_ fun σ hσ => ?_
    · simpa using top_binary b (fun d => ∑ j, u j * E c0 d j) (fun e => hu (congrFun e d0))
    · simpa using top_grid a (fun c => ∑ d : Fin b → Fin 2,
        (∏ i, (![1 + σ i, σ i] : Fin 2 → K) (d i)) * ∑ j, u j * E c d j) (fun e => hσ (congrFun e c0))
end Honest

#print axioms rigid_line_bound
#print axioms rigid_line_unique
#print axioms pin_hidden_calls
#print axioms pin_short_batch
#print axioms pin_tight
#print axioms glue_ternary_basis
#print axioms glue_binary_basis
#print axioms gate_data
#print axioms grid_complete
#print axioms grid_sound
#print axioms tail_roots_one
#print axioms glue_sum
#print axioms glue_eval
#print axioms glue_deg
#print axioms grid_tensor_zero
#print axioms grid_tensor_conj
#print axioms gf4_mul_ands
#print axioms grid_and_count
#print axioms class_survives
#print axioms dual_poly_identity
#print axioms trace_dual_exists
#print axioms frob_exists
#print axioms twist_identity
#print axioms twist_bits
#print axioms untwist_linear
#print axioms twist_err
#print axioms twist_complete
#print axioms twist_switch
#print axioms twist_sound
#print axioms twist_pad
#print axioms gram_dual
#print axioms norm_exists
#print axioms gadget_expand
#print axioms gadget_class
#print axioms gadget_start
#print axioms gadget_round
#print axioms gadget_link
#print axioms gadget_sound
#print axioms gadget_honest
#print axioms gadget_complete
#print axioms rows_link
#print axioms span_event
#print axioms span_rows
#print axioms fields_exist
#print axioms step_two
#print axioms quad
#print axioms tail_roots
#print axioms conv_roots
#print axioms last_expand
#print axioms last_roots
#print axioms last_coin
#print axioms opened_points
end HiddenCallLemmas
