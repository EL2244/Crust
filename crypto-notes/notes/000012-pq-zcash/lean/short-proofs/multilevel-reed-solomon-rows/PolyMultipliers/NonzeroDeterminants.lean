import PolyMultipliers.ProductSpaces
/-! Counting tuples of survivors with a nonzero determinant. -/
open Polynomial Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
namespace PolyMultLevels
section
variable {α β : Type} [Fintype α] [Fintype β]

lemma markov_prod (E : α × β → Prop) {ε : ℝ} (hε : 0 < ε) :
    Pr (fun a => ε ≤ Pr fun b => E (a, b)) ≤ Pr E / ε := by
  rw [le_div_iff₀ hε, Pr_prod E, Pr_eq_sum, div_mul_eq_mul_div, sum_mul]
  gcongr with a
  split_ifs with h
  · rwa [one_mul]
  · rw [zero_mul]; exact Pr_nonneg _

lemma Pr_prod_ge {G : α → Prop} {E : α × β → Prop} {p : ℝ} (hp : 0 < p)
    (h : ∀ a, G a → p ≤ Pr fun b => E (a, b)) : Pr G * p ≤ Pr E :=
  (le_div_iff₀ hp).1 ((Pr_mono h).trans (markov_prod E hp))

lemma Pr_some [Nonempty β] (E : α × β → Prop) :
    Pr (fun a => ∃ b, E (a, b)) * (1 / Fintype.card β) ≤ Pr E := by
  refine Pr_prod_ge (by positivity) ?_
  rintro a ⟨b, h⟩
  rw [Pr]
  gcongr
  exact_mod_cast card_pos.2 ⟨b, by simpa using h⟩

lemma many_indep_tuples {E V : Type} [Field E] [AddCommGroup V] [Module E V] (P : α → Prop)
    (v : α → V) {b : ℝ} (hb : 0 < b)
    (h : ∀ N : Submodule E V, N ≠ ⊤ → b ≤ Pr fun a => P a ∧ v a ∉ N) : ∀ i ≤ finrank E V,
      b ^ i ≤ Pr fun t : Fin i → α => (∀ j, P (t j)) ∧ LinearIndependent E fun j => v (t j) := by
  intro i
  induction i with
  | zero => exact fun _ => by simp [Pr]
  | succ i ih =>
    intro hi
    rw [pow_succ, ← Pr_equiv (Fin.consEquiv fun _ => α), Pr_swap]
    refine (mul_le_mul_of_nonneg_right (ih (by omega)) hb.le).trans (Pr_prod_ge hb fun t ht => ?_)
    refine (h (Submodule.span E (Set.range fun j => v (t j))) fun e => ?_).trans ?_
    · have := finrank_range_le_card (R := E) fun j => v (t j)
      rw [Set.finrank, e, finrank_top, Fintype.card_fin] at this
      omega
    · apply Pr_mono
      intro a ha
      refine ⟨fun j => Fin.cases ha.1 ht.1 j, ?_⟩
      have := (linearIndependent_finCons (x := v a)).2 ⟨ht.2, ha.2⟩
      convert this using 1
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
end

variable {B F : Type} [Field B] [Field F] [Algebra B F] {Dom : Finset B}

lemma enumerate {A : Set B[X]} {n L : ℕ} (h : A.encard ≤ L) (hd : ∀ G ∈ A, G.degree < n) :
    ∃ en : Fin L → B[X], (∀ i, (en i).degree < n) ∧ ∀ G ∈ A, ∃ i, en i = G := by
  have hf := Set.finite_of_encard_le_coe h
  rw [hf.encard_eq_coe_toFinset_card, Nat.cast_le] at h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := hf.toFinset) (β := Fin L) (by simpa using h)
  refine ⟨Function.extend f Subtype.val 0, fun i => ?_, fun G hG =>
    ⟨f ⟨G, hf.mem_toFinset.2 hG⟩, f.injective.extend_apply _ _ _⟩⟩
  by_cases hi : ∃ a, f a = i
  · obtain ⟨a, rfl⟩ := hi
    rw [f.injective.extend_apply]
    exact hd _ (hf.mem_toFinset.1 a.2)
  · rw [Function.extend_apply' _ _ _ hi]
    simp

lemma Pr_all_roots {p : B[X]} (hp : p ≠ 0) {d : ℕ} (hd : p.natDegree ≤ d) (Z : Finset F) (τ : ℕ) :
    Pr (fun χ : Fin τ → Z => ∀ j, aeval (χ j : F) p = 0) ≤ ((d : ℝ) / #Z) ^ τ := by
  have h1 : Pr (fun x : Z => aeval (x : F) p = 0) ≤ (d : ℝ) / #Z := by
    have := Pr_le_of_card (E := fun x : Z => aeval (x : F) p = 0) (n := d)
      ((card_le_card_of_injOn (t := (p.aroots F).toFinset) Subtype.val (fun x hx => by
        simpa [hp] using hx) Subtype.val_injective.injOn).trans ((Multiset.toFinset_card_le _).trans
          ((card_roots' _).trans (natDegree_map_le.trans hd))))
    simpa using this
  refine le_trans ?_ (pow_le_pow_left₀ (Pr_nonneg _) h1 τ)
  rw [← Fin.prod_const, ← Pr_pi]
  convert le_rfl

variable [Fintype B] {c e : ℕ}

lemma flat {W : Type} [Fintype W] [DecidableEq W] (M : W → B[X]) {m : B[X]} (m0 : m ≠ 0)
    {a : W → RatFunc B} (ha : a ≠ 0) :
    Pr (fun z : W → Fin e → B => ∑ i, rat (lateMult M m z i) * a i = 0) ≤ (1 / Fintype.card B) ^ e := by
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 ha
  have := Pr_dir (E := RatFunc B) (fun p : Fin e → B => (Pi.single i₀ p : W → Fin e → B))
    (fun p q => Pi.single_add _ _ _) (fun z : W → Fin e → B => ∑ i, rat (m * poly (z i)) * a i)
    (fun x y => by simp [poly_add, mul_add, add_mul, sum_add_distrib]) ⊥ (∑ i, rat (M i) * a i)
  refine le_trans (le_of_eq (Pr_congr fun z => ?_)) (this.trans ?_)
  · simp only [Submodule.mem_bot, lateMult, rat, map_add, add_mul, sum_add_distrib]
  · refine (Pr_le_of_card (n := 1) ((card_le_card (t := {0}) fun p hp => ?_).trans (by simp))).trans_eq
      (by simp)
    simp only [mem_filter, mem_univ, true_and, Submodule.mem_bot] at hp
    rw [sum_eq_single i₀ (fun j _ hj => by simp [Pi.single_eq_of_ne hj, poly]) (by simp),
      Pi.single_eq_same] at hp
    have h1 : poly p = 0 := by_contra fun h => mul_ne_zero (rat_ne (mul_ne_zero m0 h)) hi hp
    exact mem_singleton.2 (poly_inj (h1.trans (by simp [poly])))

theorem rich {τ N₁ As dψ L₄ : ℕ} {Zt : Type} [Fintype Zt] (U : Fin c → Dom → B)
    (M : Zt → Fin c → B[X]) (m : Zt → B[X]) (m0 : ∀ ζ, m ζ ≠ 0)
    (hd : ∀ ζ (z : Fin c → Fin e → B) a, (lateMult (M ζ) (m ζ) z a).natDegree ≤ dψ) (Z : Finset F)
    (hN : N₁ ≤ As) (hL : pack Dom As N₁ ≤ L₄) {εz εζ β : ℝ} (hz : 0 < εz) (hζ : 0 < εζ)
    (hβ : (1 / Fintype.card B) ^ e ≤ β) :
    Pr (fun χ : Fin τ → Z => εζ < Pr fun ζ : Zt =>
      ∃ (υ : Fin c → Fin τ → F) (Ex : (Fin c → RatFunc B) → Prop),
        (∀ φ, ¬ Ex φ → Pr (fun z : Fin c → Fin e → B => ∃ G,
          rat G = ∑ a, rat (lateMult (M ζ) (m ζ) z a) * φ a ∧
          Survives U N₁ As (fun j => (χ j : F)) υ (lateMult (M ζ) (m ζ) z) G) ≤ β) ∧
        εz + β < Pr fun z : Fin c → Fin e → B => ∃ G,
          Survives U N₁ As (fun j => (χ j : F)) υ (lateMult (M ζ) (m ζ) z) G ∧
          ∀ φ, Ex φ → rat G ≠ ∑ a, rat (lateMult (M ζ) (m ζ) z a) * φ a) ≤
      ((N₁ + c * dψ : ℕ) / #Z) ^ τ * (L₄ / εz) ^ (c + 1) / εζ := by
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  have hen : ∀ ψ : Fin c → B[X], ∃ en : Fin L₄ → B[X], (∀ i, (en i).degree < N₁) ∧
      ∀ G ∈ {G : B[X] | G.degree < N₁ ∧ As ≤ #(passing univ U ψ G)}, ∃ i, en i = G := fun ψ =>
    enumerate ((encard_le_pack (passing univ U ψ) hN (fun _ h => h.2) fun G hG G' hG' h =>
      sub_eq_zero.1 (eq_zero_of_ev (deg_lt_mono (deg_sub_lt hG.1 hG'.1) h) fun x hx => by
        simp only [passing, mem_inter, mem_filter] at hx
        rw [ev_sub, hx.1.2, hx.2.2, sub_self])).trans (by exact_mod_cast hL)) fun _ h => h.1
  choose en hen1 hen2 using hen
  rcases Nat.eq_zero_or_pos L₄ with rfl | hL4
  · refine (Pr_false fun χ h => ?_).trans_le (by positivity)
    rw [Pr_false] at h
    · exact absurd h hζ.le.not_gt
    rintro ζ ⟨υ, Ex, -, h2⟩
    rw [Pr_false] at h2
    · linarith
    rintro z ⟨G, hG, -⟩
    exact (hen2 _ G ⟨hG.1, hG.2.2⟩).choose.elim0
  have : Nonempty (Fin L₄) := ⟨⟨0, hL4⟩⟩
  have hL4' : (0 : ℝ) < L₄ := by exact_mod_cast hL4
  obtain ⟨row, hrow⟩ : ∃ row : Zt → (Fin c → Fin e → B) × Fin L₄ → Fin (c + 1) → B[X], ∀ ζ x,
    row ζ x = Fin.cons (en (lateMult (M ζ) (m ζ) x.1) x.2) (lateMult (M ζ) (m ζ) x.1) := ⟨_, fun _ _ => rfl⟩
  let E : ((Fin τ → Z) × Zt) × (Fin (c + 1) → (Fin c → Fin e → B) × Fin L₄) → Prop := fun q =>
    (Matrix.of fun i => row q.1.2 (q.2 i)).det ≠ 0 ∧
      ∀ j, aeval (q.1.1 j : F) (Matrix.of fun i => row q.1.2 (q.2 i)).det = 0
  have hE : Pr E ≤ ((N₁ + c * dψ : ℕ) / #Z) ^ τ := by
    rw [Pr_swap]
    refine Pr_prod_le' (by positivity) fun t => ?_
    rw [Pr_swap]
    refine Pr_prod_le' (by positivity) fun ζ => ?_
    by_cases h0 : (Matrix.of fun i => row ζ (t i)).det = 0
    · exact (Pr_false fun χ h => h.1 h0).trans_le (by positivity)
    refine le_trans ?_ (Pr_all_roots h0 ?_ Z τ)
    · apply Pr_mono
      exact fun χ h => h.2
    rw [Matrix.det_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_smul_le _ _).trans
      ((natDegree_prod_le _ _).trans ?_)
    rw [Fin.sum_univ_succ]
    simp only [Matrix.of_apply, hrow, Fin.cons_zero, Fin.cons_succ]
    exact add_le_add (natDegree_le_of_degree_le (hen1 _ _).le)
      ((sum_le_card_nsmul _ _ _ fun a _ => hd _ _ a).trans_eq (by simp))
  have hb : (0 : ℝ) < εz / L₄ := by positivity
  have h1 := (markov_prod E (pow_pos hb (c + 1))).trans
    (div_le_div_of_nonneg_right hE (pow_pos hb _).le)
  have h2 := (markov_prod (fun q : (Fin τ → Z) × Zt => (εz / L₄) ^ (c + 1) ≤ Pr fun t => E (q, t))
    hζ).trans (div_le_div_of_nonneg_right h1 hζ.le)
  refine le_trans ?_ (h2.trans_eq (by rw [div_eq_mul_inv (_ ^ τ), ← inv_pow, inv_div]))
  apply Pr_mono
  intro χ h
  refine h.le.trans ?_
  apply Pr_mono
  rintro ζ ⟨υ, Ex, h3, h4⟩
  let P : (Fin c → Fin e → B) × Fin L₄ → Prop := fun x =>
    Survives U N₁ As (fun j => (χ j : F)) υ (lateMult (M ζ) (m ζ) x.1) (row ζ x 0) ∧
      ∀ φ, Ex φ → rat (row ζ x 0) ≠ ∑ a, rat (lateMult (M ζ) (m ζ) x.1 a) * φ a
  refine (many_indep_tuples (E := RatFunc B) P (fun x j => rat (row ζ x j)) hb (fun N hN => ?_)
    (c + 1) (by simp)).trans ?_
  · obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top N (lt_top_iff_ne_top.2 hN)
    have key : ∀ x, (fun j => rat (row ζ x j)) ∈ N → rat (row ζ x 0) * f (Pi.single 0 1) +
        ∑ a, rat (lateMult (M ζ) (m ζ) x.1 a) * f (Pi.single a.succ 1) = 0 := fun x hx => by
      have := LinearMap.mem_ker.1 (hker hx)
      rw [pi_eq_sum_univ' fun j => rat (row ζ x j), map_sum, Fin.sum_univ_succ] at this
      simpa only [map_smul, smul_eq_mul, hrow, Fin.cons_succ] using this
    have h5 : Pr (fun z : Fin c → Fin e → B => ∃ i, P (z, i) ∧ (fun j => rat (row ζ (z, i) j)) ∈ N) ≤
        β := by
      by_cases h0 : f (Pi.single 0 1) = 0
      · refine le_trans ?_ ((flat (e := e) (M ζ) (m0 ζ) (a := fun a => f (Pi.single a.succ 1))
          fun e0 => hf (LinearMap.pi_ext' fun j => ?_)).trans hβ)
        · apply Pr_mono
          rintro z ⟨i, -, hi⟩
          simpa only [h0, mul_zero, zero_add] using key _ hi
        · ext
          simpa using Fin.cases h0 (congrFun e0) j
      have h6 : ∀ x, (fun j => rat (row ζ x j)) ∈ N → rat (row ζ x 0) = ∑ a,
          rat (lateMult (M ζ) (m ζ) x.1 a) * (-f (Pi.single a.succ 1) / f (Pi.single 0 1)) :=
        fun x hx => by
          simp only [← mul_div_assoc, ← sum_div, mul_neg, sum_neg_distrib]
          rw [eq_div_iff h0, eq_neg_iff_add_eq_zero, key x hx]
      by_cases hx : Ex fun a => -f (Pi.single a.succ 1) / f (Pi.single 0 1)
      · exact (Pr_false fun z ⟨i, a, b⟩ => a.2 _ hx (h6 _ b)).trans_le hβ0
      · refine le_trans ?_ (h3 _ hx)
        apply Pr_mono
        rintro z ⟨i, a, b⟩
        exact ⟨row ζ (z, i) 0, h6 (z, i) b, a.1⟩
    have h7 := Pr_some fun x => P x ∧ (fun j => rat (row ζ x j)) ∉ N
    rw [Fintype.card_fin, mul_one_div] at h7
    refine le_trans (div_le_div_of_nonneg_right ?_ hL4'.le) h7
    have h8 := Pr_or_le (fun z : Fin c → Fin e → B => ∃ i, P (z, i) ∧ (fun j => rat (row ζ (z, i) j)) ∉ N)
      fun z => ∃ i, P (z, i) ∧ (fun j => rat (row ζ (z, i) j)) ∈ N
    have h9 := h4.le.trans (le_trans (by
      apply Pr_mono
      rintro z ⟨G, a, b⟩
      obtain ⟨i, rfl⟩ := hen2 _ G ⟨a.1, a.2.2⟩
      have hp : P (z, i) := by simpa only [P, hrow, Fin.cons_zero] using And.intro a b
      exact (em' _).imp (fun h => ⟨i, hp, h⟩) fun h => ⟨i, hp, h⟩) h8)
    linarith
  · apply Pr_mono
    rintro t ⟨a, b⟩
    refine ⟨fun h0 => ?_, fun j => ?_⟩
    · have := ((Matrix.isUnit_iff_isUnit_det _).1 ((Matrix.linearIndependent_rows_iff_isUnit
        (A := (algebraMap B[X] (RatFunc B)).mapMatrix (Matrix.of fun i => row ζ (t i)))).1 b)).ne_zero
      rw [← RingHom.map_det, h0, map_zero] at this
      exact this rfl
    · rw [AlgHom.map_det]
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨Fin.cons (-1) fun a => υ a j,
        fun e0 => by simpa using congrFun e0 0, funext fun i => ?_⟩
      have := (a i).1.2.1 j
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, AlgHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, this, Pi.zero_apply]
      simp only [hrow, Fin.cons_succ]
      ring
end PolyMultLevels
