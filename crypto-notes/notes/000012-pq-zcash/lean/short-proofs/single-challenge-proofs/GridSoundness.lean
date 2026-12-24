import Mathlib
import SchemeEndToEnd
/-! The grid of Section E: the relation, the table, the test and the extractor; Lemma E1 and Theorem E. -/
open Finset Polynomial
open scoped TensorProduct
namespace GridTest
abbrev B := ZMod 2

/-- Parameters and statement. Lanes are indexed by H, bits of a symbol by U, routes by A, public symbols by Pb. -/
structure Grid (K U H A Pb : Type) [Field K] [Algebra B K] [Fintype H] where
  β : Module.Basis U B K
  (D tr tc k0 k nX nY : ℕ)
  hD : 2 ≤ D
  htr : 1 ≤ tr
  htc : 1 ≤ tc
  hk0 : 1 ≤ k0
  hk : k0 + tc ≤ k
  /-- the lanes' points, the other points of H⁺, and the points of H' -/
  h : H → K
  hp : Fin tr → K
  hq : Fin (D * (Fintype.card H + tr - 1) + 1 - Fintype.card H) → K
  inj_p : Function.Injective (Sum.elim h hp)
  inj_q : Function.Injective (Sum.elim h hq)
  x : Fin nX → K
  y : Fin nY → K
  inj_x : Function.Injective x
  inj_y : Function.Injective y
  y_ne : ∀ r l, y r ≠ h l
  claimed : Finset ℕ
  claimed_lt : ∀ p ∈ claimed, p < k0
  Φ : ℕ → MvPolynomial ((Fin k0 × U) ⊕ Pb) K
  deg : ∀ p, (Φ p).totalDegree ≤ D
  out : ℕ → Fin k0 × U → K
  o : A → ℕ
  ho : ∀ i, o i + (k0 + tc) ≤ k
  M : A → H → H → K
  pub : H → Pb → K
  c : H → K[X]
  c_deg : ∀ l, (c l).natDegree < k0

variable {K U H A Pb : Type} [Field K] [Algebra B K] [Fintype U] [Fintype H] [DecidableEq H] [Fintype A] (G : Grid K U H A Pb)
namespace Grid
abbrev dP : ℕ := G.D * (Fintype.card H + G.tr - 1) + 1
abbrev dQ : ℕ := G.dP - Fintype.card H
/-- the strings: one for each lane, and s for each other point of H⁺ -/
abbrev Str := H ⊕ Fin G.tr × U
noncomputable def lam : G.Str → K[X]
  | .inl l => Lagrange.basis univ (Sum.elim G.h G.hp) (.inl l)
  | .inr t => C (G.β t.2) * Lagrange.basis univ (Sum.elim G.h G.hp) (.inr t.1)
noncomputable def pubY (b : Pb) : K[X] := Lagrange.interpolate univ G.h fun l => G.pub l b

/-- The relation. -/
def Witness (w : H → Fin G.k0 × U → B) : Prop := ∀ l, ∀ p ∈ G.claimed,
  MvPolynomial.eval (Sum.elim (fun v => algebraMap B K (w l v)) (G.pub l)) (G.Φ p) =
    ∑ i, (if G.o i ≤ p then ∑ l', G.M i l l' * ∑ v, G.out (p - G.o i) v * algebraMap B K (w l' v) else 0) + (G.c l).coeff p

/-- A table: any assignment of symbols to the entries of the rows and the columns. -/
structure Table where
  W : Fin G.nY → ℕ → U → K
  τ : Fin G.nY → ℕ → K
  θ : Fin G.nY → ℕ → K
  Uc : Fin G.nX → G.Str → K
  V : Fin G.nX → H ⊕ Fin G.tr → K
  Ψ : Fin G.nX → Fin G.dQ → K

/-- V(X, y) from the values of the wires and the masks at y -/
noncomputable def mkV (W : ℕ → U → K) (τ : ℕ → K) : K[X] :=
  ∑ p ∈ range G.k0, monomial p (∑ v : Fin G.k0 × U, G.out p v * W v.1 v.2) + ∑ j ∈ range G.tc, monomial (G.k0 + j) (τ j)
variable {G} (T : G.Table)
noncomputable def Table.rowV (r : Fin G.nY) : K[X] := G.mkV (T.W r) (T.τ r)
noncomputable def Table.rowΨ (r : Fin G.nY) : K[X] := ∑ p ∈ range G.k, monomial p
  (if p ∈ G.claimed then MvPolynomial.eval (Sum.elim (fun v => T.W r v.1 v.2) fun b => (G.pubY b).eval (G.y r)) (G.Φ p) else T.θ r p)
noncomputable def Table.colV (c : Fin G.nX) : K[X] := Lagrange.interpolate univ (Sum.elim G.h G.hp) (T.V c)
noncomputable def Table.colI (c : Fin G.nX) (l : H) : K :=
  ∑ i, G.x c ^ G.o i * ∑ l', G.M i l l' * (T.colV c).eval (G.h l') + (G.c l).eval (G.x c)
noncomputable def Table.colΨ (c : Fin G.nX) : K[X] := Lagrange.interpolate univ (Sum.elim G.h G.hq) (Sum.elim (T.colI c) (T.Ψ c))
/-- The crossing of row r and column c passes (T1), (T2) and (T3). -/
def Table.Pass (r : Fin G.nY) (c : Fin G.nX) : Prop :=
  ∑ p ∈ range (G.k0 + G.tc), ∑ u, (G.x c ^ p * G.β u) ⊗ₜ[B] T.W r p u = ∑ ρ, T.Uc c ρ ⊗ₜ[B] (G.lam ρ).eval (G.y r) ∧
  (T.rowV r).eval (G.x c) = (T.colV c).eval (G.y r) ∧ (T.rowΨ r).eval (G.x c) = (T.colΨ c).eval (G.y r)
open Classical in
noncomputable def Table.fails (N : Finset (Fin G.nY)) (c : Fin G.nX) : ℕ := (N.filter fun r => ¬ T.Pass r c).card
/-- L is a set of k columns with fewest failures on the rows N. -/
def Table.Best (N : Finset (Fin G.nY)) (L : Finset (Fin G.nX)) : Prop :=
  L.card = G.k ∧ ∀ c ∈ L, ∀ c' ∉ L, T.fails N c ≤ T.fails N c'
/-- Interpolation from the columns L. -/
noncomputable def Table.bits (L : Finset (Fin G.nX)) (ρ : G.Str) (p : ℕ) (u : U) : B :=
  G.β.repr ((Lagrange.interpolate L G.x fun c => T.Uc c ρ).coeff p) u
noncomputable def Table.extract (L : Finset (Fin G.nX)) : H → Fin G.k0 × U → B := fun l v => T.bits L (.inl l) v.1 v.2

variable (G) in
/-- Conditions (i) to (iii) of Lemma E3, with (ii) multiplied by ab. -/
def Cond (a b F eX eY : ℕ) : Prop := F < (eX + 1) * (eY + 1) ∧ (G.k - 1 + eX) * a + (G.dQ - 1 + eY) * b < a * b ∧
  (G.dP : ℝ) ≤ a - F / (b - min (eX : ℝ) (F / (a - eY - G.dQ + 1)) - G.k + 1)

lemma dims [Nonempty H] : 2 ≤ G.dQ ∧ Fintype.card H + G.tr - 1 ≤ G.dQ - 1 ∧ Fintype.card H + G.dQ = G.dP ∧ 2 ≤ G.k := by
  have := G.htr; have := G.htc; have := G.hk0; have := G.hk
  have : 0 < Fintype.card H := Fintype.card_pos
  have := Nat.mul_le_mul_right (Fintype.card H + G.tr - 1) G.hD
  simp only [dQ, dP]; omega
lemma lam_deg (ρ : G.Str) : (G.lam ρ).natDegree ≤ Fintype.card H + G.tr - 1 := by
  rcases ρ with l | t
  · rw [lam, Lagrange.natDegree_basis G.inj_p.injOn (mem_univ _)]; simp
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [Lagrange.natDegree_basis G.inj_p.injOn (mem_univ _)]; simp
lemma lam_lane (b : G.Str → B) (l : H) : ∑ ρ, b ρ • (G.lam ρ).eval (G.h l) = algebraMap B K (b (.inl l)) := by
  have e : ∀ z, (Lagrange.basis univ (Sum.elim G.h G.hp) z).eval (G.h l) = if z = .inl l then 1 else 0 := fun z => by
    split_ifs with e
    · rw [e]; exact Lagrange.eval_basis_self (v := Sum.elim G.h G.hp) (i := .inl l) G.inj_p.injOn (mem_univ _)
    · exact Lagrange.eval_basis_of_ne (v := Sum.elim G.h G.hp) (j := .inl l) e (mem_univ _)
  simp [lam, e, Algebra.smul_def]
lemma pubY_deg [Nonempty H] (b : Pb) : (G.pubY b).natDegree ≤ Fintype.card H + G.tr - 1 := by
  have i : Function.Injective G.h := fun a b e => Sum.inl_injective (G.inj_p (a₁ := .inl a) (a₂ := .inl b) e)
  have := Lagrange.degree_interpolate_le (s := univ) (fun l => G.pub l b) i.injOn
  have := natDegree_le_iff_degree_le.2 this
  rw [card_univ] at this; unfold pubY; omega
lemma pubY_lane (b : Pb) (l : H) : (G.pubY b).eval (G.h l) = G.pub l b :=
  Lagrange.eval_interpolate_at_node _ (fun a _ b _ e => Sum.inl_injective (G.inj_p (a₁ := .inl a) (a₂ := .inl b) e)) (mem_univ l)
lemma mkV_deg (W τ) : (G.mkV W τ).natDegree ≤ G.k0 + G.tc - 1 :=
  natDegree_add_le_of_degree_le
    (natDegree_sum_le_of_forall_le _ _ fun p m => (natDegree_monomial_le _).trans (by have := mem_range.1 m; omega))
    (natDegree_sum_le_of_forall_le _ _ fun p m => (natDegree_monomial_le _).trans (by have := mem_range.1 m; omega))
lemma mkV_coeff (W τ) {p} (hp : p < G.k0) : (G.mkV W τ).coeff p = ∑ v : Fin G.k0 × U, G.out p v * W v.1 v.2 := by
  simp only [mkV, coeff_add, finset_sum_coeff, coeff_monomial]
  rw [sum_ite_eq', if_pos (mem_range.2 hp), sum_eq_zero fun j _ => if_neg (by omega), add_zero]
lemma aeval_eval {S : Type} (f : S → K[X]) (P : MvPolynomial S K) (z : K) :
    (MvPolynomial.aeval f P).eval z = MvPolynomial.eval (fun s => (f s).eval z) P := by
  induction P using MvPolynomial.induction_on <;> simp_all
lemma floor_iii [Nonempty H] {a b F F' eX eY : ℕ} (h : G.Cond a b F eX eY) (le : F' ≤ F) :
    Fintype.card H + G.dQ + F' / (b + 1 - min eX (F' / (a + 1 - eY - G.dQ)) - G.k) ≤ a := by
  obtain ⟨d1, -, d3, d4⟩ := dims (G := G)
  obtain ⟨a1, a2, -⟩ := GridLocatorCount.arith a b G.k G.dQ eX eY F d4 d1 h.1 h.2.1
  have iii := h.2.2
  set m := min eX (F' / (a + 1 - eY - G.dQ))
  have m1 : m ≤ eX := min_le_left _ _
  have le' : (F' : ℝ) ≤ F := by exact_mod_cast le
  have ca : ((a + 1 - eY - G.dQ : ℕ) : ℝ) = a - eY - G.dQ + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have pa : (0 : ℝ) ≤ a - eY - G.dQ + 1 := ca ▸ Nat.cast_nonneg _
  have m2 : (m : ℝ) ≤ min (eX : ℝ) (F / (a - eY - G.dQ + 1)) := le_min (by exact_mod_cast m1)
    ((Nat.cast_le.2 (min_le_right _ _)).trans (Nat.cast_div_le.trans (by rw [ca]; gcongr)))
  have cb : ((b + 1 - m - G.k : ℕ) : ℝ) = b - m - G.k + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have a1' : (G.k : ℝ) + eX ≤ b := by exact_mod_cast a1
  have := min_le_left (eX : ℝ) (F / (a - eY - G.dQ + 1))
  have : ((F' / (b + 1 - m - G.k) : ℕ) : ℝ) ≤ F / (b - min (eX : ℝ) (F / (a - eY - G.dQ + 1)) - G.k + 1) :=
    Nat.cast_div_le.trans (by rw [cb]; gcongr; linarith)
  rw [d3]
  exact_mod_cast (by rw [Nat.cast_add]; linarith : ((G.dP + F' / (b + 1 - m - G.k) : ℕ) : ℝ) ≤ a)

open Classical in
/-- **Lemma E3.** Rows N and columns S with at most F failing crossings; L any k columns of S with fewest failures. -/
theorem grid_lemma [Finite K] [Nonempty H] (N : Finset (Fin G.nY)) (S L : Finset (Fin G.nX)) (hL : L ⊆ S) (hk : L.card = G.k)
    (least : ∀ c ∈ L, ∀ c' ∈ S, c' ∉ L → T.fails N c ≤ T.fails N c') {F eX eY : ℕ} (h : G.Cond N.card S.card F eX eY)
    (hF : ∑ c ∈ S, T.fails N c ≤ F) : G.Witness (T.extract L) := by
  intro l p hp
  obtain ⟨d1, d2, d3, d4⟩ := dims (G := G)
  have k0k : G.k0 ≤ G.k := (Nat.le_add_right _ _).trans G.hk
  haveI := Module.Finite.of_basis G.β
  obtain ⟨e⟩ : Nonempty (U ≃ (K ≃ₐ[B] K)) := Fintype.card_eq.1 (by
    rw [← Nat.card_eq_fintype_card (α := K ≃ₐ[B] K), IsGalois.card_aut_eq_finrank, Module.finrank_eq_card_basis G.β])
  have ih : Function.Injective G.h := fun a b e => Sum.inl_injective (G.inj_p (a₁ := .inl a) (a₂ := .inl b) e)
  have fc : ∀ c, (univ.filter fun r : N => ¬ T.Pass r c).card = T.fails N c := fun c => by
    rw [Table.fails, ← card_map (Function.Embedding.subtype _)]
    congr 1; ext r; simp [and_comm]
  have up : ∀ (f : Fin G.k0 × U → K) (g : Fin G.k × U → K),
      ∑ v : Fin G.k × U, (if h : v.1.val < G.k0 then f (⟨_, h⟩, v.2) else 0) * g v = ∑ v, f v * g (v.1.castLE k0k, v.2) := fun f g => by
    symm
    refine sum_of_injOn (fun v => (v.1.castLE k0k, v.2)) (fun a _ b _ e => ?_) (fun _ _ => mem_univ _) (fun v _ n => ?_) fun v _ => by simp
    · simp only [Prod.mk.injEq, Fin.castLE_inj] at e; exact Prod.ext e.1 e.2
    · rw [dif_neg fun c => n ⟨(⟨_, c⟩, v.2), mem_coe.2 (mem_univ _), rfl⟩, zero_mul]
  have key := GridDivision.scheme_end_to_end (R := N) (Cl := S) G.β (fun u => (e u : K →ₐ[B] K))
    (fun a b c => e.injective (AlgEquiv.ext fun z => DFunLike.congr_fun c z))
    G.k G.k0 (G.k0 + G.tc - 1) G.dQ (Fintype.card H + G.tr - 1) eX eY d4 d1 d2 (by have := G.hk; omega)
    (fun c => G.x c) (fun r => G.y r) G.h (G.inj_x.comp Subtype.val_injective) (G.inj_y.comp Subtype.val_injective) ih
    (fun r l => G.y_ne r l) G.lam lam_deg (· ∈ G.claimed)
    (fun p v => if h : v.1.val < G.k0 then G.out p (⟨_, h⟩, v.2) else 0)
    (fun p z w => MvPolynomial.eval (Sum.elim (fun v => w (v.1.castLE k0k, v.2)) fun b => (G.pubY b).eval z) (G.Φ p))
    (fun p _ Ws dW => ⟨MvPolynomial.aeval (Sum.elim (fun v => Ws (v.1.castLE k0k, v.2)) G.pubY) (G.Φ p),
      degree_le_natDegree.trans_lt (by
        rw [d3]
        exact_mod_cast Nat.lt_succ_of_le (MvPolynomial.aeval_natDegree_le _ (G.deg p) _ (by rintro (v | b); exacts [dW _, pubY_deg b]))),
      fun z => by rw [aeval_eval]; congr 2; funext s; cases s <;> rfl⟩)
    G.o (fun i => by have := G.ho i; have := G.htc; omega) G.M G.c (fun l => by have := G.c_deg l; omega)
    (fun r v => if v.1.val < G.k0 + G.tc then T.W r v.1 v.2 else 0) (fun r => T.rowV r) (fun r => T.rowΨ r)
    (fun ρ c => T.Uc c ρ) (fun c => T.colV c) (fun c => T.colΨ c)
    (fun r => ⟨mkV_deg _ _, fun p hp => by
      rw [up, Table.rowV, mkV_coeff _ _ hp]
      exact sum_congr rfl fun v _ => by rw [if_pos (by have := v.1.isLt; simp only [Fin.val_castLE]; omega)]; rfl⟩)
    (fun r => ⟨natDegree_sum_le_of_forall_le _ _ fun p m => (natDegree_monomial_le _).trans (by have := mem_range.1 m; omega),
      fun p hp => by
        simp only [Table.rowΨ, finset_sum_coeff, coeff_monomial]
        rw [sum_ite_eq', if_pos (mem_range.2 ((G.claimed_lt p hp).trans_le k0k)), if_pos hp]
        congr 3; funext v
        rw [if_pos (by have := v.1.isLt; simp only [Fin.val_castLE]; omega)]; rfl⟩)
    (fun c => by simpa [Table.colV] using natDegree_le_iff_degree_le.2 (Lagrange.degree_interpolate_le (s := univ) (T.V c) G.inj_p.injOn))
    (fun c => ⟨by
      simpa [Table.colΨ] using natDegree_le_iff_degree_le.2 (Lagrange.degree_interpolate_le (s := univ) (Sum.elim (T.colI c) (T.Ψ c)) G.inj_q.injOn),
      fun l => Lagrange.eval_interpolate_at_node (i := Sum.inl l) _ G.inj_q.injOn (mem_univ _)⟩)
    (fun r c => ¬ T.Pass r c) (fun r c f => by
      obtain ⟨t1, t2⟩ := not_not.1 f
      refine ⟨fun j => ?_, t2⟩
      have := congrArg (Algebra.TensorProduct.productMap (e j : K →ₐ[B] K) (AlgHom.id B K)) t1
      simp only [map_sum, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply] at this
      rw [← this, Fin.sum_univ_eq_sum_range
        (fun p => ∑ u, (e j : K →ₐ[B] K) (G.x c ^ p * G.β u) * if p < G.k0 + G.tc then T.W r p u else 0)]
      symm
      refine (sum_congr rfl fun p m => ?_).trans (sum_subset (range_mono G.hk) fun p _ n => ?_)
      · simp only [if_pos (mem_range.1 m)]
      · simp only [if_neg (mt mem_range.2 n), mul_zero, sum_const_zero])
    (∑ c ∈ S, T.fails N c) (by rw [← sum_coe_sort]; exact sum_congr rfl fun c _ => by convert (fc c).symm)
    (hF.trans_lt h.1) (by simpa only [Fintype.card_coe] using h.2.1) (by simpa only [Fintype.card_coe] using floor_iii h hF)
    (L.subtype (· ∈ S)) (by rw [card_subtype, filter_true_of_mem hL, hk])
    (fun c m c' n => by convert least c (mem_subtype.1 m) c' c'.2 (mt mem_subtype.2 n) using 1 <;> convert fc _)
    (fun ρ p u => T.bits L ρ p u) (fun ρ c m => by
      have d := Lagrange.degree_interpolate_lt (s := L) (fun c => T.Uc c ρ) G.inj_x.injOn
      rw [← Lagrange.eval_interpolate_at_node (fun c => T.Uc c ρ) G.inj_x.injOn (mem_subtype.1 m),
        eval_eq_sum_range' (n := G.k) (by
          rw [hk] at d
          rcases eq_or_ne (Lagrange.interpolate L G.x fun c => T.Uc c ρ) 0 with z | z
          · rw [z, natDegree_zero]; omega
          · exact (natDegree_lt_iff_degree_lt z).2 d), ← Fin.sum_univ_eq_sum_range]
      simp only [Table.bits, Module.Basis.sum_repr])
    (fun l v => algebraMap B K (T.bits L (.inl l) v.1 v.2)) (fun l v => (lam_lane (fun ρ => T.bits L ρ v.1 v.2) l).symm) l p (G.claimed_lt p hp) hp
  simpa only [up, pubY_lane, Table.extract, Fin.val_castLE] using key

lemma Table.best_exists (h : G.k ≤ G.nX) (N : Finset (Fin G.nY)) : ∃ L, T.Best N L := by
  suffices ∀ n ≤ G.nX, ∃ S : Finset (Fin G.nX), S.card = n ∧ ∀ r ∈ S, ∀ r' ∉ S, T.fails N r ≤ T.fails N r' from this _ h
  intro n hn
  induction n with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨S, c, l⟩ := ih (by omega)
    obtain ⟨a, m, k⟩ := exists_min_image Sᶜ (T.fails N) (card_pos.1 (by rw [card_compl, Fintype.card_fin]; omega))
    refine ⟨insert a S, by rw [card_insert_of_notMem (mem_compl.1 m), c], fun r hr r' hr' => ?_⟩
    have n' : r' ∉ S := fun z => hr' (mem_insert_of_mem z)
    rcases mem_insert.1 hr with rfl | hr
    exacts [k _ (mem_compl.2 n'), l r hr r' n']

lemma subgrad {f : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ f) (hm : Monotone f) :
    ∃ s : ℝ → ℝ, (∀ t u, f t + s t * (u - t) ≤ f u) ∧ ∀ t, 0 ≤ s t := by
  have lb : ∀ t, ∀ z ∈ (fun u => (f u - f t) / (u - t)) '' Set.Ioi t, (0 : ℝ) ≤ z := by
    rintro t _ ⟨u, hu, rfl⟩
    exact div_nonneg (sub_nonneg.2 (hm hu.le)) (sub_nonneg.2 hu.le)
  refine ⟨fun t => sInf ((fun u => (f u - f t) / (u - t)) '' Set.Ioi t), fun t u => ?_, fun t => Real.sInf_nonneg (lb t)⟩
  rcases lt_trichotomy u t with l | rfl | l
  · have : (f t - f u) / (t - u) ≤ sInf ((fun u => (f u - f t) / (u - t)) '' Set.Ioi t) :=
      le_csInf (Set.nonempty_Ioi.image _) (by rintro _ ⟨v, hv, rfl⟩; exact hc.slope_mono_adjacent trivial trivial l hv)
    rw [div_le_iff₀ (sub_pos.2 l)] at this; linarith
  · simp
  · have := csInf_le ⟨0, lb t⟩ ⟨u, l, rfl⟩
    rw [le_div_iff₀ (sub_pos.2 l)] at this; linarith

open Classical in
lemma pr_sum {R : Type*} [Fintype R] {n : ℕ} (hn : 0 < n) (fail : R → Fin n → Prop) (X : Finset R → Prop) (tr i : ℕ) : ∀ N : Finset R,
    ∑ cs : Fin i → Fin n, (if ∀ j, X (N.filter fun r => ∀ a < j, ¬ fail r (cs a)) then
      (((N.filter fun r => ∀ a, ¬ fail r (cs a)).card : ℝ) / Fintype.card R) ^ tr else 0) = n ^ i * GridLocatorCount.pr fail X tr i N := by
  induction i with
  | zero => intro N; simp [GridLocatorCount.pr]
  | succ i ih =>
    intro N
    rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type, GridLocatorCount.pr]
    have e : ∀ (c : Fin n) (cs : Fin i → Fin n),
        (∀ j : Fin (i+1), X (N.filter fun r => ∀ a < j, ¬ fail r ((Fin.cons c cs : Fin (i+1) → Fin n) a))) ↔
          X N ∧ ∀ j : Fin i, X ((N.filter fun r => ¬ fail r c).filter fun r => ∀ a < j, ¬ fail r (cs a)) := fun c cs => by
      rw [Fin.forall_fin_succ]
      refine and_congr (by simp) (forall_congr' fun j => iff_of_eq (congrArg X ?_))
      ext r; simp [Fin.forall_fin_succ, and_assoc]
    have e' : ∀ (c : Fin n) (cs : Fin i → Fin n), (N.filter fun r => ∀ a, ¬ fail r ((Fin.cons c cs : Fin (i+1) → Fin n) a)) =
        (N.filter fun r => ¬ fail r c).filter fun r => ∀ a, ¬ fail r (cs a) := fun c cs => by
      ext r; simp [Fin.forall_fin_succ, and_assoc]
    split_ifs with hX
    · rw [pow_succ, mul_assoc, mul_div_cancel₀ _ (by positivity), mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [← ih]
      refine sum_congr rfl fun cs _ => ?_
      exact if_congr ((e c cs).trans (and_iff_right hX)) (by rw [← e']; rfl) rfl
    · rw [mul_zero]
      exact sum_eq_zero fun c _ => sum_eq_zero fun cs _ => if_neg fun h => hX ((e c cs).1 h).1

variable (G) in
/-- The data of the recursion: g, the functions V i and their convex nondecreasing majorants Vc i. -/
structure Recursion (g V : ℕ → ℕ → ℝ) (Vc : ℕ → ℝ → ℝ) : Prop where
  /-- the first b values of g a sum to at most the largest S(a, b'') with b'' ≤ b -/
  pre : ∀ a ≤ G.nY, ∀ b ≤ G.nX, ∑ i ∈ range b, g a i ≤ 0 ∨
    ∃ b'' ≤ b, ∃ F eX eY, G.Cond a b'' F eX eY ∧ ∑ i ∈ range b, g a i ≤ F + 1
  zero : ∀ a ≤ G.nY, ((a : ℝ) / G.nY) ^ G.tr ≤ V 0 a
  step : ∀ i, ∀ a ≤ G.nY, (∑ b ∈ range G.nX, Vc i (a - g a b)) / G.nX ≤ V (i+1) a
  nonneg : ∀ i t, 0 ≤ Vc i t
  convex : ∀ i, ConvexOn ℝ Set.univ (Vc i)
  mono : ∀ i, Monotone (Vc i)
  major : ∀ i, ∀ a ≤ G.nY, V i a ≤ Vc i a

variable (G) in
/-- a challenge: t_c columns and t_r rows -/
abbrev Chal := (Fin G.tc → Fin G.nX) × (Fin G.tr → Fin G.nY)
def Table.Accept (ω : G.Chal) : Prop := ∀ a b, T.Pass (ω.2 b) (ω.1 a)
open Classical in
/-- the rows that pass with the first j challenge columns -/
noncomputable def Table.rows (ω : G.Chal) (j : Fin G.tc) : Finset (Fin G.nY) := univ.filter fun r => ∀ a < j, T.Pass r (ω.1 a)

open Classical in
/-- **Theorem E.** sel is the extractor's rule for choosing k columns with fewest failures. -/
theorem soundness [Finite K] [Nonempty H] (sel : Finset (Fin G.nY) → Finset (Fin G.nX)) (hsel : ∀ N, T.Best N (sel N))
    {g V : ℕ → ℕ → ℝ} {Vc : ℕ → ℝ → ℝ} (h : G.Recursion g V Vc) :
    ((univ.filter fun ω : G.Chal => T.Accept ω ∧ ∀ j, ¬ G.Witness (T.extract (sel (T.rows ω j)))).card : ℝ) / Fintype.card G.Chal
      ≤ V G.tc G.nY := by
  obtain ⟨d1, -, -, d4⟩ := dims (G := G)
  have n0 : 0 < G.nX := by have := card_le_univ (sel ∅); rw [(hsel _).1, Fintype.card_fin] at this; omega
  choose s s1 s0 using fun i => subgrad (h.convex i) (h.mono i)
  have cY : ∀ N : Finset (Fin G.nY), N.card ≤ G.nY := fun N => card_finset_fin_le N
  have key := GridLocatorCount.recursion_bound (fun r c => ¬ T.Pass r c) (fun N => ¬ G.Witness (T.extract (sel N))) G.tr g
    (fun N hN S => by
      rcases h.pre _ (cY N) _ (card_finset_fin_le S) with z | ⟨b, hb, F, eX, eY, co, le⟩
      · exact z.trans (by positivity)
      refine le.trans ?_
      obtain ⟨S1, s1, c1⟩ := exists_subset_card_eq hb
      obtain ⟨S2, l2, c2, f2⟩ := GridLocatorCount.exchange (T.fails N) (sel N) (hsel N).2 _ S1 rfl (by
        have := (GridLocatorCount.arith _ _ _ _ _ _ _ d4 d1 co.1 co.2.1).1
        rw [(hsel N).1]; omega)
      have : F + 1 ≤ ∑ c ∈ S, T.fails N c := by
        by_contra n
        exact hN (grid_lemma T N S2 _ l2 (hsel N).1 (fun c m c' _ n => (hsel N).2 c m c' n) (by rwa [c2, c1])
          (f2.trans ((sum_le_sum_of_subset s1).trans (by omega))))
      have : ((F + 1 : ℕ) : ℝ) ≤ (∑ c ∈ S, T.fails N c : ℕ) := Nat.cast_le.2 this
      push_cast at this
      simp only [Table.fails] at this
      convert this)
    (fun i a => if a ≤ G.nY then V i a else 0) Vc s (fun a ha => by rw [Fintype.card_fin] at *; rw [if_pos ha]; exact h.zero a ha)
    (fun i a => by
      split_ifs with ha
      · cases i with
        | zero => exact le_trans (by positivity) (h.zero a ha)
        | succ i => exact le_trans (div_nonneg (sum_nonneg fun _ _ => h.nonneg _ _) (by positivity)) (h.step i a ha)
      · rfl)
    (fun i a ha => by rw [Fintype.card_fin] at ha; rw [if_pos ha]; exact h.major i a ha) s1 s0
    (fun i a ha => by rw [Fintype.card_fin] at ha; rw [if_pos ha]; exact h.step i a ha) G.tc univ
  rw [card_univ, Fintype.card_fin, if_pos le_rfl] at key
  refine le_trans (le_of_eq ?_) key
  have ps := pr_sum n0 (fun r c => ¬ T.Pass r c) (fun N => ¬ G.Witness (T.extract (sel N))) G.tr G.tc univ
  rw [← mul_right_inj' (a := (G.nX : ℝ) ^ G.tc) (by positivity), ← ps, card_filter, Fintype.sum_prod_type]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [mul_div_assoc', mul_div_mul_left _ _ (by positivity), sum_div]
  refine sum_congr rfl fun cs _ => ?_
  simp only [not_not]
  split_ifs with c
  · rw [div_pow, ← Nat.cast_pow (card _), ← Fintype.card_piFinset_const, ← sum_filter, sum_const, nsmul_one]
    congr 3; ext rs
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun z b a => z.1 a b, fun z => ⟨fun a b => z b a, fun j => by unfold Table.rows; convert c j⟩⟩
  · rw [sum_eq_zero fun rs _ => if_neg fun z => c fun j => by have := z.2 j; unfold Table.rows at this; convert this, zero_div]

open Classical in
/-- A false statement is accepted on a set of challenges of density at most V. -/
theorem soundness_false [Finite K] [Nonempty H] (hX : G.k ≤ G.nX) (no : ∀ w, ¬ G.Witness w)
    {g V : ℕ → ℕ → ℝ} {Vc : ℕ → ℝ → ℝ} (h : G.Recursion g V Vc) :
    ((univ.filter T.Accept).card : ℝ) / Fintype.card G.Chal ≤ V G.tc G.nY := by
  choose sel hsel using T.best_exists hX
  simpa only [no, not_false_iff, implies_true, and_true] using soundness T sel hsel h

section honest
variable (G) (b : G.Str → ℕ → U → B) (τ : ℕ → K[X]) (m : ℕ → Fin G.dQ → K)
noncomputable def wire (p : ℕ) (u : U) : K[X] := ∑ ρ, C (algebraMap B K (b ρ p u)) * G.lam ρ
noncomputable def polyV (z : K) : K[X] := G.mkV (fun p u => (G.wire b p u).eval z) fun j => (τ j).eval z
noncomputable def arrive (l : H) : K[X] := ∑ i, X ^ G.o i * ∑ l', C (G.M i l l') * G.polyV b τ (G.h l') + G.c l
/-- the coefficient of X^p in Ψ -/
noncomputable def gate (p : ℕ) : K[X] :=
  if p ∈ G.claimed then MvPolynomial.aeval (Sum.elim (fun v => G.wire b v.1 v.2) G.pubY) (G.Φ p)
  else Lagrange.interpolate univ (Sum.elim G.h G.hq) (Sum.elim (fun l => (G.arrive b τ l).coeff p) (m p))
/-- The prover's table, for strings of bits b, masks τ, and values m of the θ_p on H'. -/
noncomputable def honest : G.Table where
  W r p u := (G.wire b p u).eval (G.y r)
  τ r j := (τ j).eval (G.y r)
  θ r p := (G.gate b τ m p).eval (G.y r)
  Uc c ρ := ∑ p ∈ range (G.k0 + G.tc), G.x c ^ p * ∑ u, b ρ p u • G.β u
  V c z := (G.polyV b τ (Sum.elim G.h G.hp z)).eval (G.x c)
  Ψ c z := ∑ p ∈ range G.k, G.x c ^ p * (G.gate b τ m p).eval (G.hq z)

/-- **Lemma E1.** In an honest table every crossing passes. -/
theorem complete [Nonempty H] (hτ : ∀ j, (τ j).natDegree ≤ Fintype.card H + G.tr - 1)
    (hw : G.Witness fun l v => b (.inl l) v.1 v.2) (r c) : (G.honest b τ m).Pass r c := by
  obtain ⟨d1, d2, d3, d4⟩ := dims (G := G)
  have h0 : 0 < Fintype.card H := Fintype.card_pos
  have dg : ∀ (f : K[X]) (n : ℕ), f.natDegree < n → f.degree < n := fun f n h2 =>
    degree_le_natDegree.trans_lt (by exact_mod_cast h2)
  have dW : ∀ p u, (G.wire b p u).natDegree ≤ Fintype.card H + G.tr - 1 := fun p u =>
    natDegree_sum_le_of_forall_le _ _ fun ρ _ => (natDegree_C_mul_le _ _).trans (lam_deg ρ)
  have eW : ∀ p u z, (G.wire b p u).eval z = ∑ ρ, b ρ p u • (G.lam ρ).eval z := fun p u z => by
    simp only [wire, eval_finset_sum, eval_mul, eval_C, Algebra.smul_def]
  have cV : ∀ z, ((G.honest b τ m).colV c).eval z = (G.polyV b τ z).eval (G.x c) := by
    set f : K[X] := ∑ p ∈ range G.k0, C (G.x c ^ p) * ∑ v : Fin G.k0 × U, C (G.out p v) * G.wire b v.1 v.2 +
      ∑ j ∈ range G.tc, C (G.x c ^ (G.k0 + j)) * τ j with hf
    have ef : ∀ z, f.eval z = (G.polyV b τ z).eval (G.x c) := fun z => by
      simp only [hf, polyV, mkV, eval_add, eval_finset_sum, eval_mul, eval_C, eval_monomial, mul_comm]
    have df : f.natDegree ≤ Fintype.card H + G.tr - 1 := natDegree_add_le_of_degree_le
      (natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_le _ _).trans
        (natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_le _ _).trans (dW _ _)))
      (natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_le _ _).trans (hτ _))
    intro z
    have := G.htr
    rw [← ef, Table.colV, ← Lagrange.eq_interpolate_of_eval_eq (s := univ) (f := f) ((G.honest b τ m).V c) G.inj_p.injOn
      (dg _ _ (by rw [card_univ, Fintype.card_sum, Fintype.card_fin]; omega)) fun i _ => ef _]
  have gl : ∀ p l, (G.gate b τ m p).eval (G.h l) = (G.arrive b τ l).coeff p := fun p l => by
    rw [gate]; split_ifs with hp
    · have := hw l p hp
      have hp' := G.claimed_lt p hp
      simp only [arrive, coeff_add, finset_sum_coeff, coeff_X_pow_mul', coeff_C_mul, polyV,
        fun i W t => mkV_coeff (G := G) W t (p := p - G.o i) (by omega), eW, fun p u => lam_lane (fun ρ => b ρ p u)]
      rw [← this, aeval_eval]; congr 2; funext s
      rcases s with v | s
      · exact (eW _ _ _).trans (lam_lane (fun ρ => b ρ v.1 v.2) l)
      · exact pubY_lane _ _
    · exact Lagrange.eval_interpolate_at_node (i := Sum.inl l) _ G.inj_q.injOn (mem_univ _)
  have gd : ∀ p, (G.gate b τ m p).natDegree ≤ G.dP - 1 := fun p => by
    rw [gate]; split_ifs
    · rw [dP, Nat.add_sub_cancel]
      exact MvPolynomial.aeval_natDegree_le _ (G.deg p) _ (by rintro (v | b); exacts [dW _ _, pubY_deg b])
    · have := natDegree_le_iff_degree_le.2 (Lagrange.degree_interpolate_le (s := univ)
        (Sum.elim (fun l => (G.arrive b τ l).coeff p) (m p)) G.inj_q.injOn)
      rw [card_univ, Fintype.card_sum, Fintype.card_fin] at this
      exact this.trans (Nat.sub_le_sub_right d3.le 1)
  have ad : ∀ l, (G.arrive b τ l).natDegree < G.k := fun l => by
    have := G.c_deg l; have := G.hk
    refine (natDegree_add_le_of_degree_le (n := G.k - 1) (natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans
      ((add_le_add (natDegree_X_pow_le _) (natDegree_sum_le_of_forall_le _ _ fun _ _ =>
        (natDegree_C_mul_le _ _).trans (mkV_deg _ _))).trans ?_)) (by omega)).trans_lt (by omega)
    have := G.ho i; have := G.htc; omega
  refine ⟨?_, (cV _).symm, ?_⟩
  · simp only [honest, eW, TensorProduct.tmul_sum, TensorProduct.sum_tmul, mul_sum, mul_smul_comm, TensorProduct.smul_tmul]
    rw [sum_comm (s := univ)]
    exact sum_congr rfl fun p _ => sum_comm
  · set f : K[X] := ∑ p ∈ range G.k, C (G.x c ^ p) * G.gate b τ m p with hf
    have ef : ∀ z, f.eval z = ∑ p ∈ range G.k, G.x c ^ p * (G.gate b τ m p).eval z := fun z => by
      simp only [hf, eval_finset_sum, eval_mul, eval_C]
    have df : f.natDegree ≤ G.dP - 1 := natDegree_sum_le_of_forall_le _ _ fun _ _ => (natDegree_C_mul_le _ _).trans (gd _)
    rw [Table.colΨ, ← Lagrange.eq_interpolate_of_eval_eq (s := univ) (f := f) _ G.inj_q.injOn
      (dg _ _ (by rw [card_univ, Fintype.card_sum, Fintype.card_fin]; change _ < _ + G.dQ; omega)) fun i _ => ?_, ef]
    · simp only [Table.rowΨ, eval_finset_sum, eval_monomial]
      refine sum_congr rfl fun p _ => ?_
      rw [mul_comm]; congr 1
      split_ifs with hp
      · rw [gate, if_pos hp, aeval_eval]; congr 2; funext s; cases s <;> rfl
      · rfl
    · rcases i with l | z
      · simp only [Sum.elim_inl, ef, gl, Table.colI, cV]
        rw [sum_congr rfl fun p _ => mul_comm _ _, ← eval_eq_sum_range' (ad l)]
        simp only [arrive, eval_add, eval_finset_sum, eval_mul, eval_pow, eval_X, eval_C]
      · exact ef _
/-- So an honest table is accepted at every challenge. -/
theorem complete_accept [Nonempty H] (hτ : ∀ j, (τ j).natDegree ≤ Fintype.card H + G.tr - 1)
    (hw : G.Witness fun l v => b (.inl l) v.1 v.2) (ω : G.Chal) : (G.honest b τ m).Accept ω :=
  fun _ _ => G.complete b τ m hτ hw _ _
end honest
end Grid

section shape
abbrev K16 := GaloisField 2 16
noncomputable def pt (i : ℕ) : K16 :=
  if h : i < 2 ^ 16 then (Finite.equivFinOfCardEq (GaloisField.card 2 16 (by norm_num))).symm ⟨i, h⟩ else 0
lemma pt_inj {i j : ℕ} (hi : i < 2 ^ 16) (hj : j < 2 ^ 16) (e : pt i = pt j) : i = j := by
  simpa only [pt, dif_pos hi, dif_pos hj, EmbeddingLike.apply_eq_iff_eq, Fin.mk.injEq] using e
lemma pt_sum {n : ℕ} (hn : n ≤ 1000) : Function.Injective (Sum.elim (fun l : Fin 74 => pt l) fun z : Fin n => pt (74 + z)) := by
  rintro (a | a) (b | b) e <;> have := pt_inj (by omega) (by omega) e
  exacts [congrArg _ (Fin.ext this), by omega, by omega, congrArg _ (Fin.ext (by omega))]
/-- The shape with 74 lanes, cubic gates, k = 557, 17 of 64,512 rows and 29 of 32,768 columns over GF(2^16),
for the relation P = 1 at position 0 of every lane. -/
noncomputable def shape (P : MvPolynomial ((Fin 528 × Fin 16) ⊕ Empty) K16) (hP : P.totalDegree ≤ 3) :
    Grid K16 (Fin 16) (Fin 74) Unit Empty where
  β := Module.finBasisOfFinrankEq _ _ (GaloisField.finrank 2 (by norm_num))
  D := 3; tr := 17; tc := 29; k0 := 528; k := 557; nX := 32768; nY := 64512
  hD := by norm_num
  htr := by norm_num
  htc := by norm_num
  hk0 := by norm_num
  hk := by norm_num
  h l := pt l
  hp z := pt (74 + z)
  hq z := pt (74 + z)
  inj_p := pt_sum (by norm_num)
  inj_q := pt_sum (by simp)
  x c := pt (1 + c)
  y r := pt (74 + r)
  inj_x a b e := Fin.ext (by have := pt_inj (by omega) (by omega) e; omega)
  inj_y a b e := Fin.ext (by have := pt_inj (by omega) (by omega) e; omega)
  y_ne r l e := by have := pt_inj (by omega) (by omega) e; omega
  claimed := {0}
  claimed_lt := by simp
  Φ _ := P
  deg _ := hP
  out := 0
  o _ := 0
  ho := by simp
  M := 0
  pub _ := Empty.elim
  c _ := 1
  c_deg := by simp
open MvPolynomial in
lemma deg1 : (X (.inl (0, 0)) : MvPolynomial ((Fin 528 × Fin 16) ⊕ Empty) K16).totalDegree ≤ 3 := by simp
open MvPolynomial in
lemma deg2 : (X (.inl (0, 0)) ^ 2 + X (.inl (0, 0)) : MvPolynomial ((Fin 528 × Fin 16) ⊕ Empty) K16).totalDegree ≤ 3 :=
  (totalDegree_add _ _).trans (max_le (by simp) deg1)
/-- The statement w = 1 has a witness. -/
theorem shape_true : (shape _ deg1).Witness 1 := by
  intro l p hp; obtain rfl := mem_singleton.1 hp
  simp only [shape, Pi.zero_apply, zero_mul, sum_const_zero, ite_self, coeff_one_zero, zero_add]
  exact (MvPolynomial.eval_X _).trans (map_one (algebraMap B K16))
/-- The statement w² + w = 1 has none, since the wires are bits. -/
theorem shape_false (w) : ¬ (shape _ deg2).Witness w := fun h => by
  have := h 0 0 (mem_singleton_self _)
  have e : ∀ z : B, z ^ 2 + z = 0 := by decide
  simp only [shape, Pi.zero_apply, zero_mul, sum_const_zero, ite_self, coeff_one_zero, zero_add] at this
  have key : ∀ f : Fin 528 × Fin 16 → B, MvPolynomial.eval (Sum.elim (fun v => algebraMap B K16 (f v)) Empty.elim)
      (MvPolynomial.X (.inl (0, 0)) ^ 2 + MvPolynomial.X (.inl (0, 0))) = 0 := fun f => by
    simp only [map_add, map_pow, MvPolynomial.eval_X, Sum.elim_inl]
    rw [← map_pow, ← map_add, e, map_zero]
  exact zero_ne_one ((key (w 0)).symm.trans this)
/-- The recursion has a solution with a value below 1 at this shape: one use of Lemma E3, on all rows and half the columns. -/
theorem shape_recursion (P hP) : ∃ g V Vc, (shape P hP).Recursion g V Vc ∧ V 29 64512 < 0.51 := by
  set Vc : ℝ → ℝ := fun t => (max t 0 / 64512) ^ 17 with hVc
  have nn : ∀ t : ℝ, 0 ≤ max t 0 / 64512 := fun t => div_nonneg (le_max_right _ _) (by norm_num)
  have sp : ∀ (u v : ℝ) (n : ℕ), ∑ b ∈ range (16384 + n), (if b < 16384 then u else v) = 16384 * u + n * v := fun u v n => by
    rw [sum_range_add, sum_congr rfl fun b m => if_pos (mem_range.1 m), sum_congr rfl fun b _ => if_neg (by omega)]; simp
  refine ⟨fun a b => if a = 64512 then (if b < 16384 then 0 else 14000) else 0,
    fun i a => if a = 64512 ∧ i ≠ 0 then 0.509 else Vc a, fun _ => Vc, ⟨fun a _ b hb => ?_, fun a _ => ?_, fun i a _ => ?_,
      fun _ t => pow_nonneg (nn t) _, fun _ => ?_, fun _ s t h => ?_, fun i a _ => ?_⟩, by norm_num⟩
  · by_cases ha : a = 64512
    swap; · simp [ha]
    rcases le_total b 16384 with l | l
    · exact .inl (sum_nonpos fun i m => by rw [if_pos ha, if_pos ((mem_range.1 m).trans_le l)])
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l
    refine .inr ⟨16384, l, 240000000, 7800, 31000, ?_, ?_⟩
    · subst ha; simp only [Grid.Cond, Grid.dQ, Grid.dP, shape, Fintype.card_fin]; norm_num
    · simp only [if_pos ha, sp]
      have : (n : ℝ) ≤ 16384 := by exact_mod_cast (by change _ ≤ 32768 at hb; omega : n ≤ 16384)
      push_cast; linarith
  · simp [hVc, shape]
  · change (∑ b ∈ range (16384 + 16384), _) / ((32768 : ℕ) : ℝ) ≤ _
    by_cases ha : a = 64512
    · simp only [ha, if_true, apply_ite (fun z : ℝ => Vc (((64512 : ℕ) : ℝ) - z)), sp, true_and, ne_eq, Nat.succ_ne_zero, not_false_iff]
      simp only [hVc]; norm_num
    · simp only [ha, if_false, false_and, sub_zero, sum_const, card_range, nsmul_eq_mul]
      push_cast; linarith
  · have c : ConvexOn ℝ Set.univ fun t : ℝ => max t 0 / 64512 := by
      simp only [div_eq_inv_mul]
      exact ((convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)).smul (c := (64512 : ℝ)⁻¹) (by norm_num)
    exact c.pow (fun t _ => nn t) 17
  · exact pow_le_pow_left₀ (nn s) (by gcongr) _
  · split_ifs with c
    · rw [c.1]; simp only [hVc]; norm_num
    · rfl
end shape
end GridTest
#print axioms GridTest.Grid.grid_lemma
#print axioms GridTest.Grid.soundness
#print axioms GridTest.Grid.soundness_false
#print axioms GridTest.Grid.complete_accept
#print axioms GridTest.shape_true
#print axioms GridTest.shape_false
#print axioms GridTest.shape_recursion
