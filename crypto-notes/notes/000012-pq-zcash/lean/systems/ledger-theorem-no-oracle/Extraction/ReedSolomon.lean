import MainLines.Model
/-! The Reed–Solomon IOP has column knowledge. The IOP is built as an instance of IOP. -/
open Finset BigOperators Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems

/-- The data and hypotheses of the Reed–Solomon IOP. Columns are maps Row → F; a witness is given by its rows. -/
structure RS (F Row Inst Chal : Type) [Field F] [Fintype Row] [Fintype Chal] where
  ℓ : ℕ
  z : ℕ → F
  z_inj : Set.InjOn z (range ℓ)
  (k k' a : ℕ)
  hk : k ≤ k'
  ha : k' ≤ a
  law : ℕ → Law Chal
  coef : Chal → Row → F
  Ψ : Inst → Chal → F → (Row → F) → F
  test : Inst → Chal → F[X] → Prop
  pos : Chal → Finset ℕ
  pos_ne : ∀ ρ, (pos ρ).Nonempty
  pos_sub : ∀ ρ, pos ρ ⊆ range ℓ
  /-- Dec keeps any k (or more) of the fitting columns -/
  keep : Finset ℕ → Finset ℕ
  keep_spec : ∀ G, keep G ⊆ G ∧ (k ≤ #G → k ≤ #(keep G))
  /-- the rows encode a witness -/
  Enc : Inst → (Row → F[X]) → Prop
  /-- the polynomial Ψ(z, F(z)) -/
  comp : Inst → Chal → (Row → F[X]) → F[X]
  comp_spec : ∀ X ρ (P : Row → F[X]), (∀ j, (P j).degree < k) → (comp X ρ P).degree < k' ∧
    ∀ p ∈ range ℓ, (comp X ρ P).eval (z p) = Ψ X ρ (z p) fun j => (P j).eval (z p)
  ε : ℕ → ℝ
  ε0 : ∀ i, 0 ≤ ε i
  /-- mutual correlated agreement at threshold a -/
  mca : ∀ f : ℕ → Row → F, (law 0).P (fun ρ => ∃ A ⊆ range ℓ, a ≤ #A ∧
    (∃ g : F[X], g.degree < k ∧ ∀ p ∈ A, g.eval (z p) = ∑ j, coef ρ j * f p j) ∧
    ∃ j, ¬ ∃ g : F[X], g.degree < k ∧ ∀ p ∈ A, g.eval (z p) = f p j) ≤ ε 0
  test_err : ∀ X (P : Row → F[X]), (∀ j, (P j).degree < k) → ¬ Enc X P → (law 1).P (fun ρ => test X ρ (comp X ρ P)) ≤ ε 1
  /-- cov(a - 1) ≤ ε_3 -/
  cov : ∀ A ⊆ range ℓ, #A < a → (law 2).P (fun ρ => pos ρ ⊆ A) ≤ ε 2

namespace RS
variable {F Row Inst Chal : Type} [Field F] [Fintype Row] [Fintype Chal] (C : RS F Row Inst Chal)
/-- A column fits at p; e = (ρ_1, m_2) and e' = (ρ_2, m_3). -/
def Fits (X : Inst) (e e' : Chal × F[X]) (p : ℕ) (col : Row → F) : Prop :=
  e.2.eval (C.z p) = ∑ j, C.coef e.1 j * col j ∧ e'.2.eval (C.z p) = C.Ψ X e'.1 (C.z p) col
def V (X : Inst) : List (Chal × F[X]) → Chal → (ℕ → Row → F) → Prop
  | [e', e], ρ, f => e.2.degree < C.k ∧ e'.2.degree < C.k' ∧ C.test X e'.1 e'.2 ∧ ∀ p ∈ C.pos ρ, C.Fits X e e' p (f p)
  | _, _, _ => False
/-- A*: where m_2 agrees with the combination. -/
noncomputable def agree (f : ℕ → Row → F) (e : Chal × F[X]) : Finset ℕ :=
  {p ∈ range C.ℓ | e.2.eval (C.z p) = ∑ j, C.coef e.1 j * f p j}
def Rows (f : ℕ → Row → F) (A : Finset ℕ) (P : Row → F[X]) : Prop :=
  ∀ j, (P j).degree < C.k ∧ ∀ p ∈ A, (P j).eval (C.z p) = f p j
def B (X : Inst) (f : ℕ → Row → F) : List (Chal × F[X]) → Chal → Prop
  | [], ρ => ∃ A ⊆ range C.ℓ, C.a ≤ #A ∧
      (∃ g : F[X], g.degree < C.k ∧ ∀ p ∈ A, g.eval (C.z p) = ∑ j, C.coef ρ j * f p j) ∧
      ∃ j, ¬ ∃ g : F[X], g.degree < C.k ∧ ∀ p ∈ A, g.eval (C.z p) = f p j
  | [e], ρ => C.a ≤ #(C.agree f e) ∧ ∃ P, C.Rows f (C.agree f e) P ∧ ¬ C.Enc X P ∧ C.test X ρ (C.comp X ρ P)
  | _, _ => False
/-- Interpolate each row on known columns that fit. -/
noncomputable def Dec (X : Inst) : List (Chal × F[X]) → (ℕ → Option (Row → F)) → Row → F[X]
  | [e', e], g => fun j => Lagrange.interpolate (C.keep {p ∈ range C.ℓ | ∃ col, g p = some col ∧ C.Fits X e e' p col}) C.z
      fun p => (g p).elim 0 (· j)
  | _, _ => 0

theorem deg_lt {g : F[X]} {n m : ℕ} (h : g.degree < n) (hm : n ≤ m) : g.degree < m :=
  h.trans_le (by exact_mod_cast hm)

/-- The Reed–Solomon IOP as an instance of IOP. -/
noncomputable def iop : IOP Inst F[X] (Row → F) Chal (Row → F[X]) where
  last := 2
  ℓ := C.ℓ
  law := C.law
  pos := C.pos
  pos_ne := C.pos_ne
  pos_sub := C.pos_sub
  V := C.V
  V_local X c ρ f f' h := by
    rcases c with _ | ⟨e', _ | ⟨e, _ | _⟩⟩
    any_goals exact id
    exact fun v => ⟨v.1, v.2.1, v.2.2.1, fun p hp => h p hp ▸ v.2.2.2 p hp⟩
  R := C.Enc
  ε := C.ε
  ε0 := C.ε0
  B := C.B
  B_small X f c h := by
    rcases c with _ | ⟨e, _ | _⟩
    · exact C.mca f
    · by_cases ex : C.a ≤ #(C.agree f e) ∧ ∃ P, C.Rows f (C.agree f e) P ∧ ¬ C.Enc X P
      · obtain ⟨big, P0, r0, n0⟩ := ex
        refine (Law.P_mono _ ?_).trans (C.test_err X P0 (fun j => (r0 j).1) n0)
        rintro ρ ⟨-, P, r, -, t⟩
        have le := C.hk.trans (C.ha.trans big)
        rwa [show P0 = P from funext fun j => eq_of_degrees_lt_of_eval_index_eq _
          (C.z_inj.mono (coe_subset.mpr (filter_subset _ _))) (deg_lt (r0 j).1 le) (deg_lt (r j).1 le)
          fun p hp => ((r0 j).2 p hp).trans ((r j).2 p hp).symm]
      · refine (Law.P_mono _ ?_).trans ((Law.P_false _).trans_le (C.ε0 _))
        rintro ρ ⟨big, P, r, n, -⟩; exact ex ⟨big, P, r, n⟩
    · simp at h
  Dec := C.Dec
  CK X f c hl hg A hA h := by
    obtain ⟨e', e, rfl⟩ := List.length_eq_two.mp hl
    obtain ⟨nb2, nb1, -⟩ := hg
    obtain ⟨ρ, -, d2, d3, t, -⟩ : ∃ ρ, C.pos ρ ⊆ A ∧ C.V X [e', e] ρ f := by
      by_contra hn
      exact absurd ((Law.P_mono _ fun ρ h => hn ⟨ρ, h⟩).trans ((Law.P_false _).trans_le (C.ε0 2))) (not_le.mpr h)
    simp only [Dec]
    generalize hG : ({p ∈ range C.ℓ | ∃ col, (if p ∈ A then some (f p) else none) = some col ∧
      C.Fits X e e' p col} : Finset ℕ) = G
    have mem : ∀ p, p ∈ G ↔ p ∈ A ∧ C.Fits X e e' p (f p) := fun p => by
      rw [← hG, mem_filter]
      by_cases hp : p ∈ A
      · simp [hp, mem_range.mp (hA hp)]
      · simp [hp]
    have sub : G ⊆ range C.ℓ := fun p hp => hA ((mem p).mp hp).1
    have inj := C.z_inj.mono (coe_subset.mpr sub)
    have big : C.a ≤ #G := by
      by_contra hs
      refine absurd ((Law.P_mono _ ?_).trans (C.cov G sub (not_le.mp hs))) (not_le.mpr h)
      exact fun ρ v p hp => (mem p).mpr ⟨v.1 hp, v.2.2.2.2 p hp⟩
    have ag : G ⊆ C.agree f e := fun p hp => mem_filter.mpr ⟨sub hp, ((mem p).mp hp).2.1⟩
    have big' := big.trans (card_le_card ag)
    have : ∀ j, ∃ g : F[X], g.degree < C.k ∧ ∀ p ∈ C.agree f e, g.eval (C.z p) = f p j := fun j => by
      by_contra hn
      exact nb1 ⟨_, filter_subset _ _, big', ⟨e.2, d2, fun p hp => (mem_filter.mp hp).2⟩, j, hn⟩
    choose P hP using this
    obtain ⟨c1, c2⟩ := C.comp_spec X e'.1 P fun j => (hP j).1
    have e3 : e'.2 = C.comp X e'.1 P := eq_of_degrees_lt_of_eval_index_eq _ inj (deg_lt d3 (C.ha.trans big))
      (deg_lt c1 (C.ha.trans big)) fun p hp => by
        rw [((mem p).mp hp).2.2, c2 p (sub hp)]; exact congrArg _ (funext fun j => ((hP j).2 p (ag hp)).symm)
    have enc : C.Enc X P := by by_contra hn; exact nb2 ⟨big', P, hP, hn, e3 ▸ t⟩
    refine (congrArg (C.Enc X) (funext fun j => ?_)).mpr enc
    obtain ⟨k1, k2⟩ := C.keep_spec G
    refine (Lagrange.eq_interpolate_of_eval_eq _ (inj.mono (coe_subset.mpr k1))
      (deg_lt (hP j).1 (k2 (C.hk.trans (C.ha.trans big)))) fun p hp => ?_).symm
    simp [((mem p).mp (k1 hp)).1, (hP j).2 p (ag (k1 hp))]
end RS

/-- A bound on cov when the last challenge picks one uniform position in each stratum, as in the supplement
(ledger-theorem-extractor). Of the n q points of stratum q, a q are in the set. -/
theorem strata {ι : Type} [Fintype ι] [Nonempty ι] (a n : ι → ℝ) (ha : ∀ q, 0 ≤ a q) (hn : ∀ q, 0 < n q) :
    ∏ q, a q / n q ≤ ((∑ q, a q) / Fintype.card ι) ^ (Fintype.card ι) / ∏ q, n q := by
  rw [prod_div_distrib]
  refine div_le_div_of_nonneg_right ?_ (prod_nonneg fun q _ => (hn q).le)
  have hc : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (Fintype.card ι : ℝ)⁻¹) a (fun _ _ => by positivity)
    (by simp) (fun q _ => ha q)
  have h2 := pow_le_pow_left₀ (prod_nonneg fun q _ => Real.rpow_nonneg (ha q) _) this (Fintype.card ι)
  rw [← prod_pow] at h2
  simp only [Real.rpow_inv_natCast_pow (ha _) Fintype.card_ne_zero, ← mul_sum] at h2
  rwa [div_eq_inv_mul]
end TapeTheorems
