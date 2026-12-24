import FlatLedger.TraceRebasing
/-! The parameter set: fields, reader, strata and layout exist for any row system of these sizes;
the errors in numbers. -/
open Finset BigOperators Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option exponentiation.threshold 300
namespace FlatLedger.PaymentProof
open TapeTheorems

abbrev F2 := ZMod 2
abbrev GB := GaloisField 2 16
abbrev GK := GaloisField 2 128
abbrev GF := GaloisField 2 112
noncomputable instance : Fintype GB := Fintype.ofFinite _
noncomputable instance : Fintype GK := Fintype.ofFinite _
noncomputable instance : Fintype GF := Fintype.ofFinite _
theorem rkB : Module.finrank F2 GB = 16 := GaloisField.finrank 2 (by norm_num)
theorem rkK : Module.finrank F2 GK = 128 := GaloisField.finrank 2 (by norm_num)
theorem rkF : Module.finrank F2 GF = 112 := GaloisField.finrank 2 (by norm_num)
theorem cdB : Fintype.card GB = 2 ^ 16 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 16 (by norm_num)
theorem cdK : Fintype.card GK = 2 ^ 128 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 128 (by norm_num)
theorem cdF : Fintype.card GF = 2 ^ 112 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 112 (by norm_num)
noncomputable instance : Algebra GB GF :=
  (FiniteField.nonempty_algHom_of_finrank_dvd (F := F2) (K := GB) (L := GF) (by rw [rkB, rkF]; norm_num)).some.toRingHom.toAlgebra
theorem rkBF : Module.finrank GB GF = 7 := by
  have := Module.card_eq_pow_finrank (K := GB) (V := GF)
  rw [cdB, cdF, ← pow_mul] at this
  have := Nat.pow_right_injective (le_refl 2) this
  omega

/-- sigma = X^8 + X^4 + X^2 + X. -/
noncomputable def sg : GB[X] := X ^ 8 + (X ^ 4 + X ^ 2 + X)
theorem sg_deg : sg.natDegree = 8 := by unfold sg; compute_degree!
theorem sg_monic : sg.Monic := by unfold sg; monicity!
/-- 128 strata of 512 points that cover GF(2^16) and have disjoint images under sigma. -/
theorem strata_exist : ∃ e : Fin 128 × Fin 512 → GB, Function.Injective e ∧
    ∀ z z', sg.eval (e z) = sg.eval (e z') → z.1 = z'.1 := by
  let σ : GB →ₗ[F2] GB := AddMonoidHom.toZModLinearMap 2
    { toFun := fun b => sg.eval b
      map_zero' := by simp [sg]
      map_add' := fun a b => by
        have h1 := add_pow_char_pow a b 2 1
        have h2 := add_pow_char_pow a b 2 2
        have h3 := add_pow_char_pow a b 2 3
        norm_num at h1 h2 h3
        simp only [sg, eval_add, eval_pow, eval_X, h1, h2, h3]; ring }
  have ker : Module.finrank F2 (LinearMap.ker σ) ≤ 3 := by
    have := roots_sub (fun b => b ∈ LinearMap.ker σ) sg_monic.ne_zero
    rw [filter_true_of_mem fun b _ => b.2, card_univ, Module.card_eq_pow_finrank (K := F2), ZMod.card, sg_deg] at this
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (this.trans (by norm_num : 8 ≤ 2 ^ 3))
  obtain ⟨W, le, rk⟩ : ∃ W : Submodule F2 GB, LinearMap.ker σ ≤ W ∧ Module.finrank F2 W = 9 := by
    have : ∀ n ≤ 16, Module.finrank F2 (LinearMap.ker σ) ≤ n → ∃ W : Submodule F2 GB, LinearMap.ker σ ≤ W ∧
        Module.finrank F2 W = n := fun n h16 h => by
      induction n, h using Nat.le_induction with
      | base => exact ⟨_, le_rfl, rfl⟩
      | succ n _ ih =>
        obtain ⟨W, le, rk⟩ := ih (by omega)
        obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
          by_contra hn
          push Not at hn
          rw [Submodule.eq_top_iff'.2 hn, finrank_top, rkB] at rk
          omega
        exact ⟨W ⊔ Submodule.span F2 {v}, le.trans le_sup_left, by rw [Submodule.finrank_sup_span_singleton hv, rk]⟩
    exact this 9 (by norm_num) (by omega)
  obtain ⟨W', c⟩ := W.exists_isCompl
  have rk' : Module.finrank F2 W' = 7 := by
    have := Submodule.finrank_add_eq_of_isCompl c
    rw [rk, rkB] at this; omega
  let a : Fin 128 ≃ W' := Fintype.equivOfCardEq (by rw [Module.card_eq_pow_finrank (K := F2) (V := W'), rk']; simp)
  let b : Fin 512 ≃ W := Fintype.equivOfCardEq (by rw [Module.card_eq_pow_finrank (K := F2) (V := W), rk]; simp)
  have key : ∀ z z' : Fin 128 × Fin 512, ((a z.1 : GB) + b z.2) - (a z'.1 + b z'.2) ∈ W → z.1 = z'.1 := fun z z' h => by
    have m : (a z.1 : GB) - a z'.1 ∈ W := by
      have := W.sub_mem h (W.sub_mem (b z.2).2 (b z'.2).2)
      rwa [add_sub_add_comm, add_sub_cancel_right] at this
    exact a.injective (Subtype.ext (sub_eq_zero.1
      (Submodule.disjoint_def.1 c.disjoint _ m (W'.sub_mem (a z.1).2 (a z'.1).2))))
  refine ⟨fun z => a z.1 + b z.2, fun z z' e => ?_, fun z z' e => key z z' (le ?_)⟩
  · have e1 := key z z' (by rw [sub_eq_zero.2 e]; exact W.zero_mem)
    simp only [e1, add_right_inj] at e
    exact Prod.ext e1 (b.injective (Subtype.ext e))
  · rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact e

/-- A row system on 64 x 32 x (m - 1) cells, rows of 1,664 entries, H = entries 0..15, with any placing of cells,
any basis e of B, nonzero form tr, and binary bases by degree pb (for the X^p) and xb (for the entries). -/
structure Rows (Inst : Type) where
  (Ic Sy Nc Eq : Type)
  [fI : Fintype Ic] [fSy : Fintype Sy] [fEq : Fintype Eq]
  e : Module.Basis (Fin 16) F2 GB
  tr : GB →ₗ[F2] F2
  tr_ne : tr ≠ 0
  (pb xb : Polynomial.Sequence F2)
  D : Fin 3 → Finset GK
  (c0 : #(D 0) = 64) (c1 : #(D 1) = 32) (c2 : 3 ≤ #(D 2)) (c2' : #(D 2) ≤ 1571)
  ν : GK
  hν : ν ∈ D 2
  o : Fin 3 → GK
  ho : ∀ i, o i ∈ D i
  sym : Sy → MvPolynomial (Fin 1664 ⊕ Nc) GK
  sym_deg : ∀ y, (sym y).totalDegree ≤ 4
  blind : ∀ s (j : Fin 1664), (j : ℕ) < 16 → Sum.inl j ∉ (sym s).vars
  c : Pt GK → Nc → GK
  Γ : Inst → Eq → Pt GK → Sy → GK
  y : Inst → Eq → GK
  nv : ℕ
  mon : Eq → (Fin nv →₀ ℕ)
  mon_inj : Function.Injective mon
  mon_ne : ∀ ι, mon ι ≠ 0
  mon_deg : ∀ ι, ((mon ι).sum fun _ e => e) ≤ 8
  lc : Pt GK → Option (Ic × Fin 16 × Fin 8)
  lc_inj : ∀ a a' z, lc a = some z → lc a' = some z → a = a'
attribute [instance] Rows.fI Rows.fSy Rows.fEq

noncomputable def pK : PowerBasis F2 GK := Field.powerBasisOfFiniteOfSeparable F2 GK
theorem pK_dim : pK.dim = 128 := pK.finrank.symm.trans rkK
noncomputable def z0 : Fin pK.dim := ⟨0, pK.dim_pos⟩
/-- The wide rows fill phases 1..7 of 20 polynomials. -/
noncomputable def wl : Fin pK.dim ⊕ (Option (Fin 3 × Fin 5) × Fin pK.dim) ↪ Fin 20 × Fin 16 × Fin 7 :=
  (Function.Embedding.nonempty_of_card_le (by simp [pK_dim])).some
def wp {Ic : Type} (z : Fin 20 × Fin 16 × Fin 7) : (Ic ⊕ Option (Fin 20)) × Fin 16 × Fin 8 := (.inr (some z.1), z.2.1, z.2.2.succ)
theorem wp_inj {Ic : Type} {z z'} : wp (Ic := Ic) z = wp z' ↔ z = z' := by simp [wp, Prod.ext_iff]

namespace Rows
variable {Inst : Type} (R : Rows Inst)
theorem card_le (i) : 3 ≤ #(R.D i) ∧ #(R.D i) ≤ 1571 := by
  have := R.c0; have := R.c1; have := R.c2; have := R.c2'
  fin_cases i <;> simp <;> omega
theorem rd_ex : ∃ T : TraceReader.Reader F2 GB (Fin 16 × Fin 8) 8 (Fintype.card (Fin 16)), T.io = aeval sg ∧
    (∀ c, T.el c = C (R.e c.1) * (R.pb c.2).map (algebraMap F2 GB)) ∧
    (∀ f, T.rd f = TraceReader.cf R.tr (TraceReader.Psi sg_monic sg_deg (by norm_num) f 7)) ∧
    (∀ a c, c.2 ≠ 0 → T.comp c (C a) = 0) ∧ ∀ u, ∃ e0 ≠ 0, T.du (u, 7) = C e0 :=
  reader_exists (μ := 7) R.e R.tr_ne sg_monic sg_deg R.pb fun p =>
    (by decide : ∀ a : F2, a ≠ 0 → a = 1) _ (leadingCoeff_ne_zero.2 (R.pb.ne_zero p))
noncomputable def loc : Row GK (Fin pK.dim) → Option ((R.Ic ⊕ Option (Fin 20)) × Fin 16 × Fin 8)
  | .inl (.inl a) => (R.lc a).map fun z => (.inl z.1, z.2)
  | .inl (.inr b) => if b = z0 then some (.inr none, 0, 7) else some (wp (wl (.inl b)))
  | .inr e => some (wp (wl (.inr e)))
/-- l = 2^16, mu = 8, k_0 = 1,664, A = 39,424, t = 128, s = 7. -/
@[reducible] noncomputable def par : Par F2 GB GK GF Inst where
  I := R.Ic ⊕ Option (Fin 20)
  C := Fin 16 × Fin 8
  S := Fin 7
  Z := Fin pK.dim
  Sy := R.Sy
  Nc := R.Nc
  Eq := R.Eq
  μ := 8
  dB := _
  k0 := 1664
  A := 39424
  Δ := 94 + (#(R.D 2) - 1)
  nv := R.nv
  dl := 8
  t := 128
  n := 512
  R := R.rd_ex.choose
  xb := R.xb
  ζ := pK.basis
  κ := Module.finBasisOfFinrankEq GB GF rkBF
  D := R.D
  D3 i := (R.card_le i).1
  Doff i := (exists_mem_notMem_of_card_lt_card (s := R.D i) (t := univ) ((R.card_le i).2.trans_lt (by
    rw [card_univ, cdK]; norm_num))).imp fun _ h => h.2
  ν := R.ν
  hν := R.hν
  o := R.o
  ho := R.ho
  rg i d := ⟨min (![0, 63, 94] i + d) 1663, by omega⟩
  sym := R.sym
  sym_deg := R.sym_deg
  c := R.c
  Γ := R.Γ
  y := R.y
  mon := R.mon
  mon_inj := R.mon_inj
  mon_ne := R.mon_ne
  mon_deg := R.mon_deg
  loc := R.loc
  x p := strata_exist.choose (⟨p / 512 % 128, by omega⟩, ⟨p % 512, by omega⟩)
  x_inj p hp p' hp' e := by
    have := strata_exist.choose_spec.1 e
    simp only [Prod.mk.injEq, Fin.mk.injEq, coe_range, Set.mem_Iio] at this hp hp'
    omega
  pt q j := 512 * q + j
  pt_lt q j := by omega
  pt_inj z z' e := by
    have e : 512 * (z.1 : ℕ) + z.2 = 512 * (z'.1 : ℕ) + z'.2 := e
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  t0 := by norm_num
  n0 := by norm_num
  big := by rw [rkK]; norm_num
  prim := ⟨pK.gen, pK.natDegree_minpoly.trans pK.finrank.symm⟩
  keep G := ((G.sort (· ≤ ·)).take (8 * 1664)).toFinset
  keep_spec G := by
    refine ⟨fun a h => (mem_sort _).1 (List.mem_of_mem_take (List.mem_toFinset.1 h)), fun h => ?_⟩
    rw [List.toFinset_card_of_nodup ((sort_nodup G _).sublist (List.take_sublist _ _)), List.length_take, length_sort]
    exact le_min le_rfl h

theorem half : R.par.Half := by norm_num [Par.Half, Par.ℓ, Par.kk]
/-- The hypotheses of completeness and of the reach property (every accepted view is reached by the same number of honest oracles) hold at this set, t' = 16. -/
noncomputable def hid : R.par.Hid where
  ax j := if (j : ℕ) < 63 then 0 else if (j : ℕ) < 94 then 1 else 2
  ix j := if (j : ℕ) < 63 then j else if (j : ℕ) < 94 then j - 63 else j - 94
  into i d h := by
    have := R.c0; have := R.c1; have := R.c2; have := R.c2'
    have key : ∀ j : ℕ, j = min (![0, 63, 94] i + d) 1663 → j < 94 + (#(R.D 2) - 1) ∧
        (if j < 63 then 0 else if j < 94 then 1 else 2 : Fin 3) = i ∧
        (if j < 63 then j else if j < 94 then j - 63 else j - 94) = d := by
      intro j hj
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at h hj ⊢ <;>
        refine ⟨by omega, ?_, ?_⟩ <;> split_ifs <;> first | rfl | omega
    exact key _ rfl
  onto j h := by
    have : (j : ℕ) < 1664 := j.2
    refine Fin.ext ?_
    split_ifs <;> simp only [Matrix.cons_val] <;> omega
  t' := 16
  t'_le := by norm_num
  ht' := by norm_num
  ht := by rw [rkK]; norm_num
  blind s v v' c h := by
    refine MvPolynomial.eval₂Hom_congr' rfl ?_ rfl
    rintro (j | j) hj _
    exacts [h j (not_lt.1 fun z => R.blind s j z hj), rfl]
  dq i := by
    have := R.card_le i
    have : 5 * (#(R.D i) - 1) < 2 ^ 128 := lt_of_le_of_lt (by omega : _ ≤ 8000) (by norm_num)
    rwa [cdK]
  zb := pK.basis
  hζ _ := rfl
  kb := Module.finBasisOfFinrankEq GB GF rkBF
  hκ _ := rfl
  small := by rw [rkB, rkK]; norm_num
  ph0 c := c.2 = 0
  ph0_spec := R.rd_ex.choose_spec.2.2.2.1
  wd i := i.isRight
  loc_inj := by
    rintro ((a | b) | e) ((a' | b') | e') ic h h' <;> simp only [loc, Option.map_eq_some_iff] at h h'
    · obtain ⟨z, hz, rfl⟩ := h
      obtain ⟨z', hz', e⟩ := h'
      obtain rfl : z' = z := by simpa [Prod.ext_iff] using e
      rw [R.lc_inj _ _ _ hz hz']
    · obtain ⟨z, -, rfl⟩ := h; split_ifs at h' <;> simp [wp] at h'
    · obtain ⟨z, -, rfl⟩ := h; simp [wp] at h'
    · obtain ⟨z, -, rfl⟩ := h'; split_ifs at h <;> simp [wp] at h
    · rw [← h'] at h
      split_ifs at h with x y
      · rw [x, y]
      · simp [wp] at h
      · simp [wp] at h
      · simpa [wp_inj] using h
    · rw [← h'] at h
      split_ifs at h
      · simp [wp] at h
      · simp [wp_inj] at h
    · obtain ⟨z, -, rfl⟩ := h'; simp [wp] at h
    · rw [← h] at h'
      split_ifs at h'
      · simp [wp] at h'
      · simp [wp_inj] at h'
    · rw [← h'] at h; simpa [wp_inj] using h
  loc_cell a ic h := by
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 h; simp
  loc_wide := by
    rintro ((a | b) | e) h
    · exact absurd rfl (h a)
    · simp only [loc]
      split_ifs
      exacts [⟨_, rfl, rfl, (by decide : ¬ (7 : Fin 8) = 0)⟩, ⟨_, rfl, rfl, Fin.succ_ne_zero _⟩]
    · exact ⟨_, rfl, rfl, Fin.succ_ne_zero _⟩
  i' := .inr none
  b0 := z0
  c0 := (0, 7)
  e0 := (R.rd_ex.choose_spec.2.2.2.2 0).choose
  loc0 := by simp [loc]
  only := by
    rintro ((a | b) | e) c h <;> simp only [loc, Option.map_eq_some_iff] at h
    · obtain ⟨z, -, e⟩ := h; simp at e
    · split_ifs at h
      · simpa using h.symm
      · simp [wp] at h
    · simp [wp] at h
  ζ0 := by simp [z0]
  du0 := (R.rd_ex.choose_spec.2.2.2.2 0).choose_spec.2
  e0_ne := (R.rd_ex.choose_spec.2.2.2.2 0).choose_spec.1
  apart q q' j j' e := by
    rw [R.rd_ex.choose_spec.1, aeval_X] at e
    have := strata_exist.choose_spec.2 _ _ e
    simp only [Fin.mk.injEq] at this
    exact Fin.ext (by omega)

/-- The errors, symbolically and in numbers (m_3 <= 128 for the fourth). -/
theorem errors : R.par.ε 0 = 2 ^ 16 / (2 ^ 112 - 1) + 8 / 2 ^ 128 ∧ R.par.ε 1 = 315 / (2 ^ 128 - 64) ∧
    R.par.ε 2 = 155 / (2 ^ 128 - 32) ∧ (#(R.D 2) ≤ 128 → R.par.ε 3 ≤ 635 / (2 ^ 128 - 128)) ∧
    R.par.ε 4 ≤ 1663 / (2 ^ 128 - 2 ^ 64) + 1 / 2 ^ 128 ∧ R.par.ε 5 = (39423 / 65536) ^ 128 ∧
    ((39423 : ℝ) / 65536) ^ 128 ≤ 111 / 100 / 2 ^ 94 := by
  refine ⟨?_, ?_, ?_, fun h => ?_, ?_, ?_, by norm_num⟩ <;> simp only [Par.ε, Par.ℓ, Par.d, cdK, cdF, R.c0, R.c1]
  · norm_num
  · norm_num
  · norm_num
  · have h1 : (#(R.D 2) : ℝ) ≤ 128 := by exact_mod_cast h
    have h2 : ((5 * (#(R.D 2) - 1) : ℕ) : ℝ) ≤ 635 := by exact_mod_cast (by omega)
    exact div_le_div₀ (by norm_num) h2 (by norm_num) (by push_cast; linarith)
  · have := card_full (k := F2) (K := GK) (g := 64) (by norm_num) fun d h n => by
      rw [rkK] at h n
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 7)).1 h
      exact pow_dvd_pow 2 (show i ≤ 6 from Nat.le_of_lt_succ (lt_of_le_of_ne hi fun e => n (by rw [e]; rfl)))
    rw [cdK, ZMod.card] at this
    have := (Nat.cast_le (α := ℝ)).2 this
    refine add_le_add (div_le_div₀ (by norm_num) (by norm_num) (by norm_num) ?_) (by norm_num)
    push_cast at this; linarith
  · norm_num
/-- The fourth error for any third domain that the rows admit. -/
theorem error_third : R.par.ε 3 ≤ 7850 / (2 ^ 128 - 1571) := by
  have h := R.c2'
  have h1 : (#(R.D 2) : ℝ) ≤ 1571 := by exact_mod_cast h
  have h2 : ((5 * (#(R.D 2) - 1) : ℕ) : ℝ) ≤ 7850 := by exact_mod_cast (by omega)
  simp only [Par.ε, Par.d, cdK]
  exact div_le_div₀ (by norm_num) h2 (by norm_num) (by push_cast; linarith)
end Rows

/-- Not empty: for every m_3 there is such a system with ALL cells committed in 16 (m_3 - 1) polynomials, and with
an instance that has a witness and one that has none (one cell, entry 16 times entry 17 = the instance). -/
theorem rows_exist (m : ℕ) (h3 : 3 ≤ m) (hm : m ≤ 1571) : ∃ R : Rows GK, #(R.D 2) = m ∧ Fintype.card R.Ic = 16 * (m - 1) ∧
    (∀ a ∈ R.par.cells, R.lc a ≠ none) ∧ (∃ w, R.par.Rel 1 w) ∧ ∃ X, ∀ w, ¬ R.par.Rel X w := by
  have big : 1571 ≤ #(univ : Finset GK) := by rw [card_univ, cdK]; norm_num
  choose D _ hD using fun i : Fin 3 => exists_subset_card_eq (s := (univ : Finset GK)) (n := ![64, 32, m] i)
    (le_trans (by fin_cases i <;> simp <;> omega) big)
  have d0 : #(D 0) = 64 := hD 0
  have d1 : #(D 1) = 32 := hD 1
  have d2 : #(D 2) = m := hD 2
  choose o ho using fun i => card_pos.1 (show 0 < #(D i) by rw [hD]; fin_cases i <;> simp <;> omega)
  obtain ⟨ν, hν, ne⟩ := exists_mem_ne (show 1 < #(D 2) by omega) (o 2)
  let cl : Finset (Pt GK) := Fintype.piFinset ![D 0, D 1, (D 2).erase ν]
  have mem : ∀ a : Pt GK, (∀ i, a i ∈ D i) ∧ a 2 ≠ ν → a ∈ cl := fun a h =>
    Fintype.mem_piFinset.2 fun i => by fin_cases i <;> simp [h.1, h.2]
  let E : cl ≃ Fin (16 * (m - 1)) × Fin 16 × Fin 8 := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_piFinset, Fin.prod_univ_three]
    simp [d0, d1, d2, card_erase_of_mem hν]; omega)
  let mo : Polynomial.Sequence F2 := ⟨fun i => X ^ i, fun i => degree_X_pow i⟩
  let R : Rows GK :=
    { Ic := Fin (16 * (m - 1)), Sy := Unit, Nc := Empty, Eq := Unit, e := Module.finBasisOfFinrankEq F2 GB rkB
      tr := Algebra.trace F2 GB, tr_ne := Algebra.trace_ne_zero F2 GB, pb := mo, xb := mo, D := D, c0 := d0, c1 := d1
      c2 := by omega, c2' := by omega, ν := ν, hν := hν, o := o, ho := ho
      sym := fun _ => MvPolynomial.X (.inl 16) * MvPolynomial.X (.inl 17)
      sym_deg := fun _ => (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      blind := fun _ j hj h => by
        have := MvPolynomial.vars_mul _ _ h
        simp only [MvPolynomial.vars_X, mem_union, mem_singleton, Sum.inl.injEq] at this
        rcases this with rfl | rfl <;> exact absurd hj (by decide)
      c := fun _ => Empty.elim, Γ := fun _ _ a _ => if a = o then 1 else 0, y := fun X _ => X, nv := 1
      mon := fun _ => Finsupp.single 0 1, mon_inj := fun _ _ _ => rfl, mon_ne := by simp, mon_deg := by simp
      lc := fun a => if h : a ∈ cl then some (E ⟨a, h⟩) else none
      lc_inj := fun a a' z h h' => by
        split_ifs at h h'
        exact congrArg Subtype.val (E.injective (Option.some.inj (h.trans h'.symm))) }
  have oc : o ∈ R.par.cells := R.par.mem_cells.2 ⟨ho, ne.symm⟩
  have lhs : ∀ X w, R.par.lhs X w () = algebraMap F2 GK (w o 16 * w o 17) := fun X w => by
    rw [Par.lhs, sum_eq_single o (fun a _ n => by simp [R, n]) fun n => absurd oc n]
    simp [R]
  refine ⟨R, d2, Fintype.card_fin _, fun a ha => by simp [R, mem a (R.par.mem_cells.1 ha)],
    ⟨fun a => if a ∈ cl then 1 else 0, fun a h => if_neg fun c => by simp [Rows.loc, R, c] at h, fun _ => ?_⟩, ?_⟩
  · rw [lhs]; simp [mem o ⟨ho, ne.symm⟩, R]
  · obtain ⟨X, -, hX⟩ := exists_mem_notMem_of_card_lt_card (s := univ.image (algebraMap F2 GK)) (t := univ)
      (card_image_le.trans_lt (lt_of_lt_of_le (by simp) big))
    exact ⟨X, fun w h => hX (mem_image.2 ⟨_, mem_univ _, (lhs X w).symm.trans (h.2 ())⟩)⟩
end FlatLedger.PaymentProof
