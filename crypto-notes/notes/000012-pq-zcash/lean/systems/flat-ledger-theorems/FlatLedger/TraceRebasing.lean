import FlatLedger.UniformView
/-! Any nonzero form may replace the trace, and any basis monic by degree the X^p; change of carriers; rejection. -/
open Finset BigOperators Classical Polynomial
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
namespace FlatLedger.PaymentProof
open TapeTheorems

section
variable {k B : Type} [Field k] [Field B] [Algebra k B]
theorem dual_exists {U : Type} [Fintype U] [DecidableEq U] (e : Module.Basis U k B) {tr : B →ₗ[k] k} (h : tr ≠ 0) :
    ∃ es : U → B, ∀ u u', tr (es u * e u') = if u' = u then 1 else 0 := by
  haveI := Module.Finite.of_basis e
  let φ : B →ₗ[k] Module.Dual k B := (LinearMap.mul k B).compr₂ tr
  have inj : Function.Injective φ := (injective_iff_map_eq_zero _).2 fun a z => by_contra fun n => h (LinearMap.ext fun b => by
    simpa [φ, n] using LinearMap.congr_fun z (a⁻¹ * b))
  choose es hes using fun u => (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 inj (e.coord u)
  exact ⟨es, fun u u' => by simpa [φ, Finsupp.single_apply] using LinearMap.congr_fun (hes u) (e u')⟩

variable {C : Type} [Fintype C] [DecidableEq C] {μ d : ℕ}
/-- Another basis over k of the span of the el c. -/
noncomputable def rebase (R : TraceReader.Reader k B C μ d) (M N : Matrix C C k) (h : M * N = 1) : TraceReader.Reader k B C μ d :=
  { R with
    el := fun c => ∑ a, M c a • R.el a
    du := fun c => ∑ b, N b c • R.du b
    comp := fun c => ∑ b, N b c • R.comp b
    el_deg := fun c => (natDegree_sum_le_of_forall_le _ _ fun a _ => (natDegree_smul_le _ _).trans
      (Nat.le_sub_one_of_lt (R.el_deg a))).trans_lt (Nat.sub_lt R.pos one_pos)
    du_deg := fun c => (natDegree_sum_le_of_forall_le _ _ fun a _ => (natDegree_smul_le _ _).trans
      (Nat.le_sub_one_of_lt (R.du_deg a))).trans_lt (Nat.sub_lt R.pos one_pos)
    rd_du := fun c f => by simp [sum_mul, R.rd_du]
    comp_deg := fun c f n hf => by
      rw [LinearMap.sum_apply]
      exact PolyMultLevels.deg_sum_lt _ fun b _ => (degree_smul_le _ _).trans_lt (R.comp_deg b f n hf)
    recon := fun f => by
      have h2 : N * M = 1 := mul_eq_one_comm.1 h
      have h' := fun b a => congrFun (congrFun h2 b) a
      simp only [Matrix.mul_apply, Matrix.one_apply] at h'
      conv_lhs => rw [R.recon f]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, sum_mul, mul_sum, smul_mul_assoc,
        mul_smul_comm, smul_smul, smul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [sum_comm]
      simp [← sum_smul, h']
    comp_el := fun c g => by
      have h' := fun a => congrFun (congrFun h a) c
      simp only [Matrix.mul_apply, Matrix.one_apply] at h'
      have : ∑ c', (∑ a, M c' a • R.el a) * R.io (g c') = ∑ a, R.el a * R.io (∑ c', M c' a • g c') := by
        simp only [map_sum, map_smul, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm]
        exact sum_comm
      rw [this]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, R.comp_el, smul_sum, smul_smul]
      rw [sum_comm]
      simp [← sum_smul, mul_comm (N _ _), h'] }

variable {U : Type} [Fintype U] [DecidableEq U] (e : Module.Basis U k B) {tr : B →ₗ[k] k} (htr : tr ≠ 0) {s : B[X]}
  (hs : s.Monic) (hd : s.natDegree = μ + 1) (b : Polynomial.Sequence k) (hb : ∀ p, (b p).Monic)
include htr hs hd hb
/-- A reader for any basis e, any nonzero form tr and any monic basis b by degree. -/
theorem reader_exists : ∃ R : TraceReader.Reader k B (U × Fin (μ + 1)) (μ + 1) (Fintype.card U), R.io = aeval s ∧
    (∀ c, R.el c = Polynomial.C (e c.1) * (b c.2).map (algebraMap k B)) ∧
    (∀ f, R.rd f = TraceReader.cf tr (TraceReader.Psi hs hd μ.succ_pos f (Fin.last μ))) ∧
    (∀ a c, c.2 ≠ 0 → R.comp c (Polynomial.C a) = 0) ∧ ∀ u, ∃ e0 ≠ 0, R.du (u, Fin.last μ) = Polynomial.C e0 := by
  obtain ⟨es, hes⟩ := dual_exists e htr
  have hc : ∀ i, IsUnit (b i).leadingCoeff := fun i => (leadingCoeff_ne_zero.2 (b.ne_zero i)).isUnit
  have ex : ∀ p : Fin (μ + 1), ∑ q : Fin (μ + 1), (b p).coeff q • X ^ (q : ℕ) = b p := fun p => by
    conv_rhs => rw [as_sum_range_C_mul_X_pow' (b p) (n := μ + 1) (by rw [b.natDegree_eq]; exact p.2)]
    rw [Fin.sum_univ_eq_sum_range fun q => (b p).coeff q • (X : k[X]) ^ q]
    simp only [smul_eq_C_mul]
  let M : Matrix (U × Fin (μ + 1)) (U × Fin (μ + 1)) k := fun c a => if c.1 = a.1 then (b c.2).coeff a.2 else 0
  let N : Matrix (U × Fin (μ + 1)) (U × Fin (μ + 1)) k := fun c a =>
    if c.1 = a.1 then (b.basis hc).repr (X ^ (c.2 : ℕ)) a.2 else 0
  have h : M * N = 1 := by
    ext c a
    have := congrArg (fun p => (b.basis hc).repr p a.2) (ex c.2)
    conv_rhs at this => rw [← b.basis_eq_self hc, Module.Basis.repr_self]
    simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply, Fin.val_inj] at this
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, sum_eq_single c.1 (fun u _ n => by simp [M, n.symm]) (by simp)]
    by_cases z : c.1 = a.1 <;> simp [M, N, z, this, Prod.ext_iff]
  have h2 : N * M = 1 := mul_eq_one_comm.1 h
  let R := rebase (TraceReader.Reader.ofMonic e es tr hes hs hd μ.succ_pos) M N h
  have el : ∀ c, R.el c = Polynomial.C (e c.1) * (b c.2).map (algebraMap k B) := fun c => by
    change ∑ a, M c a • (Polynomial.C (e a.1) * X ^ (a.2 : ℕ)) = _
    conv_rhs => rw [← ex c.2]
    simp [Fintype.sum_prod_type, M, Polynomial.map_sum, mul_sum]
  refine ⟨R, rfl, el, fun _ => rfl, fun a c hc => ?_, fun u => ⟨es u, fun z => by simpa [z] using hes u u, ?_⟩⟩
  · have b0 : b 0 = 1 := (hb 0).natDegree_eq_zero.1 (b.natDegree_eq 0)
    have := R.comp_el c fun c => if c.2 = 0 then Polynomial.C (e.repr a c.1) else 0
    rw [if_neg hc] at this
    rw [← this]
    congr 1
    have ioC : ∀ z, R.io (Polynomial.C z) = Polynomial.C (algebraMap k B z) := fun z => R.io.commutes z
    conv_lhs => rw [← e.sum_repr a]
    simp [Fintype.sum_prod_type, el, apply_ite R.io, b0, ioC, Algebra.smul_def, mul_comm]
  · have col : ∀ c, N c (u, Fin.last μ) = if c = (u, Fin.last μ) then 1 else 0 := fun c => by
      have := congrFun (congrFun h2 c) (u, Fin.last μ)
      rw [Matrix.one_apply, Matrix.mul_apply, sum_eq_single (u, Fin.last μ) (fun a _ n => ?_) (by simp)] at this
      · have top : (b μ).coeff μ = 1 := by simpa using (hb μ).coeff_natDegree
        simpa [M, top] using this
      · refine mul_eq_zero_of_right _ ?_
        simp only [M]
        split_ifs with z
        · exact coeff_eq_zero_of_natDegree_lt (by
            rw [b.natDegree_eq]; exact Fin.lt_last_iff_ne_last.2 fun y => n (Prod.ext z y))
        · rfl
    have one : divX^[μ + 1] s = 1 := by
      ext j
      rw [TraceReader.coeff_it, coeff_one]
      split_ifs with h
      · rw [h, zero_add, ← hd]; exact hs
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    change ∑ c, N c (u, Fin.last μ) • (Polynomial.C (es c.1) * divX^[c.2 + 1] s) = _
    simp only [col, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ, if_true, Fin.val_last, one, mul_one]
end

/-- The first valid word among n uniform ones has density at most the uniform law on valid words. -/
theorem reject {α : Type} [Fintype α] [Nonempty α] (G : α → Prop) [Nonempty {a // G a}] (E : α → Prop) (n : ℕ) :
    (Law.uniform α).Ex n (fun l => ind (∃ a, l.find? (fun a => G a) = some a ∧ E a)) ≤
      (Law.uniform {a // G a}).P fun a => E a := by
  set p := (Law.uniform {a // G a}).P fun a => E a with hp
  have key : (Law.uniform α).P (fun a => G a ∧ E a) = p * (Law.uniform α).P G := by
    have : (Fintype.card {a // G a} : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have e : #{a : {a // G a} | E a} = #{a | G a ∧ E a} :=
      card_nbij Subtype.val (fun a h => by simpa [a.2] using h) Subtype.val_injective.injOn fun a h => by simpa [and_comm] using h
    rw [hp, P_uniform, P_uniform, P_uniform, ← Fintype.card_subtype G, e]
    field_simp
    congr
  induction n with
  | zero => rw [Law.Ex_zero, ind_neg (by simp)]; exact Law.P_nonneg _ _
  | succ n ih =>
    rw [Law.Ex_succ]
    refine (Law.E_mono _ (g := fun a => ind (G a ∧ E a) + p * ind (¬ G a)) fun a => ?_).trans (le_of_eq ?_)
    · by_cases h : G a
      · simp [h, Law.Ex_const, ind_neg]
      · simpa [h, ind_neg, ind_pos] using ih
    · rw [Law.E_add, Law.E_mul]
      change Law.P _ _ + p * Law.P _ _ = p
      rw [key, Law.P_not]; ring

/-- How another set of carriers is read: instances, messages, columns, challenges (valid or not), witnesses. -/
structure Pull {Inst Msg Sym Chal Wit : Type} [Fintype Chal] (I : IOP Inst Msg Sym Chal Wit)
    (Inst' Msg' Sym' Chal' Wit' : Type) [Fintype Chal'] where
  fx : Inst' → Inst
  fm : ℕ → Msg' → Msg
  fs : Sym' → Sym
  fc : ℕ → Chal' → Chal
  ok : ℕ → Chal' → Prop
  law : ℕ → Law Chal'
  dens : ∀ i E, (law i).P (fun ρ => ok i ρ ∧ E (fc i ρ)) ≤ (I.law i).P E
  fw : Inst' → Wit → Wit'
  R : Inst' → Wit' → Prop
  rows : ∀ X w, I.R (fx X) w → R X (fw X w)
namespace Pull
variable {Inst Msg Sym Chal Wit Inst' Msg' Sym' Chal' Wit' : Type} [Fintype Chal] [Fintype Chal']
  {I : IOP Inst Msg Sym Chal Wit} (T : Pull I Inst' Msg' Sym' Chal' Wit')
def tr : List (Chal' × Msg') → List (Chal × Msg)
  | [] => []
  | e :: c => (T.fc c.length e.1, T.fm c.length e.2) :: tr c
theorem tr_len (c) : (T.tr c).length = c.length := by induction c <;> simp [tr, *]
/-- Column knowledge and the errors carry over; the verifier refuses invalid challenges. -/
noncomputable def iop : IOP Inst' Msg' Sym' Chal' Wit' where
  last := I.last
  ℓ := I.ℓ
  law := T.law
  pos ρ := I.pos (T.fc I.last ρ)
  pos_ne _ := I.pos_ne _
  pos_sub _ := I.pos_sub _
  V X c ρ f := Good (fun c ρ => ¬ T.ok c.length ρ) c ∧ T.ok I.last ρ ∧ I.V (T.fx X) (T.tr c) (T.fc I.last ρ) fun p => T.fs (f p)
  V_local X c ρ f f' h v := ⟨v.1, v.2.1, I.V_local _ _ _ _ _ (fun p hp => by rw [h p hp]) v.2.2⟩
  R := T.R
  ε := I.ε
  ε0 := I.ε0
  B X f c ρ := T.ok c.length ρ ∧ I.B (T.fx X) (fun p => T.fs (f p)) (T.tr c) (T.fc c.length ρ)
  B_small X f c h := (T.dens _ _).trans (T.tr_len c ▸ I.B_small _ _ (T.tr c) (by rwa [T.tr_len]))
  Dec X c g := T.fw X (I.Dec (T.fx X) (T.tr c) fun p => (g p).map T.fs)
  CK X f c hl hg A hA h := by
    have ok : Good (fun c ρ => ¬ T.ok c.length ρ) c := by
      by_contra n
      exact absurd ((Law.P_mono _ fun ρ v => n v.2.1).trans ((Law.P_false _).trans_le (I.ε0 _))) (not_le.2 h)
    have good : Good (I.B (T.fx X) fun p => T.fs (f p)) (T.tr c) := by
      clear hl h
      induction c with
      | nil => trivial
      | cons e c ih => exact ⟨fun b => hg.1 ⟨not_not.1 ok.1, b⟩, ih hg.2 ok.2⟩
    have := I.CK _ _ _ ((T.tr_len c).trans hl) good A hA (h.trans_le ((Law.P_mono _ fun ρ v => ⟨v.2.2.1, v.1, v.2.2.2⟩).trans
      (T.dens I.last fun ρ => I.pos ρ ⊆ A ∧ I.V (T.fx X) (T.tr c) ρ fun p => T.fs (f p))))
    refine T.rows _ _ (cast (congrArg (fun g => I.R _ (I.Dec _ _ g)) (funext fun p => ?_)) this)
    by_cases hp : p ∈ A <;> simp [hp]
end Pull

theorem P_coord {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (i : ι)
    (E : A i → Prop) : (Law.uniform (∀ j, A j)).P (fun x => E (x i)) = (Law.uniform (A i)).P E :=
  (uniform_map (Equiv.piSplitAt i A) 1 (fun b => card_eq_one.2 ⟨(Equiv.piSplitAt i A).symm b, by
    ext; simp only [mem_filter, mem_univ, true_and, mem_singleton, Equiv.eq_symm_apply]⟩) fun z => ind (E z.1)).trans (P_fst E)

/-- Finitely many types on common carriers, as Sys wants them, for one relation R that the rows imply. -/
noncomputable def family {k B K F Inst Ty Wit : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K]
    [Algebra B F] [Fintype K] [Fintype F] [Fintype Ty] (P : Ty → Par k B K F Inst) (half : ∀ ty, (P ty).Half) (R : Ty → Inst → Wit → Prop)
    (read : ∀ ty, Inst → (P ty).Wit → Wit) (rows : ∀ ty X w, (P ty).Rel X w → R ty X (read ty X w)) (ty : Ty) :
    IOP Inst (∀ ty, (P ty).Msg) (∀ ty, (P ty).Col) (∀ ty, (P ty).Chal) Wit :=
  Pull.iop (I := (P ty).iop (half ty)) ⟨id, fun _ m => m ty, fun c => c ty, fun _ ρ => ρ ty, fun _ _ => True, fun _ => Law.uniform _,
    fun _ E => (Law.P_mono _ fun _ h => h.2).trans (P_coord (A := fun ty => (P ty).Chal) ty E).le, read ty, R ty, rows ty⟩
end FlatLedger.PaymentProof
