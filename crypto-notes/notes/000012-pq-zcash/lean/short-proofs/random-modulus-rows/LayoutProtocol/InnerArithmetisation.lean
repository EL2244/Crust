import LayoutProtocol.UniformProbability
import LayoutProtocol.ArithmetisationDefs
/-! The arithmetisation is an inner argument. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs
section
variable {K : Type} [Field K]
/-- f is a polynomial function of degree at most n -/
def PD (n : ℕ) (f : K → K) : Prop := ∃ P : K[X], P.natDegree ≤ n ∧ ∀ z, P.eval z = f z
variable {n m : ℕ} {f g : K → K}
lemma PD.mono (h : PD n f) (hn : n ≤ m) : PD m f := let ⟨P, a, b⟩ := h; ⟨P, a.trans hn, b⟩
lemma PD.const (n : ℕ) (c : K) : PD n fun _ => c := ⟨C c, by simp, by simp⟩
lemma PD.add (h : PD n f) (h' : PD n g) : PD n fun z => f z + g z :=
  let ⟨P, a, b⟩ := h; let ⟨Q, c, d⟩ := h'
  ⟨P + Q, (natDegree_add_le _ _).trans (max_le a c), by simp [b, d]⟩
lemma PD.mul (h : PD n f) (h' : PD m g) : PD (n + m) fun z => f z * g z :=
  let ⟨P, a, b⟩ := h; let ⟨Q, c, d⟩ := h'
  ⟨P * Q, natDegree_mul_le.trans (add_le_add a c), by simp [b, d]⟩
lemma PD.mulc (h : PD n f) (c : K) : PD n fun z => f z * c := h.mul (PD.const 0 c)
lemma PD.pow (h : PD n f) (e : ℕ) : PD (e * n) fun z => f z ^ e :=
  let ⟨P, a, b⟩ := h
  ⟨P ^ e, natDegree_pow_le.trans (Nat.mul_le_mul_left _ a), by simp [b]⟩
lemma PD.comp (h : PD n f) (Q : K[X]) : PD (Q.natDegree * n) fun z => Q.eval (f z) :=
  let ⟨P, a, b⟩ := h
  ⟨Q.comp P, natDegree_comp_le.trans (Nat.mul_le_mul_left _ a), by simp [eval_comp, b]⟩
lemma PD.sum {ι : Type} (t : Finset ι) {f : ι → K → K} (h : ∀ i ∈ t, PD n (f i)) :
    PD n fun z => ∑ i ∈ t, f i z := by
  induction t using Finset.induction_on with
  | empty => simpa using PD.const n (0 : K)
  | insert a t ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
lemma PD.prod {ι : Type} (t : Finset ι) {f : ι → K → K} {n : ι → ℕ} (h : ∀ i ∈ t, PD (n i) (f i)) :
    PD (∑ i ∈ t, n i) fun z => ∏ i ∈ t, f i z := by
  induction t using Finset.induction_on with
  | empty => simpa using PD.const 0 (1 : K)
  | insert a t ha ih =>
    simp only [sum_insert ha, prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))
lemma PD.mv {σ : Type} (S : MvPolynomial σ K) {f : K → σ → K} (h : ∀ v, PD n fun z => f z v) :
    PD (S.totalDegree * n) fun z => MvPolynomial.eval (f z) S := by
  simp only [MvPolynomial.eval_eq]
  refine PD.sum _ fun d hd => ((PD.const 0 _).mul (PD.prod _ fun v _ => (h v).pow (d v))).mono ?_
  rw [zero_add, ← sum_mul]
  exact Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hd)
end

variable {F K W J I V N N' Sy Bx : Type} [Field F] [Field K] [Algebra F K] [Fintype W] [Fintype J]
  [Fintype I] [Fintype Sy] [Fintype Bx] {dl : ℕ}
variable (a : Arith K W J I V N N' Sy Bx dl)

lemma comb_add (γ γ' : W → J → K) (w : W → J → F[X]) :
    comb (fun i j => γ i j + γ' i j) w = comb γ w + comb γ' w := by
  simp only [comb, map_add, add_mul, sum_add_distrib]
lemma comb_mul (c : K) (γ : W → J → K) (w : W → J → F[X]) : comb (fun i j => c * γ i j) w = c • comb γ w := by
  simp only [comb, map_mul, smul_eq_C_mul, mul_sum, mul_assoc]
lemma comb_sum {ι : Type} (t : Finset ι) (γ : ι → W → J → K) (w : W → J → F[X]) :
    comb (fun i j => ∑ x ∈ t, γ x i j) w = ∑ x ∈ t, comb (γ x) w := by
  simp only [comb, map_sum, sum_mul]
  rw [sum_comm (s := t)]
  exact sum_congr rfl fun _ _ => sum_comm
lemma comb_ite (q : Option (W × J)) (c : K) (w : W → J → F[X]) :
    comb (fun i j => if q = some (i, j) then c else 0) w = c • q.elim 0 (Arith.row K w) := by
  rw [comb, ← Fintype.sum_prod_type']
  cases q with
  | none => simp
  | some p =>
    rw [sum_eq_single p (fun b _ h => by simp [h.symm]) (by simp)]
    simp [Arith.row, smul_eq_C_mul]
lemma comb_γw (p : Bx → W × J) (w : W → J → F[X]) : comb (a.γw p) w = a.wide w p := by
  unfold Arith.γw
  rw [comb_sum]
  exact sum_congr rfl fun b _ => by simpa using comb_ite (some (p b)) (a.ζ b) w
lemma comb_γ (r : K × K × K) (w : W → J → F[X]) : comb (a.γ r) w = a.wZ w r := by
  unfold Arith.γ
  rw [comb_add, comb_sum, comb_mul, comb_γw]
  simp only [comb_ite]; rfl
lemma comb_γ0 (r : K × K × K) (w : W → J → F[X]) : comb (a.γ0 r) w = a.w0Z w r := by
  unfold Arith.γ0
  rw [comb_add]
  simp only [comb_sum, comb_mul, comb_γw]; rfl

lemma cells_mem {p : K × K × K} (h : p ∈ a.cells) (i : Fin 3) : co p i ∈ a.D i := by
  simp only [Arith.cells, mem_product, mem_erase] at h
  fin_cases i
  exacts [h.1, h.2.1, h.2.2.2]

lemma arith_deg (w : W → J → F[X]) (l : V → K) (i₀ : Fin 3) (ρ : K → K × K × K)
    (h : ∀ i, PD (if i = i₀ then 1 else 0) fun z => co (ρ z) i) :
    PD (5 * (#(a.D i₀) - 1)) fun z => a.fin l (ρ z) (a.wZ w (ρ z)) (a.w0Z w (ρ z)) := by
  have h3 := a.three i₀
  set M := #(a.D i₀) - 1 with hM
  have hL : ∀ i x, x ∈ a.D i → PD (if i = i₀ then M else 0) fun z => a.Lg i x (co (ρ z) i) := fun i x hx =>
    ((h i).comp _).mono (by
      rw [Lagrange.natDegree_basis (Set.injOn_id _) hx]
      split_ifs with e
      · rw [e]; omega
      · simp)
  have h1 : ∀ p ∈ a.cells, PD M fun z => a.L3 p (ρ z) := fun p hp =>
    (PD.prod univ fun i _ => hL i _ (cells_mem a hp i)).mono (by simp)
  have hc : ∀ i, PD 1 fun z => co (ρ z) i := fun i => (h i).mono (by split_ifs <;> omega)
  have h0 : ∀ f : K[X] →ₗ[K] K, PD 5 fun z => f (a.w0Z w (ρ z)) := fun f => by
    simp only [Arith.w0Z, map_add, map_sum, map_smul, smul_eq_mul]
    exact (PD.const _ _).add (PD.sum _ fun i _ => PD.sum _ fun e _ =>
      (((hc i).pow _).mulc _).mono (by omega))
  refine (PD.sum _ fun s _ => ?_).add (PD.sum _ fun i _ => ?_)
  · refine ((PD.sum _ fun p hp => (h1 p hp).mulc _).mul (PD.mv (n := M) _ fun v => ?_)).mono
      (by have := Nat.mul_le_mul_right M (a.S_deg s); omega)
    cases v with
    | inl n =>
      simp only [Sum.elim_inl, Arith.wZ, map_add, map_sum, map_smul, smul_eq_mul]
      exact (PD.sum _ fun p hp => (h1 p hp).mulc _).add
        (((hL 2 _ a.hν).mulc _).mono (by split_ifs <;> omega))
    | inr n => exact PD.sum _ fun p hp => (h1 p hp).mulc _
  · refine ((PD.prod _ fun i' _ => hL i' _ (a.ho i')).mul (PD.sum (n := if i = i₀ then 5 * M else 5) _
      fun d hd => (((h i).pow _).mul (h0 _)).mono ?_)).mono ?_
    · have := mem_range.1 hd
      split_ifs with e
      · rw [e] at this; omega
      · omega
    · rw [sum_ite_eq']
      by_cases e : i = i₀
      · simp [e]
      · rw [if_neg e]; split_ifs <;> omega

lemma Lg_eq {i : Fin 3} {x z : K} (hx : x ∈ a.D i) (hz : z ∈ a.D i) : a.Lg i x z = if x = z then 1 else 0 := by
  split_ifs with e
  · subst e; exact Lagrange.eval_basis_self (v := id) (Set.injOn_id _) hx
  · exact Lagrange.eval_basis_of_ne (v := id) e hz

lemma L3_eq {p r : K × K × K} (hp : p ∈ a.cells) (hr : r ∈ a.D 0 ×ˢ a.D 1 ×ˢ a.D 2) :
    a.L3 p r = if p = r then 1 else 0 := by
  simp only [mem_product] at hr
  rw [Arith.L3, Fin.prod_univ_three, Lg_eq a (z := co r 0) (cells_mem a hp 0) hr.1,
    Lg_eq a (z := co r 1) (cells_mem a hp 1) hr.2.1, Lg_eq a (z := co r 2) (cells_mem a hp 2) hr.2.2]
  simp only [co, Prod.ext_iff]
  by_cases h1 : p.1 = r.1 <;> by_cases h2 : p.2.1 = r.2.1 <;> by_cases h3 : p.2.2 = r.2.2 <;> simp [h1, h2, h3]

lemma arith_grid (w : W → J → F[X]) (l : V → K) :
    ∑ r ∈ a.D 0 ×ˢ a.D 1 ×ˢ a.D 2, a.fin l r (a.wZ w r) (a.w0Z w r) =
      ∑ r ∈ a.D 0 ×ˢ a.D 1 ×ˢ a.D 2, a.Ψ r (a.w0Z w r) + ∑ ι, monv (a.lam ι) l * a.lhs ι w := by
  simp only [Arith.fin, sum_add_distrib]
  rw [add_comm]
  congr 1
  have sub : a.cells ⊆ a.D 0 ×ˢ a.D 1 ×ˢ a.D 2 :=
    product_subset_product_right (product_subset_product_right (erase_subset _ _))
  rw [← sum_subset sub fun r hr hn => sum_eq_zero fun s _ => by
    rw [Arith.ΓZ, sum_eq_zero fun p hp => by
      rw [L3_eq a hp hr, if_neg (fun e : p = r => hn (e ▸ hp)), zero_mul], zero_mul]]
  simp only [Arith.lhs, mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have e1 : a.wZ w r = a.cellRow w r := by
    have : a.ν ≠ co r 2 := by
      simp only [Arith.cells, mem_product, mem_erase] at hr
      exact hr.2.2.1.symm
    rw [Arith.wZ, Lg_eq a a.hν (cells_mem a hr 2), if_neg this, zero_smul, add_zero,
      sum_congr rfl fun p hp => by rw [L3_eq a hp (sub hr)]]
    simp [hr]
  have e2 : a.cZ r = a.c r := funext fun n => by
    rw [Arith.cZ, sum_congr rfl fun p hp => by rw [L3_eq a hp (sub hr)]]
    simp [hr]
  rw [e1, e2, Arith.ΓZ, sum_congr rfl fun p hp => by rw [L3_eq a hp (sub hr)]]
  simp [hr, sum_mul, mul_assoc]

lemma PD.id' : PD 1 fun z : K => z := ⟨X, by simp, by simp⟩

/-- the inner argument of an arithmetisation -/
noncomputable def inner (F : Type) [Field F] [Algebra F K] : Inner F K W J I V dl where
  D := a.D
  dg i := 5 * (#(a.D i) - 1)
  lam := a.lam
  monos := a.monos
  lhs := a.lhs
  y := a.y
  c0 w := ∑ r ∈ a.D 0 ×ˢ a.D 1 ×ˢ a.D 2, a.Ψ r (a.w0Z w r)
  Φ w l x y z := a.fin l (x, y, z) (a.wZ w (x, y, z)) (a.w0Z w (x, y, z))
  γ := a.γ
  γ0 := a.γ0
  fin := a.fin
  deg0 w l b c := arith_deg a w l 0 (fun z => (z, b, c)) fun i => by
    fin_cases i
    exacts [PD.id', PD.const _ b, PD.const _ c]
  deg1 w l b c := arith_deg a w l 1 (fun z => (b, z, c)) fun i => by
    fin_cases i
    exacts [PD.const _ b, PD.id', PD.const _ c]
  deg2 w l b c := arith_deg a w l 2 (fun z => (b, c, z)) fun i => by
    fin_cases i
    exacts [PD.const _ b, PD.const _ c, PD.id']
  grid w l := by rw [← arith_grid]; simp only [sum_product]
  last w l r := by rw [comb_γ, comb_γ0]

theorem arith_inner : ∃ n : Inner F K W J I V dl, a.Gives n ∧
    (∀ w, n.Wit w ↔ ∀ ι, ∑ p ∈ a.cells, ∑ s, a.Γ ι p s * a.sym (a.cellRow w p) (a.c p) s = a.y ι) ∧
    ∀ r (w : W → J → F[X]), comb (n.γ r) w = a.wZ w r ∧ comb (n.γ0 r) w = a.w0Z w r :=
  ⟨inner a F, ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ => rfl⟩,
    fun _ => Iff.rfl, fun r w => ⟨comb_γ a r w, comb_γ0 a r w⟩⟩

theorem arith_exists [Fintype K] (hK : 3 ≤ Fintype.card K) (hd : 1 ≤ dl) (i : W) (j : J) (y : K) :
    ∃ a : Arith K W J Unit Unit Unit Unit Unit Empty dl, (∀ i, #(a.D i) = 3) ∧ a.y () = y ∧
      (∀ w : W → J → F[X], a.lhs () w = algebraMap F K ((w i j).coeff 0)) ∧
      ∀ r (w : W → J → F[X]), a.Ψ r (a.w0Z w r) = 0 := by
  obtain ⟨D, -, hD⟩ := exists_subset_card_eq (s := (univ : Finset K)) hK
  obtain ⟨ν, hν, x, hx, hn⟩ := one_lt_card.1 (by omega : 1 < #D)
  refine ⟨{ D := fun _ => D, three := fun _ => hD.ge, ν := ν, hν := hν, o := fun _ => ν, ho := fun _ => hν
            cell := fun _ => some (i, j), ζ := Empty.elim, wN := Empty.elim, wQ0 := Empty.elim
            wQ := fun _ _ => Empty.elim, ent := fun _ => lcoeff K 0, ent0 := fun _ d => lcoeff K d
            S := fun _ => MvPolynomial.X (.inl ()), S_deg := fun _ => by simp, c := 0
            Γ := fun _ p _ => if p = (x, x, x) then 1 else 0, y := fun _ => y
            lam := fun _ => Finsupp.single () 1
            monos := ⟨fun _ _ _ => rfl, fun _ => by simp, fun _ => by simpa using hd⟩ },
    fun _ => hD, rfl, fun w => ?_, fun r w => ?_⟩
  · simp [Arith.lhs, Arith.sym, Arith.cellRow, Arith.row, Arith.cells, hx, hn.symm]
  · simp [Arith.Ψ, Arith.w0Z, Arith.wide]
end ClaimLayer.LayerProofs
