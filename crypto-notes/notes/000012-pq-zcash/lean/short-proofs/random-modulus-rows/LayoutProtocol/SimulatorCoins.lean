import LayoutProtocol.HonestProverDefs
import LayoutProtocol.LayoutKnowledge
import LayoutProtocol.InnerArithmetisation
import LayoutProtocol.MaskHiding
/-! Coins as a group, and rows with given components. -/
open Polynomial Finset Module
open scoped Classical
namespace ClaimLayer.LayerProofs

lemma law_shift {A X : Type} [AddCommGroup A] [Fintype A] (H₀ : AddSubgroup A) (V V' : A → X) (n : A)
    (h : ∀ c, ∃ g₀ ∈ H₀, ∀ g ∈ H₀, V (c + g) = V' (c + n + (g₀ + g))) (E : X → Prop) :
    Pr (fun c => E (V c)) = Pr fun c => E (V' c) := by
  have av : ∀ (U : A → X) (n : A), Pr (fun c => E (U c)) = Pr fun p : A × H₀ => E (U (p.1 + n + p.2)) := fun U n => by
    rw [← Pr_equiv (Equiv.prodComm H₀ A), Pr_prod,
      sum_congr rfl (g := fun _ => Pr fun c => E (U c)) fun g _ => by
        simpa [add_assoc] using Pr_equiv (Equiv.addRight (n + g)) fun c => E (U c)]
    have : (0 : ℝ) < Fintype.card H₀ := by exact_mod_cast Fintype.card_pos
    rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
  rw [av V 0, av V' n, Pr_prod, Pr_prod]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  obtain ⟨g₀, h0, h1⟩ := h c
  rw [← Pr_equiv (Equiv.addLeft (⟨g₀, h0⟩ : H₀)) fun g : H₀ => E (V' (c + n + g))]
  exact Pr_congr fun g => by simp [h1 g g.2]

lemma coords {F K Bx : Type} [Field F] [Field K] [Algebra F K] [Fintype Bx] (ζ : Basis Bx F K) (v : K[X]) :
    ∑ b, ζ b • (piX (ζ.coord b) v).map (algebraMap F K) = v := by
  ext n
  simp only [finsetSum_coeff, coeff_smul, coeff_map, hX_coeff, smul_eq_mul, Basis.coord_apply]
  conv_rhs => rw [← ζ.sum_repr (v.coeff n)]
  exact sum_congr rfl fun b _ => by rw [Algebra.smul_def, mul_comm]

variable {F B K W L G V J I V' N N' Sy Bx E : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype Sy] [Fintype Bx] [Fintype E] {s dd dl μ k₀ t' : ℕ}

section
variable (y : Layout F B J μ k₀) (a : Arith K W J I V' N N' Sy Bx dl)
noncomputable def cmpH (j : J) : B[X] →+ F[X] := .mk' (fun f => y.cmp f j) fun f g => by
  simp [Layout.cmp, mul_add]
lemma cmp_add (f g : B[X]) (j : J) : y.cmp (f + g) j = y.cmp f j + y.cmp g j := (cmpH y j).map_add f g
lemma cmp_neg (f : B[X]) (j : J) : y.cmp (-f) j = - y.cmp f j := (cmpH y j).map_neg f
lemma cmp_zero (j : J) : y.cmp 0 j = 0 := (cmpH y j).map_zero
lemma cmp_sum {ι : Type} (t : Finset ι) (f : ι → B[X]) (j : J) : y.cmp (∑ i ∈ t, f i) j = ∑ i ∈ t, y.cmp (f i) j :=
  map_sum (cmpH y j) f t
lemma cmp_lift (g : F[X]) (f : B[X]) (j : J) : y.cmp (y.lift g * f) j = g * y.cmp f j := by
  rw [Layout.cmp, mul_left_comm, rd_lift]; rfl
lemma pp_eq {f : W → B[X]} (hf : ∀ i, (f i).degree < (μ * k₀ : ℕ)) : y.pp f = fun i => y.cmp (f i) :=
  funext fun i => funext fun j => y.pr_fix _ (y.cmp_deg j _ _ (hf i))

noncomputable def CB (γ : W → J → K) : (W → B[X]) →+ K[X] := .mk' (fun f => comb γ fun i => y.cmp (f i))
  fun f g => by simp [comb, cmp_add, mul_add, sum_add_distrib]
lemma CB_γ (r : K × K × K) (f : W → B[X]) : CB y (a.γ r) f = a.wZ (fun i => y.cmp (f i)) r := comb_γ a r _
lemma CB_γ0 (r : K × K × K) (f : W → B[X]) : CB y (a.γ0 r) f = a.w0Z (fun i => y.cmp (f i)) r := comb_γ0 a r _
lemma CB_γw (p : Bx → W × J) (f : W → B[X]) :
    CB y (a.γw p) f = ∑ b, a.ζ b • (y.cmp (f (p b).1) (p b).2).map (algebraMap F K) := comb_γw a p _
noncomputable def PS (r : K × K × K) : K[X] →+ K := .mk' (a.Ψ r) fun u v => by
  simp [Arith.Ψ, mul_add, sum_add_distrib]
noncomputable def SUM : (W → B[X]) →+ K := ∑ r ∈ a.D 0 ×ˢ a.D 1 ×ˢ a.D 2, (PS a r).comp (CB y (a.γ0 r))
lemma SUM_eq (g : W → B[X]) :
    SUM y a g = ∑ r ∈ a.D 0 ×ˢ a.D 1 ×ˢ a.D 2, a.Ψ r (a.w0Z (fun i => y.cmp (g i)) r) := by
  simp only [SUM, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, CB_γ0]; rfl
lemma γ_split (r : K × K × K) (f : W → B[X]) : CB y (a.γ r) f =
    ∑ p ∈ a.cells, a.L3 p r • a.cellRow (fun i => y.cmp (f i)) p + a.Lg 2 a.ν (co r 2) • CB y (a.γw a.wN) f := by
  rw [CB_γ, CB_γw]; rfl
lemma γ0_split (r : K × K × K) (f : W → B[X]) : CB y (a.γ0 r) f = CB y (a.γw a.wQ0) f +
    ∑ i, ∑ e : Fin 5, co r i ^ ((e : ℕ) + 1) • CB y (a.γw (a.wQ i e)) f := by
  simp only [CB_γ0, CB_γw]; rfl
lemma Lg_ne {i : Fin 3} {p z : K} (hz : z ∉ a.D i) : a.Lg i p z ≠ 0 := by
  rw [Arith.Lg, Lagrange.basis, eval_prod]
  refine prod_ne_zero_iff.2 fun q hq => ?_
  simp only [Lagrange.basisDivisor, id, eval_mul, eval_C, eval_sub, eval_X]
  exact mul_ne_zero (inv_ne_zero (sub_ne_zero.2 (mem_erase.1 hq).1.symm))
    (sub_ne_zero.2 fun e => hz (e ▸ (mem_erase.1 hq).2))
end

variable {x : First B K W L G V s dd} {y : Layout F B J μ k₀} {a : Arith K W J I V' N N' Sy Bx dl}
  (P : Plan x y a E t')

def CG : AddSubgroup (W → B[X]) where
  carrier := {g | (∀ i, (g i).degree < (μ * k₀ : ℕ)) ∧ P.Coin g}
  zero_mem' := ⟨by simp [← Nat.cast_mul, - Nat.cast_mul], by simp [cmp_zero], by simp, by simp [cmp_zero],
    by simp [cmp_zero], by simp [cmp_zero], by rw [← SUM_eq, map_zero]⟩
  add_mem' := fun {f g} ⟨a1, a2⟩ ⟨b1, b2⟩ => ⟨fun i => deg_add_lt (a1 i) (b1 i),
    fun i j h => by rw [Pi.add_apply, cmp_add]; exact deg_add_lt (a2.cell i j h) (b2.cell i j h),
    fun i h => by simp [a2.zero i h, b2.zero i h],
    fun i j h h' h'' => by simp [cmp_add, a2.other i j h h' h'', b2.other i j h h' h''],
    fun b => by rw [Pi.add_apply, cmp_add]; exact add_mem (a2.q0 b) (b2.q0 b),
    fun i e b => by rw [Pi.add_apply, cmp_add]; exact add_mem (a2.q i e b) (b2.q i e b),
    by rw [← SUM_eq, map_add, SUM_eq, SUM_eq, a2.sum, b2.sum, add_zero]⟩
  neg_mem' := fun {f} ⟨a1, a2⟩ => ⟨fun i => by simpa using a1 i,
    fun i j h => by simpa [cmp_neg] using a2.cell i j h, fun i h => by simp [a2.zero i h],
    fun i j h h' h'' => by simp [cmp_neg, a2.other i j h h' h''],
    fun b => by simpa [cmp_neg] using a2.q0 b, fun i e b => by simpa [cmp_neg] using a2.q i e b,
    by rw [← SUM_eq, map_neg, SUM_eq, a2.sum, neg_zero]⟩

/-- coins that move N on H only -/
noncomputable def C0 : AddSubgroup (W → B[X]) := CG P ⊓ (degreeLT K t').toAddSubgroup.comap (CB y (a.γw a.wN))
lemma mem_C0 {g : W → B[X]} : g ∈ C0 P ↔ g ∈ CG P ∧ (CB y (a.γw a.wN) g).degree < t' :=
  and_congr_right fun _ => mem_degreeLT

lemma cellRow_lt {g : W → B[X]} (h : ∀ i j, P.kind i = .cell → (y.cmp (g i) j).degree < t') (p : K × K × K) :
    (a.cellRow (fun i => y.cmp (g i)) p).degree < t' := by
  rw [Arith.cellRow]
  rcases e : a.cell p with _ | q
  · simp
  · simpa [Arith.row] using h _ _ (P.cells p q e)

lemma quiet {g : W → B[X]} (h : g ∈ C0 P) (r : K × K × K) : (CB y (a.γ r) g).degree < t' := by
  rw [γ_split]
  exact deg_add_lt (deg_sum_lt _ fun p _ => (degree_smul_le _ _).trans_lt (cellRow_lt P h.1.2.cell p))
    ((degree_smul_le _ _).trans_lt ((mem_C0 P).1 h).2)

include P in
lemma sym_add (v : K[X]) {u : K[X]} (h : u.degree < t') : a.sym (v + u) = a.sym v := by
  funext c s
  simp [Arith.sym, P.noH _ u h]

lemma slot_kind (q) : P.kind (a.slot q).1 = .wide ∨ P.kind (a.slot q).1 = .prime := by
  by_cases h : q = (none, P.b₀)
  · exact .inr ((P.prime _).2 (by rw [h]; rfl))
  · exact .inl (P.wide q h)

lemma no_cells {g : W → B[X]} (h : ∀ i, P.kind i = .cell → g i = 0) (r : K × K × K) :
    CB y (a.γ r) g = a.Lg 2 a.ν (co r 2) • CB y (a.γw a.wN) g := by
  rw [γ_split, sum_eq_zero, zero_add]
  intro p _
  rw [Arith.cellRow]
  rcases e : a.cell p with _ | q
  · simp
  · simp [Arith.row, h _ (P.cells p q e), cmp_zero]

lemma no_Q {g : W → B[X]} (h : ∀ q b, y.cmp (g (a.slot (some q, b)).1) (a.slot (some q, b)).2 = 0)
    (r : K × K × K) : CB y (a.γ0 r) g = 0 := by
  have h0 : ∀ b, y.cmp (g (a.wQ0 b).1) (a.wQ0 b).2 = 0 := h none
  have h1 : ∀ i e b, y.cmp (g (a.wQ i e b).1) (a.wQ i e b).2 = 0 := fun i e => h (some (i, e))
  simp [γ0_split, CB_γw, h0, h1]

lemma coin_of {g : W → B[X]} (h1 : ∀ i, (g i).degree < (μ * k₀ : ℕ))
    (h2 : ∀ i j, P.kind i = .cell → (y.cmp (g i) j).degree < t') (h3 : ∀ i, P.kind i = .zero → g i = 0)
    (h4 : ∀ i j, P.kind i = .wide → (∀ u, j ≠ P.ph0 u) → (∀ q, a.slot q ≠ (i, j)) → y.cmp (g i) j = 0)
    (h : ∀ q b, y.cmp (g (a.slot (some q, b)).1) (a.slot (some q, b)).2 = 0) : g ∈ CG P :=
  ⟨h1, h2, h3, h4, fun b => (show y.cmp (g (a.wQ0 b).1) (a.wQ0 b).2 = 0 from h none b) ▸ zero_mem _,
    fun i e b => (show y.cmp (g (a.wQ i e b).1) (a.wQ i e b).2 = 0 from h (some (i, e)) b) ▸ zero_mem _,
    sum_eq_zero fun r _ => by rw [← CB_γ0, no_Q h]; exact (PS a r).map_zero⟩

/-- coins that no wide row sees -/
lemma silent {g : W → B[X]} (h1 : ∀ i, (g i).degree < (μ * k₀ : ℕ))
    (h2 : ∀ i j, P.kind i = .cell → (y.cmp (g i) j).degree < t') (h3 : ∀ i, P.kind i = .zero → g i = 0)
    (h4 : ∀ i j, P.kind i = .wide → (∀ u, j ≠ P.ph0 u) → y.cmp (g i) j = 0)
    (h5 : y.cmp (g (a.wN P.b₀).1) (a.wN P.b₀).2 = 0) :
    g ∈ C0 P ∧ CB y (a.γw a.wN) g = 0 ∧ ∀ r, CB y (a.γ0 r) g = 0 := by
  have h : ∀ q, y.cmp (g (a.slot q).1) (a.slot q).2 = 0 := fun q => by
    by_cases e : q = (none, P.b₀)
    · rw [e]; exact h5
    · exact h4 _ _ (P.wide q e) (P.phase q)
  have h0 : CB y (a.γw a.wN) g = 0 := by
    simp [CB_γw, show ∀ b, y.cmp (g (a.wN b).1) (a.wN b).2 = 0 from fun b => h (none, b)]
  exact ⟨(mem_C0 P).2 ⟨coin_of P h1 h2 h3 (fun i j a b _ => h4 i j a b) fun q b => h _, by simp [h0]⟩, h0,
    no_Q fun q b => h _⟩

/-- rows with given wide rows -/
lemma ex_rows (val : Option (Option (Fin 3 × Fin 5)) × Bx → F[X]) (hv : ∀ q, (val q).degree < k₀) :
    ∃ g : W → B[X], (∀ i, (g i).degree < (μ * k₀ : ℕ)) ∧ (∀ q, y.cmp (g (a.slot q).1) (a.slot q).2 = val q) ∧
      (∀ i j, (∀ q, a.slot q ≠ (i, j)) → y.cmp (g i) j = 0) ∧
      ∀ i, P.kind i ≠ .wide → P.kind i ≠ .prime → g i = 0 := by
  have c : ∀ i j, y.cmp (∑ j, y.lift (Function.extend a.slot val 0 (i, j)) * P.b j) j =
      Function.extend a.slot val 0 (i, j) := fun i j => by simp [cmp_sum, cmp_lift, P.dual]
  have z : ∀ p, (∀ q, a.slot q ≠ p) → Function.extend a.slot val 0 p = 0 := fun p h =>
    Function.extend_apply' _ _ _ fun ⟨q, e⟩ => h q e
  refine ⟨fun i => ∑ j, y.lift (Function.extend a.slot val 0 (i, j)) * P.b j, fun i => deg_sum_lt _ fun j _ => ?_,
    fun q => (c _ _).trans (P.own.extend_apply _ _ q), fun i j h => (c _ _).trans (z _ h), fun i h h' =>
      sum_eq_zero fun j _ => ?_⟩
  · have : (Function.extend a.slot val (0 : W × J → F[X]) (i, j)).degree < k₀ := by
      by_cases h : ∃ q, a.slot q = (i, j)
      · obtain ⟨q, e⟩ := h
        rw [← e, P.own.extend_apply]; exact hv q
      · rw [z _ fun q e => h ⟨q, e⟩]; simp
    rcases (deg_lt_iff _ _).1 this with h | h
    · simp [h, lift_eq, ← Nat.cast_mul, - Nat.cast_mul]
    · exact deg_mul_lt (lift_deg y _).le (P.b_deg j) (by nlinarith)
  · rw [z _ fun q e => by have := slot_kind P q; rw [e] at this; tauto]; simp [lift_eq]

lemma fixN {r : K × K × K} (hr : r.2.2 ∉ a.D 2) {u : K[X]} {n : ℕ} (hu : u.degree < n) (hn : n ≤ k₀) :
    ∃ g ∈ CG P, CB y (a.γ r) g = u ∧ (CB y (a.γw a.wN) g).degree < n ∧ (∀ r, CB y (a.γ0 r) g = 0) ∧
      ∀ i, P.kind i = .cell → g i = 0 := by
  have h0 : a.Lg 2 a.ν (co r 2) ≠ 0 := Lg_ne a hr
  have hd : ((a.Lg 2 a.ν (co r 2))⁻¹ • u).degree < n := (degree_smul_le _ _).trans_lt hu
  obtain ⟨g, g1, g2, g3, g4⟩ := ex_rows P
    (fun q => q.1.elim (piX (P.ζ.coord q.2) ((a.Lg 2 a.ν (co r 2))⁻¹ • u)) fun _ => 0) fun q => by
      rcases q with ⟨_ | q, b⟩
      · exact deg_lt_mono (hX_deg _ hd) hn
      · simp
  have c : ∀ i, P.kind i = .cell → g i = 0 := fun i h => g4 i (by simp [h]) (by simp [h])
  have e : CB y (a.γw a.wN) g = (a.Lg 2 a.ν (co r 2))⁻¹ • u := by
    rw [CB_γw, P.hζ, ← coords P.ζ (_ • u)]
    exact sum_congr rfl fun b _ => by rw [show y.cmp (g (a.wN b).1) (a.wN b).2 = _ from g2 (none, b)]; rfl
  exact ⟨g, coin_of P g1 (fun i j h => by simp [c i h, cmp_zero]) (fun i h => g4 i (by simp [h]) (by simp [h]))
    (fun i j _ _ => g3 i j) fun q b => g2 _, by rw [no_cells P c, e, smul_inv_smul₀ h0], e ▸ hd,
    no_Q fun q b => g2 _, c⟩

/-- phase 0 takes any values on points with distinct images -/
lemma phase0 (hμ : 1 ≤ μ) {T : Finset B} (hT : Set.InjOn (fun z : B => aeval z y.σ) T) (v : B → B) :
    ∃ g : B[X], g.degree < (μ * #T : ℕ) ∧ (∀ z ∈ T, g.eval z = v z) ∧ ∀ j, (∀ u, j ≠ P.ph0 u) → y.cmp g j = 0 := by
  set q := Lagrange.interpolate T (fun z : B => aeval z y.σ) v
  refine ⟨q.comp (y.σ.map (algebraMap F B)), ?_, fun z hz => ?_, fun j h => ?_⟩
  · rcases (deg_lt_iff _ _).1 (Lagrange.degree_interpolate_lt v hT) with h | h
    · simp [q, h, ← Nat.cast_mul, - Nat.cast_mul, - Lagrange.interpolate_apply]
    · refine nat_lt ?_
      rw [natDegree_comp, natDegree_map, y.deg]; nlinarith
  · rw [eval_comp, eval_map_algebraMap]
    exact Lagrange.eval_interpolate_at_node v hT hz
  · rw [← coords P.e q, Polynomial.sum_comp, cmp_sum]
    refine sum_eq_zero fun u _ => ?_
    rw [smul_comp, ← map_comp, smul_eq_C_mul, mul_comm, ← P.b_ph0]
    exact (cmp_lift y _ _ _).trans (by rw [P.dual, if_neg (h u).symm, mul_zero])
end ClaimLayer.LayerProofs
