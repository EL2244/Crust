import LayoutProtocol.ProtocolSimulator
/-! The simulation of the layout protocol, for an inner argument without polynomial symbols and any group of tapes. -/
open Polynomial Finset Module
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace ClaimLayer.LayerProofs
theorem equiv_of_law {A X : Type} [Fintype A] {U U' : A → X} (h : ∀ E : X → Prop, Pr (fun c => E (U c)) = Pr fun c => E (U' c)) : ∃ e : A ≃ A, ∀ c, U c = U' (e c) := by
  refine ⟨Equiv.ofFiberEquiv fun z => Fintype.equivOfCardEq ?_, fun c => (Equiv.ofFiberEquiv_map _ c).symm⟩
  rcases isEmpty_or_nonempty A with _ | _
  · simp
  have := h (· = z)
  rw [Pr, Pr, div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at this
  rw [Fintype.card_subtype, Fintype.card_subtype]; convert this
variable {F B K W L G V J I V' I0 V0 N N' Sy Bx E : Type} [Field F] [Field B] [Field K] [Algebra F B] [Algebra F K]
  [Algebra B K] [IsScalarTower F B K] [Fintype F] [Fintype B] [Fintype K] [Fintype W] [Fintype L] [Fintype V]
  [Fintype J] [Fintype I] [Fintype I0] [Fintype Sy] [Fintype Bx] [Fintype E] {s dd dl μ k₀ t' : ℕ}
variable {x : First B K W L G V s dd} {y : Layout F B J μ k₀} {a : Arith K W J I0 V0 N N' Sy Bx dl}
  (P : Plan x y a E t') (n : Inner F K W J I V' dl)
structure Gv : Prop where
  D : n.D = a.D
  dg : ∀ i, n.dg i = 5 * (#(a.D i) - 1)
  γ : n.γ = a.γ
  γ0 : n.γ0 = a.γ0
  fin : ∀ l r v (u : K[X]) v0 u0, u.degree < t' → n.fin l r (v + u) (v0 + u0) = n.fin l r v v0 + a.Ψ r u0
  lhs : ∀ ι (w u : W → J → F[X]), (∀ i j, P.kind i = .cell → (u i j).degree < t') → n.lhs ι (w + u) = n.lhs ι w
  c0 : ∀ w, n.c0 w = ∑ r ∈ a.D 0 ×ˢ a.D 1 ×ˢ a.D 2, a.Ψ r (comb (a.γ0 r) w)
structure St (l : V' → K) (r : K × K × K) (f : W → B[X]) : Prop where
  deg : ∀ i, (f i).degree < (μ * k₀ : ℕ)
  off : ∀ i, P.kind i = .zero → f i = 0
  v0 : comb (n.γ0 r) (y.pp f) = 0
  sum : n.c0 (y.pp f) + ∑ ι, monv (n.lam ι) l * n.lhs ι (y.pp f) = ∑ ι, monv (n.lam ι) l * n.y ι
theorem Gv.of {n : Inner F K W J I0 V0 dl} (h : a.Gives n) : Gv P n := by
  refine ⟨h.D, h.dg, h.γ, h.γ0, fun l r v u v0 u0 d => ?_, fun ι w u d => ?_, fun w => by rw [h.c0]; simp only [comb_γ0]⟩
  · rw [h.fin, Arith.fin, Arith.fin, sym_add P _ d, add_assoc]; exact congrArg _ ((PS a _).map_add _ _)
  · rw [h.lhs]
    refine sum_congr rfl fun p _ => ?_
    rw [← sym_add P (a.cellRow w p) (u := a.cellRow u p)] <;> simp only [Arith.cellRow] <;> rcases e : a.cell p with _ | q
    · simp
    · simp [Arith.row]
    · simp [← Nat.cast_withBot]
    · exact degree_map_le.trans_lt (d _ _ (P.cells p q e))
variable {P n} (hn : Gv P n)
include hn
lemma c0_eq {f : W → B[X]} (hf : ∀ i, (f i).degree < (μ * k₀ : ℕ)) : n.c0 (y.pp f) = SUM y a f := by
  rw [hn.c0, pp_eq y hf, SUM_eq]; exact sum_congr rfl fun r _ => congrArg _ (CB_γ0 y a r f)
lemma keep' {f : W → B[X]} (hf : ∀ i, (f i).degree < (μ * k₀ : ℕ)) {g : W → B[X]} (hg : g ∈ CG P) : (∀ i, ((f + g) i).degree < (μ * k₀ : ℕ)) ∧
      (∀ ι, n.lhs ι (y.pp (f + g)) = n.lhs ι (y.pp f)) ∧ n.c0 (y.pp (f + g)) = n.c0 (y.pp f) := by
  have d : ∀ i, ((f + g) i).degree < (μ * k₀ : ℕ) := fun i => deg_add_lt (hf i) (hg.1 i)
  refine ⟨d, fun ι => ?_, ?_⟩
  · rw [pp_eq y d, pp_eq y hf, ← hn.lhs ι (fun i => y.cmp (f i)) _ hg.2.cell]
    exact congrArg _ (funext₂ fun i j => cmp_add y _ _ j)
  · rw [c0_eq hn d, c0_eq hn hf, map_add, SUM_eq _ _ g, hg.2.sum, add_zero]
lemma Φ_eq' {f : W → B[X]} (hf : ∀ i, (f i).degree < (μ * k₀ : ℕ)) (l : V' → K) (u v w : K) :
    n.Φ (y.pp f) l u v w = n.fin l (u, v, w) (CB y (a.γ (u, v, w)) f) (CB y (a.γ0 (u, v, w)) f) := by
  rw [n.last _ l (u, v, w), hn.γ, hn.γ0, pp_eq y hf]; rfl
lemma Φ_add' {f g : W → B[X]} (hf : ∀ i, (f i).degree < (μ * k₀ : ℕ)) (hg : g ∈ C0 P) (l : V' → K) (u v w : K) :
    n.Φ (y.pp (f + g)) l u v w = n.Φ (y.pp f) l u v w + a.Ψ (u, v, w) (CB y (a.γ0 (u, v, w)) g) := by
  rw [Φ_eq' hn (f := f + g) fun i => deg_add_lt (hf i) (hg.1.1 i), Φ_eq' hn hf, map_add, map_add, hn.fin _ _ _ _ _ _ (quiet P hg _)]
theorem Z1_gen (hμ : 1 ≤ μ) (hg : 2 ≤ finrank B K)
    (τ : K →ₗ[B] B) (l₀ : L) (κs : K) (hκ : ∀ l, τ (x.κ l * κs) = if l = l₀ then 1 else 0)
    (𝓘 : Finset W) (h𝓘 : ∀ i ∈ 𝓘, P.kind i = .cell) (iM : W) (hM : x.num iM = (none, l₀))
    (o : Coin1 K V s) (l : V' → K) (r : K × K × K) (hr : ∀ i, co r i ∉ n.D i) (c : Coin6 F B K 𝓘 s)
    (T : Finset B) (h1 : ∀ a ∈ T, (Mod o.1).eval (algebraMap B K a) ≠ 0)
    (h2 : CoprimeCoords x.κ τ κs o.1 c.1.2.2)
    (hT : Set.InjOn (fun z : B => aeval z y.σ) T) (t1 : #T ≤ μ * t')
    (t2 : #T + finrank F K ≤ k₀) (t3 : 2 * s + #T ≤ μ * k₀)
    (f f' : W → B[X]) (hf : St P n l r f) (hf' : St P n l r f') {H : Type} [AddCommGroup H] [Fintype H] (p : H →+ (W → B[X]))
    (pm : ∀ M, p M ∈ CG P) (ps : ∀ g ∈ CG P, ∃ M, p M = g) :
    ∃ e : H ≃ H, ∀ M, fullView x y n τ 𝓘 iM o l r c T (f + p M) = fullView x y n τ 𝓘 iM o l r c T (f' + p (e M)) := by
  obtain ⟨r₁, r₂, r₃⟩ := r
  have hD := hn.D
  rw [hD] at hr
  set FV := fullView x y n τ 𝓘 iM o l (r₁, r₂, r₃) c T with hFV
  have cb : ∀ (γ : W → J → K) {f : W → B[X]}, (∀ i, (f i).degree < (μ * k₀ : ℕ)) → comb γ (y.pp f) = CB y γ f :=
    fun γ f hf => by rw [pp_eq y hf]; rfl
  have step : ∀ {f f' g : W → B[X]}, (∀ i, (f i).degree < (μ * k₀ : ℕ)) → (∀ i, (f' i).degree < (μ * k₀ : ℕ)) →
      g ∈ C0 P → FV f = FV f' → FV (f + g) = FV (f' + g) := fun {f f' g} d d' hg e => by
    simp only [hFV, fullView, Prod.mk.injEq, funext_iff, cb _ d, cb _ d'] at e
    simp only [hFV, fullView, Prod.mk.injEq, funext_iff, Φ_add' hn d hg, Φ_add' hn d' hg, sum_add_distrib,
      cb _ (f := f + g) fun i => deg_add_lt (d i) (hg.1.1 i), cb _ (f := f' + g) fun i => deg_add_lt (d' i) (hg.1.1 i),
      map_add, view_add, e, implies_true, and_self]
  obtain ⟨gN, mN, eN, -, qN, -⟩ := fixN P (r := (r₁, r₂, r₃)) (hr 2) (u := CB y (a.γ (r₁, r₂, r₃)) (f - f'))
    (comb_deg _ fun i j => y.cmp_deg j _ _ (deg_sub_lt (hf.deg i) (hf'.deg i))) le_rfl
  have main : ∀ g ∈ CG P, ∃ g₀ ∈ C0 P, FV (f + g) = FV (f' + (g + gN) + g₀) := fun g hg => by
    obtain ⟨u1, u2, u3⟩ := keep' hn hf.deg hg
    obtain ⟨v1, v2, v3⟩ := keep' hn hf'.deg (add_mem hg mN)
    set A := f + g with hA
    set A' := f' + (g + gN) with hA'
    have ev : CB y (a.γ (r₁, r₂, r₃)) A = CB y (a.γ (r₁, r₂, r₃)) A' := by
      simp only [hA, hA', map_add, eN, map_sub]; ring
    have ev0 : CB y (a.γ0 (r₁, r₂, r₃)) A = CB y (a.γ0 (r₁, r₂, r₃)) A' := by
      have a1 := hf.v0
      have a2 := hf'.v0
      rw [cb _ hf.deg, hn.γ0] at a1
      rw [cb _ hf'.deg, hn.γ0] at a2
      simp only [hA, hA', map_add, qN, a1, a2, add_zero]
    obtain ⟨P₁, d1, e1⟩ := sum_poly (n.D 1) fun b => sum_poly (n.D 2) fun c => n.deg0 (y.pp A) l b c
    obtain ⟨P₂, d2, e2⟩ := sum_poly (n.D 2) fun c => n.deg1 (y.pp A) l r₁ c
    obtain ⟨P₃, d3, e3⟩ := n.deg2 (y.pp A) l r₁ r₂
    obtain ⟨Q₁, d1', e1'⟩ := sum_poly (n.D 1) fun b => sum_poly (n.D 2) fun c => n.deg0 (y.pp A') l b c
    obtain ⟨Q₂, d2', e2'⟩ := sum_poly (n.D 2) fun c => n.deg1 (y.pp A') l r₁ c
    obtain ⟨Q₃, d3', e3'⟩ := n.deg2 (y.pp A') l r₁ r₂
    rw [hn.dg] at d1 d2 d3 d1' d2' d3'
    have s1 : ∑ z ∈ a.D 0, (P₁ - Q₁).eval z = 0 := by
      simp only [← hD, eval_sub, sum_sub_distrib, e1, e1', n.grid, u3, v3, u2, v2, hf.sum, hf'.sum, sub_self]
    have s2 : ∑ z ∈ a.D 1, (P₂ - Q₂).eval z = (P₁ - Q₁).eval r₁ := by
      simp only [← hD, eval_sub, sum_sub_distrib, e1, e1', e2, e2']
    have s3 : ∑ z ∈ a.D 2, (P₃ - Q₃).eval z = (P₂ - Q₂).eval r₂ := by
      simp only [← hD, eval_sub, sum_sub_distrib, e3, e3', e2, e2']
    have s4 : (P₃ - Q₃).eval r₃ = 0 := by rw [eval_sub, e3, e3', Φ_eq' hn u1, Φ_eq' hn v1, ev, ev0, sub_self]
    have l1 : a.Lg 0 (a.o 0) r₁ ≠ 0 := Lg_ne a (hr 0)
    have l2 : a.Lg 1 (a.o 1) r₂ ≠ 0 := Lg_ne a (hr 1)
    have dL : ∀ i (c : K), (C c * Lagrange.basis (a.D i) id (a.o i)).natDegree ≤ 5 * (#(a.D i) - 1) := fun i c => by
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [Lagrange.natDegree_basis (Set.injOn_id _) (a.ho i)]; omega
    have eL : ∀ i z, (Lagrange.basis (a.D i) id (a.o i)).eval z = a.Lg i (a.o i) z := fun _ _ => rfl
    generalize hΔ1 : P₁ - Q₁ = Δ₁ at s1 s2
    generalize hΔ2 : P₂ - Q₂ = Δ₂ at s2 s3
    generalize hΔ3 : P₃ - Q₃ = Δ₃ at s3 s4
    set π₁ := Δ₁ - C (Δ₁.eval r₁ / a.Lg 0 (a.o 0) r₁) * Lagrange.basis (a.D 0) id (a.o 0) with h₁
    set π₂ := C (a.Lg 0 (a.o 0) r₁)⁻¹ * (Δ₂ - C (Δ₂.eval r₂ / a.Lg 1 (a.o 1) r₂) *
      Lagrange.basis (a.D 1) id (a.o 1)) with h₂
    set π₃ := C (a.Lg 0 (a.o 0) r₁ * a.Lg 1 (a.o 1) r₂)⁻¹ * Δ₃ with h₃
    have z1 : π₁.eval r₁ = 0 := by simp only [h₁, eval_sub, eval_mul, eval_C, eL]; field_simp; ring
    have z2 : π₂.eval r₂ = 0 := by simp only [h₂, eval_sub, eval_mul, eval_C, eL]; field_simp; ring
    have w2 : ∑ z ∈ a.D 1, π₂.eval z = (a.Lg 0 (a.o 0) r₁)⁻¹ * (Δ₁.eval r₁ - Δ₂.eval r₂ / a.Lg 1 (a.o 1) r₂) := by
      simp only [h₂, eval_sub, eval_mul, eval_C, eL, ← mul_sum, sum_sub_distrib, s2, sum_Lg, mul_one]
    have w3 : ∑ z ∈ a.D 2, π₃.eval z = (a.Lg 0 (a.o 0) r₁ * a.Lg 1 (a.o 1) r₂)⁻¹ * Δ₂.eval r₂ := by
      simp only [h₃, eval_mul, eval_C, ← mul_sum, s3]
    obtain ⟨g2, m2, -, c2, q2, eΨ⟩ := fixQ P (r₁, r₂, r₃) ![π₁, π₂, π₃] (fun i => by
        fin_cases i
        · exact (natDegree_sub_le _ _).trans (max_le (hΔ1 ▸ (natDegree_sub_le _ _).trans (max_le d1 d1')) (dL 0 _))
        · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
            (max_le (hΔ2 ▸ (natDegree_sub_le _ _).trans (max_le d2 d2')) (dL 1 _)))
        · exact (natDegree_C_mul_le _ _).trans (hΔ3 ▸ (natDegree_sub_le _ _).trans (max_le d3 d3')))
      (fun i => by
        fin_cases i
        · exact z1
        · exact z2
        · show π₃.eval r₃ = 0
          rw [h₃, eval_mul, s4, mul_zero])
    replace m2 := m2 (by
        rw [Fin.sum_univ_three]
        show ∑ z ∈ a.D 0, π₁.eval z + ∑ z ∈ a.D 1, π₂.eval z + ∑ z ∈ a.D 2, π₃.eval z = 0
        rw [w2, w3]
        simp only [h₁, eval_sub, eval_mul, eval_C, eL, ← mul_sum, sum_sub_distrib, s1, sum_Lg]
        field_simp; ring)
    replace eΨ : ∀ u v w, a.Ψ (u, v, w) (CB y (a.γ0 (u, v, w)) g2) =
      a.Lg 1 (a.o 1) v * a.Lg 2 (a.o 2) w * π₁.eval u + a.Lg 0 (a.o 0) u * a.Lg 2 (a.o 2) w * π₂.eval v +
        a.Lg 0 (a.o 0) u * a.Lg 1 (a.o 1) v * π₃.eval w := eΨ
    obtain ⟨g', m', q', c', vw⟩ := lin_onto P hμ ‹_› τ l₀ κs hκ 𝓘 h𝓘 iM hM o (r₁, r₂, r₃) (hr 2) c.1.1 c.1.2.1 c.1.2.2
      c.2 T h1 h2 hT t1 t2 t3 (A - A' - g2) (fun i => deg_sub_lt (deg_sub_lt (u1 i) (v1 i)) (m2.1.1 i))
      (fun i k => by simp [hA, hA', hf.off i k, hf'.off i k, mN.2.zero i k, m2.1.2.zero i k])
      (by simp [ev, c2]) (by simp [ev0, q2])
    have m0 := add_mem m2 m'
    refine ⟨g2 + g', m0, ?_⟩
    simp only [hFV, fullView, Prod.mk.injEq, funext_iff, Φ_add' hn v1 m0, sum_add_distrib, cb _ u1,
      cb _ (f := A' + (g2 + g')) fun i => deg_add_lt (v1 i) (m0.1.1 i), map_add, q', add_zero, eΨ, hn.γ, hn.γ0,
      ← e1, ← e1', c', c2, q2, map_sub, ev, ev0]
    simp only [← e2, ← e2']
    simp only [← e3, ← e3', hD, ← sum_mul, ← mul_sum, sum_Lg, mul_one, one_mul, w2, w3, z1, z2]
    refine ⟨⟨fun z => ?_, fun z => ?_, fun z => ?_⟩, by simp, ?_⟩
    · rw [h₁, eq_add_of_sub_eq hΔ1]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eL]; field_simp; ring
    · rw [h₂, eq_add_of_sub_eq hΔ2]
      simp only [eval_add, eval_sub, eval_mul, eval_C, eL]; field_simp; ring
    · rw [h₃, eq_add_of_sub_eq hΔ3]
      simp only [eval_add, eval_mul, eval_C]; field_simp; ring
    · rw [← add_assoc, view_add (f := A' + g2), vw, ← view_add]
      congr 1
      abel
  obtain ⟨nN, rfl⟩ := ps gN mN
  exact equiv_of_law (U' := fun M => FV (f' + p M)) (law_shift ((C0 P).comap p) _ _ nN fun M => by
      obtain ⟨g₀, h0, e⟩ := main _ (pm M)
      obtain ⟨M₀, rfl⟩ := ps g₀ h0.1
      refine ⟨M₀, h0, fun g hg => ?_⟩
      have := step (f' := f' + (p M + p nN) + p M₀) (keep' hn hf.deg (pm M)).1
        (fun i => deg_add_lt ((keep' hn hf'.deg (add_mem (pm M) mN)).1 i) (h0.1.1 i)) hg e
      simpa only [map_add, add_assoc] using this)
end ClaimLayer.LayerProofs
