import GowersFour.Marton
import GowersFour.FreimanRuzsa.Misfit
/-!
# Equations that hold rarely, but exactly

The Balog–Szemerédi–Gowers lemma and the Freiman–Ruzsa theorem, applied to the graph of a map, fit a linear map to it.

The paper conditions on the last point of an additive quadruple all through Section 6. We fix that point once and move
it to the origin, after which the equations read `g a + g b = g (a + b)`, and the paper's reference `w = (a₃, a₄)` is
the sum `a + b`.
-/

noncomputable section

open Law Module Real

namespace GowersFour

variable {p : ℕ} [Fact p.Prime] {G W Ω β : Type} [AddCommGroup G] [Module (ZMod p) G] [Fintype G]
  [AddCommGroup W] [Module (ZMod p) W]

/-! ## Quadruples and pairs -/

/-- The fraction of all additive quadruples `(a + s, a + t, a + s + t, a)` that lie in `A` and on which the discrepancy
of `φ` is `Small`. -/
def quadrupleRate (A : Set G) (φ : G → W) (Small : W → Prop) : ℝ :=
  (unif (G × G × G)).pr fun (a, s, t) =>
    (a + s ∈ A ∧ a + t ∈ A ∧ a + s + t ∈ A ∧ a ∈ A) ∧ Small (φ (a + s) + φ (a + t) - φ (a + s + t) - φ a)

/-- The same for the equation `φ a + φ b = φ (a + b)`. Only `a` is required to lie in `A`. -/
def pairRate (A : Set G) (φ : G → W) (Small : W → Prop) : ℝ :=
  (unif (G × G)).pr fun (a, b) => a ∈ A ∧ Small (φ a + φ b - φ (a + b))

/-- To fit affine maps to quadruples, it is enough to fit them to pairs. -/
theorem fit_of_pairs {Small Near : W → Prop} {r R : ℝ} {A : Set G} {φ : G → W} (h : Large p r (quadrupleRate A φ Small))
    (pairs : ∀ (A : Set G) (φ : G → W), Large p r (pairRate A φ Small) →
      ∃ (L : G →ₗ[ZMod p] W) (c : W), Large p R Pr[a, a ∈ A ∧ Near (φ a - L a - c)]) :
    ∃ (L : G →ₗ[ZMod p] W) (c : W), Large p R Pr[a, a ∈ A ∧ Near (φ a - (L a + c))] := by
  rw [quadrupleRate, pr_unif_prod, ex_unif_eq_expect] at h
  obtain ⟨a, h⟩ := h.exists
  obtain ⟨L, c, fit⟩ := pairs {s | a + s ∈ A} (fun s => φ (a + s) - φ a) <| h.trans <| pr_mono _ fun q hq =>
    ⟨hq.1.1, (congrArg Small (by simp only [add_assoc a]; abel)).mp hq.2⟩
  refine ⟨L, φ a - L a + c, ?_⟩
  rw [← pr_unif_comp (law_add_left a)]
  exact fit.trans (pr_mono _ fun s hs => ⟨hs.1, (congrArg Near (by simp only [map_add]; abel)).mp hs.2⟩)

variable [Finite W]

/-! ## Fitting a linear map -/

/-- **Lemma 6.1.** A graph that is close to anything in the Ruzsa distance is close to the graph of a linear map. -/
theorem exists_fit_of_graph (μ : Law Ω) (a : Ω → G) (g : G → W) (Y : Law (G × W)) :
    ∃ N : G →ₗ[ZMod p] W, (μ.map fun w => g (a w) - N (a w)).entropy ≤
      2 * martonConstant p * d[μ.map fun w => (a w, g (a w)) ; Y] := by
  let X := μ.map fun w => (a w, g (a w))
  obtain ⟨H, near⟩ := polynomial_freiman_ruzsa (p := p) X Y
  obtain ⟨N, hN⟩ := exists_linear_selection H
  have coset {u v : G × W} (e : H.mkQ u = H.mkQ v) : u - v ∈ H := (Submodule.Quotient.eq H).1 e
  -- The coset of `H` determines `a` modulo the shadow of `H`, and `g a - N a` modulo its vertical part.
  have across := entropy_le_add_dim X Prod.fst H.mkQ (H.map (LinearMap.fst _ G W)) fun u _ v _ e => ⟨_, coset e, rfl⟩
  have vertical := entropy_le_add_dim X (fun u => ((0 : G), u.2 - N u.1)) H.mkQ (H ⊓ LinearMap.ker (LinearMap.fst _ G W))
    fun u _ v _ e => ⟨by
      rw [show ((0 : G), u.2 - N u.1) - (0, v.2 - N v.1) = u - v - ((u - v).1, N (u - v).1) by
        ext <;> simp [sub_sub_sub_comm u.2]]
      exact H.sub_mem (coset e) (hN _ (u - v).2 (coset e)), sub_self (0 : G)⟩
  have noisy : (X.map H.mkQ).entropy + dim H * logb 2 p ≤ (X + -uniformOn H).entropy := by
    have silent (t) (ht : t ∈ (X.prod (uniformOn H)).support) : H.mkQ (t.1 + -t.2) = H.mkQ t.1 :=
      (Submodule.Quotient.eq H).2 (by simpa using mem_support_uniformOn.1 (mem_support_prod.1 ht).2)
    have := (X.prod (uniformOn H)).entropy_add_entropy_le (fun t => t.1 + -t.2) Prod.fst (fun t => H.mkQ t.1) (fun t => t)
      (fun s hs t ht e => by rw [← silent s hs, e, silent t ht]) (fun _ _ _ _ => congrArg _)
      fun s _ t _ e e' => Prod.ext e' (by simpa [e'] using e)
    rw [← Law.map_map _ Prod.fst, prod_map_fst, Law.map_id, entropy_prod, entropy_uniformOn] at this
    exact le_of_add_le_add_right (le_of_eq_of_le (by ring) this)
  have graph : X.entropy = (X.map Prod.fst).entropy := μ.entropy_map_congr (fun w => (a w, g (a w))) a
  have residual : (μ.map fun w => g (a w) - N (a w)).entropy ≤ (X.map fun u => ((0 : G), u.2 - N u.1)).entropy :=
    (X.map fun u => ((0 : G), u.2 - N u.1)).entropy_map_le Prod.snd
  rw [ruzsaDist, entropy_uniformOn] at near
  refine ⟨N, show _ ≤ _ * d[X ; Y] from ?_⟩
  linarith [congrArg (· * logb 2 p) (dim_map_add_dim_inf_ker (LinearMap.fst _ G W) H)]

/-- If `g` is additive at a random pair `(a, b)` of almost full entropy, then given `a + b` some linear map fits `g` at
`a`. -/
theorem exists_fit (μ : Law Ω) (a b : Ω → G) (g : G → W) (add : ∀ w ∈ μ.support, g (a w) + g (b w) = g (a w + b w)) :
    ∃ N : G → G →ₗ[ZMod p] W, μ.condEntropy (fun w => g (a w) - N (a w + b w) (a w)) (fun w => a w + b w) ≤
      6 * martonConstant p * (2 * finrank (ZMod p) G * logb 2 p - (μ.map fun w => (a w, b w)).entropy) := by
  let X (w : Ω) := (a w, g (a w))
  let Y (w : Ω) := (b w, g (b w))
  let Z (w : Ω) := X w + Y w
  have onGraph (w) (hw : w ∈ μ.support) : Z w = (a w + b w, g (a w + b w)) := Prod.ext rfl (add w hw)
  have graph (c : Ω → G) : (μ.map fun w => (c w, g (c w))).entropy ≤ finrank (ZMod p) G * logb 2 p :=
    (μ.entropy_comp_le c fun x => (x, g x)).trans (entropy_le_finrank p _)
  have close : ((μ.map Z).ex fun z => d[fibre μ X Z z ; fibre μ Y Z z]) ≤
      3 * (2 * finrank (ZMod p) G * logb 2 p - (μ.map fun w => (a w, b w)).entropy) := by
    refine (balog_szemeredi_gowers μ X Y).trans ?_
    rw [mutualInfo_eq, μ.map_congr_support onGraph]
    linarith [graph a, graph b, graph fun w => a w + b w,
      μ.entropy_comp_le (fun w => (X w, Y w)) fun t => (t.1.1, t.2.1)]
  choose N fit using fun z => exists_fit_of_graph (p := p) (μ.cond (Z · = z)) a g (fibre μ Y Z z)
  refine ⟨fun s => N (s, g s), ?_⟩
  calc _ ≤ μ.condEntropy (fun w => g (a w) - N (Z w) (a w)) Z :=
        μ.condEntropy_mono _ _ _ _ fun w hw w' hw' e => by simp only [onGraph w hw, onGraph w' hw', e, imp_self, and_self]
    _ ≤ 2 * martonConstant p * (μ.map Z).ex fun z => d[fibre μ X Z z ; fibre μ Y Z z] := by
        rw [condEntropy_eq_ex_given μ (fun z w => g (a w) - N z (a w)) Z, ← ex_const_mul]
        exact ex_mono _ fit
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left close (martonConstant_nonneg p)]

/-- The same for a map that depends on a random `y` (Step 1 in the proof of Theorem 2.1). -/
theorem exists_fits (μ : Law Ω) (a b : Ω → G) (y : Ω → β) (g : β → G → W)
    (add : ∀ w ∈ μ.support, g (y w) (a w) + g (y w) (b w) = g (y w) (a w + b w)) :
    ∃ N : G → β → G →ₗ[ZMod p] W,
      μ.condEntropy (fun w => g (y w) (a w) - N (a w + b w) (y w) (a w)) (fun w => (a w + b w, y w)) ≤
        6 * martonConstant p * (2 * finrank (ZMod p) G * logb 2 p - μ.condEntropy (fun w => (a w, b w)) y) := by
  have each (v) (hv : v ∈ (μ.map y).support) := exists_fit (p := p) (μ.cond (y · = v)) a b (g v) fun w hw => by
    obtain ⟨mem, rfl⟩ := (mem_support_cond (show 0 < μ.pr (y · = v) from mass_pos hv)).1 hw
    exact add w mem
  choose! N fit using each
  refine ⟨fun s v => N v s, ?_⟩
  have mean := (μ.map y).ex_mono_support fit
  simp only [condEntropy] at mean
  rw [ex_const_mul, ex_sub, ex_sub, ex_const, ← condEntropy_eq_ex, ← condEntropy_eq_ex, ← condEntropy_eq_ex_given,
    condEntropy_pair'] at mean
  linarith

/-- **The Freiman–Ruzsa theorem for maps.** A map that respects a fraction `p ^ (-r)` of the additive quadruples agrees
with an affine map on a fraction `p ^ (-O(r))` of the points. -/
theorem exact_freiman_ruzsa {r : ℝ} {A : Set G} {g : G → W} (h : Large p r (quadrupleRate A g (· = 0))) :
    ∃ (L : G →ₗ[ZMod p] W) (c : W), Large p ((6 * martonConstant p + 1) * r) Pr[a, a ∈ A ∧ g a - (L a + c) = 0] := by
  refine fit_of_pairs (Near := (· = 0)) h fun A g h => ?_
  obtain ⟨μ, good, full⟩ := h.exists_law
  rw [finrank_prod, Nat.cast_add] at full
  obtain ⟨N, fit⟩ := exists_fit (p := p) μ Prod.fst Prod.snd g fun q hq => sub_eq_zero.1 (good q hq).2
  have mean := ex_misfit_le (p := p) μ Prod.fst (fun q => q.1 + q.2) (fun s a => g a - N s a) fun q hq => (good q hq).1
  have free : μ.entropy - finrank (ZMod p) G * logb 2 p ≤ μ.condEntropy Prod.fst fun q => q.1 + q.2 :=
    sub_le_sub (μ.entropy_map_mono (fun q => q) fun q => (q.1, q.1 + q.2)) (entropy_le_finrank p _)
  obtain ⟨q, hq, typical⟩ := μ.exists_mem_le_ex fun q => misfit p A fun a => g a - N (q.1 + q.2) a
  simp only [sub_eq_zero]
  refine ⟨N (q.1 + q.2), _, (large_pr_mode ⟨_, (good q hq).1⟩ _).mono
    (typical.trans (le_of_mul_le_mul_right ?_ (logb_prime_pos (p := p))))⟩
  rw [Law.map_id] at fit
  linarith [mul_le_mul_of_nonneg_left full (martonConstant_nonneg p)]

end GowersFour
