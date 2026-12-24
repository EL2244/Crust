import QuantumIdealCipher.Square.OneCall

/-! # Moving a symbolic state into another space

The theorem on symbolic execution speaks of formal sums, while the circuits are understood in a universe, which has a
space of words of its own. A circuit only ever sees the span of its input. So a linear map that is injective on this
span carries the whole execution from one space to the other. -/

noncomputable section
namespace QuantumIdealCipher
variable {C W P V V' : Type} [AddCommGroup V] [Module F2 V] [AddCommGroup V'] [Module F2 V'] {K U : Submodule F2 V}
  {ι : V →ₗ[F2] V'} {z z' : C × (W → V)}

/-- The state with `ι` applied to all its words. -/
def mapWords (ι : V →ₗ[F2] V') (z : C × (W → V)) : C × (W → V') := (z.1, fun i => ι (z.2 i))

variable [Fintype W]

theorem passes_map (h : Set.InjOn ι U) (hK : K ≤ U) {x : W → V} (hx : ∀ i, x i ∈ U) (kind : TestKind) :
    Passes (K.map ι) kind (fun i => ι (x i)) = Passes K kind x := by
  have known (a : Form W) : ι (combine x a) ∈ K.map ι ↔ combine x a ∈ K := h.mem_image_iff hK (combine_mem x hx a)
  ext a
  cases kind
  · simpa only [Passes, ← map_combine, map_zero] using h.eq_iff (combine_mem x hx a) U.zero_mem
  · simp only [passes_uniformity_iff, ← map_combine, known]

theorem Symmetries.Alike.of_mapWords {G : Symmetries C W} (h : Set.InjOn ι U) (hz : ∀ i, z.2 i ∈ U)
    (hz' : ∀ i, z'.2 i ∈ U) (alike : G.Alike (K.map ι) (mapWords ι z) (mapWords ι z')) : G.Alike K z z' := by
  obtain ⟨τ, symmetry, fixes⟩ := alike
  refine ⟨τ, symmetry, fun a known => h (combine_mem _ (fun _ => hz' _) a) (combine_mem _ hz a) ?_⟩
  rw [map_combine, map_combine]
  exact fixes a ⟨_, known, map_combine ..⟩

variable [DecidableEq W]

/-- The words never leave a subspace that contains the input. -/
theorem TestCircuit.run_mem (T : TestCircuit C W) (hz : ∀ i, z.2 i ∈ U) (i : W) : (T.run K z).2 i ∈ U := by
  induction T generalizing z with
  | nil => exact hz i
  | cons S T ih =>
    refine ih fun j => ?_
    simp only [Step.run_eq]
    exact combine_mem _ hz _

theorem run_mapWords (h : Set.InjOn ι U) (hK : K ≤ U) (T : TestCircuit C W) (hz : ∀ i, z.2 i ∈ U) :
    T.run (K.map ι) (mapWords ι z) = mapWords ι (T.run K z) := by
  induction T generalizing z with
  | nil => rfl
  | cons S T ih =>
    have step : S.run (Passes (K.map ι)) (mapWords ι z) = mapWords ι (S.run (Passes K) z) := by
      simp only [Step.run_eq, mapWords, passes_map h hK hz, map_act]
    rw [TestCircuit.run_cons, step]
    exact ih (TestCircuit.run_mem [S] hz)

theorem accepts_mapWords (h : Set.InjOn ι U) (hK : K ≤ U) (g : Guard C W) (hz : ∀ i, z.2 i ∈ U) :
    g.accepts (K.map ι) (mapWords ι z) = g.accepts K z := by
  rw [Guard.accepts, run_mapWords h hK g.circuit hz]
  rfl

/-- If the square commutes on the image of a state, it commutes on the state. -/
theorem Square.CommutesAt.of_mapWords [Fintype C] [Fintype P] [DecidableEq P] (h : Set.InjOn ι U) (hK : K ≤ U)
    {sq : Square P C W} {G : Symmetries C W} {z : C × (P ⊕ W → V)} (hz : ∀ i, z.2 i ∈ U)
    (commutes : sq.CommutesAt G (K.map ι) (mapWords ι z)) : sq.CommutesAt G K z := by
  obtain ⟨alike, again, next⟩ := commutes
  rw [run_mapWords h hK _ hz] at alike again next
  rw [accepts_mapWords h hK _ (TestCircuit.run_mem _ hz)] at again next
  exact ⟨alike.of_mapWords h hz (TestCircuit.run_mem _ hz), again, next⟩

end QuantumIdealCipher
