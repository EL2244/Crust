import TowerBytes.EndTheorem
/-! Fin's quantum clause joined to acceptance, by qbridge. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace TowerProofs.ByteImages.FTwoLanes.QuantumJoin
open HashProofs.CompressedOracleModel SliceQuantum Bt Nt TLanes Im
open Rows (In)
attribute [-instance] Rows.instDecidableEqD Rows.instDecidableEqIn Rows.instDecidableEqOut
variable {σ τ ρ H O : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype O]
theorem inst0 {X Y : Type} [Fintype X] [Fintype Y] {n} : Instab (X := X) (Y := Y) (fun _ => False) n 0 := fun D x _ _ => by simp [flips]
attribute [local irreducible] opn gs tLanes pinF chkAt Got Im.claim in
/-- q = adversary, then validator; outcome o = "object ob o of image im o passed on the k cells L o", which occurs only if G holds them -/
theorem FinQ (φ : In → H) (h0 : ∑ x, ‖φ x‖ ^ 2 ≤ 1) (q : List (Step In GSeal.Cell H)) (hA : ∀ s ∈ q, ∀ φ, ∑ x, ‖s.A φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) (hU : ∀ s ∈ q, ∀ x c h, ‖s.U x c h‖ ≤ ‖h‖)
    (M : O → (In → H) →ₗ[ℝ] (In → H)) (hM : ∀ φ, ∑ o, ∑ x, ‖M o φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2) (L : O → Finset (In × GSeal.Cell)) {k : ℕ} (hk : ∀ o, #(L o) ≤ k)
    (rd : ∀ o D, ∀ e ∈ L o, D e.1 ≠ some e.2 → M o (runT D φ q) = 0) (im : O → (fam σ τ ρ).ι) (ob : O → Ob) {ptr pa} (acc : ∀ o, (chkAt (im o).1 ptr pa (ob o)).Runs (GSeal.prim (· ∈ L o)) true) :
    ∑ o, ∑ D with ¬ ∃ X V, Got (im o) (db ∅ D) (ob o) X V ∧ (opn (im o).1).claim (fun y => ((fam σ τ ρ).t (im o)).EvBase RealK X y ∨ (opn (im o).1).EvC RealB V y) (ob o), ∑ x, ‖M o (runC φ q D) x‖ ^ 2 ≤
      8 * q.length ^ 2 * (1 / 2 ^ 132 + q.length / 2 ^ 256) + 2 * k / Fintype.card GSeal.Cell := by
  have a := qbridge (P := fun _ => False) (I := 0) id le_rfl φ h0 q inst0 hA hU M hM L hk rd (Good := fun o D => ∀ e ∈ L o, D e.1 = some e.2) fun _ _ h _ => h
  have b := (Fin (σ := σ) (τ := τ) (ρ := ρ)).2.2.1 H q.length _ _ _ (reach_runC φ h0 q hA hU) le_rfl
  have c : ∑ o, ∑ D with ¬ DownAImage σ τ ρ (db ∅ D), ∑ x, ‖M o (runC φ q D) x‖ ^ 2 ≤ mass (fun D => ¬ DownAImage σ τ ρ (db ∅ D)) (runC φ q) := by
    rw [sum_comm, mass]; simp only [sum_filter]; exact sum_le_sum fun D _ => by split_ifs; exacts [le_rfl, hM _]
  rw [mul_zero, zero_add] at a
  refine le_trans ?_ (add_le_add (c.trans b) a)
  rw [← sum_add_distrib]; refine sum_le_sum fun o _ => ?_
  simp only [sum_filter]; rw [← sum_add_distrib]; refine sum_le_sum fun D _ => ?_
  have p : 0 ≤ ∑ x, ‖M o (runC φ q D) x‖ ^ 2 := by positivity
  split_ifs with u v w w v w w <;> try linarith
  exact (u (v (im o) ptr pa _ ((acc o).mono fun g ⟨c, n, e⟩ => ⟨c, mem_union_right _ (mem_filter.2 ⟨mem_univ _, w _ n⟩), e⟩))).elim
#print axioms FinQ
end TowerProofs.ByteImages.FTwoLanes.QuantumJoin
