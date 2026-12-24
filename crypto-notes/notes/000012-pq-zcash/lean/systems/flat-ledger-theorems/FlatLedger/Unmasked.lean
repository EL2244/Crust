import FlatLedger.PaymentProofClaims
/-! Without the mask N the view shows the witness: no simulator exists for two witnesses that differ in one cell entry. -/
open Finset Classical Polynomial TapeTheorems
namespace FlatLedger.PaymentProof.Par
variable {k B K F Inst : Type} [Field k] [Field B] [Field K] [Field F] [Algebra k B] [Algebra k K] [Algebra B F]
  [Fintype K] [Fintype F] {P : Par k B K F Inst}
def Hid.Bare (H : P.Hid) (wt : P.Wit) (ω : P.Orc) : Prop := H.Hon wt ω ∧ ∀ b, P.tab ω.1 (.inl (.inr b)) = 0
theorem bare_leaks (H : P.Hid) {wt wt' : P.Wit} {a : Pt K} (ha : a ∈ P.cells) {j : Fin P.k0} (hj : H.t' ≤ j)
    (ne : wt a j ≠ wt' a j) (eq : ∀ a' ≠ a, wt a' j = wt' a' j) (X : Inst) (ρ : P.Coins) {ω ω'} (h : H.Bare wt ω) (h' : H.Bare wt' ω') :
    (P.view X ρ ω).v j ≠ (P.view X ρ ω').v j := by
  have v : ∀ {wt ω}, H.Bare wt ω → (P.view X ρ ω).v j = P.interp (fun a => algebraMap k K (wt a j)) ρ.r := fun h => by
    simp only [view, w, wide, h.2, h.1.cell _ j hj, Pi.zero_apply, map_zero, mul_zero, sum_const_zero, add_zero]
  rw [v h, v h', interp, interp, ← add_sum_erase _ _ ha, ← add_sum_erase _ _ ha,
    sum_congr rfl fun a' h => by rw [eq a' (mem_erase.mp h).1]]
  intro e
  have n : ∏ i, P.L i (a i) (ρ.r i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => by
    simp only [L, Lagrange.basis, eval_prod]
    refine prod_ne_zero_iff.mpr fun b hb => ?_
    simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, id]
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr (mem_erase.mp hb).1.symm))
      (sub_ne_zero.mpr fun e => ρ.hr i (e ▸ (mem_erase.mp hb).2))
  exact ne ((algebraMap k K).injective (mul_right_cancel₀ n (add_right_cancel e)))
/-- Such oracles exist. -/
theorem bare_nonempty [Finite B] (H : P.Hid) {X : Inst} {wt : P.Wit} (rel : P.Rel X wt) : ∃ ω, H.Bare wt ω := by
  let W : P.Tab := Sum.elim (Sum.elim wt 0) 0
  have z : (0 : B[X]).degree < P.kk := (PolyMultLevels.deg_lt_iff _ _).2 (Or.inl rfl)
  have t : P.tab (fun i => i.elim 0 (P.pack W)) = W := funext fun row => by
    cases e : P.loc row with
    | some ic => simp only [tab, e, Option.elim]; exact H.pack_loc W e
    | none =>
      simp only [tab, e, Option.elim]
      rcases row with (a | b) | b
      exacts [(rel.1 a e).symm, rfl, rfl]
  refine ⟨(fun i => i.elim 0 (P.pack W), 0), ⟨?_, fun _ => z, fun a j _ => by rw [t]; rfl,
    fun i c n j _ => congrFun (pack_free W n) j, fun b j _ => by rw [t]; rfl, fun e b j _ => by rw [t]; rfl, ?_⟩, fun b => by rw [t]; rfl⟩
  · rintro (_ | i)
    exacts [z, H.pack_deg W i]
  · rw [t]; simp [Par.pad, Ψ, w0, wide, W]
end FlatLedger.PaymentProof.Par
