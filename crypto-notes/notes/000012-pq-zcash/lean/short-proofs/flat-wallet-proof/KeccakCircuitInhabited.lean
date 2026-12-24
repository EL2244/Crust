import KeccakLayers

/-! Circ is inhabited with the Keccak layers, all 3,200 junction bits and a program with one product. -/
open Finset Module
namespace SampledLists.BuiltInstances
open MaskedFront Pt
theorem circ_ex {K Rw Zz : Type} [Field K] [Fintype K] [Algebra Z2 K] [Fintype Rw] [DecidableEq Rw] [Fintype Zz]
    [DecidableEq Zz] (hK : finrank Z2 K = 128) (h : Fintype.card Rw = 320) (L : Sta Rw ≃ₗ[Z2] Sta Rw)
    (rc : ℕ → Sta Rw) (l : ℕ) (M : Fin 3 → Cube l → Dual K (GK Rw Zz → K))
    (c0 : Cube l → GK Rw Zz → Z2) :
    ∃ (C : Circ K (GK Rw Zz) (Fin 3) Unit (Fin (finrank Z2 K)) l 5) (pl : ∀ i, PK Rw i ↪ Cube 10 × Fin 5)
      (ix : Cube C.f → Fin (finrank Z2 K) → Option (Bool × Rw × Fin 5)),
      (∀ i, C.Γ i = kec L rc i _ _ (pl i)) ∧ (∀ a, ∃ j i, ix j i = some a) ∧
      (∀ j i, C.je j i = (ix j i).elim 0 fun a => jun L a.1 a.2) ∧ (∀ c, C.live c = 1) ∧ C.M = M ∧
      (∀ b, C.val b 2 = C.val b 0 * C.val b 1) ∧ C.c0 = c0 ∧ (∀ i, C.row i = some 2) ∧
      ∀ b w, w ≠ 2 → C.val b w = ∑ c, M w c (upb K (b c)) := by
  classical
  have e := fun i => (PK_place h i).some
  obtain ⟨x, hx⟩ := powers_ex (K := K)
  obtain ⟨f⟩ : Nonempty (Bool × Rw × Fin 5 ↪ Cube 5 × Fin (finrank Z2 K)) :=
    Function.Embedding.nonempty_of_card_le (by simp [h, hK])
  refine ⟨{ Γ := fun i => kec L rc i _ _ (Function.Embedding.inl.trans (e i)), live := 1, c0 := c0
            p := { k := 0, co := 0, ct := fun w _ => if w = 2 then 1 else 0, lf := fun _ => 0, rt := fun _ => 1 }
            sum := fun w => w = 2, M := M, rk := fun w => w, dp := fun w => if w = 2 then 6 else 0, sg := 1
            hco := by simp, hct := by simp, hdp := by decide, hsg := by simp
            pl := fun i _ => (fun _ => false, e i (.inr 0))
            uc := fun i _ a j => if 0 < i ∧ (a, j) = e i (.inr 0) then some 0 else none
            huc := fun i c a j u k => by
              split_ifs at k with z
              obtain rfl := Option.some.inj k
              exact ⟨z.1, fun q w => Sum.inl_ne_inr ((e i).injective (w.trans z.2))⟩
            hpl := fun _ => ite_eq_left ⟨one_pos, rfl⟩, g := 0, f := 5, row := fun _ => some 2, bX := _, ind := hx
            je := fun j i => (Function.partialInv f (j, i)).elim 0 fun a => jun L a.1 a.2 },
    _, fun j i => Function.partialInv f (j, i), fun _ => rfl,
    fun a => ⟨_, _, Function.partialInv_left f.injective a⟩, fun _ _ => rfl, fun _ => rfl, rfl, fun b => ?_,
    rfl, fun _ => rfl, fun b w e => ?_⟩
  · refine (congrFun ((Circ.val_iff _ b _).2 rfl) 2).symm.trans ?_
    simp [Circ.stepv]
  · refine (congrFun ((Circ.val_iff _ b _).2 rfl) w).symm.trans ?_
    simp [Circ.stepv, e, Circ.bw]
end SampledLists.BuiltInstances
#print axioms SampledLists.BuiltInstances.circ_ex
