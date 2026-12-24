import ThreeXors.Background.Translation.SumsProgramsAndCircuits
import ThreeXors.Statements.LocalGenerators

/-! The security of a generator with a public index, as the working statements write it (`Local.Fools`), is
pseudorandomness in the library's sense. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.LocalGenerators
open Filter Pke.Keys ThreeXors.Bridge ThreeXors.Split

/-- A generator X with a public index fools circuits of size S up to 1/e exactly if the index and the output are jointly
(S, 1/e)-pseudorandom. -/
theorem fools_iff {p M m S e : ℕ} {X : V p → V M → V m} :
    Local.Fools (ThreeXors.pairs (ThreeXors.bits p) (ThreeXors.bits M)) (fun (w, s) => Sum.elim w (X w s))
      (ThreeXors.pairs (ThreeXors.bits p) (ThreeXors.bits m)) (fun (w, y) => Sum.elim w y) S e ↔
    Pseudorandom S (1 / e) fun ω : V p × V M => (ω.1, X ω.1 ω.2) := by
  have f1 := (ThreeXors.full_bits p).pairs (ThreeXors.full_bits M)
  have f2 := (ThreeXors.full_bits p).pairs (ThreeXors.full_bits m)
  constructor
  -- A test on the pair of index and output is a test of the same size on their concatenation.
  · intro fools D hD
    let split (z : Fin p ⊕ Fin m → F2) : V p × V m := (fun j => z (.inl j), fun i => z (.inr i))
    have hsplit : IsProj split := by fun_prop
    have o := fools (fun z _ => D (split z))
        (circ_iff.2 ((HasCirc.pi_const (δ := fun _ : Unit => F2) fun _ => (hD.comp_proj hsplit)).mono (by simp)))
    rw [close_iff, ← ThreeXors.Bridge.prob_eq f1, ← ThreeXors.Bridge.prob_eq f2] at o
    have o2 := (abs_prob_sub_le_iff (X := fun (ω : V p × V M) _ => D (ω.1, X ω.1 ω.2))
      (Y := fun (ω : V p × V m) _ => D (ω.1, ω.2)) (S := e)).1 (by
        simp only [unit_iff]
        exact o)
    rw [pr_law]
    exact o2
  -- Conversely, a test on the concatenation is one on the pair.
  · intro h A hA
    have hA' : HasCirc (β := F2) (fun q : V p × V m => A (Sum.elim q.1 q.2) ()) S :=
      ((IsProj.apply ()).comp_circ (circ_iff.1 hA)).comp_proj (f := fun q : V p × V m => Sum.elim q.1 q.2)
        (IsProj.sumElim (by fun_prop) (by fun_prop))
    have o := h _ hA'
    rw [pr_law] at o
    have o2 := (abs_prob_sub_le_iff (X := fun (ω : V p × V M) _ => A (Sum.elim ω.1 (X ω.1 ω.2)) ())
      (Y := fun (ω : V p × V m) _ => A (Sum.elim ω.1 ω.2) ()) (S := e)).2 o
    -- Its output is a string of one bit, which is 1 when that bit is.
    have e (z : Unit → F2) : z = 1 ↔ z () = 1 := ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
    have k1 : Notions.prob (fun ω : V p × V M => (fun _ : Unit => (show F2 from A (Sum.elim ω.1 (X ω.1 ω.2)) ())) = 1) =
        Notions.prob fun ω : V p × V M => (show F2 from A (Sum.elim ω.1 (X ω.1 ω.2)) ()) = 1 :=
          congrArg _ (funext fun ω => propext (e _))
    have k2 : Notions.prob (fun ω : V p × V m => (fun _ : Unit => (show F2 from A (Sum.elim ω.1 ω.2) ())) = 1) =
        Notions.prob fun ω : V p × V m => (show F2 from A (Sum.elim ω.1 ω.2) ()) = 1 :=
          congrArg _ (funext fun ω => propext (e _))
    replace o2 := (congrArg₂ (fun a b : ℚ => |a - b|) k1 k2).symm.trans_le o2
    rw [close_iff, ← ThreeXors.Bridge.prob_eq f1, ← ThreeXors.Bridge.prob_eq f2]
    exact o2

end Pke.LocalGenerators
