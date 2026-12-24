import Vrf.Transparency.Main.Running
import Vrf.Transparency.Main.AsconSystem
import Vrf.Transparency.Witness.List
/-! The premises of Theorem 1 on a running transcript hold together at ref.py's sizes. -/
noncomputable section
namespace Vrf.Transparency.Witness
open Classical Vrf.Vole Transparency.Lists Vrf.Math.Sumcheck
/-- The family of Witness/List.lean with exactly `2^ν` rows. -/
def rows (K : Type) [Field K] (ν : ℕ) : Lists K (Empty ⊕ Unit) (Fin 2) Unit (Fin 5) (size ν) where
  St := Fin (2 ^ ν) → Bits (Fin 2)
  NQ := Empty
  NH := Unit
  quad _ := nofun
  high _ _ x := x (.inr ()) - 1
  key j x := x (.inr j)
  circuit _ := toy
  rows s := s
  top _ := rfl
  outs _ := rfl
  gates _ d := by simp only [toy]; split <;> rfl
/-- ref.py's parameters, with inputs `D` to the hashes of challenges. -/
@[reducible] def roomy (c t : ℕ) (D : Type) [Fintype D] [Nonempty D] : Whole :=
  { padded 8 9 106 c t with z := { (padded 8 9 106 c t).z with D, finD := inferInstance, neD := inferInstance }, co := .fresh, sa := .hashed }
/-- Transcripts can be written, the sizes and constraints fit, and the family has true and false lists. -/
theorem running (c t ν : ℕ) : ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D), let F := roomy c t D; let L := rows F.G.K ν
    Nonempty (Writes F L) ∧ Sized F ∧ Fit F L ∧ (itself F L).Reads ∧ (∃ s w, (itself F L).rel s w) ∧ ∃ s, ¬ ∃ w, (itself F L).rel s w := by
  let F₀ := padded 8 9 106 c t
  let A := Script (S := (wrap F₀ (rows F₀.G.K ν)).S) (rows F₀.G.K ν).rel F₀.z.Sent
  have : Finite (wrap F₀ (rows F₀.G.K ν)).S.Fix := inferInstance
  have : Finite (wrap F₀ (rows F₀.G.K ν)).S.First := inferInstance
  have : Finite (rows F₀.G.K ν).rel.St := inferInstanceAs (Finite (Fin (2 ^ ν) → Bits (Fin 2)))
  have : Finite (rows F₀.G.K ν).rel.M0 := inferInstanceAs (Finite Unit)
  have : Finite (rows F₀.G.K ν).rel.Msg := inferInstanceAs (Finite (Fin 2 → F₀.G.K))
  have : Fintype A := Fintype.ofFinite _
  have p := (paddedSized c t).1
  have d : LineDeg 1 fun x : Empty ⊕ Unit → F₀.G.K => x (.inr ()) := fun w v => by
    simpa [mul_comm, Math.Sumcheck.IsPoly] using (Math.Sumcheck.IsPoly.const 1 (w (.inr ()))).add (IsPoly.id.smul (v (.inr ())))
  refine ⟨A ⊕ F₀.z.D, inferInstance, inferInstance, ⟨.inl⟩, { p with digest := p.digest.trans (by simp [F₀]) }, ⟨fun _ => d, fun _ => nofun,
    fun _ _ w v => IsPoly.mono (Math.Sumcheck.IsPoly.sub (d w v) (.const _ _)) (by simp), fun s x _ h i => ?_⟩, itself_reads,
    ⟨fun _ => 0, 1, nofun, fun _ => ?_, fun i => ?_⟩, fun _ => ![1, 0], fun ⟨w, _, a, b⟩ => ?_⟩
  · rcases i with i | i
    exacts [i.elim, by rw [show x (.inr i) = 1 from sub_eq_zero.1 (h ()), one_pow]]
  · simp [rows, inK]
  · simp [rows, toy_accepts]
  · have := (toy_accepts _ _).1 (b 0)
    have e : algebraMap F2 F₀.G.K (w ()) = 1 := sub_eq_zero.1 (a ())
    simp [rows] at this
    simp [this] at e
end Vrf.Transparency.Witness
