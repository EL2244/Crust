import Vrf.Transparency.Statement.Keyed
import Vrf.Transparency.Proof.Wrapper
/-! A task on exact constraints is faithful and fits the wrapper. -/
noncomputable section
namespace Vrf.Transparency.Task
open Vrf.Vole Transparency.Lists Vrf.Math.Sumcheck
section
variable {K Key Pub U Y : Type} [Field K] [Algebra F2 K] {C : Keys K Key Pub U Y} {κ N R W : Type} [Fintype κ] [Fintype N]
  {z : Size} (A : Task Pub U Y C.J κ N R W z) {d : ℕ}
theorem faithful (e : C.Exact d) : A.Faithful C := by
  refine ⟨fun s k h => ⟨?_, funext fun i => (e.fill _ _ (h.1 i)).2⟩, fun s x h => ?_⟩
  · refine ((A.lists C).onBits s _ (fun j => C.bits (k j.1) j.2) fun j => ?_).2 ⟨nofun, fun n => ?_, h.2.2⟩
    · have := (e.opens _ _ (e.fill _ _ (h.1 j.1)).1).2 j.2
      rwa [(e.fill _ _ (h.1 j.1)).2] at this
    · rcases n with a | ⟨i, n⟩ | ⟨a, n⟩
      · have : ∀ b : F2, b * b + b = 0 := by decide
        show algebraMap F2 K _ * algebraMap F2 K _ + algebraMap F2 K _ = 0
        rw [← map_mul, ← map_add, this, map_zero]
      · exact (e.fill _ _ (h.1 i)).1 n
      · exact e.mid _ _ _ (h.1 _) (h.2.1 a) n
  · have k := fun i => e.opens (A.pub s i) (keyPart C x i) fun n => h.2.1 (.inr (.inl (i, n)))
    refine ⟨fun i => (k i).1, fun a => e.label _ (keyPart C x _) _ (midPart C x a) (fun n => h.2.1 (.inr (.inl (_, n))))
      fun n => h.2.1 (.inr (.inr (a, n))), ?_⟩
    exact (((A.lists C).onBits s (inK K x) (fun j => C.bits (keys C (x ∘ .inr) j.1) j.2) fun j => (k j.1).2 j.2).1 h).2.2
end
theorem fit {F : Whole} {Key Pub U Y : Type} {C : Keys F.G.K Key Pub U Y} {κ N R W : Type} [Fintype κ] [Fintype N]
    {z : Size} (A : Task Pub U Y C.J κ N R W z) (e : C.Exact (F.dm + 1)) (two : 2 ≤ F.dm + 1) : Fit F (A.lists C) := by
  have := char2 F.G.K
  refine ⟨fun j w v => e.degBit j.2 (keyPart C w j.1) (keyPart C v j.1), fun _ => nofun, fun s n w v => ?_, fun s x _ h i => ?_⟩
  · rcases n with a | ⟨i, n⟩ | ⟨a, n⟩
    · have : Math.Sumcheck.IsPoly 1 fun t => (w + t • v) (.inr a) := by
        simpa [mul_comm] using (Math.Sumcheck.IsPoly.const 1 (w (.inr a))).add (IsPoly.id.smul (v (.inr a)))
      exact IsPoly.mono ((this.mul this).add (this.mono one_le_two)) two
    · exact e.degKey _ n (keyPart C w i) (keyPart C v i)
    · exact e.degCheck _ _ n (Sum.elim (keyPart C w _) (midPart C w a)) (Sum.elim (keyPart C v _) (midPart C v a))
  · rcases i with i | i
    · exact i.elim
    · exact (sq _).trans (CharTwo.add_eq_zero.1 (h (.inl i)))
end Vrf.Transparency.Task
