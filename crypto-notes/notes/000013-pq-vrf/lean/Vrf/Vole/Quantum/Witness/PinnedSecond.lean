import Vrf.Vole.Quantum.Witness.Forms
import Vrf.Vole.Sound.Lawful
import Vrf.Math.Tables
import Vrf.Math.Query.More
/-! # A pinned value on the slim proof: the premises hold together

The key is the bit w₀, and the public key is the statement w₀^9 = s. -/
noncomputable section
namespace Vrf.Vole.QWitness
open Classical Common Fintype Select Vrf.Math
variable {G : Type} (RG : G → Type)

theorem steady_swapped {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {E : Env G RG} (h : Steady E) :
    Steady (Core.beside (.random ν) E) := fun ι _ p a c k => by
  simp only [Env.Pr, law_swap (.random ν) E]
  refine h.beside ν ι (fun i => (p i).via swap) a c fun g => ?_
  have e (i) : fixed g ((p i).via swap) = fixed (fun | .inl z => g (.inr z) | .inr x => g (.inl x)) (p i) :=
    Bounds.fixed_via (fun x => by cases x <;> rfl) _
  simpa only [fixed_pr, e] using k fun | .inl z => g (.inr z) | .inr x => g (.inl x)
instance : Inhabited (F.R.St × Proof F.ops) :=
  ⟨(0 : Gf 128), (), 0, 0, fun _ => 0, 0, (), 0, (), fun _ => (), 0, 0, (⟨0, by norm_num⟩ : Fin (2 ^ 32))⟩
/-- The value is the bit, which equals pk where pk has a key. The verifier returns it if the proof for pk passes. -/
@[reducible] def slimVrf : Core.Verifier (Pt F.R F.X ⊕ G) (Two Pt.Ans RG) := ⟨Gf 128, Unit, Gf 128, Proof F.ops, fun k _ π =>
  (fun ok => if ok = true then some k else none) <$> Core.left (F.ops.verify k π)⟩
theorem plain_check (x : F.R.St × Proof F.ops) : NoDraw (Core.left (R' := RG) (F.ops.verify x.1 x.2)) :=
  noDraw_via (fun _ _ => trivial) (F.small.verify ..).1
def slimPin : Pin (slimVrf RG) (F.R.St × Proof F.ops) F2 :=
  ⟨fun c => pure ((c.1, c.2.2), c.1), fun x => Core.left (F.ops.verify x.1 x.2), fun x => doom.False x.1 () (),
    fun k b => pure (algebraMap F2 (Gf 128) b ^ 9 = k), fun b _ _ => pure (algebraMap F2 (Gf 128) b),
    fun _ => trivial, plain_check RG, fun _ _ => trivial, fun _ _ _ => trivial⟩
theorem slimPin_ok : (slimPin RG).Ok := fun g c => by
  refine ⟨noDraw_map _ (plain_check RG (c.1, c.2.2)), fun v e => ?_, fun u => ?_⟩
  · rw [val_map] at e
    split_ifs at e with k
    exact ⟨(Option.some.inj e).symm, k⟩
  · obtain ⟨w, h⟩ : ∃ w, F.R.Holds (c.1, Real.say _) w := by_contra fun n =>
      u (fixed_dooms (S := F.S) (Real.flat _) (Real.say _) _ (Real.boolean _) c.1 n () () trivial)
    rcases Real.holds_bit _ h with e | e
    · exact ⟨0, show algebraMap F2 (Gf 128) 0 ^ 9 = c.1 by simp [e], show algebraMap F2 (Gf 128) 0 = c.1 by simp [e]⟩
    · exact ⟨1, show algebraMap F2 (Gf 128) 1 ^ 9 = c.1 by simp [e], show algebraMap F2 (Gf 128) 1 = c.1 by simp [e]⟩
/-- Beside any steady side world of tables, n claims hold a wrong value with chance at most the bound of the slim proof, at the
calls that check them, plus the chance of an ambiguous key. -/
theorem pinned_slim (E : Env G RG) (a) (tab : Quantum.Tabled E a) (st : Steady E) : ∃ plain, ∀ A (q d h n : ℕ),
    Player a Qrom.all q d h (A ()) → Core.Short n A →
    let W := work F.S F.R q d (h + n * (0 + nv F.S F.R))
    (slimVrf RG).wrong (Core.beside (.random Pt.law) E) ⟨(slimPin RG).star, plain⟩ A ≤
      W / 2 ^ 134 + chainBound W (1 / 2 ^ 128) (2 ^ 256) 4 + ambiguous (slimPin RG).twice (Core.beside (.random Pt.law) E) A := by
  obtain ⟨plain, fits⟩ := (pinnedValue.1 _ _ _ _ _ (slimPin RG)).1
  have (z : Pt F.R F.X) : Countable z.Ans := Finite.to_countable
  have room (S : Shape) (R : Rel S.K S.Wit S.Pad) : 2 * S.width + card S.E + 2 * R.more + 8 ≤ nv S R := by unfold nv Shape.width; omega
  have v (K : LeanForm) (s π) : Law.Calls Qrom.all (K.ops.verify s π) (nv K.S K.R) :=
    ((K.small.verify s π).mono (room K.S K.R)).2.law
  exact ⟨plain, fun A q d h n pl sh => pinnedSound _ G F2 _ RG F.S F.R F.ops _ _ doom _ E a _ (slimPin RG) _ _ A q d h n 0 _ digests.1 tab
    (steady_swapped RG _ st) (slimPin_ok RG) fits (fun _ => rfl) (fun _ u => u) pl sh (fun _ => trivial) (v F)⟩
end Vrf.Vole.QWitness
