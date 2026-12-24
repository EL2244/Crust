import LpnToLwe.Garbling.ManyPads
import LpnToLwe.Generator.Definition

/-!
# The missing seed hides the input columns

The security proof of Lemma 15.3, for one share. The share does not depend on one copy of the generator, and the rest of
the matrix depends only on the public part of that copy. So the keys that come from the copy can be replaced by uniform
ones, and then their pads by uniform vectors. This hides the columns of the input wires, and the garbling hides the
rest.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Finset

variable {Q : ℕ} {ι Wire X A C Ω : Type} {S d b space time : ℕ} {ε δ : ℝ}

/-- One pad for each input wire, with the keys taken from one copy `z` of the generator. -/
def Generator.pads (G : Generator (Wire × Fin d) b space time) (z : (G.Pub → F2) × Str space)
    (P : Fin d → Str b → ι → ZMod Q) (e : Wire → ι → ZMod Q) : Wire → ι → ZMod Q :=
  fun ν => ∑ l, P l (G.out z (ν, l)) + e ν

variable [NeZero Q] [Fintype ι] [Fintype Wire] [AddCommGroup X] [AddCommGroup A] [AddCommGroup C] [Finite C]
  {G : Generator (Wire × Fin d) b space time} {pad : Pad Q ι d b}

theorem RandomGiven.mixture (ρ : Law Ω) {μ : Ω → Law (A × C)} (h : ∀ ω, RandomGiven S ε (μ ω)) :
    RandomGiven S ε (ρ.bind μ) := AffIndist.bind ρ h

/-- These pads are pseudorandom given anything that is affine in the generator's public bits and in the family `P`. -/
theorem Generator.Secure.pads (hG : G.Secure S ε) (hpad : pad.Secure S ε)
    (F : (G.Pub → F2) → (Fin d → Str b → ι → ZMod Q) → X)
    (isPublic : ∀ P, (F · P) ∈ affineIn (Set.range fun p (pub : G.Pub → F2) => pub p) X)
    (affine : ∀ pub, Affine (F pub)) :
    (G.law.bind fun z => pad.family.bind fun P => (pad.noise.iid Wire).map fun e => (F z.1 P, G.pads z P e))
      ≋[S, ε + Fintype.card Wire * ε] G.law.bind fun z => pad.family.bind fun P => _root_.law (Prod.mk (F z.1 P)) := by
  classical
  let padsOf (P : Fin d → Str b → ι → ZMod Q) (e : Wire → ι → ZMod Q) (keys : Wire × Fin d → Str b) (ν : Wire) :=
    ∑ l, P l (keys (ν, l)) + e ν
  -- First make the keys uniform.
  have keys (P e) : (G.law.map fun z => (F z.1 P, G.pads z P e)) ≋[S, ε]
      G.law.bind fun z => _root_.law fun keys => (F z.1 P, padsOf P e keys) := by
    have lookup (x : X) (keys : Wire × Fin d → Str b) :
        (x, e) + ∑ k, ((0 : X), fun ν => if k.1 = ν then P k.2 (keys k) else 0) = (x, padsOf P e keys) := by
      refine Prod.ext (by simp [Prod.fst_sum]) (funext fun ν => ?_)
      simp [padsOf, Prod.snd_sum, Fintype.sum_prod_type, add_comm]
    have := hG _ _ (affineIn.prodMk (isPublic P) (affineIn.const e))
      fun k v => (0, fun ν => if k.1 = ν then P k.2 v else 0)
    simp only [lookup] at this
    exact this
  -- Then the pads.
  have pads := AffIndist.bind G.law fun z =>
    (hpad.many Wire).map (fun q => (F z.1 q.1, q.2)) (.prodMk ((affine _).comp Affine.id.fst) Affine.id.snd)
  have draw (P) (φ : (Wire → ι → ZMod Q) → ℝ) : ((pad.sample P).iid Wire).ex φ =
      (unif _).ex fun keys => (pad.noise.iid Wire).ex fun e => φ (padsOf P e keys) := by
    simp only [Pad.sample, Law.iid]
    rw [Law.pi_map, Law.pi_prod, ← unif_pi]
    exact ex_unif_equiv (Equiv.curry Wire (Fin d) (Str b)).symm
      fun keys => (pad.noise.iid Wire).ex fun e => φ (padsOf P e keys)
  refine ((AffIndist.bind pad.family fun P => .bind (pad.noise.iid Wire) (keys P)).congr ?_ ?_).trans pads <;> ext φ <;>
    simp only [Law.ex_bind, Law.ex_map, ex_law, draw, Law.ex_comm (pad.noise.iid Wire), Law.ex_comm pad.family G.law]

/-- Subtracting the pads from the input columns completes the hiding of a garbled matrix. -/
theorem Generator.Secure.hides (hG : G.Secure S ε) (hpad : pad.Secure S ε) (coins : Law Ω) (leak : Ω → A)
    (columns : Ω → (G.Pub → F2) → (Fin d → Str b → ι → ZMod Q) → (Wire → ι → ZMod Q) × C)
    (isPublic : ∀ ω P, (columns ω · P) ∈ affineIn (Set.range fun p (pub : G.Pub → F2) => pub p) _)
    (affine : ∀ ω pub, Affine (columns ω pub))
    (garbled : ∀ pub P, RandomGiven S δ (coins.map fun ω => (leak ω, (columns ω pub P).2))) :
    RandomGiven S (ε + Fintype.card Wire * ε + δ) (coins.bind fun ω => G.law.bind fun z => pad.family.bind fun P =>
      (pad.noise.iid Wire).map fun e => (leak ω, columns ω z.1 P - (G.pads z P e, 0))) := by
  have first := AffIndist.bind coins fun ω =>
    (hG.pads hpad (columns ω) (isPublic ω) (affine ω)).map fun q => (leak ω, q.1 - (q.2, 0))
  have second := AffIndist.bind G.law fun z => .bind pad.family fun P =>
    AffIndist.reduce (garbled z.1 P) (unif (Wire → ι → ZMod Q)) fun u q => (q.1, u, q.2)
  refine first.trans (second.congr ?_ ?_) <;> ext φ
  · simp only [Law.ex_bind, Law.ex_map, ex_law, Law.ex_comm coins G.law, Law.ex_comm coins pad.family]
    refine Law.ex_congr _ fun z => Law.ex_congr _ fun P => Law.ex_congr _ fun ω => ?_
    rw [← ex_unif_equiv (Equiv.subLeft (columns ω z.1 P).1)]
    exact Law.ex_congr _ fun u => congrArg (fun c => φ (leak ω, c)) (Prod.ext rfl (sub_zero _).symm)
  · simp only [Law.ex_bind, Law.ex_map, Law.ex_prod, Law.ex_const, ex_unif_pair, Law.ex_comm (unif C)]

end LpnToLwe
