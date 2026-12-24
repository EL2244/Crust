import TowerZeroKnowledge.ListPhaseHiding
/-! The masked NODE (Mk.V, refined by VMX) in the terms of MkG: rows, the claims phase and its honest prover. Definitions. -/
open Finset Classical
set_option linter.unusedSectionVars false
namespace TowerProofs
open PT AV
variable {K Msg Cell S : Type} [Field K] [Fintype K] [CharP K 2] [Fintype Cell]
/-- the true words: each re-pad (u, i, j), in order, is the product of words i and j -/
def rp (rl : List (ℕ × ℕ × ℕ)) (t : ℕ → K) : ℕ → K := rl.foldl (fun t y => Function.update t y.1 (t y.2.1 * t y.2.2)) t
namespace Mk
variable {P : Slot K} {A : Clms K} (Z : Mk K Cell P A) (N : Core K Msg Cell S)
/-- places, pads and rows of Z (only these fields are read; the verifier is Mk.mid) -/
@[reducible] noncomputable def g : MkG K Cell P := ⟨Z.ni, 0, Z.k3, Z.k4, Z.nr, Z.fi, Z.sw, Z.sq, Z.kl, Z.sp, fun q p => if P.us p ∧ P.rw p = P.rw q then 1 else 0, Z.w1, Z.top, fun _ => none, Z.cb2⟩
def Rel (_ : Mk K Cell P A) (_ : S) (V : ℕ → T2 K) : Prop := A.Holds P.n (V 0 3)
theorem g_row (q V) : P.Rg (Z.g.Mx q) V = P.err V q := sum_congr rfl fun _ _ => by simp only [g]; split_ifs <;> simp
/-- the honest prover of Mk.pre: all words padded; they read the slots of the claims only -/
noncomputable def Y : Pre K Cell where
  q V := chal Z.c0 fun c => .send (pdw Z.k1 1 (fun _ => ∑ i ∈ range (2 ^ A.kv), eqT (List.ofFn c.1) i * rd1 P.n (V 0 3) (A.vs i)) ++ []) <|
    (rT (N.s.ch 1) 2 2 (2 * ·) (Z.k1 + 1) (A.off 8) (fun m rs => ∑ i ∈ range (2 ^ A.kv), eqT (List.ofFn c.1) i * ip (m + 0) (folds rs (A.Tb i)) (folds rs (A.tens (A.vec P.n (V 0 3) i) 8))) fun _ => []).bind fun a =>
    chal Z.c1 fun k => .send (pdw Z.k2 (A.nf + 2 + Z.rl.length) (rp Z.rl fun m => if m < A.nf + 1 then ip P.n (A.kt (List.ofFn c.1) a m) (V 0 3) else 0) ++ []) <|
    chal (N.s.ch A.gbe) fun be => .ret fun _ => ⟨List.ofFn k.1, P.om (List.ofFn k.1), fun p => ∑ m ∈ range (A.nf + 1), be ^ (m + 1) * A.kt (List.ofFn c.1) a m p⟩
  I := List.range' Z.k1 1 ++ (List.range' (Z.k1 + 1) (2 * A.off 8) ++ (List.range' Z.k2 (A.nf + 2 + Z.rl.length) ++ []))
  r := Z.rl.length + 1
  E V V' := (∀ i, rd1 P.n (V 0 3) (A.vs i) = rd1 P.n (V' 0 3) (A.vs i)) ∧ ∀ m < A.nf, ∀ t, rd1 P.n (V 0 3) (A.sl m t) = rd1 P.n (V' 0 3) (A.sl m t)
/-- re-pads are the words after nf + 2, in order, of earlier words, each with its product leaf -/
structure Rp : Prop where
  ord : ∀ i : Fin Z.rl.length, Z.rl[i].1 = A.nf + 2 + i ∧ Z.rl[i].2.1 < A.nf + 2 + i ∧ Z.rl[i].2.2 < A.nf + 2 + i
  lf : ∀ ρ, (∀ q < 2 ^ P.n, P.err (P.val ρ) q = 0) → ∀ t ∈ Z.rl, err P.n Z.sw Z.sp (P.val ρ 3) (Z.k2 + t.2.1) (Z.k2 + t.2.2) = 0
/-- what the proof needs of the claims phase (proved from OK and Rp) -/
structure YOK (enc : List K → Msg) : Prop where
  fr : ∀ (V : ℕ → T2 K) ρ, V 0 = P.val ρ → (∀ q < 2 ^ P.n, P.err (P.val ρ) q = 0) → A.Holds P.n (P.val ρ 3) →
    FR enc Z.sw (P.val ρ 3) (fun b a => a.1 = (b 0).c ∧ P.om a.1 = (b 0).o ∧ a.2.1 = (b 0).κ ∧ a.2.2.1 (P.val ρ 3) = ip P.n a.2.1 (P.val ρ 3)) ((Z.Y N).q V) (Z.pre N)
  rl : RL (Z.rl.length + 1) (Z.pre N)
  sy : ∀ V V', Sy ((Z.Y N).q V) ((Z.Y N).q V') fun u v a b => a = b ∧ TS (Z.Y N).I ((Z.Y N).E V V') True u v
end Mk
end TowerProofs
