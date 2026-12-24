import LatticeGap.Simulation.Simulators
import LatticeGap.Sampling.Residues
/-! # The simulators run in polynomial time -/
noncomputable section
namespace LatticeGap
open Complexity Cryptography Matrix Real

/-- A uniform solution of a linear system `f x = y` is a uniform point, corrected with a generalized inverse `g`. -/
theorem unif_cond_linear {X Y : Type} [AddCommGroup X] [Finite X] [AddCommGroup Y] [DecidableEq Y] (f : X →+ Y)
    (g : Y →+ X) (inverse : ∀ x, f (g (f x)) = f x) (y : Y) :
    (unif X).cond (f · = y) = (unif X).map fun x => if f (g y) = y then x + g (y + -f x) else x := by
  by_cases solvable : f (g y) = y
  · have pos : 0 < (unif X).pr (f · = y) := Law.pr_pos_iff.2 ⟨g y, mem_support_unif _, solvable⟩
    refine Law.ext' fun φ => ?_
    simp only [Law.ex_cond pos, ite_eq_left solvable, Law.ex_map, div_eq_iff pos.ne']
    calc _ = (unif X).ex fun x => (unif X).ex fun z => if f z = y then φ (z + (x - g (f x))) else 0 := by
          refine (Law.ex_const (unif X) _).symm.trans (Law.ex_congr _ fun x => ?_)
          rw [← ex_unif_equiv (Equiv.addRight (x - g (f x)))]
          simp [inverse]
      _ = _ := by
          rw [Law.ex_comm, Law.pr_eq, ← Law.ex_const_mul]
          refine Law.ex_congr _ fun z => ?_
          by_cases h : f z = y
          · rw [← ex_unif_equiv (Equiv.addLeft z) fun x => φ (x + g (y + -f x))]
            simp [h, sub_eq_add_neg, add_assoc]
          · simp [h]
  · have zero : (unif X).pr (f · = y) = 0 := Law.pr_eq_zero_iff.2 fun x _ h => solvable (h ▸ inverse x)
    rw [Law.cond, dite_eq_right zero.not_gt]
    simp only [ite_eq_right solvable]
    rfl

variable {α : Type} {e : α → Tree} {n h : α → ℕ} {q : ∀ a, Modulus (n a)} {Q : ∀ a, Query (n a)}

section
variable {V₁ V₂ : ∀ a, Matrix (Fin (side (n a))) (Fin (n a)) (ZMod (q a).val)} {v : ∀ a, Fin (n a) → ZMod (q a).val}

@[ptime] theorem pfield_residue (hq : PTime e q) : PField e fun a => ZMod (q a).val := .binaryCode (btime_modulus hq)

theorem papprox_ratio (hn : PTime e n) (hq : PTime e q) (h₁ : PTime e V₁) (h₂ : PTime e V₂) :
    PApprox e fun a => (unif (Mat (n a) (q a).val)).cond fun A => V₁ a + A * V₂ a = 0 := by
  refine PApprox.congr (ν := fun a => (unif (Mat (n a) (q a).val)).map fun A =>
    if -V₁ a * genInverse (V₂ a) * V₂ a = -V₁ a then A + (-V₁ a + -(A * V₂ a)) * genInverse (V₂ a) else A)
    (by polytime [PTime.neg']) fun a => ?_
  simp only [add_comm (V₁ a), add_eq_zero_iff_eq_neg]
  exact unif_cond_linear (X := Mat (n a) (q a).val) (.mk' (· * V₂ a) fun _ _ => Matrix.add_mul ..)
    (.mk' (· * genInverse (V₂ a)) fun _ _ => Matrix.add_mul ..)
    (fun A => by simp [Matrix.mul_assoc A, mul_genInverse_mul]) _

theorem papprox_preimage (hn : PTime e n) (hq : PTime e q) (h₂ : PTime e V₂) (hv : PTime e v) :
    PApprox e fun a => (unif (Vec (n a) (q a).val)).cond fun b => b ᵥ* V₂ a = v a :=
  PApprox.congr (ν := fun a => (unif (Vec (n a) (q a).val)).map fun b =>
    if (v a ᵥ* genInverse (V₂ a)) ᵥ* V₂ a = v a then b + (v a + -(b ᵥ* V₂ a)) ᵥ* genInverse (V₂ a) else b)
    (by polytime [PTime.neg']) fun a =>
  unif_cond_linear (X := Vec (n a) (q a).val) (.mk' (· ᵥ* V₂ a) fun _ _ => add_vecMul ..)
    (.mk' (· ᵥ* genInverse (V₂ a)) fun _ _ => add_vecMul ..) (fun b => vecMul_genInverse _ ⟨b, rfl⟩) _

end

private theorem ptime_residue {z : α → ℤ} (hq : PTime e q) (hz : BTime e z) :
    PTime e fun a => (z a : ZMod (q a).val) := (btime_modulus hq).intCastZMod hz

/-- An algorithm may draw a Gaussian vector and go on with its coordinates in binary. -/
private theorem papprox_bind_dualGaussian {Y : α → Type} [∀ a, Coded (Y a)] {G : ∀ a, Gram (n a)} {s : α → ℝ}
    {c : ∀ a, Fin (n a) → ℚ} {f : ∀ a, (Fin (n a) → ℤ) → Law (Y a)} (hn : PTime e n) (hG : PTime e G) (hs : PWidth e s)
    (hc : BTime (ext e fun a => Fin (n a)) fun p => c p.1 p.2)
    (hf : PApprox (ext e fun a => Fin (n a) → Binary ℤ) fun p => f p.1 fun i => (p.2 i).val) :
    PApprox e fun a => (dualGaussian (G a) (s a) (c a)).bind (f a) :=
  (papprox_dualGaussian hn hG hs hc).bind (f := fun a (u : Fin (n a) → Binary ℤ) => f a fun i => (u i).val) hf

/-- Every width in the simulators has this form. -/
private theorem pwidth_of_eq {w : α → ℝ} (m k : α → ℕ) (r : α → ℚ) (hn : PTime e n) (hq : PTime e q)
    (eq : ∀ a, w a = m a * (width (n a) (q a).val / √(k a : ℝ)) * √(r a : ℝ)) (hm : BTime e m := by polytime)
    (hk : BTime e k := by polytime) (hr : BTime e r := by polytime) : PWidth e w :=
  ((((pwidth_width hn (btime_modulus hq)).div_sqrt hk).nat_mul hm).mul_sqrt hr).congr eq

/-- An algorithm may draw a uniform residue and go on with it in binary. -/
private theorem papprox_bind_unif {Y : α → Type} [∀ a, Coded (Y a)] {N : α → ℕ} [∀ a, NeZero (N a)]
    {f : ∀ a, ZMod (N a) → Law (Y a)} (hN : BTime e N)
    (hf : PApprox (ext e fun a => Binary (ZMod (N a))) fun p => f p.1 p.2.val) :
    PApprox e fun a => (unif (ZMod (N a))).bind (f a) :=
  (papprox_unif_zmod hN).bind (f := fun a (i : Binary (ZMod (N a))) => f a i.val) hf

@[ptime] theorem papprox_equation (hn : PTime e n) (hq : PTime e q) (hQ : PTime e Q) (hh : PTime e h) :
    PApprox e fun a => equation (q a) (Q a) (h a) := by
  unfold equation
  refine .bind (by ptime) (papprox_bind_unif (by polytime) (papprox_bind_dualGaussian (by polytime) (by polytime) ?_
    (by polytime) (.map (papprox_floorGaussian_residue (by polytime) (by polytime) ?_) ?_)))
  · exact pwidth_of_eq (fun p => 2 ^ h p.1.1) (fun _ => 2) (fun _ => 1) hn.weaken.weaken hq.weaken.weaken
      fun _ => by simp [mul_div_assoc]
  · exact pwidth_of_eq (fun _ => 1) (fun _ => 1) (fun p => (Q p.1.1.1).τ.val) hn.weaken.weaken.weaken
      hq.weaken.weaken.weaken fun _ => by simp
  · have two : PTime e fun a => (2 : ZMod (q a).val) := (ptime_residue hq (.const 2)).congr fun _ => by simp
    polytime [ptime_residue]

@[ptime] theorem papprox_equations (hn : PTime e n) (hq : PTime e q) (hQ : PTime e Q) (hh : PTime e h) :
    PApprox e fun a => equations (q a) (Q a) (h a) := by
  unfold equations
  polytime

@[ptime] theorem papprox_keySimulator (hn : PTime e n) (hq : PTime e q) (hQ : PTime e Q) (hh : PTime e h) :
    PApprox e fun a => keySimulator (q a) (Q a) (h a) := by
  unfold keySimulator
  polytime [papprox_ratio]

private theorem papprox_digits {c : α → ℚ} (hn : PTime e n) (hq : PTime e q) (hQ : PTime e Q) (hc : BTime e c) :
    PApprox e fun a => floorGaussian 256 (256 * c a) (256 * (width (n a) (q a).val / √(q a).val) * √(Q a).τ.val) :=
  (papprox_floorGaussian_byte ((BTime.const 256).mulRat hc) (pwidth_of_eq (fun _ => 256) (fun a => (q a).val)
    (fun a => (Q a).τ.val) hn hq fun _ => rfl)).congr fun _ => by push_cast; rfl

private theorem btime_val {x : ∀ a, ZMod (q a).val} (hx : PTime e x) : BTime e fun a => (x a).val := hx

@[ptime] theorem papprox_lastSteps {V : ∀ a, Matrix (Fin (side (n a))) (Fin (n a)) (ZMod (q a).val)}
    {ω : ∀ a, Vec (n a) (q a).val} (hn : PTime e n) (hq : PTime e q) (hQ : PTime e Q) (hV : PTime e V)
    (hω : PTime e ω) : PApprox e fun a => lastSteps (q a) (Q a) (V a) (ω a) := by
  unfold lastSteps
  refine papprox_bind_dualGaussian hn (by polytime) ?_ (by polytime) (.bind ?_ (.map ?_ (by ptime)))
  · exact pwidth_of_eq (fun _ => 1) (fun _ => 2) (fun a => (q a).val) hn hq fun _ => by push_cast; ring
  · exact papprox_preimage hn.weaken hq.weaken hV.weaken (.lam (by ptime) (ptime_residue (by ptime) (by polytime)))
  · exact papprox_digits hn.weaken.weaken hq.weaken.weaken hQ.weaken.weaken (by polytime [btime_val])

@[ptime] theorem papprox_cipherSimulator (hn : PTime e n) (hq : PTime e q) (hQ : PTime e Q) :
    PApprox e fun a => cipherSimulator (q a) (Q a) := by
  have plain : PTime e fun a => { Q a with mask := 0 } :=
    show PTime e fun a => { Q a with mask := fun _ => 0 } by polytime
  unfold cipherSimulator
  ptime [papprox_ratio]

end LatticeGap
