import Shared.Complexity.Circuit.Bool
import Shared.Complexity.Bits.Binary

/-! Comparison and addition of binary numbers by circuits of linear size. -/

noncomputable section

namespace Complexity

private theorem isProj_init (b : ℕ) :
    IsProj fun p : (Fin (b + 1) → F2) × (Fin (b + 1) → F2) => (Fin.init p.1, Fin.init p.2) := by
  unfold Fin.init
  fun_prop

/-- Comparison takes four gates for each bit. -/
theorem hasCirc_num_lt (b : ℕ) : HasCirc (fun p : (Fin b → F2) × (Fin b → F2) => decide (num p.1 < num p.2)) (4 * b) := by
  rw [hasCirc_decide]
  induction b with
  | zero => exact (IsProj.const (0 : F2)).hasCirc.congr fun p => by simp [num]
  | succ b ih =>
    have x : IsProj fun p : (Fin (b + 1) → F2) × (Fin (b + 1) → F2) => p.1 (Fin.last b) := by fun_prop
    have y : IsProj fun p : (Fin (b + 1) → F2) × (Fin (b + 1) → F2) => p.2 (Fin.last b) := by fun_prop
    exact (((x.op (fun u v => (u + 1) * v) y).op (· + ·) ((ih.comp_proj (isProj_init b)).mul (x.op (· + · + 1) y))).congr
      fun p => ite_num_lt_succ p.1 p.2).mono (by omega)

/-- Addition takes five gates for each bit. -/
theorem hasCirc_num_add (b : ℕ) : HasCirc (fun p : (Fin b → F2) × (Fin b → F2) => bin (b + 1) (num p.1 + num p.2)) (5 * b) := by
  suffices ∃ f : (Fin b → F2) × (Fin b → F2) → Fin (b + 1) → F2, HasCirc f (5 * b) ∧ ∀ p, num (f p) = num p.1 + num p.2 by
    obtain ⟨f, hf, sum⟩ := this
    exact hf.congr fun p => by rw [← sum, bin_num]
  have adder : HasCirc (fun t : F2 × F2 × F2 => (t.1 + t.2.1 + t.2.2, t.1 * t.2.1 + (t.1 + t.2.1) * t.2.2)) 5 :=
    have all := IsProj.id (α := (F2 × F2 × F2) × F2)
    (IsProj.id.fst.op (· + ·) IsProj.id.snd.fst).share ((all.snd.op (· + ·) all.fst.snd.snd).prodMk
      ((all.fst.fst.op (· * ·) all.fst.snd.fst).op (· + ·) (all.snd.op (· * ·) all.fst.snd.snd)))
  have adds : ∀ x y c : F2, 2 * (x * y + (x + y) * c).val + (x + y + c).val = x.val + y.val + c.val := by decide
  induction b with
  | zero => exact ⟨fun _ => 0, (IsProj.const _).hasCirc, by simp [num]⟩
  | succ b ih =>
    obtain ⟨f, hf, sum⟩ := ih
    let X := ((Fin (b + 1) → F2) × (Fin (b + 1) → F2)) × (Fin (b + 1) → F2)
    have top : IsProj fun q : X => (q.1.1 (Fin.last b), q.1.2 (Fin.last b), q.2 (Fin.last b)) := by unfold X; fun_prop
    have result : IsProj fun r : X × F2 × F2 => (Fin.snoc (Fin.snoc (Fin.init r.1.2) r.2.1 : Fin (b + 1) → F2) r.2.2 : Fin (b + 2) → F2) :=
      ((IsProj.pi fun i => (IsProj.apply (Fin.castSucc i)).comp IsProj.id.fst.snd).snoc IsProj.id.snd.fst).snoc IsProj.id.snd.snd
    refine ⟨_, ((hf.comp_proj (isProj_init b)).share ((adder.comp_proj top).share (result.hasCirc (s := 0)))).mono (by omega),
      fun p => ?_⟩
    have low := (num_succ _).symm.trans (sum (Fin.init p.1, Fin.init p.2))
    have high := congrArg (2 ^ b * ·) (adds (p.1 (Fin.last b)) (p.2 (Fin.last b)) (f (Fin.init p.1, Fin.init p.2) (Fin.last b)))
    simp only [num_succ, Fin.snoc_last, Fin.init_snoc, Nat.pow_succ] at low high ⊢
    linarith

end Complexity
