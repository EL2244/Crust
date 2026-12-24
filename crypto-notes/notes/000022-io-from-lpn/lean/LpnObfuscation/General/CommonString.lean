import LpnObfuscation.General.Machines
import Shared.Cryptography.ExtraGates.Indist

/-! # Obfuscators with a common random string

Such an obfuscator gives one in the plain model, which draws the string itself and makes it part of the program. -/

noncomputable section
namespace LpnObfuscation
open Complexity Cryptography

/-- `Obfuscator.Hides`, against circuits with the extra gates `G`. -/
def HidesWith (G : GateSet) {l t p : ℕ} (O : Obfuscator l t t (Str p)) (S : ℕ) (ε : ℝ) : Prop :=
  ∀ C C' : Gates (Fin l) (Fin t) t, C.run = C'.run → O.obf C ≈[G; S, ε] O.obf C'

namespace SetupObfuscator

section OneSize
variable {G : GateSet} {l t S : ℕ} {ε δ : ℝ} (O : SetupObfuscator l t)

theorem correct_plain (h : ((unif _).pr fun w => ¬(O.given w).Correct 0) ≤ δ) : O.plain.Correct δ := fun C => by
  refine (Law.ex_le_add_pr (unif _) le_rfl (fun _ => Law.pr_le_one ..) fun w good => ?_).trans ((zero_add _).trans_le h)
  simpa only [Law.pr_map, plain, Fin.append_left, Fin.append_right] using not_not.1 good C

theorem hides_plain (nonneg : 0 ≤ ε) (h : ((unif _).pr fun w => ¬HidesWith G (O.given w) S ε) ≤ δ) :
    HidesWith G O.plain S (ε + δ) := fun C C' same =>
  (IndistWith.bind_bad _ nonneg fun w (good : ¬¬HidesWith G (O.given w) S ε) =>
    (not_not.1 good C C' same).map_proj ((IsProj.const w).append .id)).mono le_rfl (add_le_add le_rfl h)

end OneSize

/-! ## Running time -/

variable {α γ : Type} {e : α → Tree} {l t : α → ℕ} {O : ∀ a, SetupObfuscator (l a) (t a)}

/-- The lengths and the two algorithms of `O a` are computed in polynomial time from the code `e a`. -/
structure Computed (e : α → Tree) (O : ∀ a, SetupObfuscator (l a) (t a)) : Prop where
  inputs : PTime e l
  size : PTime e t
  string : PTime e fun a => (O a).stringLength
  program : PTime e fun a => (O a).programLength
  obf : PSample (ext e fun a => Str (O a).stringLength × Gates (Fin (l a)) (Fin (t a)) (t a))
    fun p => ((O p.1).given p.2.1).obf p.2.2
  eval : PTime (ext e fun a => Str (O a).stringLength × Str (O a).programLength × Str (l a))
    fun p => ((O p.1).given p.2.1).eval p.2.2.1 p.2.2.2

namespace Computed

theorem pull (h : Computed e O) {e' : γ → Tree} (φ : γ → α) (hφ : PTree e' fun c => e (φ c)) :
    Computed e' fun c => O (φ c) :=
  ⟨h.inputs.pull φ hφ, h.size.pull φ hφ, h.string.pull φ hφ, h.program.pull φ hφ, h.obf.pull _ (hφ.ext_map _),
    h.eval.pull _ (hφ.ext_map _)⟩

theorem circuits (h : Computed e O) : Bounded e fun a => Gates (Fin (l a)) (Fin (t a)) (t a) := by
  have := h.inputs
  have := h.size
  ptime

theorem plain_obf (h : Computed e O) :
    PSample (ext e fun a => Gates (Fin (l a)) (Fin (t a)) (t a)) fun p => (O p.1).plain.obf p.2 := by
  let e' := ext (ext e fun a => Gates (Fin (l a)) (Fin (t a)) (t a)) fun p => Str (O p.1).stringLength
  have string : PTime e' fun p => p.2 := .var
  have circuit : PTime e' fun p => p.1.2 := PTime.var.weaken
  have program : PSample e' fun p => ((O p.1.1).given p.2).obf p.1.2 :=
    h.obf.pull (e' := e') (fun p => ⟨p.1.1, p.2, p.1.2⟩) (PTree.self.fst.fst.node (string.pair circuit))
  exact (PSample.unif (PSpace.cube h.string.weaken)).bind (program.map (string.weaken.finAppend .var))

theorem plain_eval (h : Computed e O) :
    PTime (ext e fun a => Str ((O a).stringLength + (O a).programLength) × Str (l a))
      fun p => (O p.1).plain.eval p.2.1 p.2.2 := by
  let e' := ext e fun a => Str ((O a).stringLength + (O a).programLength) × Str (l a)
  have halves {m n : _ → ℕ} {z : ∀ p, Str (m p + n p)} (hm : PTime e' m) (hn : PTime e' n) (hz : PTime e' z) :
      PTime e' fun p => (left (z p), right (z p)) := by unfold left right; ptime
  have input : PTime e' fun p => p.2 := .var
  have program := halves h.string.weaken h.program.weaken input.fst
  exact h.eval.pull (e' := e') (fun p => ⟨p.1, left p.2.1, right p.2.1, p.2.2⟩)
    (ptree_ext.node (program.fst.pair (program.snd.pair input.snd)))

variable [Coded α] {T : α → ℕ}

theorem runsIn (h : Computed (paddedBy T) O) (clock : Clocked T) : SetupRunsIn T O := by
  let e' := paddedBy fun a : Σ a, Str (O a).stringLength => T a.1
  have h' := h.pull (e' := e') Sigma.fst (PTree.self.fst.fst.node PTree.self.snd)
  have string : PTime e' fun a => a.2 := PTree.self.fst.snd
  exact ⟨(polyTimeIn_iff_ptime clock).2 h.string,
    clock.weaken.randomizedIn
      (h'.obf.pull (e' := ext e' fun a => Gates (Fin (l a.1)) (Fin (t a.1)) (t a.1)) (fun p => ⟨p.1, p.1.2, p.2⟩)
        (ptree_ext.node (string.weaken.pair .var))) h'.circuits,
    clock.weaken.efficientIn
      (h'.eval.pull (e' := ext e' fun a => Str (O a.1).programLength × Str (l a.1)) (fun p => ⟨p.1, p.1.2, p.2⟩)
        (ptree_ext.node (string.weaken.pair .var)))⟩

theorem plain_runsIn (h : Computed (paddedBy T) O) (clock : Clocked T) : ObfuscatorRunsIn T fun a => (O a).plain :=
  ⟨clock.randomizedIn h.plain_obf h.circuits, clock.efficientIn h.plain_eval⟩

end Computed
end SetupObfuscator

/-- An obfuscator that is correct on all circuits at once is correct on each. -/
theorem Attackers.Obfuscation.plain {V : Attackers} {T : ℕ → ℕ} (h : V.Obfuscation T) :
    ∃ (p : ℕ → ℕ) (O : ∀ n, Obfuscator n n n (Str (p n))),
      ObfuscatorRunsIn T O ∧ AtSize (2 ^ ·) fun n S ε => (O n).Correct ε ∧ V.Hides (O n) S ε :=
  let ⟨O, _, runs, good⟩ := h.withoutSetup
  ⟨_, _, runs, good.mono fun n h => ⟨(O n).correct_plain h.1, h.2⟩⟩

end LpnObfuscation
