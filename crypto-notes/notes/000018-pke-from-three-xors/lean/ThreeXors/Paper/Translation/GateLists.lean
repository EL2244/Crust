import ThreeXors.Paper.Translation.Descriptions
import Bridges.ThreeXors.Descriptions
import Shared.Complexity.PolyTime.Bridge

/-! # Obfuscating a list of gates

To obfuscate a list of gates, first turn it into a description. -/

noncomputable section
namespace ThreeXors.Paper
open Filter Complexity Cryptography

/-- The description of a list of gates. -/
def describe {l s m : ℕ} (C : Gates (Fin l) (Fin m) s) : Description l s m := .ofString (Bridges.describe C)

theorem run_describe {l s m : ℕ} (hl : 0 < l) (C : Gates (Fin l) (Fin m) s) : (describe C).run = C.run := by
  funext x o
  rw [Description.run, ← Description.wire_flatten, describe, Description.flatten_ofString]
  exact Bridges.wireOf_output C x hl o

theorem ptime_describe {α : Type} {e : α → Complexity.Tree} {l s m : α → ℕ}
    {C : ∀ a, Gates (Fin (l a)) (Fin (m a)) (s a)} (hl : PTime e l) (hs : PTime e s) (hm : PTime e m) (hC : PTime e C) :
    PTime e fun a => describe (C a) :=
  Description.ptime_ofString ((hl.addNat hs).addNat hm) (Bridges.ptime_describe hl hs hC)

variable {V : Attackers}

/-- `AlmostPerfectObfuscationExists Exponentially`, against V. -/
def Attackers.GateListObfuscatorExists (V : Attackers) : Prop :=
  ∃ (r p : ℕ → ℕ) (obf : ∀ t, Gates (Fin t) (Fin t) t × Str (r t) → Str (p t)) (eval : ∀ t, Str (p t) × Str t → Str t),
    Complexity.PolyTime r ∧ Efficient obf ∧ Efficient eval ∧ Exponentially fun t S ε =>
      ((unif (Str (r t))).pr fun ρ => ∃ C x, eval t (obf t (C, ρ), x) ≠ C.run x) ≤ ε ∧
      ∀ C C' : Gates _ _ t, C.run = C'.run → V.Indist (law fun ρ => obf t (C, ρ)) (law fun ρ => obf t (C', ρ)) S ε

theorem Attackers.PlainObfuscatorExists.for_gate_lists (h : V.PlainObfuscatorExists) : V.GateListObfuscatorExists := by
  obtain ⟨r, p, O, coins, obf, eval, h⟩ := h
  refine ⟨r, p, fun t q => (O t).obf (describe q.1, q.2), _, coins, ?_, eval, ?_⟩
  · let e := ext enc fun t => Gates (Fin t) (Fin t) t × Str (r t)
    have size : PTime e fun q => q.1 := PTime.self.weaken
    have x : PTime e fun q => q.2 := .var
    exact polyTime_iff_ptime.2 <| (polyTime_iff_ptime.1 obf).substAlong (f := fun t => (O t).obf) _ size <|
      (ptime_describe size size size x.fst).pair x.snd
  filter_upwards [h, eventually_gt_atTop 0] with t ⟨correct, secure⟩ pos
  refine ⟨le_trans (Law.pr_mono _ ?_) correct, fun C C' same => secure (describe C) (describe C') ?_⟩
  · exact fun ρ ⟨C, x, errs⟩ right => errs ((right _ x).trans (congrFun (run_describe pos C) x))
  · rw [run_describe pos, run_describe pos, same]

/-- The library's `ObfuscationExists Exponentially`, against V. -/
theorem Attackers.GateListObfuscatorExists.obfuscationExists (h : V.GateListObfuscatorExists) :
    ∃ (p : ℕ → ℕ) (O : ∀ t, Obfuscator t t t (Str (p t))), Obfuscator.IsEfficient O ∧ Exponentially fun t S ε =>
      (O t).Correct ε ∧ ∀ C C', C.run = C'.run → V.Indist ((O t).obf C) ((O t).obf C') S ε := by
  obtain ⟨r, p, obf, eval, coins, fast, fast', h⟩ := h
  refine ⟨p, fun t => ⟨fun C => law fun ρ => obf t (C, ρ), (eval t).curry⟩,
    ⟨⟨fun q => r q.1, fun q ρ => obf q.1 (q.2, ρ), polyTime_iff_ptime.2 coins.ptime.weaken, ?_, fun _ => rfl⟩, fast'⟩,
    Eventually.mono h fun t ⟨correct, secure⟩ => ⟨fun C => ?_, secure⟩⟩
  · let e := ext (ext enc fun t => Gates (Fin t) (Fin t) t) fun q => Str (r q.1)
    have size : PTime e fun q => q.1.1 := PTime.self.weaken.weaken
    have circuit : PTime e fun q => q.1.2 := PTime.var.weaken
    exact polyTime_iff_ptime.2 <|
      (polyTime_iff_ptime.1 fast).substAlong (f := obf) _ size (circuit.pair .var)
  · exact le_trans (Law.pr_mono (unif (Str (r t))) fun ρ errs => ⟨C, Function.ne_iff.1 errs⟩) correct

end ThreeXors.Paper
