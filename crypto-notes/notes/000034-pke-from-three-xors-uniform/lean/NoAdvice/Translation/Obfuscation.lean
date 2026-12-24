import NoAdvice.Definitions
import NoAdvice.PublicKeys.Games
import NoAdvice.Translation.Libraries
import Bridges.ThreeXors.Descriptions
import ThreeXors.Background.Translation.ObfuscatorsAndDescriptions

/-! # Obfuscation, in the terms of the statements

To obfuscate a list of gates, first turn it into a description of the kind that Three XORs uses. -/

noncomputable section
namespace NoAdvice.Paper
open Filter Complexity Cryptography
open Bridges (describe)

theorem run_describe {l t : ℕ} (pos : 0 < l) (C : Gates (Fin l) (Fin t) t) :
    Notions.Description.run (n := l) (s := t) (m := t) (describe C) = C.run :=
  (CircuitObfuscation.run_eq _).symm.trans (funext fun x => Bridges.run_describe C x pos)

theorem ptime_describe {α : Type} {e : α → Complexity.Tree} {shape : α → ℕ × ℕ} {C : ∀ x, CircuitOfShape (shape x)}
    (h : PTime e shape) (hC : PTime e C) : PTime e fun x => describe (C x) := Bridges.ptime_describe h.fst h.snd hC

instance {a : ℕ × ℕ} : SameCodes (CircuitOfShape a) := ⟨fun C => SameCodes.same (C.op, C.left, C.right, C.out)⟩

theorem SecureObfuscatorExists.of_working {Given : ℕ × ℕ → Type} [∀ a, Coded (Given a)] [∀ a, Pke.Unif.Coded (Given a)]
    [∀ a, SameCodes (Given a)] {inputs T : ℕ → ℕ → ℕ} (h : NoAdvice.ObfuscatorExists Given inputs T) :
    SecureObfuscatorExists Given inputs T := by
  obtain ⟨r, p, O, runs, correct, secure⟩ := h
  refine ⟨r, p, fun a x => (O a).obf (describe x.1, x.2), fun a => (O a).eval, polyTime_iff.2 runs.coins, ?_,
    efficient_iff.2 runs.eval, ?_, fun i j choose guess first second => ?_⟩
  · have obf : Efficient fun a => (O a).obf := efficient_iff.2 runs.obf
    have shape : PTime (ext enc fun a => CircuitOfShape a × Str (r a)) fun x => x.1 := PTime.self.weaken
    have given : PTime (ext enc fun a => CircuitOfShape a × Str (r a)) fun x => x.2 := .var
    exact polyTime_iff_ptime.2 <| PTime.substAlong (f := fun a => (O a).obf) (polyTime_iff_ptime.1 obf) _ shape <|
      (ptime_describe shape given.fst).pair given.snd
  · filter_upwards [correct] with t rare l ⟨pos, _⟩
    refine le_trans (Law.pr_mono _ fun ρ ⟨C, x, wrong⟩ => ?_) ((pr_unif_same _).ge.trans (rare l))
    exact ⟨describe C, x, by rwa [run_describe pos]⟩
  · have chosen : PTime (ext enc fun a : ℕ × ℕ => Given a × Str (T j a.2)) fun x => choose x.1 x.2 :=
      polyTime_iff_ptime.1 first
    have described : Efficient fun a coins b => describe (choose a coins b) := polyTime_iff_ptime.2 <|
      PTime.lam (e := ext enc fun a : ℕ × ℕ => Given a × Str (T j a.2)) (.const _)
        (ptime_describe PTime.self.weaken.weaken chosen.unlam)
    filter_upwards [secure i j (fun a coins b => describe (choose a coins b)) guess (efficient_iff.1 described)
      (efficient_iff.1 second)] with t close l ⟨pos, few⟩ given
    simpa only [obfuscationGame, SameFunction, pr_unif_same, run_describe pos] using close l few given

end NoAdvice.Paper
