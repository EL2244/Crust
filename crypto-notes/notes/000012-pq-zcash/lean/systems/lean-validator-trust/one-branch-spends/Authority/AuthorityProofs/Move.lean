import Authority.AuthorityProofs.Items
/-! Seals read whole answers only at calls of G'. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open SealLevels
namespace WholeAnswers
variable {g g' : Log} (A : ∀ p, ¬ p[0]! < 32 → g p = g' p)
include A
theorem at' {k h j b i C D} (hb : b < 32) : g (gp k h j b i C D) = g' (gp k h j b i C D) := A _ fun u => by have : (b + 32) % 256 < 32 := u; omega
theorem sd {k h j i C D} : SealLevels.dig g (gp k h j 0 i C D) = SealLevels.dig g' (gp k h j 0 i C D) := congrArg _ (at' A (by decide))
theorem drain_eq : ∀ n st ix b, drain g n st ix b = drain g' n st ix b
  | 0, _, _, _ => rfl
  | n + 1, _, _, _ => by simp only [drain, sd A, drain_eq n]
theorem col_eq (l q) : ∀ n f h c, colDig g l q n f h c = colDig g' l q n f h c
  | 0, _, _, _ => rfl
  | n + 1, _, _, _ => by simp only [colDig, sd A, col_eq l q n]
variable (sid : Str) (l : ℕ)
theorem cols_eq (nb) : ∀ qs s, readCols g sid l nb qs s = readCols g' sid l nb qs s
  | [], _ => rfl
  | _ :: qs, _ => by simp only [readCols, col_eq A, cols_eq nb qs]
theorem climb1_eq (ht wd) : ∀ d s, climb1 g sid l ht wd d s = climb1 g' sid l ht wd d s
  | [], _ => by rw [climb1, climb1]
  | [_], _ => by simp only [climb1, alone, node, sd A]
  | _ :: y :: d, _ => by rw [climb1, climb1]; simp only [alone, node, sd A, climb1_eq ht wd d, climb1_eq ht wd (y :: d)]
theorem climb_eq : ∀ n ht wd d s, climb g sid l n ht wd d s = climb g' sid l n ht wd d s
  | 0, _, _, _, _ => rfl
  | n + 1, _, _, _, _ => by simp only [climb, climb1_eq A, climb_eq n]
theorem grind_eq {b} (hb : b < 32) (n f0 f1 ix st buf) : ∀ m c, grind g b n f0 f1 ix st buf m c = grind g' b n f0 f1 ix st buf m c
  | 0, _ => rfl
  | m + 1, c => by simp only [grind, rpt, at' A hb, grind_eq hb n f0 f1 ix st buf m]
theorem run_eq {α : Type} (e : XP α) : ∀ c, e.run g sid c = e.run g' sid c := by
  induction e with
  | round b n f0 f1 k ih =>
    intro c
    simp only [XP.run, ih]
    exact if_ctx_congr .rfl (fun h => by simp only [grind_eq A h.1]) fun _ => rfl
  | _ => intro c; simp only [XP.run, drain_eq A, sd A, openc, cols_eq A, climb_eq A, *]
end WholeAnswers
theorem gr_eq {g g' : Log} (h : ∀ p, (g p).map (· 0) = (g' p).map (· 0)) : gr g = gr g' := funext₂ fun p k => by
  have := congrArg (Option.map fun x : Wd 64 => x.1.take 32) (h p)
  rw [Option.map_map, Option.map_map] at this
  rw [gr_iff, gr_iff]; exact congrArg (· = _) this
theorem Fine.move {X : Type} {M : Mods X} {fl Q g g'} (F : Fine M fl Q g) (h : ∀ p, (g p).map (· 0) = (g' p).map (· 0))
    (A : ∀ p, ¬ p[0]! < 32 → g p = g' p) : Fine M fl Q g' := by
  have f : found g' = found g := by unfold found; rw [gr_eq h]
  simp only [Fine, f, ← gr_eq h, XP.verify, ← WholeAnswers.run_eq A] at F ⊢
  exact F
end ByteValidator
#print axioms ByteValidator.Fine.move
