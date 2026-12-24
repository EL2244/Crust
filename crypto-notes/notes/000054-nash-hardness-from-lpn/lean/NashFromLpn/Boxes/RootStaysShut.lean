import NashFromLpn.Boxes.Hybrid

/-!
# Nobody opens the root (Proposition 9.1)

The published programs almost always make ideal boxes, and in the last hybrid the root almost never opens. So a circuit that opens
the published root would tell the two apart.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace NashFromLpn
open Complexity Cryptography PathHiding Spare

section
variable {N : ℕ} {G : Generator N} {E : BoxEncoding N}

variable (G E) in
/-- Except with probability `ε` the published programs make ideal boxes, and circuits of size `S` open the root with probability
at most `ε`. -/
structure HardBoxes (S : ℕ) (ε : ℝ) : Prop where
  ideal : ((published G E).pr fun V => ¬∃ s, (boxesOf E V).Hold s) ≤ ε
  shut : ∀ guess : Programs E → Str (3 * N), HasCirc guess S → ((published G E).pr fun V => (boxesOf E V [] (guess V)).1 = 1) ≤ ε

theorem HardBoxes.mono {S S' : ℕ} {ε ε' : ℝ} (h : HardBoxes G E S ε) (hS : S' ≤ S) (hε : ε ≤ ε') : HardBoxes G E S' ε' :=
  ⟨h.ideal.trans hε, fun guess small => (h.shut guess (small.mono hS)).trans hε⟩

variable (correct : E.Correct (Spare.program G (boxProgram G) _))
include correct

/-- Almost always, all the programs compute what they should. -/
theorem publishAll_correct (a : ℕ → BoxState N) {bad : Programs E → Prop}
    (h : ∀ V : Programs E, (∀ i, E.read (V i) = (boxProgram G).value (a i)) → ¬bad V) :
    (publishAll E a).pr bad ≤ (3 * N + 1 : ℕ) * (1 / 2 ^ N) := by
  have one (i : Fin (3 * N + 1)) : ((publishAll E a).pr fun V => E.read (V i) ≠ (boxProgram G).value (a i)) ≤ 1 / 2 ^ N := by
    have rare := publish_correct correct (a i)
    rwa [← law_comp (law_apply (K := fun _ => Coins E) i)] at rare
  refine le_trans (Law.pr_mono _ fun V hV => not_forall.1 fun all => h V all hV) ?_
  simpa only [Fintype.card_fin] using Law.pr_exists_le_card_mul_const _ one

/-- The second claim of Proposition 8.4. -/
theorem published_ideal : ((published G E).pr fun V => ¬∃ s, (boxesOf E V).Hold s) ≤ (3 * N + 1 : ℕ) * (1 / 2 ^ N) := by
  refine (levelKeys N).ex_le_const fun k => publishAll_correct correct _ fun V reads =>
    not_not.2 ⟨fun p => share G _ (k p.length) p, fun p w short => ?_⟩
  rw [boxesOf, dite_eq_left (Nat.lt_succ_of_le short), reads, value_level G short]
  simp [combination]

/-- No guess opens a root that is welded shut. -/
theorem welded_root : ((hybrid G E 0).pr fun V => ∃ w, (boxesOf E V [] w).1 = 1) ≤ (3 * N + 1 : ℕ) * (1 / 2 ^ N) := by
  refine (levelKeys N).ex_le_const fun k => (unif _).ex_le_const fun z => publishAll_correct correct _ fun V reads => ?_
  simp [boxesOf, reads, weldedFrom, value_weld]

end

/-- **Proposition 9.1.** The boxes are as secure as the generator and the encoding, up to a polynomial `C`. -/
theorem root_stays_shut : ∃ e, ∀ {N B C S : ℕ} {ε : ℝ} {G : Generator N} {E : BoxEncoding N},
    let P := Spare.program G (boxProgram G) _
    E.HasSize B → E.Correct P → (N + G.1 + B + 2) ^ e ≤ C → 1 / 2 ^ N ≤ ε →
      Pseudorandom (law G.run) (S + C) ε → E.Simulatable P (S + C) ε → HardBoxes G E S (C * ε) := by
  obtain ⟨k, alike⟩ := published_alike_welded
  obtain ⟨e, loss⟩ : ∃ e, ∀ N c B : ℕ, AtMost (N + c + B) e ((6 * N + 1 + c + B + 2) ^ k + (3 * N + 1) + B) := by small
  refine ⟨e, fun {N B C S ε G E} size correct large tiny generator simulatable => ?_⟩
  replace loss := (loss N G.1 B).le.trans large
  have nonneg : 0 ≤ ε := Indist.nonneg generator
  have secure : Secure G (boxProgram G) E ⟨6 * N + 1 + G.1 + B, S + C, ε, nonneg, k⟩ := by
    refine ⟨⟨?_, ?_, generator⟩, size.mono ?_, simulatable, ?_, ?_, tiny⟩ <;> simp <;> omega
  have unnoticed := (alike secure).indist le_rfl (S + B) (by simp only; omega)
  generalize (6 * N + 1 + G.1 + B + 2) ^ k = C' at loss unnoticed
  have total : C' * ε + (3 * N + 1 : ℕ) * (1 / 2 ^ N) ≤ C * ε := calc
    _ ≤ C' * ε + (3 * N + 1 : ℕ) * ε := by gcongr
    _ ≤ C * ε := by rw [← add_mul, ← Nat.cast_add]; gcongr; omega
  refine .mono ⟨(published_ideal correct).trans (le_add_of_nonneg_left (by positivity)), fun guess small => ?_⟩ le_rfl total
  -- The distinguisher tries the guess on the root.
  have test : HasCirc (fun V => (boxesOf E V [] (guess V)).1) (S + B) :=
    (IsProj.id.fst.comp_circ (size.encoding.read.comp (((IsProj.apply (0 : Fin (3 * N + 1))).hasCirc (s := 0)).prodMk
      ((isProj_attempt []).comp_circ small)))).mono (by omega)
  have never := (Law.pr_mono _ fun V opens => ⟨guess V, opens⟩).trans (welded_root correct)
  linarith [(abs_le.1 (unnoticed _ test)).2]

end NashFromLpn
