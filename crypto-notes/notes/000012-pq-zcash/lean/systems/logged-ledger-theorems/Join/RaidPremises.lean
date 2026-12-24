import Join.RaidBytes
import Join.SealKinds
import Join.PressInstance
/-! Premises of raid_bytes met by idle parties: Hyp holds, and ShortCol, salts, words and Hit are all at most 0. -/
open Finset Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LoggedLedger
open TapeTheorems TapeTheorems.CompiledLine TapeTheorems.CompiledLine.Car WitnessLedger WitnessLedger.Par
section
variable {S : Sys} {F : Fmt S} {is : F.Is} {P : Par S.Hash} {Ws : ℝ} {Wd : F.Kd → ℝ} (w0 : 0 < S.wb) (w1 : 0 < Ws) (w2 : ∀ k, 0 < Wd k)
include w0 w1 w2
theorem Game.idle (Γ : Game is P) (v : ∀ H, (Γ.out H).moves = [] ∧ (Γ.out H).held = [] ∧ Γ.view H = ⟨0, [], [], [], [], []⟩)
    (nf : Γ.M.Fork → False) {n} (q : Γ.Q ≤ n) : Γ.ledgerGame.use.Hyp Γ.Q n 1 Ws Wd ∧ Γ.M.law.P Γ.ledgerGame.ShortCol ≤ 0 := by
  have tp : ∀ H o p, ¬ Placed (Γ.M.tops H) o p := fun H o p h => by
    induction h with
    | top m =>
      obtain ⟨_, b, -⟩ := List.mem_flatMap.1 (List.mem_filter.1 m).1
      exact nomatch (v H).1 ▸ (List.reduceOption_mem_iff.1 (List.mem_filter.1 b).1 : _ ∈ (Γ.out H).moves)
    | kid _ _ _ ih => exact ih
  have ne : ∀ H, Γ.M.Need H = ∅ := fun H => eq_empty_of_forall_notMem fun a h => tp H _ _ (Γ.M.need_ok H a h).2.1
  refine ⟨⟨Γ.run.budget, q, fun s => (nf s).elim, fun H => by simp [ne], by simpa using w0, w1, w2, fun _ => ?_, ?_, fun k => ?_, ?_⟩,
    (Law.P_mono _ fun H h => found_iff.mp h ?_).trans (Law.P_false _).le⟩
  · simp only [ne, sum_empty]; simp [Space.MeanU]
  · simp only [ne, sum_empty]; simp [Space.MeanU]
  · refine (Law.P_mono _ ?_).trans ((Law.P_false _).trans_le ?_)
    · rintro ω ⟨_, _, (⟨_, h, -⟩ | h | ⟨_, h, -⟩) | h, -⟩
      exacts [tp _ _ _ (.top h), (nomatch h), by simp [ne] at h, List.eq_nil_iff_forall_not_mem.1 (v ω.1).2.1 _ h]
    simp only [ne, sum_empty, Law.E_const]
    have := w2 k
    positivity
  · exact unsolved' Γ.ledgerGame (fun H => (v H).2.2) _
  · rw [show Γ.ledgerGame.view H = _ from (v H).2.2]; nofun
/-- Parties that do nothing meet all assumptions, with advantage 0. -/
theorem Raid.rests [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] {X : World is P} {G} (Y : Raid X G) {j}
    (o : X.o0 = ⟨[], [], [], [], [], j, fun _ => False, [], False⟩) (e : Y.t = fun _ => .done X.o0) {n} (q : Y.Q ≤ n) :
    (Y.world.game.ledgerGame.use.Hyp Y.Q n 1 Ws Wd ∧ Y.world.game.M.law.P Y.world.game.ledgerGame.ShortCol ≤ 0) ∧ Y.world.salts ≤ 0 ∧ Y.world.words ≤ 0 ∧
    ∀ {α : _ → Type} [∀ Ys, Fintype (α Ys)] ν qf, Y.world.Hit (α := α) ν qf = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := X
  obtain ⟨_, _, _, _, _, _, _, _⟩ := Y
  cases o; cases e
  refine ⟨Game.idle w0 w1 w2 _ (fun _ => by exact ⟨rfl, rfl, rfl⟩) (by rintro ⟨_, ⟨⟩⟩) q, (sub_self _).le, sub_nonpos.2 (Law.E_le _ fun _ =>
    (if_neg ?_).trans_le (Law.E_nonneg _ fun _ => ind_nonneg _)), fun _ _ => (Law.E_const _ _).trans (if_neg id)⟩
  rintro (⟨-, _, h, -⟩ | h) <;> cases h
end
end LoggedLedger
