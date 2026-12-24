import NodeStrings.LateClaim.SideReadings
/-! Plants for Late. A node that does not test loads meets Late only if it almost never took the moves before; one that takes all fails it. -/
open Classical
set_option linter.deprecated false
namespace ByteValidator.LateRecords
open TapeTheorems ByteValidator.Core
variable {W : Warden} {n : Node} {ι : List ByteArray → W.Files} {δ U L T N : ℕ}
theorem pos (a : Always W.1) (c f r g bs) (h : W.run c f r g bs ≠ none) : 0 < c.stop :=
  let ⟨_, e⟩ := Option.ne_none_iff_exists'.1 h; let ⟨_, _, _, ⟨s, _⟩, _⟩ := a _ _ _ _ _ _ e; (Nat.zero_le _).trans_lt (s.2.2 _ (.head _)).2.2.2.2.1
def Last (n : Node) (ι δ) (P : Play (W.live n ι δ).1 U) (ω : Tape T) : Prop := ∃ m b f r N, let m' := m ++ [(.load b f 0, r)]
  (P.t.go (.ofFn ω) fun _ => none) = .done ⟨(ghost m').c, m', (ghost m').bs, N⟩ ∧ n.after δ (P.G ω T) m ≠ none
theorem skip (a : Always W.1) (h : ∀ c f g s b f' p r, n δ c f g s (.load b f' p, r) ≠ none) (l : Late W n ι δ) (Z) :
    (mean fun ρ : Fin L → Coin => (lives (U := U) Z T N ρ).pr 0 (Last n ι δ)) ≤ L / 2 ^ 109 := by
  refine le_trans ?_ (node_keeps (T := T) (N := N) Z l (pos a))
  rw [mean_eq _ inferInstance, mean_eq _ inferInstance]
  refine Law.E_mono _ fun ρ => (World.pr_eq ..).trans_le (le_of_le_of_eq ?_ (World.pr_eq ..).symm)
  refine Law.E_mono _ fun _ => Law.E_mono _ fun _ => Law.E_mono _ fun _ => Law.P_mono _ fun ω ⟨m, b, f, r, N, x, y⟩ => ⟨_, _, ⟨x, if_pos ⟨rfl, rfl, by simp, ?_⟩⟩, ?_⟩
  swap
  · obtain ⟨_, y⟩ := Option.ne_none_iff_exists'.1 y
    exact ((after_snoc ..).trans (congrArg (Option.bind · _) y)).trans_ne (h _ _ _ _ _ _ _ _)
  · show ¬ 0 < (ghost _).c.stop
    rw [show ghost (m ++ [_]) = (ghost m).next _ from List.foldl_concat ..]; exact lt_irrefl 0
theorem fails (a : Always W.1) (h : ∀ c f g s b f' p r, n δ c f g s (.load b f' p, r) ≠ none) : ¬ Late W n ι δ := fun l => by
  have := skip (U := 0) (L := 1) (T := 1) (N := 0) a h l (.out ⟨W.hm (ι []), fun _ => .out ⟨.load [] [] 0, fun _ => .out ⟨1, [], ⟨rfl⟩, [], [], [], [], []⟩⟩⟩)
  rw [mean_eq _ inferInstance, Law.E_congr (g := fun _ => 1) _ fun ρ => (World.pr_eq ..).trans ?_, Law.E_const] at this
  · norm_num at this
  iterate 4 refine (Law.E_congr _ fun _ => ?_).trans (Law.E_const ..)
  exact ind_pos ⟨[], [], [], ρ 0, _, congrArg (Q.go · _ _) (List.ofFn_succ (n := 0)), nofun⟩
end ByteValidator.LateRecords
#print axioms ByteValidator.LateRecords.skip
#print axioms ByteValidator.LateRecords.fails
