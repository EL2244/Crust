import ConcreteGap.Protocol.Correctness

/-!
# Excluded rows

The analysis of a stage gives some rows away. A row that an earlier stage has used is excluded. Conversely, a visit that
addresses a row which is not excluded succeeds, unless its position is already known.
-/

namespace ConcreteGap.Layout
open Complexity Finset

/-- The number of turns after which a visit to the second class reaches a switch that also serves the first. -/
def meet (y : List F2) : List F2 → ℕ
  | [] => 0
  | _ :: y' => if y' <:+ y then 0 else meet y y' + 1

/-- The visit `v` of stage `k` reaches a switch between the row `(ρ, x)` and the class `y`. -/
def Blocks (L : Layout) (k : ℕ) (v : Talk) (y : List F2) (ρ : ℕ) (x : Point L.a) : Prop :=
  L.Reaches k v (meet y (L.word k)) ∧ L.tile v = x ∧
    L.descend k (ρ / 2 ^ L.depth k) v (meet y (L.word k)) = ρ / 2 ^ (L.depth k - meet y (L.word k))

/-- The row in the column `ρ` and the tile `x` is spoiled for stage `j`, by its own class or by another. -/
def Excluded (L : Layout) (c : Conversation) (j ρ : ℕ) (x : Point L.a) : Prop :=
  x ∈ L.spanned c (L.word j) (ρ / 2 ^ L.depth j) j ∨
    ∃ k < j, L.word k ≠ L.word j ∧ L.Blocks k (c k (ρ / 2 ^ L.depth k)) (L.word j) ρ x

variable {L : Layout} {c c' : Conversation} {j k β n : ℕ} {v : Talk}

theorem meet_le {y y' : List F2} (h : y'.drop (n + 1) <:+ y) : meet y y' ≤ n := by
  induction y' generalizing n with
  | nil => exact Nat.zero_le _
  | cons b y' ih =>
    rw [meet]
    split_ifs with shared
    · exact Nat.zero_le _
    · cases n with
      | zero => exact (shared h).elim
      | succ n => exact Nat.succ_le_succ (ih h)

theorem meet_le_depth (y : List F2) (k : ℕ) : meet y (L.word k) ≤ L.depth k :=
  meet_le (by rw [depth, List.drop_eq_nil_of_le (Nat.le_add_right ..)]; exact List.nil_suffix)

theorem Reaches.mono {i : ℕ} (h : L.Reaches j v n) (hi : i ≤ n) : L.Reaches j v i := ⟨h.1, fun l hl => h.2 l (by omega)⟩

theorem descend_div_of_le {i : ℕ} (hi : i ≤ n) : L.descend j β v n / 2 ^ (n - i) = L.descend j β v i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left, descend_div]

theorem column_div : L.column j β v / 2 ^ L.depth j = β := descend_div_self _

theorem spanned_congr {y : List F2} (h : ∀ k < j, L.word k = y → c k β = c' k β) :
    L.spanned c y β j = L.spanned c' y β j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [spanned, spanned, ih fun k hk => h k (by omega)]
    split_ifs with same
    · rw [h j j.lt_succ_self same]
    · rfl

theorem excluded_congr (h : ∀ k < j, c k = c' k) (ρ : ℕ) (x : Point L.a) : L.Excluded c j ρ x ↔ L.Excluded c' j ρ x :=
  or_congr (by rw [spanned_congr fun k hk _ => congrFun (h k hk) _])
    (exists_congr fun k => and_congr_right fun hk => by rw [h k hk])

/-- If an earlier visit has come down to a run of columns on the way to the class of stage `j`, that run is excluded. -/
theorem excluded_of_reaches {ρ : ℕ} (hk : k < j) (hn : n ≤ L.depth k) (reaches : L.Reaches k (c k β) n)
    (shared : (L.word k).drop (n + 1) <:+ L.word j) (run : ρ / 2 ^ (L.depth k - n) = L.descend k β (c k β) n) :
    L.Excluded c j ρ (L.tile (c k β)) := by
  have above (i) (hi : i ≤ n) : ρ / 2 ^ (L.depth k - i) = L.descend k β (c k β) i := by
    rw [← descend_div_of_le hi, ← run, Nat.div_div_eq_div_mul, ← pow_add]
    congr 2; omega
  have bucket : ρ / 2 ^ L.depth k = β := above 0 n.zero_le
  by_cases same : L.word k = L.word j
  · refine .inl ?_
    rw [depth, ← same, ← depth, bucket]
    exact tile_mem_spanned hk
  · refine .inr ⟨k, hk, same, ?_⟩
    rw [Blocks, bucket]
    exact ⟨reaches.mono (meet_le shared), rfl, (above _ (meet_le shared)).symm⟩

/-- **A row that was used is excluded.** -/
theorem excluded_of_used (hk : k < j) (reaches : L.Reaches k (c k β) (L.depth k)) :
    L.Excluded c j (L.column k β (c k β)) (L.tile (c k β)) :=
  excluded_of_reaches hk le_rfl reaches (by rw [depth, List.drop_eq_nil_of_le (Nat.le_add_right ..)]; exact List.nil_suffix)
    (by simp [column])

/-- **A row that is not excluded can be used**, at any position that is not yet known. -/
theorem successful_of_not_excluded (reaches : L.Reaches j v (L.depth j))
    (free : ¬L.Excluded c j (L.column j β v) (L.tile v)) (new : ∀ w ∈ L.known c (L.word j) β j, w.1 ≠ L.position v) :
    L.Successful c j β v := by
  refine ⟨fun w hw => ⟨new w hw, fun same => free (.inl ?_)⟩, reaches, ?_⟩
  · rw [column_div]
    exact L.knownTiles_subset_spanned c _ β j _ (List.mem_map.2 ⟨w, hw, same⟩)
  · rintro i hi ⟨k, hk, γ, -, n, hn, reached, same⟩
    simp only [switchAt, Prod.mk.injEq] at same
    obtain ⟨⟨decisions, run⟩, tile⟩ := same
    have level : L.depth k - n = L.depth j - i := by
      have := congrArg List.length decisions
      simp only [List.length_drop, depth] at *
      omega
    refine free (tile ▸ excluded_of_reaches hk hn.le reached (decisions ▸ List.drop_suffix _ _) ?_)
    rw [level, run, column, descend_div_of_le hi.le]

end ConcreteGap.Layout
