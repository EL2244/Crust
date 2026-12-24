import DepthHierarchy.Switching.Guessing
import DepthHierarchy.Switching.RandomProjection
/-!
# Without one share, the uncolored rows are hidden (Lemma 14.4, Step 1)

Share `i` consists of the `i`th color of every table and the `i`th matching of every chain. Without it every chain is cut, and the
tables fall into components with one main table each. In all the tables of one component, exchange the uncolored row with a decoy of
color `i`. The other colors and the other matchings stay as they were. So a DNF that misses share `i` cannot tell where the
uncolored rows are. The paper conditions on the other shares, where we use this symmetry.
-/
namespace DepthHierarchy.Switching
open ProofSystems Complexity Lift Classical
variable {τ : ThreeCNF} {q K M k h : ℕ}

/-- The share to which a variable belongs (Definition 12.2). The value variables belong to none. -/
def share : Var τ q K → Option (Fin q)
  | .color _ _ i | .matched _ i _ _ | .aux _ i _ _ _ => some i
  | .value .. | .carried .. => none

/-- The term `t` has no variable of share `i`. -/
def Misses (i : Fin q) (t : List (Literal (Var τ q K))) : Prop := ∀ l ∈ t, share l.1 ≠ some i

variable (i : Fin q)

/-! ## Cutting the chains -/

/-- The end of its chain to which table `t` stays connected when link `i` is cut, and how the patterns arrive from there. -/
noncomputable def side (ch : Chain τ) (t : Fin (q + 1)) : Table τ q × Equiv.Perm (Fin 10) :=
  if t.val ≤ i.val then (ch.source, twist ch) else (ch.target, 1)

/-- The same, for any table. -/
noncomputable def origin : Table τ q → Table τ q × Equiv.Perm (Fin 10)
  | .inner ch t => side i ch t
  | X => (X, 1)

theorem origin_source (ch : Chain τ) : origin i ch.source = (ch.source, 1) := by cases ch <;> rfl

theorem origin_table (ch : Chain τ) {t : Fin (q + 1)} (ht : t.val ≠ 0) : origin i (ch.table t) = side i ch t := by
  rw [Chain.table, ite_eq_right ht]
  split
  · rw [side, ite_eq_right (by omega)]
    cases ch <;> rfl
  · rfl

/-- The main table from which a value variable gets its value. -/
noncomputable def home : Var τ q K → Table τ q
  | .value y _ => .ofVar y
  | .carried c j t _ => (side i (.toClause c j) t.succ).1
  | _ => .root

/-- The literal that it holds if its row is uncolored. -/
def hidden : Var τ q K → Option (Literal τ.Var)
  | .value y _ => some (y, true)
  | .carried c j _ _ => some (τ.lit c j)
  | _ => none

/-- The constant that it holds if its row has the pattern `p` in that main table. -/
noncomputable def bit : Var τ q K → Fin 10 → Bool
  | .carried c j t _, p => pattern ((side i (.toClause c j) t.succ).2 p) j
  | _, p => pattern p 0

/-- A value variable copies the table of a variable, up to sign, or else a column of the table of a clause. -/
theorem home_cases {w : Var τ q K} {l} (hw : hidden w = some l) :
    (home i w = .ofVar l.1 ∧ ∀ p, bit i w p = (l.2 == pattern p 0)) ∨
      ∃ c j, home i w = .ofClause c ∧ l = τ.lit c j ∧ ∀ p, bit i w p = pattern p j := by
  cases w <;> cases hw
  case value y r => exact .inl ⟨rfl, by simp [bit]⟩
  case carried c j t r =>
    simp only [home, bit, side]
    split
    · exact .inl ⟨rfl, pattern_twist c j⟩
    · exact .inr ⟨c, j, rfl, rfl, fun _ => rfl⟩

noncomputable def layout : Layout τ.toCNF (Var τ q K) (Table τ q) where
  home := home i
  hidden := hidden
  bit := bit i
  few X := by
    refine ⟨match X with | .ofVar y => {y} | .ofClause c => Finset.univ.image fun j => (τ.lit c j).1 | _ => ∅, ?_, ?_⟩
    · cases X
      case ofClause => exact Finset.card_image_le.trans (by simp)
      all_goals simp
    · intro w l hX hw
      rcases home_cases i hw with ⟨at', -⟩ | ⟨c, j, at', rfl, -⟩ <;> obtain rfl := hX.symm.trans at' <;> simp
  imitate π hπ X := by
    have forVar (y : τ.Var) : ∃ p, pattern p 0 = decide ((y, true) ∈ π) := (by decide : ∀ b, ∃ p, pattern p 0 = b) _
    have forClause (c : τ.Clause) : ∃ p, ∀ j, pattern p j = decide (negate (τ.lit c j) ∉ π) := by
      obtain ⟨l, hl, notFalse⟩ := hπ.safe _ (τ.clause_mem c)
      obtain ⟨j, rfl⟩ := ThreeCNF.mem_clause.1 hl
      exact exists_pattern _ ⟨j, decide_eq_true notFalse⟩
    choose p hp using forVar
    choose p' hp' using forClause
    refine ⟨match X with | .ofVar y => p y | .ofClause c => p' c | _ => 0, fun w l b hX hw value => ?_⟩
    have value : (l.1, l.2 == b) ∈ π := value
    have only := hπ.one_value _ value
    rcases home_cases i hw with ⟨at', shows⟩ | ⟨c, j, at', hl, shows⟩ <;> obtain rfl := hX.symm.trans at'
    · simp only [shows, hp]
      rcases l with ⟨y, _ | _⟩ <;> cases b <;> first | simpa using value | simpa using only
    · simp only [shows, hp', ← hl]
      rcases l with ⟨y, _ | _⟩ <;> cases b <;> first | simpa using value | simpa using only

theorem layout_fits (γ : Shuffle τ q M) : (layout i).Fits (projection γ) := by
  have of_entry {j ℓ l} {x : Content q M} (h : entry (V := τ.Var) j ℓ x = .lit l) : some ℓ = some l := by
    rcases x with _ | ⟨_, _, _⟩ <;> cases h
    rfl
  intro w l image
  cases w
  case value | carried => exact of_entry image
  all_goals cases image

/-! ## Moving the uncolored rows -/

variable (κ : Table τ q → Fin 10) (u : Table τ q → Fin M) (γ : Shuffle τ q M)

/-- In the component of a main table `X`, exchange the uncolored row with copy `u X` of the decoy of color `i` and pattern `κ X`. -/
noncomputable def exchange (o : Table τ q × Equiv.Perm (Fin 10)) : Equiv.Perm (Content q M) :=
  if o.1 = .root then 1 else Equiv.swap none (some (i, u o.1, o.2 (κ o.1)))

/-- Do so in all tables. This is a bijection, so the shuffle stays uniform. -/
noncomputable def move : Shuffle τ q M ≃ Shuffle τ q M := Equiv.mulLeft fun X => exchange i κ u (origin i X)

theorem content_move (X r) : content (move i κ u γ) X r = exchange i κ u (origin i X) (content γ X r) := by
  cases X
  case root => simp [content, exchange, origin]
  all_goals rfl

theorem label_move (ch t r) : label (move i κ u γ) ch t r = exchange i κ u (side i ch t) (label γ ch t r) := by
  unfold label
  split
  next first =>
    rw [Equiv.trans_apply, Equiv.trans_apply, content_move, origin_source, side, ite_eq_left (by omega)]
    simp only [exchange]
    split
    · rfl
    · exact (relabel (twist ch)).injective.map_swap _ _ _
  next later => rw [content_move, origin_table i ch later]

/-- The other matchings do not change. -/
theorem mate_move {t : Fin q} (other : t ≠ i) (ch forward r) : mate (move i κ u γ) ch t forward r = mate γ ch t forward r := by
  have same : side i ch t.succ = side i ch t.castSucc :=
    if_congr (by have := Fin.val_ne_of_ne other; simp only [Fin.val_succ, Fin.val_castSucc]; omega) rfl rfl
  cases forward <;> simp [mate, Equiv.symm_apply_eq (e := label (move i κ u γ) _ _), label_move, same]

/-- Nor do the other colors. -/
theorem hasColor_exchange {w : Fin q} (other : w ≠ i) (o x) : hasColor (exchange i κ u o x) w = hasColor x w := by
  unfold exchange
  split
  · rfl
  · rw [Equiv.swap_apply_def]
    split_ifs <;> simp [*, hasColor, other.symm]

/-- A value is a fixed constant, unless its row is one of the `M` decoys that can change places with the uncolored row. -/
theorem entry_exchange {o : Table τ q × Equiv.Perm (Fin 10)} (main : o.1 ≠ .root) (j) (ℓ : Literal τ.Var) (x : Content q M) :
    (∃ c, ∀ u, entry j ℓ (exchange i κ u o x) = .const c) ∨
      ∃ m l, ∀ u, entry j ℓ (exchange i κ u o x) = if u o.1 = m then .lit l else .const (pattern (o.2 (κ o.1)) j) := by
  simp only [exchange, ite_eq_right main]
  rcases x with _ | ⟨w, m, p⟩
  · exact .inl ⟨pattern (o.2 (κ o.1)) j, fun u => by simp [entry]⟩
  by_cases alike : w = i ∧ p = o.2 (κ o.1)
  · obtain ⟨rfl, rfl⟩ := alike
    refine .inr ⟨m, ℓ, fun u => ?_⟩
    by_cases here : u o.1 = m
    · simp [here, entry]
    · rw [ite_eq_right here, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [Ne.symm here]), entry]
  · exact .inl ⟨pattern p j, fun u => by
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by rintro ⟨⟩; exact alike ⟨rfl, rfl⟩), entry]⟩

/-- **The secret sharing works:** the uncolored rows are hidden from a DNF that misses a share. -/
theorem hides_of_misses {F : DNF (Var τ q (rows q M))} (misses : ∀ t ∈ F, Misses i t) :
    (layout i).Hides (projection (τ := τ) (q := q) (M := M)) F M := by
  refine fun κ => ⟨move i κ, fun γ t ht l hl => ?_⟩
  have other := misses t ht l hl
  generalize l.1 = w at other
  cases w with
  | color X r w =>
    exact .inl ⟨hasColor (content γ X r) w, fun u => by
      simp only [projection, content_move, hasColor_exchange i κ u fun h => other (congrArg some h)]⟩
  | matched ch t r s =>
    exact .inl ⟨mate γ ch t true r = s, fun u => by simp only [projection, mate_move i κ u γ fun h => other (congrArg some h)]⟩
  | aux ch t forward r s =>
    exact .inl ⟨(mate γ ch t forward r).val < s.val, fun u => by
      simp only [projection, mate_move i κ u γ fun h => other (congrArg some h)]⟩
  | value y r =>
    simp only [Layout.Disguised, projection, content_move]
    exact entry_exchange i κ (o := (.ofVar y, 1)) (by simp) _ _ _
  | carried c j t r =>
    simp only [Layout.Disguised, projection, content_move, origin_table i (.toClause c j) (t := t.succ) (by simp)]
    exact entry_exchange i κ (by unfold side; split <;> simp [Chain.source, Chain.target]) _ _ _

/-- **Lemma 14.4.** The canonical tree of a `k`-DNF that misses a share has height `h` with probability at most `2⁻ʰ`. -/
theorem pr_deep_of_misses {F : DNF (Var τ q (rows q M))} (narrow : F.WidthAtMost k) (misses : ∀ t ∈ F, Misses i t)
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hM : 2 ^ 14 * k ≤ M) :
    (unif (Shuffle τ q M)).pr (fun γ => Deep τ.toCNF (projection γ) F h) ≤ (1 / 2) ^ h :=
  (hides_of_misses i misses).pr_deep_le (layout_fits i) narrow hk hh hM

end DepthHierarchy.Switching
