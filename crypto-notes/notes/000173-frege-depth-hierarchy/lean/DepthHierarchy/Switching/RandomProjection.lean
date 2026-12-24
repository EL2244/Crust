import DepthHierarchy.Trees
import DepthHierarchy.Formulas.Lift
/-!
# The random projection (Section 12.2)

The tables are filled in a fixed way. The literals of `τ` go into the uncolored rows, and each decoy gets one color and constant
values that satisfy the clauses. Then every table except the root is shuffled, and the matchings are set accordingly. Whatever the
shuffle, nothing is left of the lifted formula but the clauses of `τ`.
-/
namespace DepthHierarchy.Switching
open ProofSystems Lift
variable {τ : ThreeCNF} {q M : ℕ} {V : Type}

/-! ## Filling the tables -/

/-- The ten triples of values (12.4). A table with one value column uses one coordinate. -/
def pattern (p : Fin 10) (j : Fin 3) : Bool := Nat.testBit [1, 1, 2, 2, 4, 4, 3, 5, 6, 7][p] j

theorem pattern_nonzero : ∀ p, ∃ j, pattern p j = true := by decide

theorem exists_pattern (x : Fin 3 → Bool) (nonzero : ∃ j, x j = true) : ∃ p, ∀ j, pattern p j = x j := by
  have all : ∀ a b c : Bool, a ∨ b ∨ c → ∃ p, pattern p 0 = a ∧ pattern p 1 = b ∧ pattern p 2 = c := by decide
  obtain ⟨p, h₀, h₁, h₂⟩ := all (x 0) (x 1) (x 2) (by simpa [Fin.exists_fin_succ] using nonzero)
  exact ⟨p, fun | 0 => h₀ | 1 => h₁ | 2 => h₂⟩

/-- Every coordinate is balanced, so it can be matched with the first one or with its negation. -/
theorem exists_twist (j : Fin 3) (sign : Bool) : ∃ f : Equiv.Perm (Fin 10), ∀ p, pattern (f p) j = (sign == pattern p 0) := by
  let having (j : Fin 3) (b : Bool) := (List.finRange 10).filter (pattern · j == b)
  let f (j : Fin 3) (sign : Bool) (p : Fin 10) := (having j (sign == pattern p 0)).getD ((having 0 (pattern p 0)).idxOf p) 0
  have works : ∀ j sign, (∀ p p', f j sign p = f j sign p' → p = p') ∧ ∀ p, pattern (f j sign p) j = (sign == pattern p 0) := by
    simp only [f, having]; decide +kernel
  exact ⟨.ofBijective (f j sign) (Finite.injective_iff_bijective.1 (works j sign).1), (works j sign).2⟩

/-- The contents of a row: `none` for the uncolored row, and otherwise a color, one of `M` copies, and a pattern. -/
abbrev Content (q M : ℕ) := Option (Fin q × Fin M × Fin 10)

def hasColor (x : Content q M) (w : Fin q) : Bool := x.any (·.1 = w)

/-- What a value column with the coordinate `j` and the literal `ℓ` holds in a row. -/
def entry (j : Fin 3) (ℓ : Literal V) : Content q M → Image V
  | none => .lit ℓ
  | some (_, _, p) => .const (pattern p j)

theorem exists_unshuffled : ∃ e : Fin (rows q M) ≃ Content q M, ∀ r w, hasColor (e r) w = decide (r.val ≠ 0 ∧ r.val % q = w.val) := by
  have pos (r : Fin (10 * M * q)) : 0 < q := Nat.pos_of_mul_pos_left r.pos
  have small (r : Fin (10 * M * q)) : r.val / q < 10 * M := (Nat.div_lt_iff_lt_mul (pos r)).2 r.2
  let e : Fin (rows q M) → Content q M := Fin.cases none fun r =>
    some (⟨(r + 1) % q, Nat.mod_lt _ (pos r)⟩, ⟨r / q / 10, by have := small r; omega⟩, ⟨r / q % 10, by omega⟩)
  have injective : Function.Injective e := by
    intro r s
    cases r using Fin.cases <;> cases s using Fin.cases <;> simp [e]
    rename_i r s
    intro color copy pattern
    have rem : r.val % q = s.val % q := Nat.ModEq.add_right_cancel' 1 color
    have quot : r.val / q = s.val / q := by omega
    exact Fin.ext (by rw [← Nat.div_add_mod r q, rem, quot, Nat.div_add_mod])
  refine ⟨.ofBijective e ((Fintype.bijective_iff_injective_and_card e).2 ⟨injective, by simp [rows]; ring⟩), fun r w => ?_⟩
  change hasColor (e r) w = _
  cases r using Fin.cases <;> simp [e, hasColor, Fin.ext_iff]

/-- The order of the rows before the shuffle. It has the colors that the root clauses prescribe. -/
noncomputable def unshuffled : Fin (rows q M) ≃ Content q M := exists_unshuffled.choose

/-- How the first link of a chain matches the patterns. The later links match equal contents. -/
noncomputable def twist : Chain τ → Equiv.Perm (Fin 10)
  | .toVar _ => 1
  | .toClause c j => (exists_twist j (τ.lit c j).2).choose

theorem pattern_twist (c : τ.Clause) (j p) : pattern (twist (.toClause c j) p) j = ((τ.lit c j).2 == pattern p 0) :=
  (exists_twist j _).choose_spec p

def relabel (f : Equiv.Perm (Fin 10)) : Equiv.Perm (Content q M) := .optionCongr (.prodCongr (.refl _) (.prodCongr (.refl _) f))

@[simp] theorem relabel_none (f) : relabel f (none : Content q M) = none := rfl
@[simp] theorem relabel_some (f) (w : Fin q) (m : Fin M) (p) : relabel f (some (w, m, p)) = some (w, m, f p) := rfl

/-! ## Shuffling the rows -/

/-- A permutation for each table. That of the root table is ignored. -/
abbrev Shuffle (τ : ThreeCNF) (q M : ℕ) := Table τ q → Equiv.Perm (Content q M)

variable (γ : Shuffle τ q M)

/-- The contents of the rows of a table after the shuffle. -/
noncomputable def content : Table τ q → Fin (rows q M) ≃ Content q M
  | .root => unshuffled
  | X => unshuffled.trans (γ X)

/-- Along a chain, the rows with the same label are matched. -/
noncomputable def label (ch : Chain τ) (i : Fin (q + 1)) : Fin (rows q M) ≃ Content q M :=
  if i.val = 0 then (content γ ch.source).trans (relabel (twist ch)) else content γ (ch.table i)

/-- The partner of the row `r` in the `i`th matching of a chain. -/
noncomputable def mate (ch : Chain τ) (i : Fin q) (forward : Bool) (r : Fin (rows q M)) : Fin (rows q M) :=
  if forward then (label γ ch i.succ).symm (label γ ch i.castSucc r) else (label γ ch i.castSucc).symm (label γ ch i.succ r)

/-- **Definition 12.3.** For a uniformly random `γ`, this is the random projection from `lift q M τ` to `τ`. -/
noncomputable def projection : Projection (Var τ q (rows q M)) τ.Var
  | .color X r w => .const (hasColor (content γ X r) w)
  | .value y r => entry 0 (y, true) (content γ (.ofVar y) r)
  | .carried c j i r => entry j (τ.lit c j) (content γ ((Chain.toClause c j).table i.succ) r)
  | .matched ch i r s => .const (mate γ ch i true r = s)
  | .aux ch i forward r s => .const ((mate γ ch i forward r).val < s.val)

/-! ## What becomes of the clauses -/

theorem projection_partner (ch i forward r s) : projection γ (partner ch i forward r s) = .const (mate γ ch i forward r = s) := by
  cases forward
  · simp only [partner, projection, mate, Bool.false_eq_true, ite_false, ite_true, Equiv.symm_apply_eq,
      eq_comm (a := label γ ch i.succ r)]
  · rfl

theorem label_mate (ch i r) : label γ ch i.succ (mate γ ch i true r) = label γ ch i.castSucc r := by simp [mate]

/-- The colors of a row are determined by its label. -/
theorem projection_color (ch : Chain τ) (i r w) : projection γ (.color (ch.table i) r w) = .const (hasColor (label γ ch i r) w) := by
  rw [projection, label]
  split
  next first =>
    rw [Chain.table, ite_eq_left first, Equiv.trans_apply]
    rcases content γ ch.source r with _ | ⟨_, _, _⟩ <;> rfl
  next => rfl

/-- So is its value. -/
theorem holds_mem_pull (c j i r b π) :
    holds c j i r b ∈ (projection γ).pull π ↔ (entry j (τ.lit c j) (label γ (.toClause c j) i r)).Is π b := by
  cases i using Fin.cases with
  | succ i => simp [holds, Projection.mem_pull, projection, label]
  | zero =>
    simp only [holds, Projection.mem_pull, Fin.cases_zero, projection, label, Fin.val_zero, ite_true, Equiv.trans_apply,
      Chain.source]
    rcases content γ (.ofVar (τ.lit c j).1) r with _ | ⟨w, m, p⟩
    · simp [entry, Image.Is]
    · simp only [relabel_some, entry, Image.Is, pattern_twist]
      cases (τ.lit c j).2 <;> cases b <;> simp

theorem negate_holds {K} (c : τ.Clause) (j) (i : Fin (q + 1)) (r : Fin K) (b) : negate (holds c j i r b) = holds c j i r (!b) := by
  cases i using Fin.cases <;> cases b <;> simp [holds]

/-- **Lemma 12.4.** Every outcome of the random projection preserves local consistency. -/
theorem projection_preserves : (projection γ).Preserves (lift q M τ).toCNF τ.toCNF := by
  intro π hπ
  have one (x : Image τ.Var) (b) (h : x.Is π b) (h' : x.Is π (!b)) : False := by
    rcases x with c | ⟨y, s⟩
    · exact absurd (h.symm.trans h') (by simp)
    · have := hπ.unique h h'
      cases s <;> cases b <;> cases this
  refine ⟨fun l => one _ _, fun C hC => ?_⟩
  obtain ⟨c, rfl⟩ := ThreeCNF.mem_toCNF.1 hC
  by_contra falsified
  have all (j) : negate (Lift.lit c j) ∈ (projection γ).pull π :=
    by_contra fun h => falsified ⟨_, (ThreeCNF.mem_clause (τ := lift q M τ)).2 ⟨j, rfl⟩, h⟩
  clear falsified hC
  cases c with
  | root r w =>
    have h : hasColor (unshuffled r) w = !decide (r.val ≠ 0 ∧ r.val % q = w.val) := all 0
    exact one (.const _) _ (exists_unshuffled.choose_spec r w) h
  | somePartner ch i forward r piece =>
    cases piece with
    | first => simpa [Lift.lit, split, Projection.mem_pull, projection, Image.Is] using all 0
    | last => exact absurd (mate γ ch i forward r).2 (of_decide_eq_false (all 0))
    | step s =>
      have h₀ : ¬(mate γ ch i forward r).val < s.val := of_decide_eq_false (all 0)
      have h₂ : (mate γ ch i forward r).val < s.val + 1 := of_decide_eq_true (all 2)
      have h₁ : (projection γ (partner ch i forward r s)).Is π false := all 1
      rw [projection_partner] at h₁
      exact of_decide_eq_false h₁ (Fin.ext (by omega))
  | onePartner ch i forward r s s' distinct =>
    have h₀ : (projection γ (partner ch i forward r s)).Is π true := all 0
    have h₁ : (projection γ (partner ch i forward r s')).Is π true := all 1
    rw [projection_partner] at h₀ h₁
    exact distinct ((of_decide_eq_true h₀).symm.trans (of_decide_eq_true h₁))
  | sameColor ch i r s w b =>
    have matched : mate γ ch i true r = s := of_decide_eq_true (all 0)
    have h₁ : (projection γ (.color (ch.table i.castSucc) r w)).Is π (!!b) := all 1
    have h₂ : (projection γ (.color (ch.table i.succ) s w)).Is π (!b) := all 2
    rw [projection_color] at h₁ h₂
    rw [← matched, label_mate] at h₂
    exact one _ _ h₂ h₁
  | sameValue c j i r s b =>
    have matched : mate γ (.toClause c j) i true r = s := of_decide_eq_true (all 0)
    have h₁ : negate (holds c j i.castSucc r (!b)) ∈ (projection γ).pull π := all 1
    have h₂ : negate (holds c j i.succ s b) ∈ (projection γ).pull π := all 2
    rw [negate_holds, holds_mem_pull] at h₁ h₂
    rw [← matched, label_mate] at h₂
    exact one _ _ h₂ h₁
  | row c r =>
    have h (j) : (entry j (τ.lit c j) (label γ (.toClause c j) (Fin.last q) r)).Is π false := by
      simpa only [Lift.lit, negate_holds, holds_mem_pull, Bool.not_true] using all j
    have same (j) : label γ (.toClause c j) (Fin.last q) r = content γ (.ofClause c) r := by
      cases q with
      | zero => exact Option.ext fun x => x.1.elim0
      | succ q => simp [label, Chain.table, Chain.target]
    simp only [same] at h
    generalize content γ (.ofClause c) r = x at h
    rcases x with _ | ⟨w, m, p⟩
    · obtain ⟨l, hl, open'⟩ := hπ.safe _ (τ.clause_mem c)
      obtain ⟨j, rfl⟩ := ThreeCNF.mem_clause.1 hl
      exact open' (by simpa [entry, Image.Is, negate] using h j)
    · obtain ⟨j, hj⟩ := pattern_nonzero p
      exact one (.const _) true hj (h j)

end DepthHierarchy.Switching
