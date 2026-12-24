import RandomFrege.Limits
/-!
# Each gate makes its own repairs (Sections 11.1 and 11.3)

This file is the heart of the proof. It defines what the liar writes on one OR gate, given what it writes on the inputs,
and shows that the invariant passes from the inputs to the gate. There is no probability in it.
-/
noncomputable section
namespace RandomFrege
open Finset
variable {κ : Constants} {Φ : SparseCNF κ}

/-- What the liar attaches to a wire `e`: the value `F_e` and the short list `W_e`. -/
structure Signal (Φ : SparseCNF κ) where
  value : Point Φ.Var → Bool
  list : Predictor Φ

/-- **The invariant.** Unless the list makes a lucky guess, the value notices nothing. -/
def Signal.Invariant (e : Signal Φ) (s : ℕ) (x : Point Φ.Var) : Prop := Evades x e.list → NoticesNothing e.value s x

/-! ## The value and the lists of a gate with the inputs `g` -/

section
variable (g : List (Signal Φ))

/-- The honest OR `G` of the inputs. -/
def honest (x : Point Φ.Var) : Bool := g.any (·.value x)

/-- The position `Q_g` of the first true input, or the number of inputs if there is none. -/
def firstTrue (x : Point Φ.Var) : ℕ := g.findIdx (·.value x)

/-- The long list `V_g`: the lists of all the inputs, and the clauses that they notice only jointly. -/
def longList : Predictor Φ := fun x => sensitiveClauses (firstTrue g) x ∪ univ.biUnion fun j => (g.get j).list x

/-- **Definition 11.1.** Once the clauses `J₀` are repaired, the OR has the value `u`, and resampling `s` more does not
change it. -/
def Stable (s : ℕ) (x : Point Φ.Var) (J₀ : Finset Φ.Clause) (u : Bool) : Prop :=
  #J₀ ≤ κ.r ∧ AllViolated x J₀ ∧ ∀ J, #J ≤ s → AllViolated x J → HasLimit (honest g) x (J₀ ∪ J) u

/-- The value `F_g` that the gate reports: the OR of its inputs after its repairs. -/
def repaired (x : Point Φ.Var) : Bool := open Classical in decide (∃ J₀, Stable g κ.r x J₀ true)

/-- The selector `φ` of the first stable set. -/
def repairs (x : Point Φ.Var) : Finset Φ.Clause := firstSet fun J₀ => ∃ u, Stable g κ.r x J₀ u

/-- The predictor `U`. The repairs succeed if it is evaded. -/
def repairList : Predictor Φ := fun x => sensitiveClauses (honest g) x ∪ selectorList (firstPredicted (longList g)) x

/-- The short list `W_g`. The first two parts keep `U` evaded after a resampling, and the last two give `φ` and `F_g`
their limits. -/
def shortList : Predictor Φ := fun x =>
  (nearby κ.ρ (repairList g) x ∪ selectorList (firstPredicted (repairList g)) x) ∪
    (selectorList (repairs g) x ∪ sensitiveClauses (repaired g) x)

end

/-- **Definition 11.3.** The set `J` is the record of `s` repairs in a row, each called for by the list `V`. -/
def Chain (V : Predictor Φ) (x : Point Φ.Var) : ℕ → Finset Φ.Clause → Prop
  | 0, J => J = ∅
  | s + 1, J => ∃ C, C ∈ J ∧ Chain V x s (J.erase C) ∧ Violated x C ∧ ∃ Y, #Y ≤ κ.b ∧ C ∈ V x⟪J, Y⟫

def HasChain (V : Predictor Φ) (x : Point Φ.Var) : Prop := ∃ J, Chain V x κ.r J

variable {g : List (Signal Φ)} {s s' : ℕ} {x : Point Φ.Var} {J J₀ : Finset Φ.Clause} {u : Bool} {V : Predictor Φ}

theorem Chain.card_and_violated (h : Chain V x s J) : #J = s ∧ AllViolated x J := by
  induction s generalizing J with
  | zero => simp [show J = ∅ from h]
  | succ s ih =>
    obtain ⟨C, hC, earlier, violated, -⟩ := h
    exact ⟨by rw [← card_erase_add_one hC, (ih earlier).1],
      insert_erase hC ▸ allViolated_insert.2 ⟨violated, (ih earlier).2⟩⟩

theorem Stable.mono (h : Stable g s x J₀ u) (le : s' ≤ s) : Stable g s' x J₀ u :=
  ⟨h.1, h.2.1, fun J few => h.2.2 J (few.trans le)⟩

/-- All stable sets give the same value, since each can go on to resample the other. -/
theorem Stable.repaired_eq (h : Stable g κ.r x J₀ u) : repaired g x = u := by
  classical
  refine Bool.eq_iff_iff.2 (decide_eq_true_iff.trans ⟨fun ⟨J₁, h₁⟩ => ?_, fun eq => ⟨J₀, eq ▸ h⟩⟩)
  exact (h.2.2 J₁ h₁.1 h₁.2.1).unique (union_comm J₁ J₀ ▸ h₁.2.2 J₀ h.1 h.2.1)

/-! ## An honest OR, with its long list -/

theorem honest_eq : honest g = fun y => decide (firstTrue g y < g.length) :=
  funext fun y => Bool.eq_iff_iff.2 (by simp [honest, firstTrue])

/-- The position of the first true input can be confirmed one input at a time. -/
theorem firstTrue_eq_of_agree {n : ℕ} (le : n ≤ g.length) (h : ∀ e ∈ g, ∃ y, firstTrue g y = n ∧ e.value y = e.value x) :
    firstTrue g x = n := by
  unfold firstTrue at *
  induction g generalizing n with
  | nil => exact (Nat.le_zero.1 le).symm
  | cons e g ih =>
    obtain ⟨y, position, same⟩ := h e List.mem_cons_self
    simp only [List.findIdx_cons, Bool.cond_eq_ite, same] at position h ⊢
    split_ifs at position ⊢
    · exact position
    rw [← position, ih List.findIdx_le_length fun e' he' => ?_]
    obtain ⟨z, position', same'⟩ := h e' (List.mem_cons_of_mem _ he')
    exact ⟨z, by split_ifs at position' <;> omega, same'⟩

/-- **Lemma 11.6.** Unless the long list makes a lucky guess, the position of the first true input notices nothing. -/
theorem firstTrue_noticesNothing (inputs : ∀ e ∈ g, e.Invariant s x) (le : s ≤ κ.R) (evades : Evades x (longList g)) :
    NoticesNothing (firstTrue g) s x := by
  intro J few violated
  obtain ⟨n, settles⟩ := limit_exists evades.left violated (few.trans le)
  obtain ⟨y, attained⟩ := WhenSpared.exists settles
  rw [firstTrue_eq_of_agree (n := n) (attained ▸ List.findIdx_le_length) fun e he => ?_]
  · exact settles.hasLimit
  obtain ⟨j, rfl⟩ := List.get_of_mem he
  have input := inputs _ he (evades.right.subset fun y _ h => mem_biUnion.2 ⟨j, mem_univ j, h⟩) J few violated
  exact (WhenSpared.and settles input).exists

/-- Then neither does the OR, -/
theorem NoticesNothing.honest (h : NoticesNothing (firstTrue g) s x) : NoticesNothing (honest g) s x :=
  honest_eq ▸ h.map fun n => decide (n < g.length)

/-- and so the gate has nothing to repair, and is correct. -/
theorem repaired_eq_honest (h : NoticesNothing (honest g) κ.r x) : repaired g x = honest g x :=
  Stable.repaired_eq (J₀ := ∅) ⟨by simp, by simp, fun J => by simpa using h J⟩

/-! ## The repairs succeed -/

/-- Resample the clauses that `V` predicts, one at a time. If there is no chain, this stops within `r` steps, and then
`V` is evaded. -/
theorem repairs_stop (evades : Evades x (selectorList (firstPredicted V))) (noChain : ¬ HasChain V x) :
    ∃ J₀, #J₀ ≤ κ.r ∧ AllViolated x J₀ ∧ WhenSpared x J₀ 1 7 (Evades · V) := by
  by_contra never
  suffices ∀ s ≤ κ.r, ∃ J, Chain V x s J from noChain (this _ le_rfl)
  intro s le
  induction s with
  | zero => exact ⟨∅, rfl⟩
  | succ s ih =>
    obtain ⟨J, chain⟩ := ih (by omega)
    obtain ⟨size, violated⟩ := chain.card_and_violated
    obtain stops | ⟨C, new, next⟩ := evades_or_predicts evades violated (by have := κ.two_mul_r_le_R; omega)
    · exact absurd ⟨J, by omega, violated, stops⟩ never
    · exact ⟨insert C J, C, mem_insert_self .., (erase_insert new).symm ▸ chain, next⟩

/-- **Lemma 11.7.** Where the repairs stop, the OR notices nothing, so they form a stable set. -/
theorem exists_stable (inputs : ∀ y ∈ ball κ.ρ x, ∀ e ∈ g, e.Invariant s y) (le : s + κ.r ≤ κ.R)
    (noChain : ¬ HasChain (longList g) x) (evades : Evades x (repairList g)) : ∃ J₀ u, Stable g s x J₀ u := by
  obtain ⟨J₀, few₀, violated₀, stops⟩ := repairs_stop evades.right noChain
  obtain ⟨u, settles₀⟩ := limit_exists evades.left violated₀ (by omega)
  refine ⟨J₀, u, few₀, violated₀, fun J few violated => ?_⟩
  have total : #(J₀ ∪ J) ≤ κ.R := (card_union_le ..).trans (by omega)
  obtain ⟨u', settles⟩ := limit_exists evades.left (violated₀.union violated) total
  suffices u' = u from this ▸ settles.hasLimit
  -- Make the repairs first, arriving at a point `y`, and resample the rest of `J` from there.
  rw [← union_sdiff_self_eq_union] at settles total
  have stages := settles.stages disjoint_sdiff (violated.subset sdiff_subset) total
  obtain ⟨y, ⟨⟨evaded, rfl⟩, violated', limit⟩, near, -⟩ :=
    (((stops.and settles₀).and stages).and (whenSpared_near violated₀ (by omega))).exists
  have quiet := (firstTrue_noticesNothing (inputs y near) (by omega) evaded).honest
  exact limit.unique (quiet _ ((card_le_card sdiff_subset).trans few) violated')

/-! ## The repairs shorten the list -/

theorem stable_repairs (h : Stable g κ.r x J₀ u) : Stable g κ.r x (repairs g x) (repaired g x) := by
  obtain ⟨u', first⟩ := (firstSet_spec fun J₀ => ∃ u, Stable g κ.r x J₀ u).2.resolve_right fun none => none.2 J₀ h.1 ⟨u, h⟩
  exact first.repaired_eq ▸ first

/-- **Lemma 11.8**, the diamond of Figure 4. The gate reports the same value whether or not `J` is resampled first,
because each side can go on to resample what only the other has. -/
theorem repaired_noticesNothing (inputs : ∀ y ∈ ball (κ.ρ + κ.ρ) x, ∀ e ∈ g, e.Invariant (s + κ.r) y)
    (le : s + 2 * κ.r ≤ κ.R) (noChain : ∀ y ∈ ball κ.ρ x, ¬ HasChain (longList g) y) (evades : Evades x (shortList g)) :
    NoticesNothing (repaired g) s x := by
  intro J few violated
  have fewR : #J < κ.R := by have := κ.r_pos; omega
  have evadesU : Evades x (repairList g) := evades.left.left.subset fun _ => subset_nearby _
  have stable (y) (near : y ∈ ball κ.ρ x) :=
    exists_stable (fun z hz => inputs z (ball_trans near hz)) (by omega) (noChain y near)
  -- The repairs are `J₀` at `x`, and `J₁` after `J` is resampled.
  obtain ⟨J₀, u₀, stable₀⟩ := stable x self_mem_ball evadesU
  obtain ⟨J₁, settlesRepairs, violated₁, disjoint₁⟩ := selector_limit (π := repairs g)
    (isSelector_firstSet fun _ _ ⟨_, h⟩ => h.2.1) evades.right.left violated fewR.le
  obtain ⟨u₁, settlesValue⟩ := limit_exists evades.right.right violated fewR.le
  suffices u₁ = u₀ from (stable₀.mono (by omega)).repaired_eq ▸ this ▸ settlesValue.hasLimit
  obtain ⟨few₀, violated₀, further₀⟩ := stable₀
  have few₁ : #(J ∪ J₁) ≤ s + κ.r := by
    obtain ⟨y, rfl⟩ := WhenSpared.exists settlesRepairs
    exact (card_union_le ..).trans (Nat.add_le_add few (firstSet_spec _).1)
  -- The first side goes on to resample `J` and `J₁`, and its value stays `u₀`.
  have total : #(J₀ ∪ (J ∪ J₁)) ≤ κ.R := (card_union_le ..).trans (by omega)
  obtain ⟨u, corner⟩ := limit_exists evadesU.left (violated₀.union (violated.union violated₁)) total
  obtain rfl : u = u₀ := corner.hasLimit.unique (further₀ _ few₁ (violated.union violated₁))
  -- The second side starts from a point `y` at which `J` has been resampled,
  rw [show J₀ ∪ (J ∪ J₁) = J ∪ (J₁ ∪ J₀ \ J) by ext; simp only [mem_union, mem_sdiff]; tauto] at corner total
  have stages := corner.stages (disjoint_union_right.2 ⟨disjoint₁, disjoint_sdiff⟩)
    (violated₁.union (violated₀.subset sdiff_subset)) total
  have stillEvaded := evades_after evades.left.right evades.left.left violated fewR
  obtain ⟨y, ⟨⟨⟨evaded, rfl⟩, rfl⟩, violated', limit⟩, near, -⟩ :=
    ((((stillEvaded.and settlesRepairs).and settlesValue).and stages).and (whenSpared_near violated fewR.le)).exists
  -- and goes on to resample `J₀`, which brings it to the same corner.
  obtain ⟨_, _, stable₁⟩ := stable y near evaded
  exact ((stable_repairs (stable₁.mono (by omega))).2.2 (J₀ \ J) ((card_le_card sdiff_subset).trans few₀)
    (violated'.subset subset_union_right)).unique limit

end RandomFrege
