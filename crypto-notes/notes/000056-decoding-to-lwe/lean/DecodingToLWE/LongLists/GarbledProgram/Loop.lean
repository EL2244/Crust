import DecodingToLWE.LongLists.GarbledProgram.Construction

/-! # A loop sums to zero (Section 4.1 and equation (9.2))

Follow the true run of the program, and take from each list the transition that it makes. The old masks of the transitions of one
step add up to the mask of the whole state before that step, and their new masks to the mask of the state after it. If decryption
succeeds, then the steps form a loop and everything cancels. This holds in any abelian group, so there are no carries.

The last section shows that there is no other loop. -/

noncomputable section
namespace DecodingToLWE.Garbling
open Classical
local notation "𝔽" => ZMod 2
variable {n g : ℕ} {H V Ω Seg Ct G : Type} [Layout Ct] [AddCommGroup G]
  (P : Vertex g H → BranchingProgram (Fin g) Seg Ct Ω V) (T : Seeds n g H V Seg) (ct : Ct) (x : Fin g → Seg)

/-! ## The true run -/

/-- The answer that the leaf `π` holds after `m` steps of pass `t`. -/
def heard (π : Vertex g H) (t m : ℕ) : 𝔽 :=
  let query := (P π).query t ((P π).state ct x t)
  if ∃ j : Fin g, j.val < m ∧ query.segment = segmentAt t j.rev then query.answer ct x else 0

theorem heard_zero (π : Vertex g H) (t : ℕ) : heard P ct x π t 0 = 0 := ite_eq_right fun ⟨_, lt, _⟩ => Nat.not_lt_zero _ lt

/-- A pass visits every segment, so it finds the answer. -/
theorem heard_all (π : Vertex g H) (t : ℕ) : heard P ct x π t g = ((P π).query t ((P π).state ct x t)).answer ct x :=
  ite_eq_left ⟨(segmentAt t ((P π).query t ((P π).state ct x t)).segment).rev, Fin.isLt _, by
    rw [Fin.rev_rev]; unfold segmentAt; split <;> simp⟩

variable [Nonempty V]

/-- The part with the vertices `π`, `β` and `a` in step `j` of pass `t` of the true run, when `m` levels have been built and level
`l` is next to be used. -/
def truePart (t : Fin (n + 1)) (j : Fin g) (m l : ℕ) (π β a : Vertex g H) : Part n g H V Ω :=
  ⟨t, j, π, (P π).state ct x t, heard P ct x π t m, node (tables T x t.succ) m β, node (tables T x t.castSucc) l a⟩

theorem listen_truePart (t : Fin (n + 1)) (j : Fin g) (l : ℕ) (π β a : Vertex g H) :
    listen P ct (x (segmentAt t j.rev)) (truePart P T ct x t j j l π β a) = heard P ct x π t (j.val + 1) := by
  by_cases now : ((P π).query t ((P π).state ct x t)).segment = segmentAt t j.rev
  · exact (ite_eq_left now).trans (Eq.trans (by rw [Query.answer, now]; rfl) (ite_eq_left ⟨j, Nat.lt_succ_self _, now⟩).symm)
  · refine (ite_eq_right now).trans (if_congr (exists_congr fun i => and_congr_left fun same => ?_) rfl rfl)
    have : i.val ≠ j.val := fun e => now (Fin.ext e ▸ same)
    omega

/-- **The planted solution:** the choice that the true run makes in each list. -/
def trueChoice (i : ListName n g H) : Choice V Ω Seg :=
  let y := truePart P T ct x i.1.1 i.1.2 i.1.2 i.1.2.rev i.2.1 i.2.2.1 i.2.2.2
  (x y.segment, y.state, y.answer, y.built.2, y.used.2)

variable [NeZero g]

/-! ## The sum telescopes -/

/-- The next step. The last step is followed by the first. -/
def nextStep (i : Fin (n + 1) × Fin g) : Fin (n + 1) × Fin g :=
  if h : i.2.val + 1 < g then (i.1, ⟨i.2.val + 1, h⟩) else if h : i.1.val + 1 < n + 1 then (⟨i.1.val + 1, h⟩, 0) else (0, 0)

theorem nextStep_bijective : Function.Bijective (nextStep (n := n) (g := g)) := Finite.injective_iff_bijective.1 <| by
  rintro ⟨⟨t, _⟩, j, _⟩ ⟨⟨t', _⟩, j', _⟩
  dsimp only [nextStep]
  split_ifs <;> simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_zero] <;> omega

section
variable [Fintype H] (μ : Part n g H V Ω → G)

/-- The sum of `μ` over all true parts at one moment. -/
def overParts (t : Fin (n + 1)) (j : Fin g) (m l : ℕ) : G :=
  ∑ π, ∑ β ∈ level g H m, ∑ a ∈ level g H l, μ (truePart P T ct x t j m l π β a)

/-- The mask of the whole state before a step. -/
def stateMask (i : Fin (n + 1) × Fin g) : G := overParts P T ct x μ i.1 i.2 i.2 (i.2.rev.val + 1)

/-- The step reads the very segment that chooses the table for the level that it builds. -/
theorem sum_grow (t : Fin (n + 1)) (j : Fin g) (l : ℕ) (π a : Vertex g H) :
    (∑ β ∈ level g H j, ∑ o, letI y := truePart P T ct x t j j l π β a
      μ (y.grow (T (y.builtSeed (x (segmentAt t j.rev)))) (heard P ct x π t (j.val + 1)) o)) =
    ∑ β ∈ level g H (j.val + 1), μ (truePart P T ct x t j (j.val + 1) l π β a) := by
  rw [← segmentAt_succ]
  exact sum_children (tables T x t.succ) j fun β => μ { truePart P T ct x t j (j.val + 1) l π a a with built := β }

/-- The transitions of a step take away the whole state. They add the parts with one more level built and one more used up. -/
theorem sum_entries (t : Fin (n + 1)) (j : Fin g) :
    overParts P T ct x (entry P μ T ct (x (segmentAt t j.rev))) t j j j.rev =
      stateMask P T ct x μ (t, j) - overParts P T ct x (fun y => μ (advance P y)) t j (j.val + 1) j.rev := by
  simp only [stateMask, overParts, entry, Finset.sum_sub_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun β _ => ?old) (Finset.sum_congr rfl fun π _ => ?new)
  case old => exact sum_children (tables T x t.castSucc) j.rev fun a => μ { truePart P T ct x t j j 0 π β β with used := a }
  case new =>
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun a listed => ?_).trans Finset.sum_comm)
    have going (β) : ¬ (truePart P T ct x t j j j.rev π β a).Stuck := fun ⟨(last : ¬ j.val + 1 < g), ne⟩ => by
      rw [show j.rev.val = 0 by rw [Fin.val_rev]; omega, level_zero, Finset.mem_singleton] at listed
      exact ne (listed ▸ node_leftmost _ _)
    simp only [newMask, ite_eq_right (going _), listen_truePart]
    exact sum_grow P T ct x (fun y => μ (advance P y)) t j j.rev π a

variable {P T ct x} (decrypts : ∀ π, (P π).result ct x n = label (tables T x 0) π g)
include decrypts

/-- **Equation (9.2).** The state after a step is the state before the next. -/
theorem sum_advance (t : Fin (n + 1)) (j : Fin g) :
    overParts P T ct x (fun y => μ (advance P y)) t j (j.val + 1) j.rev = stateMask P T ct x μ (nextStep (t, j)) := by
  by_cases inside : j.val + 1 < g
  · have moves (m l π β a) : advance P (truePart P T ct x t j m l π β a) = truePart P T ct x t ⟨_, inside⟩ m l π β a :=
      dite_eq_left inside
    have levels : (Fin.rev ⟨j.val + 1, inside⟩).val + 1 = j.rev.val := by simp only [Fin.val_rev]; omega
    rw [nextStep, dite_eq_left inside]
    simp only [stateMask, overParts, moves, levels]
  -- At the end of a pass one tree is down to its root, and the other is complete.
  have complete : j.val + 1 = g := by omega
  have gone : j.rev.val = 0 := by rw [Fin.val_rev]; omega
  have whole : (Fin.rev (0 : Fin g)).val + 1 = g := by rw [Fin.val_rev, Fin.val_zero]; omega
  rw [nextStep, dite_eq_right inside, complete, gone]
  by_cases more : t.val + 1 < n + 1
  · rw [dite_eq_left more]
    simp only [stateMask, overParts, whole, Fin.val_zero, level_zero, Finset.sum_singleton]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun β _ => congrArg μ ?_
    refine ((dite_eq_right inside).trans (dite_eq_left more)).trans ?_
    simp only [truePart, heard_all, heard_zero]
    rfl
  · -- After the last pass, the leaves that decrypted and the leaves that were built change places.
    rw [dite_eq_right more]
    simp only [stateMask, overParts, whole, Fin.val_zero, level_zero, level_last, Finset.sum_singleton]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun π _ => congrArg μ ?_)
    refine ((dite_eq_right inside).trans (dite_eq_right more)).trans ?_
    simp only [truePart, heard_all, heard_zero, show t.val = n by omega]
    exact congrArg (fun z => (⟨0, 0, β, (P β).start, 0, root, (π, z)⟩ : Part n g H V Ω)) (decrypts π)

/-- **The loop closes.** If every leaf decrypts its label, then the entries that the key chooses sum to zero, whatever the
masks. -/
theorem loop_closes :
    ∑ i ∈ listNames n g H, entry P μ T ct (trueChoice P T ct x i).1 (partAt i (trueChoice P T ct x i)) = 0 :=
  calc _ = ∑ i : Fin (n + 1) × Fin g, (stateMask P T ct x μ i - stateMask P T ct x μ (nextStep i)) := by
        simp only [listNames, Finset.sum_sigma, Finset.sum_product]
        exact Finset.sum_congr rfl fun i _ => (sum_entries P T ct x μ i.1 i.2).trans (by rw [sum_advance μ decrypts])
    _ = 0 := by
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        exact (nextStep_bijective.sum_comp _).symm

end

/-! ## There is no other loop

A pass can end only at the root, so a part that uses up any other node has no descendants in the next pass. And after the last
pass only the leftmost leaf yields the root. So every way around the loop leads through one part, and the other parts can be
put in an order that all transitions respect. -/

/-- The part through which every loop passes. -/
def firstPart : Part n g H V Ω := ⟨0, 0, leftmost, (P leftmost).start, 0, root, root⟩

theorem partAt_firstList [Fintype H] :
    partAt (firstList : listNames n g H).1 (trueChoice P T ct x firstList.1) = firstPart P := by
  simp only [trueChoice, truePart, firstList, node_leftmost, Fin.val_zero, heard_zero]
  rfl

/-- How far a part is from the loop. -/
def Part.astray (y : Part n g H V Ω) : ℕ := if y.used ≠ root then 2 else if y.leaf ≠ leftmost then 1 else 0

/-- Parts are ordered by that, and then by time. -/
def Part.order (y : Part n g H V Ω) : ℕ := (y.astray * (n + 1) + y.pass.val) * g + y.step.val

theorem advance_order {y : Part n g H V Ω} (going : ¬ y.Stuck) : advance P y = firstPart P ∨ y.order < (advance P y).order := by
  have later {z : Part n g H V Ω} (h : y.astray * (n + 1) + y.pass.val < z.astray * (n + 1) + z.pass.val) :
      y.order < z.order := by
    have := Nat.mul_le_mul_right g (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    unfold Part.order
    omega
  unfold advance
  split
  · exact .inr (Nat.lt_succ_self _)
  have finished : y.used = root := not_not.1 fun ne => going ⟨‹_›, ne⟩
  split
  · refine .inr (later ?_)
    simp only [Part.astray, finished, ne_eq, not_true_eq_false, ite_false]
    split_ifs <;> omega
  by_cases home : (y.leaf, (P y.leaf).output y.state y.answer) = (root : Node g H V)
  · by_cases first : y.built.1 = leftmost
    · exact .inl (by rw [home, first]; rfl)
    · refine .inr (later ?_)
      rw [home]
      simpa [Part.astray, finished, first, show y.leaf = leftmost from congrArg Prod.fst home] using y.pass.is_le
  · refine .inr (later ?_)
    simp only [Part.astray, finished, home, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false]
    split_ifs <;> omega

end DecodingToLWE.Garbling
