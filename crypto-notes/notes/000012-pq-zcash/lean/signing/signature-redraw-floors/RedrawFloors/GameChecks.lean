import RedrawFloors.MainStatements
import RedrawFloors.TreeCallStep
/-! Checks on the three games: their levels nest, the full game restores what any party has read,
a redraw changes what the verifier reads, and a scheme whose signatures can be reused has no level. -/
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}

/-- Keep a table of the forger's own draws, and skip every restore to a value outside it. -/
def LateR.own : LateR X Y M S → List (X × Y) → LateR X Y M S
  | .giveup, _ => .giveup
  | .out m s, _ => .out m s
  | .query x k, tab => .query x fun y => (k y).own tab
  | .sample x k, tab => .sample x fun y => (k y).own ((x, y) :: tab)
  | .rewind x y k, tab =>
      if (x, y) ∈ tab then .rewind x y fun _ => (k true).own tab else .query x fun _ => (k false).own tab
  | @LateR.coin _ _ _ _ Ω _ L k, tab => .coin Ω L fun ω => (k ω).own tab

def EarlyR.own : EarlyR X Y M S → EarlyR X Y M S
  | .late a => .late (a.own [])
  | .query x k => .query x fun y => (k y).own
  | .sign m k => .sign m fun s => (k s).own
  | @EarlyR.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).own

lemma LateR.own_calls (a : LateR X Y M S) : ∀ tab T, a.Calls T → (a.own tab).Calls T := by
  induction a with
  | giveup => intros; trivial
  | out => intros; trivial
  | query x k ih => exact fun _ _ h => ⟨h.1, fun y => ih y _ _ (h.2 y)⟩
  | sample x k ih => exact fun _ _ h => ⟨h.1, fun y => ih y _ _ (h.2 y)⟩
  | rewind x y k ih =>
      intro tab T h
      simp only [LateR.own]
      split_ifs <;> exact ⟨h.1, fun _ => ih _ _ _ (h.2 _)⟩
  | coin Ω L k ih => exact fun _ _ h ω => ih ω _ _ (h ω)

lemma EarlyR.own_calls (a : EarlyR X Y M S) : ∀ N T, a.Calls N T → a.own.Calls N T := by
  induction a with
  | late a => exact fun _ _ h => a.own_calls _ _ h
  | query x k ih => exact fun _ _ h => ⟨h.1, fun y => ih y _ _ (h.2 y)⟩
  | sign m k ih => exact fun _ _ h => ⟨h.1, fun y => ih y _ _ (h.2 y)⟩
  | coin Ω L k ih => exact fun _ _ h ω => ih ω _ _ (h ω)

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

lemma winLateT_own (pk : PK) (ms : List M) (a : LateR X Y M S) : ∀ f tab tab', tab ⊆ tab' →
    sc.winLateT pk ms (a.own tab) f tab' = sc.winLateR (sc.verPay pk) ms a f tab := by
  induction a with
  | giveup => intros; rfl
  | out m s => intro f _ _ _; by_cases h : m ∈ ms <;> simp [LateR.own, winLateT, winLateR, verPay, ind, h]
  | query x k ih => exact fun f _ _ h => ih _ f _ _ (List.subset_cons_of_subset _ h)
  | sample x k ih =>
      intro f tab tab' h
      simp only [LateR.own, winLateT, winLateR]
      congr 1; funext y; exact ih y _ _ _ (List.cons_subset_cons _ h)
  | rewind x y k ih =>
      intro f tab tab' h
      simp only [LateR.own, winLateR]
      split_ifs with c
      · simp only [winLateT, if_pos (h c)]; exact ih _ _ _ _ h
      · exact ih _ _ _ _ (List.subset_cons_of_subset _ h)
  | coin Ω L k ih =>
      intro f tab tab' h
      simp only [LateR.own, winLateT, winLateR]
      congr 1; funext ω; exact ih ω _ _ _ h

lemma winEarlyT_own (sk : SK) (pk : PK) (f : X → Y) (a : EarlyR X Y M S) : ∀ ms tab,
    sc.winEarlyT sk pk f a.own ms tab = sc.winEarlyR (sc.verPay pk) sk f a ms := by
  induction a with
  | late a => exact fun ms tab => sc.winLateT_own pk ms a f [] tab (List.nil_subset _)
  | query x k ih => exact fun ms tab => ih _ _ _
  | sign m k ih => intro ms tab; simp only [EarlyR.own, winEarlyT, winEarlyR, ih]
  | coin Ω L k ih => intro ms tab; simp only [EarlyR.own, winEarlyT, winEarlyR, ih]

theorem levels_nest : sc.LevelsNest := fun lam qs =>
  ⟨fun h A T hT hA => by
    simpa only [advT, advR, winEarlyT_own] using
      h (fun k => (A k).own) T hT fun k => (A k).own_calls _ _ (hA k),
  fun h A T hT hA => by
    have := h (fun k => (A k).toR) T hT fun k => ((A k).toR_calls _ _).2 (hA k)
    rwa [advR_eq, ← adv_eq] at this⟩
end Scheme

/-- Four cells.  Gen reads cell 0, Sign reads cell 1, and Ver compares all four cells with its input. -/
def fourCells (Y : Type) [Fintype Y] [Nonempty Y] : Scheme (Fin 4) Y Bool Unit Unit Unit Y (Y × Y × Y) where
  μ _ := Law.unif Y
  coin0 := Law.unif Unit
  coin := Law.unif Unit
  Gen _ := .ask 0 fun a => .ret ((), a)
  Sign _ _ _ := .ask 1 fun b => .ret (b, b, b)
  Ver a _ s := .ask 0 fun a' => .ask 1 fun b => .ask 2 fun c => .ask 3 fun d =>
    .ret (decide (a' = a ∧ (b, c, d) = s))

/-- Redraw the cell x, then restore the value y. -/
def undo (x : X) (y : Y) (k : LateR X Y M S) : LateR X Y M S := .sample x fun _ => .rewind x y fun _ => k

/-- The forger reads cell 2 before its last signature and cell 3 after it.  It then redraws all four
cells and restores the values that Gen, Sign and its own two queries read. -/
def undoAll (a : Y) : EarlyR (Fin 4) Y Bool (Y × Y × Y) :=
  .query 2 fun c => .sign false fun s => .late <| .query 3 fun d =>
    undo 0 a <| undo 1 s.1 <| undo 2 c <| undo 3 d <| .out true (s.1, c, d)

theorem full_game_restores (Y : Type) [Fintype Y] [Nonempty Y] :
    (∀ a : Y, (undoAll a).Calls 1 10) ∧ (fourCells Y).advT undoAll = 1 := by
  refine ⟨fun a => by simp [undoAll, undo, EarlyR.Calls, LateR.Calls], ?_⟩
  simp [Scheme.advT, Scheme.EW, Scheme.winEarlyT, Scheme.winLateT, Scheme.pk, Scheme.sk, fourCells, undoAll,
    undo, Q.run, Q.calls, ind]

/-- One cell.  The key is its value, and Ver accepts when the cell no longer holds it. -/
def changed (Y : Type) [Fintype Y] [Nonempty Y] : Scheme Unit Y Unit Unit Unit Unit Y Unit where
  μ _ := Law.unif Y
  coin0 := Law.unif Unit
  coin := Law.unif Unit
  Gen _ := .ask () fun a => .ret ((), a)
  Sign _ _ _ := .ret ()
  Ver a _ _ := .ask () fun a' => .ret (decide (a' ≠ a))

/-- The final verifier reads the redrawn value: a query of the cell never wins, and a redraw wins with probability 1 - 1/|Y|. -/
theorem redraw_takes_effect (Y : Type) [Fintype Y] [Nonempty Y] :
    (changed Y).adv (fun _ => .late (.query () fun _ => .out () ())) = 0 ∧
    (changed Y).adv (fun _ => .late (.sample () fun _ => .out () ())) = 1 - 1 / Fintype.card Y := by
  refine ⟨by simp [Scheme.adv, Scheme.EW, Scheme.winEarly, Scheme.winLate, Scheme.pk, changed, Q.run, ind], ?_⟩
  simp [Scheme.adv, Scheme.EW, Scheme.winEarly, Scheme.winLate, Scheme.pk, changed, Q.run, ind_not, Law.E_sub,
    Tree.unif_eq]

/-- If a signature on m always verifies for another message m', the scheme has no level lam > 0. -/
theorem replay_no_level (sc : Scheme X Y M R0 R SK PK S) (m m' : M) (hm : m' ≠ m)
    (h : ∀ r0 f r, (sc.Ver (sc.pk r0 f) m' ((sc.Sign (sc.sk r0 f) m r).run f)).run f = true)
    (lam : ℝ) (hl : 0 < lam) : ¬ sc.Level lam 1 := fun H => by
  have a := H (fun _ => .sign m fun s => .late (.out m' s)) 1 le_rfl fun _ => ⟨le_rfl, fun _ => trivial⟩
  simp [Scheme.adv, Scheme.EW, Scheme.winEarly, Scheme.winLate, ind, h, hm] at a
  exact absurd a (not_le.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
end PlainSigFloors
#print axioms PlainSigFloors.Scheme.levels_nest
#print axioms PlainSigFloors.full_game_restores
#print axioms PlainSigFloors.redraw_takes_effect
#print axioms PlainSigFloors.replay_no_level
