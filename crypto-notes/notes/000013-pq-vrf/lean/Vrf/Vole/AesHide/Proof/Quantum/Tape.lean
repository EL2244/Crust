import Vrf.Vole.AesHide.Proof.Quantum.Desk
/-! # Moves drawn ahead on a tape -/
noncomputable section
namespace Vrf.Vole.Moves
open Classical Common Nizk Qrom Late
open scoped ENNReal
variable {G Z X Ω α : Type} {RG : G → Type} {V : Z → Type} [Group Ω]

/-- The side world, the table, and a message that draws a position. -/
abbrev Ask' (G Z : Type) := (G ⊕ Z) ⊕ Unit
abbrev Ans' (RG : G → Type) (V : Z → Type) (X : Type) : Ask' G Z → Type := Two (Two RG V) fun _ => X
def iid {Y : Type} (ν : PMF Y) : ℕ → PMF (List Y) | 0 => .pure [] | k + 1 => ν.bind fun y => (iid ν k).map (y :: ·)
theorem iid_map {Y Y' : Type} (ν : PMF Y) (f : Y → Y') : ∀ k, (iid ν k).map (List.map f) = iid (ν.map f) k
  | 0 => PMF.pure_map ..
  | k + 1 => by
    rw [iid, iid, PMF.map_bind, PMF.bind_map, ← iid_map ν f k]
    exact congrArg _ (funext fun y => by simp only [PMF.map_comp, Function.comp_def, List.map_cons])
variable (side : Table RG) (tab : Ω → Table V) (ν : PMF (X × Ω))
def answers (u : Ω) : (x : G ⊕ Z) → Two RG V x := Math.join side (tab u)
/-- Each message moves the table. -/
def free : (c : Ask' G Z) → Ω → PMF (Ans' RG V X c × Ω)
  | .inl x, u => .pure (answers side tab u x, u) | .inr _, u => ν.map fun y => (y.1, u * y.2)
def counted : (c : Ask' G Z) → Ω × ℕ → PMF (Ans' RG V X c × Ω × ℕ)
  | .inl x, u => .pure (answers side tab u.1 x, u)
  | .inr _, (u, 0) => ν.map fun y => (y.1, u, 0) | .inr _, (u, k + 1) => ν.map fun y => (y.1, u * y.2, k)
def pop : Ω × List (X × Ω) → PMF (X × Ω × List (X × Ω))
  | (u, []) => ν.map fun y => (y.1, u, []) | (u, y :: t) => .pure (y.1, u * y.2, t)
def taped (view : Ω × List (X × Ω) → Ω) : (c : Ask' G Z) → Ω × List (X × Ω) → PMF (Ans' RG V X c × Ω × List (X × Ω))
  | .inl x, u => .pure (answers side tab (view u) x, u) | .inr _, u => pop ν u
def whole (u : Ω × List (X × Ω)) : Ω := u.1 * (u.2.map (·.2)).prod

theorem tape_lazy (p : Prog (Ask' G Z) (Ans' RG V X) α) (φ : α × Ω × List (X × Ω) → ℝ≥0∞) (u k) :
    mean (iid ν k) (fun t => mean (lawWith (taped side tab ν Prod.fst) p (u, t)) φ) =
      mean (lawWith (counted side tab ν) p (u, k)) fun r => mean (iid ν r.2.2) fun t => φ (r.1, r.2.1, t) := by
  induction p generalizing u k with
  | ret a => simp only [lawWith_ret, mean_pure]
  | draw d f ih => simp only [lawWith_draw, mean_bind, ← ih]; exact mean_comm _ _ _
  | ask x f ih =>
    rcases x with x | x
    · simp only [lawWith_ask, taped, counted, PMF.pure_bind]; exact ih _ u k
    · cases k with
      | zero => simp only [lawWith_ask, taped, counted, pop, iid, mean_pure, mean_bind, mean_map, ← ih]
      | succ k => simp only [lawWith_ask, taped, counted, pop, iid, mean_pure, mean_bind, mean_map, ← ih]
theorem counted_free {p : Prog (Ask' G Z) (Ans' RG V X) α} {k m : ℕ} (h : Law.Calls Sum.isRight p m) (le : m ≤ k) (φ : α → ℝ≥0∞) (u) :
    mean (lawWith (counted side tab ν) p (u, k)) (fun r => φ r.1) = mean (lawWith (free side tab ν) p u) fun r => φ r.1 := by
  induction p generalizing u k m with
  | ret a => simp only [lawWith_ret, mean_pure]
  | draw d f ih => simp only [lawWith_draw, mean_bind]; exact mean_congr _ fun b hb => ih b (h b hb) le u
  | ask x f ih =>
    rcases x with x | x
    · simp only [lawWith_ask, free, counted, PMF.pure_bind]; exact ih _ (h.2 _) ((Nat.sub_le ..).trans le) u
    · have h1 : 1 ≤ m := h.1
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [lawWith_ask, free, counted, mean_bind, mean_map]
      exact mean_congr _ fun y _ => ih _ (h.2 _) (show m - 1 ≤ k by omega) _
theorem moved_le {ε : ℝ≥0∞} {β : Type} (f : Ω → β) (rare : ∀ u, mean ν (fun y => ind (f (u * y.2) ≠ f u)) ≤ ε) : ∀ (k : ℕ) u,
    mean (iid ν k) (fun t => ind (f (whole (u, t)) ≠ f u)) ≤ k * ε
  | 0, u => by simp [iid, whole]
  | k + 1, u => by
    simp only [iid, mean_bind, mean_map]
    calc _ ≤ mean ν fun y => ind (f (u * y.2) ≠ f u) + k * ε := mean_mono _ fun y _ => by
          refine le_trans ?_ (add_le_add le_rfl (moved_le f rare k (u * y.2)))
          rw [add_comm, ← mean_add_const]
          refine mean_mono _ fun t _ => (ind_mono fun h => ?_).trans (ind_or_le _ _)
          by_contra c
          rw [not_or, not_not, not_not] at c
          exact h (by rw [← c.2, ← c.1]; simp [whole, mul_assoc])
      _ ≤ _ := by rw [mean_add_const, Nat.cast_succ, add_mul, one_mul, add_comm]; exact add_le_add le_rfl (rare u)
/-- With all moves made at the start, the table stands still. -/
theorem early_eq (p : Prog (Ask' G Z) (Ans' RG V X) α) (φ : α → ℝ≥0∞) (u) :
    mean (lawWith (taped side tab ν whole) p u) (fun r => φ r.1) =
      mean (lawWith (taped side tab (ν.map fun y => (y.1, 1)) Prod.fst) p (whole u, u.2.map fun y => (y.1, 1))) fun r => φ r.1 := by
  refine through (fun u : Ω × List (X × Ω) => (whole u, u.2.map fun y => (y.1, (1 : Ω)))) (Inv := fun _ => True)
    (fun _ _ _ _ _ => trivial) (fun x u _ ψ => ?_) p (fun r => φ r.1) u trivial
  rcases x with x | x
  · simp only [taped, mean_pure]
  · rcases u with ⟨u, _ | ⟨y, t⟩⟩ <;> simp [taped, pop, mean_map, whole, mul_assoc]

variable [Fintype Ω]
def oracle' : Ask' G Z → Bool := Sum.isLeft
def hash' : Ask' G Z → Bool | .inl (.inr _) => true | _ => false
/-- **The base game.** -/
theorem base (p : Prog (Ask' G Z) (Ans' RG V X) Prop) {j q d h n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (rare : ∀ u z, mean ν (fun y => ind (tab (u * y.2) z ≠ tab u z)) ≤ .ofReal ε) (cnt : Counted oracle' hash' j q d h p)
    (calls : Law.Calls Sum.isRight p n) :
    |(mean (unif Ω) fun u => mean (lawWith (free side tab (ν.map fun y => (y.1, 1))) p u) fun r => ind r.1).toReal -
      (mean (unif Ω) fun u => mean (lawWith (free side tab ν) p u) fun r => ind r.1).toReal| ≤
      √(Core.work (j * q) d h * (n * ε)) := by
  let μ : PMF (Ω × List (X × Ω)) := (unif Ω).bind fun u => (iid ν n).map (u, ·)
  let ans (view : Ω × List (X × Ω) → Ω) (ω : Ω × List (X × Ω)) : (x : Ask' G Z) → Option (Ω × List (X × Ω)) → Ans' RG V X x
    | .inl x, t => answers side tab (view (t.getD ω)) x | .inr _, _ => ν.support_nonempty.some.1
  let step (ω : Ω × List (X × Ω)) : (x : Ask' G Z) → Option (Ω × List (X × Ω)) → PMF (Ans' RG V X x × Option (Ω × List (X × Ω))) :=
    fun x t => (taped side tab ν Prod.fst x (t.getD ω)).map fun r => (r.1, some r.2)
  have run (view ω) {β : Type} (P : Prog _ (Ans' RG V X) β) (φ : β × Ω × List (X × Ω) → ℝ≥0∞) :
      mean (lawWith (host oracle' (ans view ω) (step ω)) P none) (fun r => φ (r.1, r.2.getD ω)) =
        mean (lawWith (taped side tab ν view) P ω) φ :=
    through (·.getD ω) (Inv := fun _ => True) (fun _ _ _ _ _ => trivial) (fun x t _ ψ => by
      rcases x with x | x <;> simp [host, oracle', ans, step, taped, mean_map]) P φ none trivial
  have := core μ none (ans whole) (ans Prod.fst) step (a := oracle') (o := hash') p (fun y _ => y) (ε := n * ε) (by positivity)
    (fun ω x t hx ho => by rcases x with (x | x) | x; exacts [rfl, (ho rfl).elim, rfl]) (fun P => ?_) cnt
  · convert this using 3
    · simp only [μ, mean_bind, mean_map, run _ _ p fun r => ind r.1, early_eq side tab ν p ind]
      symm
      rw [mean_comm]
      congr 1
      refine (mean_congr _ fun (t : List (X × Ω)) _ => mean_unif_equiv (Equiv.mulRight (t.map (·.2)).prod) fun u =>
        mean (lawWith (taped side tab (ν.map fun y => (y.1, 1)) Prod.fst) p (u, t.map fun y => (y.1, 1))) fun r => ind r.1).trans ?_
      rw [mean_comm]
      refine mean_congr _ fun u _ => ?_
      rw [← counted_free side tab _ calls le_rfl ind, ← mean_map (iid ν n) (List.map fun y => (y.1, (1 : Ω))) fun t =>
        mean (lawWith (taped side tab (ν.map fun y => (y.1, 1)) Prod.fst) p (u, t)) fun r => ind r.1, iid_map, tape_lazy]
      simp only [mean_const]
    · simp only [μ, mean_bind, mean_map, run _ _ p fun r => ind r.1, tape_lazy, mean_const, counted_free side tab _ calls le_rfl ind]
  · let φ (r : Ask' G Z × Ω × List (X × Ω)) : ℝ≥0∞ := ind (∃ z, r.1 = .inl (.inr z) ∧ tab (whole r.2) z ≠ tab r.2.1 z)
    refine le_trans (mean_mono _ fun ω _ => (mean_mono _ fun r _ => ?_).trans (run Prod.fst ω P φ).le) ?_
    · refine ind_mono fun e => ?_
      rcases r with ⟨(x | x) | x, t⟩
      · cases e.2.1
      · exact ⟨x, rfl, e.2.2⟩
      · cases e.1
    simp only [μ, mean_bind, mean_map, tape_lazy]
    refine mean_le _ fun u _ => mean_le _ fun r hr => ?_
    have le : r.2.2 ≤ n := lawWith_inv (Inv := fun s : Ω × ℕ => s.2 ≤ n) (fun x s i r hr => by
      rcases x with x | x
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact i
      · rcases s with ⟨u, _ | k⟩ <;> obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exacts [i, Nat.le_of_succ_le i]) P le_rfl r hr
    by_cases e : ∃ z, r.1 = .inl (.inr z)
    · obtain ⟨z, e⟩ := e
      refine (mean_mono _ fun t _ => ind_mono fun ⟨z', e', h⟩ => ?_).trans
        ((moved_le ν (tab · z) (rare · z) r.2.2 r.2.1).trans ?_)
      rotate_left
      · obtain rfl : z' = z := by simpa [e] using e'.symm
        exact h
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]; gcongr
    · exact (mean_le _ fun t _ => (ind_neg fun ⟨z, e', _⟩ => e ⟨z, e'⟩).le).trans zero_le
end Vrf.Vole.Moves
