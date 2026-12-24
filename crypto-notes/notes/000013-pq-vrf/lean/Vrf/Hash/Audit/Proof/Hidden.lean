import Vrf.Hash.Audit.Proof.Reduce
import Common.Hops.Proof.Table
import Common.OracleGames.Proof.HidePlainTop
/-! The two games of the hiding lemma for SM-TCR, and why the points where they differ are hidden. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Vrf.Hash.Audit
open Classical Common Vrf.Core Function Ahead
open scoped ENNReal
variable {X Y Par T In N β : Type}

theorem mean_redraw {F U : Type} [i : DecidableEq F] [Fintype (F → U)] [Fintype U] [Nonempty U] (f : F) (φ : (F → U) → ℝ≥0∞) :
    mean (unif (F → U)) φ = mean (unif U) fun v => mean (unif (F → U)) fun g => φ (update g f v) := by
  obtain rfl : i = fun a b => propDecidable (a = b) := Subsingleton.elim ..
  have := congrArg (mean · φ) (Hop.Moment.unif_redraw (U := fun _ : F => U) f PMF.pure)
  simp only [mean_bind, mean_pure] at this
  rw [← this, mean_comm]
variable (π : Y → N)
/-- For each value, another with a different mark. -/
abbrev Other := (y' : Y) → {y // π y ≠ π y'}
/-- The answer of the second game at a point with the cell w and the target value o. -/
def view (w : Y × Other π) (o : Option Y) : Y := o.elim w.1 fun y' => if π w.1 = π y' then (w.2 y').1 else w.1
variable [Fintype Y] [Nonempty Y] [∀ y', Nonempty {y // π y ≠ π y'}] {μ : ℝ≥0∞}
theorem one_cell (hπ : ∀ y', mean (unif Y) (fun y => ind (π y = π y')) ≤ μ) (y' : Y) (f : Y → ℝ≥0∞) :
    mean (unif (Y × Other π)) (fun w => f (view π w (some y')) * ind (π w.1 = π y')) ≤
      μ * mean (unif (Y × Other π)) fun w => f (view π w (some y')) := by
  let a := mean (unif {y // π y ≠ π y'}) fun v => f v.1
  have ha : mean (unif (Other π)) (fun r => f (r y').1) = a := by
    have := congrArg (mean · fun r : Other π => f (r y').1) (Hop.Moment.unif_redraw (U := fun y' => {y // π y ≠ π y'}) y' PMF.pure)
    simp only [mean_bind, mean_pure, update_self, mean_const] at this
    exact this.symm
  have hb : mean (unif Y) (fun y => ind (¬ π y = π y') * f y) = mean (unif Y) (fun y => ind (¬ π y = π y')) * a := by
    have s (φ : Y → ℝ≥0∞) : ∑ y, ind (¬ π y = π y') * φ y = ∑ v : {y // π y ≠ π y'}, φ v.1 := by
      rw [← Finset.sum_subtype (Finset.univ.filter fun y => π y ≠ π y') (by simp), Finset.sum_filter]
      exact Finset.sum_congr rfl fun y _ => by by_cases h : π y = π y' <;> simp [ind, h]
    have t := s fun _ => 1
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at t
    simp only [a, mean_unif, s, t, div_eq_mul_inv]
    rw [mul_mul_mul_comm, mul_comm (Fintype.card _ : ℝ≥0∞), ← mul_mul_mul_comm, mul_comm (Fintype.card _ : ℝ≥0∞),
      mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (by simp), mul_one]
  rw [mean_unif_prod, mean_unif_prod]
  calc _ = mean (unif Y) fun y => ind (π y = π y') * a := mean_congr _ fun y _ => by
        by_cases h : π y = π y' <;> simp [view, h, ha]
    _ ≤ μ * a := by rw [mean_mul_const]; gcongr; exact hπ y'
    _ = _ := by
      congr 1
      rw [← one_mul a, ← mean_ind_add_not (unif Y) fun y => π y = π y', add_mul, ← hb, ← mean_mul_const, ← mean_add]
      exact mean_congr _ fun y _ => by by_cases h : π y = π y' <;> simp [view, h, ha]

variable (Par T In) in
abbrev St := Par × (T × In → Y × Other π) × List (T × In) × Bool
variable {π}
omit [Fintype Y] [Nonempty Y] [∀ y', Nonempty {y // π y ≠ π y'}] in
/-- The value of the target at the tweak of a point that is no target. -/
def aim (W : T × In → Y × Other π) (l : List (T × In)) (z : T × In) : Option Y :=
  if z ∈ l then none else (l.lookup z.1).map fun x => (W (z.1, x)).1
def Sec (W : T × In → Y × Other π) (l : List (T × In)) (z : T × In) : Prop := ∃ y' ∈ aim W l z, π (W z).1 = π y'
variable (e : Par × T × In ↪ X) (G : X → Y)
/-- G with the table V under the parameter P. -/
def laid (P : Par) (V : T × In → Y) (x : X) : Y := if h : ∃ z, e (P, z) = x then V h.choose else G x
theorem laid_at (P V z) : laid e G P V (e (P, z)) = V z := by
  have h : ∃ z', e (P, z') = e (P, z) := ⟨z, rfl⟩
  rw [laid, dif_pos h, (Prod.mk.inj (e.injective h.choose_spec)).2]
def world (b : Bool) : (c : X ⊕ Move T In) → St Par T In π → Two (fun _ => Y) (Move.Reply Par N) c × St Par T In π
  | .inl x, s => (if b then laid e G s.1 (fun z => (s.2.1 z).1) x
      else if s.2.2.2 then laid e G s.1 (fun z => view π (s.2.1 z) (aim s.2.1 s.2.2.1 z)) x else G x, s)
  | .inr (.target t x), s => if s.2.2.2 then (none, s) else (some (π (s.2.1 (t, x)).1), s.1, s.2.1, (t, x) :: s.2.2.1, false)
  | .inr .reveal, s => (s.1, s.1, s.2.1, s.2.2.1, true)
def hit (s : St Par T In π) (c : X ⊕ Move T In) : Prop := ∃ z, c = .inl (e (s.1, z)) ∧ (s.2.2.2 → Sec s.2.1 s.2.2.1 z)
theorem pair : Pair Sum.isLeft (world (π := π) e G) (hit e) := by
  refine ⟨?_, ?_⟩
  · rintro b (x | x) s h; exacts [rfl, by cases h]
  · rintro (x | _ | _) s h <;> try rfl
    simp only [world, if_true, Bool.false_eq_true, if_false]
    by_cases u : ∃ z, e (s.1, z) = x
    · obtain ⟨z, rfl⟩ := u
      have n : ¬ (s.2.2.2 → Sec s.2.1 s.2.2.1 z) := fun t => h ⟨rfl, z, rfl, t⟩
      push Not at n
      rw [if_pos n.1, laid_at, laid_at, view]
      cases k : aim s.2.1 s.2.2.1 z with
      | none => rfl
      | some y' => exact congrArg (·, s) (if_neg fun t => n.2 ⟨y', k, t⟩).symm
    · simp [laid, u]
/-- The table with the cells u at the points of l. -/
def kept (l : List (T × In)) (u W : T × In → Y × Other π) (z : T × In) := if z ∈ l then u z else W z
theorem aim_kept (l : List (T × In)) (u W : T × In → Y × Other π) : aim (kept l u W) l = aim u l := funext fun z => by
  unfold aim; split; · rfl
  cases k : l.lookup z.1 with
  | none => rfl
  | some x => obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 k; simp [kept]
theorem val_still {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → R x × σ} {a : (x : Q) → R x} {s : σ} (hs : ∀ x, h x s = (a x, s))
    (g : β → σ → ℝ≥0∞) (p : Prog Q R β) : Ahead.val h g p s = mean (fixed a p) (g · s) := by
  induction p with
  | ret b => exact (mean_pure b (g · s)).symm
  | draw p k ih => exact (congrArg _ (funext ih)).trans (mean_bind ..).symm
  | ask x k ih => rw [val_ask, hs]; exact ih _
variable [Fintype T] [Fintype In] (hπ : ∀ y', mean (unif Y) (fun y => ind (π y = π y')) ≤ μ)
include hπ
/-- Given the whole table of the second game, a named point is a second preimage with chance at most μ. -/
theorem named_le (l : List (T × In)) (u) (L : (T × In → Y) → PMF (Option (T × In))) :
    mean (unif (T × In → Y × Other π)) (fun W => mean (L fun z => view π (kept l u W z) (aim u l z))
      fun o => ind (∃ z ∈ o, Sec (kept l u W) l z)) ≤ μ := by
  let V (W : T × In → Y × Other π) z := view π (kept l u W z) (aim u l z)
  calc _ ≤ mean (unif _) fun W => ∑ z, L (V W) (some z) * ind (Sec (kept l u W) l z) := mean_mono _ fun W _ => by
        simp only [← mean_ind_eq, ← mean_mul_const, ← mean_sum]
        refine mean_mono _ fun o _ => ?_
        by_cases h : ∃ z ∈ o, Sec (kept l u W) l z
        · obtain ⟨z, rfl, h⟩ := h
          exact (ind_le_one _).trans (le_trans (by simp [h]) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ z)))
        · rw [ind_neg h]; exact zero_le
    _ ≤ ∑ z, μ * mean (unif _) fun W => L (V W) (some z) := by
      rw [mean_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      cases k : aim u l z with
      | none => simp [Sec, aim_kept, k]
      | some y' =>
        have n : z ∉ l := fun m => by simp [aim, m] at k
        have v (W w) : V (update W z w) = update (V W) z (view π w (some y')) := funext fun z' => by
          by_cases c : z' = z
          · subst c; simp [V, kept, n, k]
          · simp [V, kept, c]
        rw [mean_redraw z, mean_redraw z fun W => L (V W) (some z), mean_comm, mean_comm (unif (Y × Other π)), ← mean_mul]
        refine mean_mono _ fun W _ => ?_
        simp only [v W]
        simpa [Sec, aim_kept, k, kept, n] using one_cell π hπ y' fun y => L (update (V W) z y) (some z)
    _ ≤ μ := by
      rw [← Finset.mul_sum, ← mean_sum]
      refine mul_le_of_le_one_right' (mean_le_one _ fun W => ?_)
      exact (ENNReal.sum_le_tsum _ |>.trans_eq' (Finset.sum_map Finset.univ .some _)).trans_eq (L (V W)).tsum_coe
variable [Fintype Par] [Nonempty Par]
theorem hidden_le (pay : β → St Par T In π → Prop) (nm : β → Par → Option (T × In))
    (h₁ : ∀ b l u, mean (unif Par) (fun P => mean (unif _) fun W => ind (pay b (P, kept l u W, l, false))) ≤ μ)
    (h₂ : ∀ b P W l, pay b (P, W, l, true) → ∃ z ∈ nm b P, Sec W l z) (p : Prog _ (Two (fun _ => Y) (Move.Reply Par N)) β) (l u) :
    mean (unif Par) (fun P => mean (unif _) fun W => Ahead.val (world e G false) (fun b s => ind (pay b s)) p (P, kept l u W, l, false)) ≤ μ := by
  induction p generalizing l u with
  | ret b => exact h₁ b l u
  | draw q k ih =>
    simp only [Join.value, mean_comm (unif _) q]
    exact mean_le _ fun b _ => ih b l u
  | ask x k ih =>
    simp only [val_ask]
    rcases x with x | ⟨t, x⟩ | _
    · exact ih _ l u
    · by_cases m : (t, x) ∈ l
      · have : kept ((t, x) :: l) u = kept l u := funext₂ fun W z => by
          by_cases c : z = (t, x) <;> simp [kept, c, m]
        simpa [world, this, kept, m] using ih (some (π (u (t, x)).1)) ((t, x) :: l) u
      · have (W : T × In → Y × Other π) (w) : kept l u (update W (t, x) w) = kept ((t, x) :: l) (update u (t, x) w) W := funext fun z => by
          by_cases c : z = (t, x)
          · subst c; simp [kept, m]
          · simp [kept, c]
        rw [mean_congr _ fun P _ => mean_redraw (t, x) _, mean_comm]
        simp only [this]
        refine mean_le _ fun w _ => ?_
        simpa [world, kept] using ih (some (π w.1)) ((t, x) :: l) (update u (t, x) w)
    · refine mean_le _ fun P _ => le_trans (mean_mono _ fun W _ => ?_) (named_le hπ l u fun V => (fixed (fun
        | .inl x => laid e G P V x | .inr (.target ..) => none | .inr .reveal => P) (k P)).map (nm · P))
      rw [mean_map]
      refine (val_still (s := (P, kept l u W, l, true)) ?_ _ _).trans_le (mean_mono _ fun b _ => ind_mono (h₂ b _ _ _))
      rintro (x | _ | _) <;> simp [world, aim_kept]
end Vrf.Hash.Audit
