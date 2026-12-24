import Games.Layer.Coins
/-! An adversary that draws a bounded number of coins does as well with one tape of outcomes, fixed before the game. -/
open Sylvanite ENNReal Classical
namespace Games
variable {Q M PK SK S V α σ : Type} {R : Q → Type}

/-- A cell of a tape names a possible outcome for each law. -/
abbrev Cell := ∀ x : Σ β : Type, PMF β, x.2.support

/-- The coins read off a tape, one cell for each draw. Draws beyond the tape stay. -/
def taped : Comp Q R α → List Cell → Comp Q R α
  | .pure a, _ => .pure a
  | .query q k, T => .query q fun r => taped (k r) T
  | .sample p k, [] => .sample p k
  | .sample p k, t :: T => taped (k (t ⟨_, p⟩).1) T

/-- At most `m` draws on each path. -/
def Draws : Comp Q R α → ℕ → Prop
  | .pure _, _ => True
  | .query _ k, m => ∀ r, Draws (k r) m
  | .sample _ k, m => 1 ≤ m ∧ ∀ b, Draws (k b) (m - 1)

/-- The programs `d x` are the `A x` with their coins fixed, by one tape for all `x` if the number of draws is bounded. -/
def Fixes (A : V → Comp Q R α) (d : V → Dice Q R α) : Prop :=
  (∀ x, Fix (A x) (d x)) ∧ ∀ m, (∀ x, Draws (A x) m) → ∃ T, ∀ x, dice (d x) = taped (A x) T

/-- The same for one program. -/
abbrev FixesOne (c : Comp Q R α) (d : Dice Q R α) : Prop := Fixes (fun _ : Unit => c) fun _ => d

theorem taped_nil (c : Comp Q R α) : taped c [] = c := by induction c <;> simp only [taped, *]

theorem taped_append (c : Comp Q R α) (T T') : taped c (T ++ T') = taped (taped c T) T' := by
  induction c generalizing T with
  | pure => rfl
  | query q k ih => simp only [taped, ih]
  | sample p k ih => cases T; exacts [rfl, ih ..]

theorem fix_taped {c : Comp Q R α} {T} (h : Draws c T.length) : ∃ d, Fix c d ∧ dice d = taped c T := by
  induction c generalizing T with
  | pure a => exact ⟨_, .pure a, rfl⟩
  | query q k ih =>
    choose d hd e using fun r => ih r (h r)
    exact ⟨.query q d, .query _ _ _ hd, congrArg _ (funext e)⟩
  | sample p k ih =>
    cases T with
    | nil => exact absurd h.1 (by simp)
    | cons t T => exact (ih _ (h.2 _)).imp fun d hd => ⟨.sample _ _ _ _ hd.1, hd.2⟩

theorem exists_mem_ge_Ex (p : PMF α) (f : α → ℝ≥0∞) (h : Ex p f ≠ ∞) : ∃ a : p.support, Ex p f ≤ f a := by
  by_contra! lt
  obtain ⟨a, ha⟩ := p.support_nonempty
  refine lt_irrefl (Ex p f) (lt_of_lt_of_eq (ENNReal.tsum_lt_tsum (g := fun b => p b * Ex p f) (i := a) h (fun b => ?_) ?_) ?_)
  · by_cases e : p b = 0
    exacts [by simp [e], mul_le_mul_right (lt ⟨b, e⟩).le _]
  · exact ENNReal.mul_lt_mul_right ha (p.apply_ne_top a) (lt ⟨a, ha⟩)
  · rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem first_draw (h : ∀ q, σ → PMF (R q × σ)) (g : α × σ → ℝ≥0∞) (c : Comp Q R α) (s) : ∃ (a : ℝ≥0∞) (b : ∀ x : Σ β : Type, PMF β, x.1 → ℝ≥0∞),
    Ex (c.run h s) g = a + ∑' x, Ex x.2 (b x) ∧ ∀ t, Ex ((taped c [t]).run h s) g = a + ∑' x, b x (t x) := by
  induction c generalizing s with
  | pure a => exact ⟨g (a, s), 0, by simp [Comp.run, Ex_pure, Ex], fun _ => by simp [taped, Comp.run, Ex_pure]⟩
  | sample p k =>
    refine ⟨0, Function.update 0 ⟨_, p⟩ fun j => Ex ((k j).run h s) g, ?_, fun t => ?_⟩ <;>
      rw [tsum_eq_single ⟨_, p⟩ fun x hx => by simp [Function.update_of_ne hx, Ex]] <;> simp [taped, taped_nil, Comp.run, Ex_bind]
  | query q k ih =>
    choose a b e e' using ih
    refine ⟨Ex (h q s) fun o => a o.1 o.2, fun x j => Ex (h q s) fun o => b o.1 o.2 x j, ?_, fun t => ?_⟩ <;>
      simp only [taped, Comp.run, Ex_bind, e, e'] <;> simp only [Ex, mul_add, ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
    · rw [ENNReal.tsum_comm]; congr 1; refine tsum_congr fun n => ?_
      rw [ENNReal.tsum_comm]; simp only [mul_left_comm]
    · rw [ENNReal.tsum_comm]

variable {ι : Type} (p : PMF ι) (v : ι → V) (h : ι → ∀ q, σ → PMF (R q × σ)) (s : ι → σ) {g : ι → α × σ → ℝ≥0∞} (hg : ∀ i x, g i x ≤ 1) (A : V → Comp Q R α)
include hg

/-- A world `i` is drawn and the adversary sees `v i`. One tape of each length does as well as the coins. -/
theorem exists_tape (m) : ∃ T : List Cell, T.length = m ∧
    Ex p (fun i => Ex ((A (v i)).run (h i) (s i)) (g i)) ≤ Ex p fun i => Ex ((taped (A (v i)) T).run (h i) (s i)) (g i) := by
  induction m with
  | zero => exact ⟨[], rfl, by simp only [taped_nil, le_refl]⟩
  | succ m ih =>
    obtain ⟨T, hT, le⟩ := ih
    choose a b e e' using fun i => first_draw (h i) (g i) (taped (A (v i)) T) (s i)
    have swap (x : Σ β : Type, PMF β) : Ex x.2 (fun j => Ex p fun i => b i x j) = Ex p fun i => Ex x.2 (b i x) := by
      simp only [Ex, ← ENNReal.tsum_mul_left, mul_left_comm (p _)]; exact ENNReal.tsum_comm
    choose t ht using fun x => exists_mem_ge_Ex x.2 (fun j => Ex p fun i => b i x j) <| ne_top_of_le_ne_top one_ne_top <| (swap x).trans_le <|
      Ex_le_one _ fun i => ((ENNReal.le_tsum x).trans (le_add_self.trans_eq (e i).symm)).trans (Ex_le_one _ (hg i))
    refine ⟨T ++ [t], by simp [hT], le.trans ?_⟩
    simp only [taped_append, e, e', swap] at ht ⊢
    simp only [Ex.eq_1 p, mul_add, ENNReal.tsum_add, ← ENNReal.tsum_mul_left] at ht ⊢
    rw [ENNReal.tsum_comm, ENNReal.tsum_comm (f := fun i x => p i * b i x (t x))]
    exact add_le_add le_rfl (ENNReal.tsum_le_tsum ht)

theorem exists_fixes : ∃ d, Fixes A d ∧
    Ex p (fun i => Ex ((A (v i)).run (h i) (s i)) (g i)) ≤ Ex p fun i => Ex ((dice (d (v i))).run (h i) (s i)) (g i) := by
  by_cases b : ∃ m, ∀ x, Draws (A x) m
  · obtain ⟨m, hm⟩ := b
    obtain ⟨T, rfl, le⟩ := exists_tape p v h s hg A m
    choose d hd e using fun x => fix_taped (hm x)
    exact ⟨d, ⟨hd, fun _ _ => ⟨T, e⟩⟩, by simpa only [e] using le⟩
  · exact (exists_fix_seen p v h s hg A).imp fun d hd => ⟨⟨hd.1, fun m hm => (b ⟨m, hm⟩).elim⟩, hd.2⟩

omit hg in
/-- Every forger is matched by itself with coins fixed in this way. -/
theorem Scheme.exists_fixes [DecidableEq Q] (D : ∀ q, PMF (R q)) (X : Scheme Q R M PK SK S) (fresh) (A : Forger Q R M PK S) :
    ∃ d, Fixes A d ∧ rom D (X.forge fresh A) true ≤ rom D (X.forge fresh fun pk => dice (d pk)) true := by
  obtain ⟨d, hd, le⟩ := Games.exists_fixes (X.keygen.run (ro D) []) (·.1.1) (fun i q (u : List (M × S) × Log Q R) =>
    ((X.signer i.1.1 i.1.2 q u.1).run (ro D) u.2).map fun o => (o.1.1, o.1.2, o.2)) (fun i => ([], i.2))
    (g := fun i o => Ex ((X.verify i.1.1 o.1.1 o.1.2).run (ro D) o.2.2) fun v => if (fresh o.2.1 o.1 && v.1) then 1 else 0)
    (fun _ _ => Ex_le_one _ fun _ => by split <;> simp) A
  refine ⟨d, hd, ?_⟩
  simpa only [rom, Scheme.forge, true_eq_Ex, Ex_map, run_bind, run_sim, Ex_bind, Comp.run, Ex_pure] using le

end Games
