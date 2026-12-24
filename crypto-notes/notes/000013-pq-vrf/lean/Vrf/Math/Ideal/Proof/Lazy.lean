import Vrf.Math.Ideal.Statement
import Common.Tools.Law
/-! # Drawing the tables of a world as they are read

A value of `Lazy W` keeps a record `t` of what is fixed so far, draws each answer from the record alone, and knows the law
`post t` of the whole tables given the record. A program then sees one joint law of its result, the record and the
tables, whether the tables are drawn first or last. -/
noncomputable section
namespace Vrf.Ideal
open Common Classical Function
open scoped ENNReal
variable {Q α σ τ Ω : Type} {R : Q → Type}

/-- Deferred sampling, for any pair of hosts that agree on one call. -/
theorem defer (post : τ → PMF Ω) (rd : Ω → (x : Q) → τ → PMF (R x × τ)) (lz : (x : Q) → τ → PMF (R x × τ))
    (Ok : τ → Prop) (ok : ∀ x t, Ok t → ∀ r ∈ (lz x t).support, Ok r.2)
    (step : ∀ x t, Ok t → ∀ φ : R x × τ → Ω → ℝ≥0∞,
      mean (post t) (fun ω => mean (rd ω x t) (φ · ω)) = mean (lz x t) fun r => mean (post r.2) (φ r))
    (p : Prog Q R α) {t : τ} (ht : Ok t) (φ : α × τ → Ω → ℝ≥0∞) :
    mean (post t) (fun ω => mean (lawWith (rd ω) p t) (φ · ω)) = mean (lawWith lz p t) fun r => mean (post r.2) (φ r) := by
  induction p generalizing t with
  | ret a => simp only [lawWith, mean_pure]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact mean_congr _ fun b _ => ih b ht
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rw [step x t ht fun r ω => mean (lawWith (rd ω) (k r.1) r.2) (φ · ω)]
    exact mean_congr _ fun r hr => ih r.1 (ok x t ht r hr)

/-- A way to draw the tables of `W` as they are read. -/
structure Lazy (W : World) where
  τ : Type
  start : PMF τ
  upd : (z : W.Z) → W.R z → τ → τ
  ans : (z : W.Z) → τ → PMF (W.R z)
  post : τ → PMF W.Ω
  Ok : τ → Prop
  ok_start : ∀ t ∈ start.support, Ok t
  post_start : start.bind post = W.μ
  ok_upd : ∀ z t, Ok t → ∀ b ∈ (ans z t).support, Ok (upd z b t)
  step : ∀ z t, Ok t → ∀ φ : W.R z → W.Ω → ℝ≥0∞,
    mean (post t) (fun ω => φ (W.g ω z) ω) = mean (ans z t) fun b => mean (post (upd z b t)) (φ b)

namespace Lazy
variable {W : World} (L : Lazy W)
/-- The host that draws each answer from the record. -/
def lazy (z : W.Z) (t : L.τ) : PMF (W.R z × L.τ) := (L.ans z t).map fun b => (b, L.upd z b t)
/-- The host that reads whole tables and keeps the record. -/
def read (ω : W.Ω) (z : W.Z) (t : L.τ) : PMF (W.R z × L.τ) := .pure (W.g ω z, L.upd z (W.g ω z) t)

theorem ok_lazy (z : W.Z) (t : L.τ) (h : L.Ok t) : ∀ r ∈ (L.lazy z t).support, L.Ok r.2 := by
  intro r hr
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact L.ok_upd z t h b hb
theorem ok_run (p : Prog W.Z W.R α) {t : L.τ} (h : L.Ok t) : ∀ r ∈ (lawWith L.lazy p t).support, L.Ok r.2 :=
  lawWith_inv L.ok_lazy p h

/-- The joint law of result, record and tables, from any record. -/
theorem joint (p : Prog W.Z W.R α) {t : L.τ} (ht : L.Ok t) (φ : α × L.τ → W.Ω → ℝ≥0∞) :
    mean (L.post t) (fun ω => mean (lawWith (L.read ω) p t) (φ · ω))
      = mean (lawWith L.lazy p t) fun r => mean (L.post r.2) (φ r) :=
  defer L.post L.read L.lazy L.Ok L.ok_lazy (fun z t h φ => by
    simp only [read, lazy, mean_pure, mean_map]
    exact L.step z t h fun b ω => φ (b, L.upd z b t) ω) p ht φ

theorem fixed_eq_read (ω : W.Ω) (p : Prog W.Z W.R α) (t : L.τ) :
    fixed (W.g ω) p = (lawWith (L.read ω) p t).map Prod.fst := by
  induction p generalizing t with
  | ret a => simp only [fixed, lawWith, PMF.pure_map]
  | draw l k ih => simp only [fixed, lawWith, PMF.map_bind]; exact congrArg _ (funext fun b => ih b t)
  | ask x k ih => simp only [fixed, lawWith, read, PMF.pure_bind]; exact ih _ _

/-- A game that reads the tables to judge the result: the tables may be drawn last, given the record. -/
theorem mean_fixed (p : Prog W.Z W.R α) (φ : α → W.Ω → ℝ≥0∞) :
    mean W.μ (fun ω => mean (fixed (W.g ω) p) (φ · ω))
      = mean L.start fun t => mean (lawWith L.lazy p t) fun r => mean (L.post r.2) (φ r.1) := by
  rw [← L.post_start, mean_bind]
  refine mean_congr _ fun t ht => ?_
  rw [← L.joint p (L.ok_start t ht) fun r => φ r.1]
  exact mean_congr _ fun ω _ => by rw [L.fixed_eq_read ω p t, mean_map]

/-! ## Under a host that reads the record -/
/-- The host that answers each call by the program `k`, which has a state of its own, sees the record, and calls `c`. -/
def hosted {Z : Type} {V : Z → Type} (c : (z : Z) → τ → PMF (V z × τ)) (k : (x : Q) → σ → τ → Prog Z V (R x × σ))
    (x : Q) (u : σ × τ) : PMF (R x × σ × τ) := (lawWith c (k x u.1 u.2) u.2).map fun r => (r.1.1, r.1.2, r.2)

theorem joint_hosted (k : (x : Q) → σ → L.τ → Prog W.Z W.R (R x × σ)) (p : Prog Q R α) (s : σ) {t : L.τ} (ht : L.Ok t)
    (φ : α × σ × L.τ → W.Ω → ℝ≥0∞) :
    mean (L.post t) (fun ω => mean (lawWith (hosted (L.read ω) k) p (s, t)) (φ · ω))
      = mean (lawWith (hosted L.lazy k) p (s, t)) fun r => mean (L.post r.2.2) (φ r) :=
  defer (τ := σ × L.τ) (fun u => L.post u.2) (fun ω => hosted (L.read ω) k) (hosted L.lazy k) (fun u => L.Ok u.2)
    (fun x u h r hr => by
      obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact L.ok_run _ h b hb)
    (fun x u h φ => by
      simp only [hosted, mean_map]
      exact L.joint (k x u.1 u.2) h fun r ω => φ (r.1.1, r.1.2, r.2) ω) p (t := (s, t)) ht φ

/-- The host for two families of calls: `c` answers the first, and `h`, which sees the record, the second. -/
def beside {Z : Type} {V : Z → Type} (c : (z : Z) → τ → PMF (V z × τ)) (h : (x : Q) → σ → τ → PMF (R x × σ)) :
    (x : Z ⊕ Q) → σ × τ → PMF (Two V R x × σ × τ)
  | .inl z, u => (c z u.2).map fun r => (r.1, u.1, r.2)
  | .inr x, u => (h x u.1 u.2).map fun r => (r.1, r.2, u.2)

theorem ok_beside (h : (x : Q) → σ → L.τ → PMF (R x × σ)) (x : W.Z ⊕ Q) (u : σ × L.τ) (hu : L.Ok u.2) :
    ∀ r ∈ (beside L.lazy h x u).support, L.Ok r.2.2 := by
  intro r hr
  rcases x with z | x <;> obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  · exact L.ok_lazy z _ hu b hb
  · exact hu

theorem joint_beside (h : (x : Q) → σ → L.τ → PMF (R x × σ)) (p : Prog (W.Z ⊕ Q) (Two W.R R) α) (s : σ) {t : L.τ}
    (ht : L.Ok t) (φ : α × σ × L.τ → W.Ω → ℝ≥0∞) :
    mean (L.post t) (fun ω => mean (lawWith (beside (L.read ω) h) p (s, t)) (φ · ω))
      = mean (lawWith (beside L.lazy h) p (s, t)) fun r => mean (L.post r.2.2) (φ r) :=
  defer (τ := σ × L.τ) (fun u => L.post u.2) (fun ω => beside (L.read ω) h) (beside L.lazy h) (fun u => L.Ok u.2)
    (L.ok_beside h)
    (fun x u hu φ => by
      rcases x with z | x
      · simp only [beside, read, lazy, mean_map, mean_pure]
        exact L.step z _ hu fun b ω => φ (b, u.1, L.upd z b u.2) ω
      · simp only [beside, mean_map]
        exact mean_comm _ _ _) p (t := (s, t)) ht φ

/-- The union rule. `Inv n` holds while `n` marked calls are left; from a good state only a call of the world turns it
bad, with chance at most `δ`. -/
theorem union (h : (x : Q) → σ → L.τ → PMF (R x × σ)) {o : W.Z ⊕ Q → Bool} (ho : ∀ z, o (.inl z))
    (Good : σ → L.τ → Prop) (Inv : ℕ → σ → L.τ → Prop) (δ : ℝ≥0∞)
    (invl : ∀ z n s t, L.Ok t → Inv (n + 1) s t → ∀ b ∈ (L.ans z t).support, Inv n s (L.upd z b t))
    (invr : ∀ x n s t, (o (.inr x)).toNat ≤ n → L.Ok t → Inv n s t → ∀ r ∈ (h x s t).support,
      Inv (n - (o (.inr x)).toNat) r.2 t ∧ (Good s t → Good r.2 t))
    (bad : ∀ z n s t, L.Ok t → Inv (n + 1) s t → Good s t → mean (L.ans z t) (fun b => ind (¬ Good s (L.upd z b t))) ≤ δ)
    {p : Prog (W.Z ⊕ Q) (Two W.R R) α} {q : ℕ} (hp : p.Calls o q) {s : σ} {t : L.τ} (ht : L.Ok t) (hi : Inv q s t)
    (hg : Good s t) : mean (lawWith (beside L.lazy h) p (s, t)) (fun r => ind (¬ Good r.2.1 r.2.2)) ≤ q * δ := by
  have := mean_lawWith_le_calls (h := beside L.lazy h) (o := o) (c := o) (Ψ := fun u => ind (¬ Good u.1 u.2)) (δ := δ)
    (Inv := fun n u => L.Ok u.2 ∧ Inv n u.1 u.2) ?_ ?_ hp.law hp.law (s := (s, t)) ⟨ht, hi⟩
  · simpa only [ind_neg (not_not.2 hg), zero_add] using this
  · rintro x u n hn ⟨h1, h2⟩ r hr
    refine ⟨L.ok_beside h x u h1 r hr, ?_⟩
    rcases x with z | x <;> obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    · obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
      rw [ho] at hn ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      exact invl z n _ _ h1 h2 c hc
    · exact (invr x n _ _ hn h1 h2 b hb).1
  · rintro x u n hn ⟨h1, h2⟩
    by_cases g : Good u.1 u.2
    swap
    · rw [ind_pos g]; exact (mean_ind_le_one _ _).trans le_self_add
    rcases x with z | x
    · rw [ho] at hn ⊢
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      simp only [beside, lazy, mean_map]
      refine (bad z n _ _ h1 h2 g).trans ?_
      simp
    · simp only [beside, mean_map]
      exact (mean_le _ fun r hr => (ind_neg (not_not.2 ((invr x n _ _ hn h1 h2 r hr).2 g))).le).trans zero_le

/-! ## Worlds side by side -/
/-- Any world, drawn at the start: the record is the whole value. -/
def whole (W : World) : Lazy W where
  τ := W.Ω
  start := W.μ
  upd _ _ t := t
  ans z t := .pure (W.g t z)
  post := .pure
  Ok _ := True
  ok_start _ _ := trivial
  post_start := PMF.bind_pure _
  ok_upd _ _ _ _ _ := trivial
  step z t _ φ := by simp only [mean_pure]

/-- Two worlds, each with its record. -/
def prod {W' : World} (L' : Lazy W') : Lazy (W.prod W') where
  τ := L.τ × L'.τ
  start := do pure (← L.start, ← L'.start)
  upd | .inl z, b, t => (L.upd z b t.1, t.2) | .inr z, b, t => (t.1, L'.upd z b t.2)
  ans | .inl z, t => L.ans z t.1 | .inr z, t => L'.ans z t.2
  post t := do pure (← L.post t.1, ← L'.post t.2)
  Ok t := L.Ok t.1 ∧ L'.Ok t.2
  ok_start t ht := by
    simp only [bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at ht
    obtain ⟨a, ha, b, hb, rfl⟩ := ht
    exact ⟨L.ok_start a ha, L'.ok_start b hb⟩
  post_start := ext_mean fun g => by
    simp only [mean_bind, mean_bind', mean_pure', ← L.post_start, ← L'.post_start]
    exact mean_congr _ fun a _ => mean_comm _ _ _
  ok_upd
    | .inl z, t, h, b, hb => ⟨L.ok_upd z _ h.1 b hb, h.2⟩
    | .inr z, t, h, b, hb => ⟨h.1, L'.ok_upd z _ h.2 b hb⟩
  step
    | .inl z, t, h, φ => by
      simp only [mean_bind', mean_pure']
      exact L.step z _ h.1 fun b ω => mean (L'.post t.2) fun ω' => φ b (ω, ω')
    | .inr z, t, h, φ => by
      simp only [mean_bind', mean_pure']
      rw [mean_comm (L'.ans z t.2)]
      exact mean_congr _ fun ω _ => L'.step z _ h.2 fun b ω' => φ b (ω, ω')
end Lazy

/-- The probability of a game as a mean. -/
theorem World.pr_eq_mean (W : World) (p : W.Ω → Prog W.Z W.R Prop) :
    W.Pr p = (mean W.μ fun ω => mean (fixed (W.g ω) (p ω)) ind).toReal := by
  rw [World.Pr, ← mean_ind_true, mean_bind]
end Vrf.Ideal
