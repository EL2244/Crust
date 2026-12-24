import Common.Tools.Law
import Common.Tools.Given
import Common.Tools.OracleTable
/-! # Early and late sampling

Two hosts give a program the same result if each state of the first stands for a distribution on states of the second
(`kernel`). Where calls commute, as with random oracles, a program may be run early, and calls whose answers nobody reads may be
added. A uniform permutation that is read at a new point gives a uniform unused value. -/
noncomputable section
namespace Vrf.Early
open Classical Common Function
open scoped ENNReal
variable {Q Q' α β σ τ Ω : Type} {R : Q → Type} {R' : Q' → Type}

abbrev Host (R : Q → Type) (σ : Type) := (x : Q) → σ → PMF (R x × σ)
/-- The mean of `φ` on the result. -/
def out (h : Host R σ) (p : Prog Q R α) (s : σ) (φ : α → ℝ≥0∞) : ℝ≥0∞ := mean (lawWith h p s) fun r => φ r.1

section
variable (h : Host R σ)
@[simp] theorem out_ret (a : α) (s φ) : out h (.ret a) s φ = φ a := mean_pure _ _
@[simp] theorem out_pure (a : α) (s φ) : out h (pure a) s φ = φ a := mean_pure _ _
theorem out_draw (l : PMF β) (k : β → Prog Q R α) (s φ) : out h (.draw l k) s φ = mean l fun b => out h (k b) s φ :=
  mean_bind _ _ _
theorem out_ask (x : Q) (k : R x → Prog Q R α) (s φ) :
    out h (.ask x k) s φ = mean (h x s) fun r => out h (k r.1) r.2 φ := mean_bind _ _ _
theorem out_seq (p : Prog Q R β) (k : β → Prog Q R α) (s φ) :
    out h (p >>= k) s φ = mean (lawWith h p s) fun r => out h (k r.1) r.2 φ := mean_lawWith_seq h _ p k s
theorem out_sample (l : PMF β) (k : β → Prog Q R α) (s φ) :
    out h (sample l >>= k) s φ = mean l fun b => out h (k b) s φ := mean_bind _ _ _
theorem out_call (x : Q) (k : R x → Prog Q R α) (s φ) :
    out h (call x >>= k) s φ = mean (h x s) fun r => out h (k r.1) r.2 φ := mean_bind _ _ _
theorem out_map (f : β → α) (p : Prog Q R β) (s φ) : out h (f <$> p) s φ = out h p s fun b => φ (f b) :=
  mean_lawWith_map h _ f p s
theorem out_via (g : (x : Q') → Prog Q R (R' x)) (p : Prog Q' R' α) (s φ) :
    out h (p.via g) s φ = out (fun x t => lawWith h (g x) t) p s φ := by rw [out, lawWith_via]; rfl
theorem out_serve (k : (x : Q') → τ → Prog Q R (R' x × τ)) (p : Prog Q' R' α) (t : τ) (s φ) :
    out h (Prod.fst <$> p.serve k t) s φ = out (under h k) p (t, s) φ := by
  rw [out_map, out, mean_lawWith_serve]; rfl
theorem mean_under (k : (x : Q') → τ → Prog Q R (R' x × τ)) (x t s) (ψ : R' x × τ × σ → ℝ≥0∞) :
    mean (under h k x (t, s)) ψ = mean (lawWith h (k x t) s) fun r => ψ (r.1.1, r.1.2, r.2) := mean_map _ _ _
end
theorem pr_eq_out (E : Env Q R) (p : Prog Q R Prop) : E.Pr p = (mean E.start fun s => out E.answer p s ind).toReal :=
  E.pr_eq_mean p

/-- A state of `h` stands for a distribution on hidden values and states of `h'`, step by step. -/
theorem kernel {h : Host R σ} {h' : Ω → Host R τ} (K : σ → PMF (Ω × τ)) (Inv : σ → Prop)
    (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (step : ∀ x s, Inv s → ∀ ψ : R x → Ω × τ → ℝ≥0∞,
      mean (K s) (fun t => mean (h' t.1 x t.2) fun r => ψ r.1 (t.1, r.2)) = mean (h x s) fun r => mean (K r.2) (ψ r.1))
    (p : Prog Q R α) (φ : α → ℝ≥0∞) : ∀ s, Inv s → mean (K s) (fun t => out (h' t.1) p t.2 φ) = out h p s φ := by
  induction p with
  | ret a => intro s _; simp
  | draw l k ih => intro s hs; simp only [out_draw]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b s hs
  | ask x k ih =>
    intro s hs; simp only [out_ask]
    rw [step x s hs fun a t => out (h' t.1) (k a) t.2 φ]
    exact mean_congr _ fun r hr => ih r.1 r.2 (keep x s hs r hr)
/-- A state of `h` stands for one state of `h'`. -/
theorem abs {h : Host R σ} {h' : Host R τ} (f : σ → τ) (Inv : σ → Prop)
    (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (step : ∀ x s, Inv s → ∀ ψ : R x → τ → ℝ≥0∞,
      mean (h' x (f s)) (fun r => ψ r.1 r.2) = mean (h x s) fun r => ψ r.1 (f r.2))
    (p : Prog Q R α) (φ : α → ℝ≥0∞) (s : σ) (hs : Inv s) : out h' p (f s) φ = out h p s φ := by
  simpa using kernel (h' := fun _ : Unit => h') (fun s => .pure ((), f s)) Inv keep
    (fun x s hs ψ => by simpa using step x s hs fun a t => ψ a ((), t)) p φ s hs
/-- Both conditions of `abs` from one: the invariant is read as a factor. -/
theorem abs' {h : Host R σ} {h' : Host R τ} (f : σ → τ) (Inv : σ → Prop)
    (step : ∀ x s, Inv s → ∃ (β : Type) (l : PMF β) (a : β → R x) (n : β → σ), (∀ b, Inv (n b)) ∧
      (∀ ψ, mean (h x s) ψ = mean l fun b => ψ (a b, n b)) ∧ ∀ ψ, mean (h' x (f s)) ψ = mean l fun b => ψ (a b, f (n b)))
    (p : Prog Q R α) (φ : α → ℝ≥0∞) (s : σ) (hs : Inv s) : out h' p (f s) φ = out h p s φ := by
  refine abs f Inv (fun x s hs r hr => ?_) (fun x s hs ψ => ?_) p φ s hs
  · obtain ⟨β, l, a, n, hi, e, -⟩ := step x s hs
    have : h x s = l.map fun b => (a b, n b) := ext_mean fun ψ => by rw [e, mean_map]
    rw [this, PMF.mem_support_map_iff] at hr
    obtain ⟨b, -, rfl⟩ := hr; exact hi b
  · obtain ⟨β, l, a, n, -, e, e'⟩ := step x s hs
    rw [e, e']

/-! ## Calls that commute -/
/-- The order of two calls changes neither their answers nor the state. -/
def Commutes (h : Host R σ) : Prop := ∀ x y s (ψ : R x → R y → σ → ℝ≥0∞),
  mean (h x s) (fun r => mean (h y r.2) fun r' => ψ r.1 r'.1 r'.2) =
    mean (h y s) fun r' => mean (h x r'.2) fun r => ψ r.1 r'.1 r.2
namespace Commutes
variable {h : Host R σ} (c : Commutes h)
include c
theorem swap (x : Q) (p : Prog Q R α) : ∀ s (ψ : R x → α → σ → ℝ≥0∞),
    mean (h x s) (fun r => mean (lawWith h p r.2) fun r' => ψ r.1 r'.1 r'.2) =
      mean (lawWith h p s) fun r' => mean (h x r'.2) fun r => ψ r.1 r'.1 r.2 := by
  induction p with
  | ret a => intro s ψ; simp [lawWith]
  | draw l k ih => intro s ψ; simp only [lawWith, mean_bind]; rw [mean_comm]; simp only [ih]
  | ask y k ih =>
    intro s ψ; simp only [lawWith, mean_bind]
    rw [c x y s fun a b t => mean (lawWith h (k b) t) fun r' => ψ a r'.1 r'.2]; simp only [ih]
/-- A program whose result nobody reads. -/
theorem silent (q : Prog Q R β) (p : Prog Q R α) (φ) : ∀ s, mean (lawWith h q s) (fun r => out h p r.2 φ) = out h p s φ := by
  induction q with
  | ret a => intro s; simp [lawWith]
  | draw l k ih => intro s; simp [lawWith, ih]
  | ask y k ih =>
    intro s; simp only [lawWith, mean_bind, ih]
    simpa [out] using c.swap y p s fun _ a _ => φ a
/-- Each answer may be followed by calls whose answers nobody reads. -/
theorem extra (g : (x : Q') → Prog Q R (R' x)) (q : Q' → Prog Q R Unit) (p : Prog Q' R' α) (φ) :
    ∀ s, out h (p.via fun x => do let a ← g x; q x; pure a) s φ = out h (p.via g) s φ := by
  induction p with
  | ret a => intro s; rfl
  | draw l k ih => intro s; simp only [Prog.via, out_draw, ih]
  | ask y k ih =>
    intro s; simp only [Prog.via, ← Prog.bind_eq, bind_assoc, pure_bind, out_seq, ih, c.silent]
/-- A value that the host makes at its first use may be made at the start. -/
theorem early {κ : Type} (make : Prog Q R κ) (o : Q' → Bool) (c' : (x : Q') → o x = false → Q)
    {k : (x : Q') → Option κ × τ → Prog Q R (R' x × Option κ × τ)} {k' : κ → (x : Q') → τ → Prog Q R (R' x × τ)}
    (pass : ∀ x (e : o x = false), ∃ a : R (c' x e) → R' x,
      (∀ u, k x u = (fun v => (a v, u)) <$> call (c' x e)) ∧ ∀ w t, k' w x t = (fun v => (a v, t)) <$> call (c' x e))
    (use : ∀ x u, o x → k x u = u.1.elim make pure >>= fun w => (fun r => (r.1, some w, r.2)) <$> k' w x u.2)
    (p : Prog Q' R' α) (t : τ) (s φ) :
    out h (Prod.fst <$> p.serve k (none, t)) s φ = out h (make >>= fun w => Prod.fst <$> p.serve (k' w) t) s φ := by
  rw [out_seq]; simp only [out_serve]
  rw [← kernel (h := under h k) (h' := fun w => under h (k' w))
    (fun u => (lawWith h (u.1.1.elim make pure) u.2).map fun r => (r.1, u.1.2, r.2)) (fun _ => True) (by simp) ?_ p φ _ trivial]
  · simp
  rintro x ⟨⟨m, t⟩, s⟩ - ψ
  simp only [mean_map, mean_under]
  cases e : o x
  · obtain ⟨a, e₁, e₂⟩ := pass x e
    simp only [e₁, e₂, mean_lawWith_map, lawWith_call]
    exact (c.swap _ _ s fun v w s => ψ (a v) (w, t, s)).symm
  · simp [use x _ e, mean_lawWith_seq, mean_lawWith_map]
end Commutes

theorem commutes_ro {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) : Commutes (σ := Tab V) (ro ν) := by
  intro x y T ψ
  by_cases e : x = y
  · subst e
    rcases hx : T x with _ | v
    · simp [ro_none ν hx, ro_some ν (T := update T x (some _)) (update_self ..)]
    · simp [ro_some ν hx]
  have e' := Ne.symm e
  rcases hx : T x with _ | v <;> rcases hy : T y with _ | w
  · have h1 : ∀ v, update T x (some v) y = none := fun v => by rw [update_of_ne e', hy]
    have h2 : ∀ v, update T y (some v) x = none := fun v => by rw [update_of_ne e, hx]
    simp only [ro_none ν hx, ro_none ν hy, mean_map, ro_none ν (h1 _), ro_none ν (h2 _)]
    rw [mean_comm]; simp only [update_comm e]
  · have h1 : ∀ v, update T x (some v) y = some w := fun v => by rw [update_of_ne e', hy]
    simp [ro_none ν hx, ro_some ν hy, ro_some ν (h1 _)]
  · have h1 : ∀ w, update T y (some w) x = some v := fun v => by rw [update_of_ne e, hx]
    simp [ro_none ν hy, ro_some ν hx, ro_some ν (h1 _)]
  · simp [ro_some ν hx, ro_some ν hy]
/-- Two hosts side by side. -/
theorem commutes_pair {h : Host R σ} {h' : Host R' τ} {g : Host (Two R R') (σ × τ)} (c : Commutes h) (c' : Commutes h')
    (l : ∀ x u, g (.inl x) u = (h x u.1).map fun r => (r.1, r.2, u.2))
    (r : ∀ x u, g (.inr x) u = (h' x u.2).map fun r => (r.1, u.1, r.2)) : Commutes g := by
  rintro (x | x) (y | y) ⟨s, t⟩ ψ <;> simp only [l, r, mean_map]
  · exact c x y s fun a b s => ψ a b (s, t)
  · exact mean_comm ..
  · exact mean_comm ..
  · exact c' x y t fun a b t => ψ a b (s, t)

/-! ## Conditioning, and uniform permutations -/
theorem mem_given {p : PMF β} {C : β → Prop} (h : ∃ x, C x ∧ x ∈ p.support) {x : β} :
    x ∈ (given p C).support ↔ C x ∧ x ∈ p.support := by
  rw [given, dif_pos (by simpa using h), PMF.mem_support_filter_iff]; rfl
/-- A draw splits into a function of it, and a draw given that value. -/
theorem mean_split (p : PMF β) (f : β → α) (ψ : α → β → ℝ≥0∞) :
    mean p (fun x => ψ (f x) x) = mean (p.map f) fun y => mean (given p fun x => f x = y) (ψ y) := by
  have e (y : α) : p.map f y * mean (given p fun x => f x = y) (ψ y) = mean p fun x => if f x = y then ψ y x else 0 := by
    have := mul_mean_given p (fun x => f x = y) (ψ y)
    convert this using 2
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
  rw [mean.eq_1 (p.map f), tsum_congr e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f x) fun v hv => if_neg hv.symm, if_pos rfl]
section Uniform
variable [Fintype β] [Nonempty β]
theorem given_unif_apply {C : β → Prop} (h : ∃ x, C x) (x : β) :
    given (unif β) C x = if C x then ((Finset.univ.filter C).card : ℝ≥0∞)⁻¹ else 0 := by
  have hn : (Finset.univ.filter C).Nonempty := by simpa [Finset.Nonempty] using h
  have hm : (unif β).toOuterMeasure {x | C x} = (Finset.univ.filter C).card / Fintype.card β := by
    rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype]; rfl
  have h0 : ((Finset.univ.filter C).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.card_pos.ne'
  have hβ : (Fintype.card β : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [given_apply (by rw [hm]; simp [h0, -Finset.card_eq_zero]), hm]
  split_ifs
  · rw [unif_apply, ENNReal.inv_div (by simp) (.inl hβ), div_eq_mul_inv, ← mul_assoc,
      ENNReal.inv_mul_cancel hβ (by simp), one_mul]
  · simp
/-- A distribution that is flat on a set and vanishes off it. -/
theorem eq_given_unif {p : PMF β} {C : β → Prop} (off : ∀ x, ¬ C x → p x = 0) (flat : ∀ x y, C x → C y → p x = p y) :
    p = given (unif β) C := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have c₀ : C x₀ := by_contra fun n => hx₀ (off _ n)
  have h1 : ((Finset.univ.filter C).card : ℝ≥0∞) * p x₀ = 1 := by
    rw [← p.tsum_coe, tsum_fintype, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ => by split_ifs with h; exacts [flat _ _ c₀ h, (off _ h).symm]
  ext x; rw [given_unif_apply ⟨_, c₀⟩]
  split_ifs with h
  · rw [flat _ _ h c₀]; exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm, h1])
  · exact off _ h
theorem mem_given_unif {C : β → Prop} (h : ∃ x, C x) {x : β} : x ∈ (given (unif β) C).support ↔ C x := by
  rw [mem_given (by simpa using h)]; simp
theorem given_given_unif {C D : β → Prop} (h : ∃ x, C x ∧ D x) :
    given (given (unif β) C) D = given (unif β) fun x => C x ∧ D x := by
  obtain ⟨x₀, c₀, d₀⟩ := h
  have hm := event_ne_zero_iff.2 (⟨x₀, d₀, (mem_given_unif ⟨_, c₀⟩).2 c₀⟩ : ∃ x ∈ {x | D x}, x ∈ (given (unif β) C).support)
  refine eq_given_unif (fun x n => ?_) fun x y hx hy => ?_ <;> simp only [given_apply hm, given_unif_apply ⟨_, c₀⟩]
  · by_cases C x <;> by_cases D x <;> simp_all
  · simp [hx.1, hx.2, hy.1, hy.2]
theorem given_unif_true : given (unif β) (fun _ => True) = unif β :=
  (eq_given_unif (by simp) fun _ _ _ _ => by simp).symm
end Uniform

section Perm
variable {B : Type} [Fintype B] [Nonempty B]
/-- The permutation has the listed values. -/
def Fits (l : List (B × B)) (π : Equiv.Perm B) : Prop := ∀ e ∈ l, π e.1 = e.2
/-- A uniform permutation with the listed values gives, at a point that is not listed, a uniform unused value. -/
theorem read_new {l : List (B × B)} (hl : ∃ π, Fits l π) {a : B} (ha : ∀ e ∈ l, e.1 ≠ a) :
    (given (unif (Equiv.Perm B)) (Fits l)).map (· a) = given (unif B) fun y => ∀ e ∈ l, e.2 ≠ y := by
  refine eq_given_unif (fun y n => ?_) fun y y' hy hy' => ?_
  · rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
    rintro ⟨π, hπ, rfl⟩
    exact n fun e he h => ha e he (π.injective (((mem_given_unif hl).1 hπ e he).trans h))
  · have sw : ∀ π, Fits l (Equiv.swap y y' * π) ↔ Fits l π := fun π => forall₂_congr fun e he => by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne (hy e he) (hy' e he)]
    rw [PMF.map_apply, PMF.map_apply, ← (Equiv.mulLeft (Equiv.swap y y')).tsum_eq]
    refine tsum_congr fun π => ?_
    simp only [Equiv.coe_mulLeft, given_unif_apply hl, sw, Equiv.Perm.mul_apply]
    congr 1; apply propext
    rw [eq_comm (a := y), Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, eq_comm]
omit [Fintype B] [Nonempty B] in
theorem fits_cons (l : List (B × B)) (a y : B) : Fits ((a, y) :: l) = fun π => Fits l π ∧ π a = y := by
  funext π; simp [Fits, and_comm]
theorem fits_new {l : List (B × B)} (hl : ∃ π, Fits l π) {a : B} (ha : ∀ e ∈ l, e.1 ≠ a) {y : B}
    (hy : y ∈ (given (unif B) fun y => ∀ e ∈ l, e.2 ≠ y).support) : ∃ π, Fits ((a, y) :: l) π := by
  rw [← read_new hl ha, PMF.mem_support_map_iff] at hy
  obtain ⟨π, hπ, e⟩ := hy
  exact ⟨π, by rw [fits_cons]; exact ⟨(mem_given_unif hl).1 hπ, e⟩⟩
/-- The same with the permutation: draw the value, and then a permutation that has it. -/
theorem mean_read_new {l : List (B × B)} (hl : ∃ π, Fits l π) {a : B} (ha : ∀ e ∈ l, e.1 ≠ a)
    (ψ : B → Equiv.Perm B → ℝ≥0∞) :
    mean (given (unif (Equiv.Perm B)) (Fits l)) (fun π => ψ (π a) π) =
      mean (given (unif B) fun y => ∀ e ∈ l, e.2 ≠ y) fun y => mean (given (unif _) (Fits ((a, y) :: l))) (ψ y) := by
  rw [mean_split _ (fun π : Equiv.Perm B => π a) ψ, read_new hl ha]
  refine mean_congr _ fun y hy => ?_
  rw [given_given_unif (by simpa [fits_cons] using fits_new hl ha hy), fits_cons]
end Perm
end Vrf.Early
