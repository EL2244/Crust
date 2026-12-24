import Common.Tools.OracleTable
import Common.Tools.Given
/-! # A run against a host whose hidden state is drawn late

A second host keeps only what the answers so far show, and a kernel completes its state to one of the first host. The
first run is then at most as likely to pass a test as the second, where bad states of the second count as passed, dead
states of the first never pass, and each step may cost an error. -/
noncomputable section
namespace Vrf.Math
open Classical Common Function
open scoped ENNReal
variable {Q α β σ τ : Type} {R : Q → Type}

/-- The value of a test from the state t of the second host. -/
def worth (K : τ → PMF σ) (Bad : τ → Prop) (t : τ) (G : σ → ℝ≥0∞) : ℝ≥0∞ := if Bad t then 1 else mean (K t) G
theorem worth_le_one {K : τ → PMF σ} {Bad : τ → Prop} {t : τ} {G : σ → ℝ≥0∞} (h : ∀ s, G s ≤ 1) : worth K Bad t G ≤ 1 := by
  unfold worth; split_ifs; exacts [le_rfl, mean_le_one _ h]
theorem worth_le_add {K : τ → PMF σ} {Bad : τ → Prop} (t : τ) (G : σ → ℝ≥0∞) :
    worth K Bad t G ≤ mean (K t) G + ind (Bad t) := by
  unfold worth; split_ifs with h
  · rw [ind_pos h]; exact le_add_self
  · exact le_self_add
theorem mean_le_worth {K : τ → PMF σ} {Bad : τ → Prop} (t : τ) {G : σ → ℝ≥0∞} (h : ∀ s, G s ≤ 1) :
    mean (K t) G ≤ worth K Bad t G := by
  unfold worth; split_ifs; exacts [mean_le_one _ h, le_rfl]

/-- One step of both hosts. Φ is an error that is owed for later, and δ the error of a marked call. -/
structure Follows (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → τ → PMF (R x × τ)) (K : τ → PMF σ)
    (Inv Bad : τ → Prop) (Dead : σ → Prop) (Φ : τ → ℝ≥0∞) (o : Q → Bool) (δ : ℝ≥0∞) : Prop where
  inv : ∀ x t, Inv t → ∀ r ∈ (h' x t).support, Inv r.2
  bad : ∀ x t, Inv t → Bad t → ∀ r ∈ (h' x t).support, Bad r.2
  dead : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2
  step : ∀ x t, Inv t → ¬ Bad t → ∃ c, c + mean (h' x t) (fun r => Φ r.2) ≤ Φ t + (o x).toNat * δ ∧
    ∀ F : R x × σ → ℝ≥0∞, (∀ r, F r ≤ 1) → (∀ r, Dead r.2 → F r = 0) →
      mean (K t) (fun s => mean (h x s) F) ≤ mean (h' x t) (fun r => worth K Bad r.2 fun s => F (r.1, s)) + c

theorem Follows.run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {K : τ → PMF σ}
    {Inv Bad : τ → Prop} {Dead : σ → Prop} {Φ : τ → ℝ≥0∞} {o : Q → Bool} {δ : ℝ≥0∞}
    (H : Follows h h' K Inv Bad Dead Φ o δ) {F : α × σ → ℝ≥0∞} (h1 : ∀ r, F r ≤ 1) (h0 : ∀ r, Dead r.2 → F r = 0)
    {p : Prog Q R α} {n : ℕ} (hp : Law.Calls o p n) {t : τ} (ht : Inv t) :
    worth K Bad t (fun s => mean (lawWith h p s) F) ≤
      mean (lawWith h' p t) (fun r => worth K Bad r.2 fun s => F (r.1, s)) + (Φ t + n * δ) := by
  have bad (p : Prog Q R α) (t : τ) (ht : Inv t) (hb : Bad t) (G e) : worth K Bad t G ≤
      mean (lawWith h' p t) (fun r => worth K Bad r.2 fun s => F (r.1, s)) + e := by
    rw [worth, if_pos hb]
    refine le_add_right (le_mean _ fun r hr => ?_)
    have := lawWith_inv (Inv := fun t => Inv t ∧ Bad t)
      (fun x t ht r hr => ⟨H.inv x t ht.1 r hr, H.bad x t ht.1 ht.2 r hr⟩) p ⟨ht, hb⟩ r hr
    rw [worth, if_pos this.2]
  induction p generalizing t n with
  | ret a => simp only [lawWith, mean_pure]; exact le_self_add
  | draw l k ih =>
    by_cases hb : Bad t
    · exact bad _ t ht hb ..
    simp only [lawWith, mean_bind]
    rw [worth, if_neg hb, mean_comm, ← mean_add_const]
    refine mean_mono _ fun b hb' => ?_
    simpa only [worth, if_neg hb] using ih b (hp b hb') ht
  | ask x k ih =>
    by_cases hb : Bad t
    · exact bad _ t ht hb ..
    simp only [lawWith, mean_bind]
    rw [worth, if_neg hb]
    obtain ⟨c, hc, st⟩ := H.step x t ht hb
    refine (st (fun r => mean (lawWith h (k r.1) r.2) F) (fun r => mean_le_one _ h1) fun r hr =>
      le_antisymm (mean_le _ fun r' hr' => (h0 r' (lawWith_inv H.dead _ hr r' hr')).le) zero_le).trans ?_
    refine (add_le_add_left (mean_mono _ fun r hr => ih r.1 (hp.2 r.1) (H.inv x t ht r hr)) c).trans ?_
    rw [mean_add, mean_add, mean_const, add_assoc]
    refine add_le_add_right ?_ _
    have e : (n : ℝ≥0∞) = (o x).toNat + (n - (o x).toNat : ℕ) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' hp.1]
    conv_rhs => rw [e, add_mul, ← add_assoc]
    rw [add_right_comm, add_comm _ c]
    exact add_le_add_left hc _

/-- The form for two hosts whose states a relation ties. -/
theorem mean_lawWith_rel {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop}
    {Bad : τ → Prop} {Dead : σ → Prop} (bad : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2)
    (dead : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2)
    (step : ∀ x s t, Rel s t → Coupled (fun r r' => Dead r.2 ∨ Bad r'.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t))
    {F : α × σ → ℝ≥0∞} {G : α × τ → ℝ≥0∞} (h1 : ∀ r, F r ≤ 1) (h0 : ∀ r, Dead r.2 → F r = 0) (hG : ∀ r, Bad r.2 → 1 ≤ G r)
    (hR : ∀ a s t, Rel s t → F (a, s) ≤ G (a, t)) (p : Prog Q R α) {s : σ} {t : τ} (hs : Rel s t) :
    mean (lawWith h p s) F ≤ mean (lawWith h' p t) G := by
  induction p generalizing s t with
  | ret a => simpa only [lawWith, mean_pure] using hR a s t hs
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b hs
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    have := step x s t hs (fun r => mean (lawWith h (k r.1) r.2) F) (fun r => mean (lawWith h' (k r.1) r.2) G)
      (fun r => mean_le_one _ h1) ?_
    · simpa using this
    rintro ⟨a, s⟩ ⟨a', t⟩ (hd | hb | ⟨rfl, hr⟩)
    · exact (mean_le _ fun r' hr' => (h0 r' (lawWith_inv dead _ hd r' hr')).le).trans zero_le
    · exact (mean_le_one _ h1).trans (le_mean _ fun r' hr' => hG r' (lawWith_inv bad _ hb r' hr'))
    · exact ih _ hr

theorem coupled_map {p : PMF α} {f : α → β} {Rel : α → β → Prop} (h : ∀ a ∈ p.support, Rel a (f a)) :
    Coupled Rel 1 0 p (p.map f) := fun F F' _ e => by
  rw [one_mul, add_zero, mean_map]; exact mean_mono _ fun a ha => e _ _ (h a ha)
theorem coupled_maps {γ : Type} {p : PMF γ} {f : γ → α} {g : γ → β} {Rel : α → β → Prop} (h : ∀ a ∈ p.support, Rel (f a) (g a)) :
    Coupled Rel 1 0 (p.map f) (p.map g) := fun F F' _ e => by
  rw [one_mul, add_zero, mean_map, mean_map]; exact mean_mono _ fun a ha => e _ _ (h a ha)
theorem coupled_left {p : PMF α} (p' : PMF β) {Rel : α → β → Prop} (h : ∀ a ∈ p.support, ∀ b, Rel a b) :
    Coupled Rel 1 0 p p' := fun F F' _ e => by
  rw [one_mul, add_zero]; exact mean_le _ fun a ha => le_mean _ fun b _ => e _ _ (h a ha b)

/-- A host may be read through a map of states that commutes with its answers on the states of an invariant. -/
theorem lawWith_abs_inv {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : σ → τ) {Inv : σ → Prop}
    (hi : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (e : ∀ x s, Inv s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s)) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    (lawWith h p s).map (fun r => (r.1, abs r.2)) = lawWith h' p (abs s) := by
  induction p generalizing s with
  | ret a => simp [lawWith, PMF.pure_map]
  | draw l k ih => simp only [lawWith, PMF.map_bind]; exact congrArg _ (funext fun b => ih b hs)
  | ask x k ih =>
    simp only [lawWith, PMF.map_bind]
    rw [← e x s hs, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih r.1 (hi x s hs r hr)

/-- A draw that a host reads at one step alone may be made at that step. -/
theorem lawWith_once {Ω : Type} (μ : PMF Ω) {h : Ω → (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ → PMF (R x × σ)}
    {Used : σ → Prop} (used : ∀ ω x s, Used s → h ω x s = h' x s) (stays : ∀ x s, Used s → ∀ r ∈ (h' x s).support, Used r.2)
    (fresh : ∀ x s, ¬ Used s → (∀ ω, h ω x s = h' x s) ∨ (μ.bind (h · x s) = h' x s ∧ ∀ r ∈ (h' x s).support, Used r.2))
    (p : Prog Q R α) (s : σ) : μ.bind (fun ω => lawWith (h ω) p s) = lawWith h' p s := by
  have after (ω) (p : Prog Q R α) {s} (hs : Used s) : lawWith (h ω) p s = lawWith h' p s :=
    (lawWith_congr (fun x s hs => (used ω x s hs).symm) stays p hs).symm
  induction p generalizing s with
  | ret a => simp [lawWith]
  | draw l k ih => simp only [lawWith]; rw [PMF.bind_comm]; exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    by_cases hs : Used s
    · simp [after _ _ hs]
    simp only [lawWith]
    rcases fresh x s hs with e | ⟨e, u⟩
    · simp only [e]; rw [PMF.bind_comm]; exact congrArg _ (funext fun r => ih r.1 r.2)
    · rw [← e, PMF.bind_bind]
      refine bind_congr_support _ fun ω hω => bind_congr_support _ fun r hr => after _ _ (u r ?_)
      rw [← e]; exact (PMF.mem_support_bind_iff ..).2 ⟨ω, hω, hr⟩

theorem map_apply_eq {Ω B : Type} (L : PMF Ω) (π : Ω → B) (b : B) : L.map π b = L.toOuterMeasure {ω | π ω = b} := by
  rw [← mean_ind_eq, mean_map, mean_ind]
/-- A draw splits into a function of it and a draw given that value. -/
theorem mean_given {Ω B : Type} (L : PMF Ω) (π : Ω → B) (ψ : Ω → ℝ≥0∞) :
    mean L ψ = mean (L.map π) fun b => mean (given L (π · = b)) ψ := by
  simp only [mean, map_apply_eq] 
  refine .trans ?_ (tsum_congr fun b => mul_mean_given L (π · = b) ψ).symm
  simp only [mean]; rw [ENNReal.tsum_comm]
  refine tsum_congr fun ω => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (π ω) fun b h => if_neg h.symm, if_pos rfl]
/-- If two joint laws of a pair agree, the mixture of the first given the first part is the second's law given it. -/
theorem given_mix {Ω B Y : Type} {L : PMF Ω} {π : Ω → B} {L₀ : PMF B} {f : Ω → PMF Y} {f₀ : B → PMF Y}
    (e : L.bind (fun ω => (f ω).map (π ω, ·)) = L₀.bind fun b => (f₀ b).map (b, ·)) :
    L.map π = L₀ ∧ ∀ b ∈ L₀.support, (given L (π · = b)).bind f = f₀ b := by
  have e₁ : L.map π = L₀ := ext_mean fun φ => by simpa using congrArg (mean · fun c : B × Y => φ c.1) e
  refine ⟨e₁, fun b hb => ext_mean fun φ => (ENNReal.mul_right_inj hb (PMF.apply_ne_top L₀ b)).1 ?_⟩
  have := congrArg (mean · fun c : B × Y => if c.1 = b then φ c.2 else 0) e
  simp only [mean_bind, mean_map] at this ⊢
  conv_lhs => rw [← e₁, map_apply_eq, mul_mean_given]
  refine .trans (mean_congr _ fun ω _ => by split_ifs <;> simp) (this.trans ?_)
  rw [mean, tsum_eq_single b fun b' h => by simp [h]]; simp
end Vrf.Math
