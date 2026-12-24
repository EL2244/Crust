import Vrf.Qrom.Proof.Normal.Aside
import Vrf.Qrom.Proof.Normal.Runs
/-! # Random oracles read through tables, with finitely many points drawn first -/
noncomputable section
namespace Vrf.Qrom.Normal.Cipher
open Classical Vrf.Core Function Vrf.Math MeasureTheory
open Common hiding right map_bind
open scoped ENNReal
variable {Q Q' Z Z' F Y α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
  {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)}

/-- Bounds at the tables that can occur hold for random oracles. -/
theorem fits_le {p p' : Prog Z V α} {φ : α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ g, Fits ν g → mean (fixed g p) φ ≤ mean (fixed g p') φ + c) :
    mean ((Env.random ν).law p) φ ≤ mean ((Env.random ν).law p') φ + c := by
  obtain ⟨Ω, m, π, one, val, hv, law⟩ := Quantum.Hiding.tables Z V ν
  have e (p : Prog Z V α) : mean ((Env.random ν).law p) φ = ∫⁻ g, mean (fixed (val g) p) φ ∂π := by
    rw [Env.law_random]; exact (law _ p φ).2
  have one : c = ∫⁻ _, c ∂π := by simp
  rw [e, e, one, ← lintegral_add_right _ measurable_const]
  exact lintegral_mono fun g => h _ (hv g)
theorem fits_eq {p p' : Prog Z V α} (h : ∀ g, Fits ν g → fixed g p = fixed g p') : (Env.random ν).law p = (Env.random ν).law p' :=
  ext_mean fun φ => le_antisymm (by simpa using fits_le (c := 0) fun g u => by simp [h g u])
    (by simpa using fits_le (c := 0) fun g u => by simp [h g u])
/-- Two families of laws as one. -/
def sides (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) : (c : Z ⊕ Z') → PMF (Two V V' c)
  | .inl z => ν z | .inr z => ν' z
/-- Oracles that are read from other oracles through a one-to-one map of points. -/
theorem read_through {e : Z → Z'} (m : (z : Z) → V' (e z) → V z) (he : Injective e) (hm : ∀ z, (ν' (e z)).map (m z) = ν z)
    {p : Prog Z V α} {p' : Prog Z' V' α} (h : ∀ g, fixed (fun z => m z (g (e z))) p = fixed g p') :
    (Env.random ν).law p = (Env.random ν').law p' := by
  rw [← random_rename _ m he hm]
  exact fits_eq fun g _ => (fixed_via g _ _ (fun z => rfl) p).trans (h g)
theorem random_unif [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y] (p : Prog F (fun _ => Y) α) :
    (Env.random fun _ => unif Y).law p = (unif (F → Y)).bind fun t => fixed t p := by
  obtain ⟨τ, e, -, law, -⟩ := randomTable F (fun _ => Y) fun _ => unif Y
  have : τ = unif (F → Y) := PMF.ext fun g => by
    rw [e]; simp only [unif_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
  rw [law, law_table, this]; rfl
/-- Uniform answers at finitely many points are drawn first. -/
theorem ahead [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y] {e : Z' → F ⊕ Z} (m : (z : Z') → Two (fun _ => Y) V (e z) → V' z)
    (he : Injective e) (hm : ∀ z, (sides (fun _ => unif Y) ν (e z)).map (m z) = ν' z) {p : Prog Z' V' α}
    {p' : (F → Y) → Prog Z V α} (h : ∀ t g, fixed (fun z => m z (Math.join t g (e z))) p = fixed g (p' t)) :
    (Env.random ν').law p = (unif (F → Y)).bind fun t => (Env.random ν).law (p' t) := by
  rw [← random_rename _ m he hm, ← random_aside (fun _ => unif Y) ν _ (fun _ => rfl) fun _ => rfl, random_unif]
  refine congrArg _ (funext fun t => ?_)
  rw [fixed_aside]
  exact fits_eq fun g _ => (Math.fixed_fill ..).trans ((fixed_via _ _ _ (fun z => rfl) p).trans (h t g))
theorem via_aside (f : (x : Q) → Prog Q' R' (R x)) (p : Prog _ (Two R V) α) :
    (aside ν p).via f = aside ν (p.via fun | .inl x => left (f x) | .inr z => right (call z)) := by
  rw [aside, aside, via_map, via_serve, serve_via]
  congr 2; funext c T
  rcases c with x | z
  · rw [serve_left, keeps, via_map, via_call]
  · have : (right (call z) : Prog _ (Two R' V) _) = call (Sum.inr z) := via_call ..
    simp only [this, serve_call, keeps]
    cases T z <;> rfl
/-- A drawn table beside random oracles, and private oracles above them. -/
theorem law_drawn {W : Type} (τ : PMF W) (tab : W → (x : Q) → R x) (p : Prog _ (Two R V) α) :
    (beside (table τ tab) (.random ν)).law p = τ.bind fun w => (Env.random ν).law (p.via (Math.fill (tab w))) := by
  simp only [Math.law_beside, law_table, fixed_aside]
theorem law_drawn_aside {W : Type} (τ : PMF W) (tab : W → (x : Q) → R x) (p : Prog _ (Two (Two R V) V') α) :
    ∃ f : W → Prog _ (Two V V') α, (∀ w g, fixed g (f w) =
      fixed (Math.join (Math.join (tab w) fun z => g (.inl z)) fun z => g (.inr z)) p) ∧
      (beside (table τ tab) (.random ν)).law (aside ν' p) = τ.bind fun w => (Env.random (sides ν ν')).law (f w) := by
  refine ⟨fun w => p.via fun | .inl x => left (Math.fill (tab w) x) | .inr z => right (call z), fun w g => ?_, ?_⟩
  · exact fixed_via _ _ _ (by rintro ((x | z) | z) <;> rfl) p
  · simp only [law_drawn, via_aside, random_aside ν ν' (sides ν ν') (fun _ => rfl) fun _ => rfl]
    congr 1; funext w; congr 2; funext c; rcases c with x | z <;> rfl
/-- A host that keeps its state is a table. -/
theorem fixed_still {g : (x : Q') → R' x} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {s : σ} {t : (x : Q) → R x}
    (e : ∀ x, fixed g (h x s) = .pure (t x, s)) (p : Prog Q R α) :
    fixed g (p.serve h s >>= fun r => pure r.1) = fixed t p := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg d.bind (funext ih)
  | ask x k ih =>
    rw [Prog.ask_eq, serve_seq, serve_call, LawfulMonad.bind_assoc, fixed_seq, e, PMF.pure_bind]; exact ih _

/-! ## Uniform draws -/
variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
/-- A map of pairs that undoes itself keeps uniform pairs. -/
theorem mean_flip (f : A × B → A × B) (hf : Involutive f) (φ : A → ℝ≥0∞) :
    mean (unif A) (fun a => mean (unif B) fun b => φ (f (a, b)).1) = mean (unif A) φ := by
  rw [← mean_unif_prod fun u => φ (f u).1]
  refine (mean_unif_equiv hf.toPerm fun u => φ u.1).trans ?_
  simp only [mean_unif_prod, mean_const]
theorem mean_point (a : A) : mean (unif A) (fun b => ind (b = a)) = (Fintype.card A : ℝ≥0∞)⁻¹ := by rw [mean_ind_eq, unif_apply]
/-- One value of a uniform table meets a value that does not read it. -/
theorem mean_meets [Fintype F] [DecidableEq F] (i : F) (v : (F → A) → A) (hv : ∀ t a, v (update t i a) = v t) :
    mean (unif (F → A)) (fun t => ind (t i = v t)) = (Fintype.card A : ℝ≥0∞)⁻¹ := by
  rw [← mean_flip (B := A) (fun u => (update u.1 i u.2, u.1 i)) (fun u => by simp)]
  simp only [update_self, hv, mean_point, mean_const]
/-- Values of a uniform table repeat, or meet one of two fixed values, rarely. -/
theorem mean_clash [Fintype F] [DecidableEq F] {a : Bool → A} (ha : a false ≠ a true) :
    mean (unif (F → A)) (fun t => ind (¬ Injective (Sum.elim a t))) ≤ (Fintype.card F + 2) ^ 2 / Fintype.card A := by
  let S : Finset (F × (Bool ⊕ F)) := Finset.univ.filter fun c => c.2 ≠ .inr c.1
  refine (mean_ind_mono _ (E' := fun t => ∃ c ∈ S, t c.1 = Sum.elim a t c.2) fun t _ n => ?_).trans
    ((mean_ind_exists_le ..).trans ?_)
  · obtain ⟨i, j, e, ne⟩ := not_injective_iff.1 n
    rcases i with i | i
    · rcases j with j | j
      · cases i <;> cases j <;> first | exact (ne rfl).elim | exact (ha e).elim | exact (ha e.symm).elim
      · exact ⟨(j, .inl i), by simp [S], e.symm⟩
    · exact ⟨(i, j), by simpa [S] using ne.symm, e⟩
  · have one (c) (hc : c ∈ S) := mean_meets c.1 (fun t => Sum.elim a t c.2) fun t v => by
      rcases c with ⟨i, j | j⟩
      · rfl
      · exact update_of_ne (β := fun _ => A) (fun e => by simp [S, show j = i from e] at hc) v t
    rw [Finset.sum_congr rfl one, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    have : S.card ≤ (Fintype.card F + 2) ^ 2 := (Finset.card_le_univ S).trans (by simp; nlinarith)
    exact_mod_cast this
/-- The uniform law holds most of the law that avoids a small set. -/
theorem avoid_share (S : Finset A) {ε : ℝ} (h : S.card / Fintype.card A ≤ ε) (v : A) :
    .ofReal (1 - ε) * Common.given (unif A) (· ∉ S) v ≤ unif A v := by
  have m : .ofReal (1 - ε) ≤ (unif A).toOuterMeasure {x | x ∉ S} := by
    have := mean_ind_add_not (unif A) (· ∈ S)
    have b := mean_unif_set (S : Set A) S.card (by simp)
    rw [← mean_ind, ENNReal.ofReal_sub _ (le_trans (by positivity) h), ENNReal.ofReal_one, tsub_le_iff_left, ← this]
    refine add_le_add (b.trans (le_trans ?_ (ENNReal.ofReal_le_ofReal h))) le_rfl
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]; simp
  refine (mul_le_mul' le_rfl (ratioLe_given_of_le m v)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left' (ENNReal.mul_inv_le_one _)
theorem avoids {S : Finset A} (h : S.card < Fintype.card A) {v : A} (hv : v ∈ (Common.given (unif A) (· ∉ S)).support) : v ∉ S := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
    by_contra n; push Not at n; rw [Finset.eq_univ_of_forall n, Finset.card_univ] at h; exact lt_irrefl _ h
  exact given_passes (test := (· ∉ S)) (event_ne_zero_iff.2 ⟨x, hx, by simp⟩) hv
end Vrf.Qrom.Normal.Cipher
