import Mathlib
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Finset Polynomial
namespace LocalChallengeSteps
set_option linter.deprecated false

/-! ## Zero bit -/
section Zero
variable {B E : Type*} [Field B] [Field E] [Algebra B E]

theorem indep {y : E} (hy : ∀ b : B, algebraMap B E b ≠ y) {a b : B}
    (h : algebraMap B E a + y * algebraMap B E b = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    apply hy (-a / b)
    have : algebraMap B E b ≠ 0 := (_root_.map_ne_zero _).mpr hb
    rw [map_div₀, map_neg, div_eq_iff this]
    linear_combination -h
  subst hb
  simp at h
  exact ⟨h, rfl⟩

/-- y a root of Y^2+Y+c, which has no root in B, lies outside B. -/
theorem y_outside {y : E} {c : B} (hy : y^2 + y + algebraMap B E c = 0)
    (hc : ∀ b : B, b^2 + b + c ≠ 0) : ∀ b : B, algebraMap B E b ≠ y := by
  intro b hb
  apply hc b
  apply (algebraMap B E).injective
  simp [hb, hy]

/-- Zero bit, any field B, any extension E, y outside B, z a bit. -/
theorem zero_bit {y : E} (hy : ∀ b : B, algebraMap B E b ≠ y) (s t z : B) (hz : z = 0 ∨ z = 1) :
    (algebraMap B E s + algebraMap B E z) *
      (algebraMap B E t + algebraMap B E z + y * algebraMap B E z) = 1 + y * algebraMap B E z
    ↔ t = s⁻¹ ∧ (z = 1 ↔ s = 0) := by
  constructor
  · intro h
    have := indep hy (a := (s+z)*(t+z) - 1) (b := z*(s+z) - z) (by
      simp only [map_sub, map_mul, map_add, map_one]; linear_combination h)
    obtain ⟨h1, h2⟩ := this
    rcases hz with rfl | rfl
    · have h3 : s * t = 1 := by linear_combination h1
      have hs : s ≠ 0 := left_ne_zero_of_mul_eq_one h3
      exact ⟨(inv_eq_of_mul_eq_one_right h3).symm, by simp [hs]⟩
    · have hs : s = 0 := by linear_combination h2
      subst hs
      refine ⟨?_, by simp⟩
      rw [inv_zero]; linear_combination h1
  · rintro ⟨rfl, h⟩
    rcases hz with rfl | rfl
    · have hs : s ≠ 0 := fun hs => zero_ne_one (h.mpr hs)
      have : algebraMap B E s ≠ 0 := (_root_.map_ne_zero _).mpr hs
      simp [this]
    · have := h.mp rfl
      subst this
      simp

theorem inv_eq_pow254 [Fintype B] (hB : Fintype.card B = 256) (s : B) : s⁻¹ = s ^ 254 := by
  by_cases hs : s = 0
  · simp [hs]
  · have := FiniteField.pow_card_sub_one_eq_one s hs
    rw [hB] at this
    apply inv_eq_of_mul_eq_one_right
    rw [← this]; ring

theorem zero_bit_256 [Fintype B] (hB : Fintype.card B = 256) {y : E} {c : B}
    (hy : y^2 + y + algebraMap B E c = 0) (hc : ∀ b : B, b^2 + b + c ≠ 0)
    (s t z : B) (hz : z = 0 ∨ z = 1) :
    (algebraMap B E s + algebraMap B E z) *
      (algebraMap B E t + algebraMap B E z + y * algebraMap B E z) = 1 + y * algebraMap B E z
    ↔ t = s ^ 254 ∧ (z = 1 ↔ s = 0) := by
  rw [zero_bit (y_outside hy hc) s t z hz, inv_eq_pow254 hB]

/-- The hypothesis that z is a bit is needed: z = 1 - s, t = s passes for every s. -/
theorem zero_bit_needs_bit (y s : E) :
    (s + (1 - s)) * (s + (1 - s) + y * (1 - s)) = 1 + y * (1 - s) := by ring

end Zero

/-! ## Root count through an injective challenge map -/
theorem inj_roots {K α : Type*} [Field K] (S : Finset α) (D : α → K) (hD : Set.InjOn D S)
    (g : K[X]) (hg : g ≠ 0) (d : ℕ) (hd : g.natDegree ≤ d) (hS : ∀ a ∈ S, g.eval (D a) = 0) :
    S.card ≤ d := by
  classical
  calc S.card = (S.image D).card := (Finset.card_image_of_injOn hD).symm
    _ ≤ g.roots.toFinset.card := by
        apply card_le_card
        intro x hx
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        simp [hg, hS a ha]
    _ ≤ g.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := card_roots' g
    _ ≤ d := hd

/-- Last coin of one group: nonzero hashed error e, any c0, c1 fixed before D. -/
theorem last_coin_two {K α : Type*} [Field K] (S : Finset α) (D : α → K) (hD : Set.InjOn D S)
    (e c1 c0 : K) (he : e ≠ 0) (hS : ∀ a ∈ S, e * D a ^ 2 + c1 * D a + c0 = 0) : S.card ≤ 2 := by
  refine inj_roots S D hD (C e * X^2 + C c1 * X + C c0) ?_ 2 natDegree_quadratic_le ?_
  · intro h
    have := natDegree_quadratic (a := e) (b := c1) (c := c0) he
    rw [h] at this; simp at this
  · intro a ha; simpa using hS a ha

/-- Y^2+Y+x^5 has no root in GF(256) when x is a root of the AES polynomial (trace of x^5 is 1). -/
theorem aes_no_root {B : Type*} [Field B] [Fintype B] (hB : Fintype.card B = 256) (x : B)
    (hx : x^8 + x^4 + x^3 + x + 1 = 0) : ∀ b : B, b^2 + b + x^5 ≠ 0 := by
  intro b hb
  have h2 : (2:B) = 0 := by
    have h := FiniteField.cast_card_eq_zero B
    rw [hB] at h
    have : (2:B)^8 = 0 := by rw [← h]; norm_num
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have sq : ∀ u v p : B, u + v = p → u^2 + v^2 = p^2 := by
    intro u v p h; rw [← h]; linear_combination (-(u*v)) * h2
  have e0 : b^2 + b^1 = ((1)*x^5) := by linear_combination hb - x^5 * h2
  have e1 : b^4 + b^2 = ((1)*x^2+(1)*x^3+(1)*x^5+(1)*x^6) := by
    have := sq _ _ _ e0
    rw [← pow_mul, ← pow_mul] at this
    rw [this]; linear_combination ((1)*x^2) * hx + ((-1)*x^2+(-1)*x^3+(-1)*x^5+(-1)*x^6) * h2
  have e2 : b^8 + b^4 = ((1)*x^0+(1)*x^1+(1)*x^2+(1)*x^4+(1)*x^7) := by
    have := sq _ _ _ e1
    rw [← pow_mul, ← pow_mul] at this
    rw [this]; linear_combination ((1)*x^0+(1)*x^2+(1)*x^4) * hx + ((-1)*x^0+(-1)*x^1+(-1)*x^2+(-1)*x^3+(-1)*x^4+(1)*x^8+(1)*x^9+(1)*x^11) * h2
  have e3 : b^16 + b^8 = ((1)*x^2+(1)*x^4+(1)*x^7) := by
    have := sq _ _ _ e2
    rw [← pow_mul, ← pow_mul] at this
    rw [this]; linear_combination ((1)*x^0+(1)*x^1+(1)*x^2+(1)*x^6) * hx + ((1)*x^8+(-1)*x^10+(1)*x^11) * h2
  have e4 : b^32 + b^16 = ((1)*x^0+(1)*x^4+(1)*x^7) := by
    have := sq _ _ _ e3
    rw [← pow_mul, ← pow_mul] at this
    rw [this]; linear_combination ((1)*x^0+(1)*x^1+(1)*x^2+(1)*x^6) * hx + ((-1)*x^0+(-1)*x^1+(-1)*x^2+(-1)*x^3+(-1)*x^4+(-1)*x^5+(-1)*x^7+(-1)*x^10+(1)*x^11) * h2
  have e5 : b^64 + b^32 = ((1)*x^7) := by
    have := sq _ _ _ e4
    rw [← pow_mul, ← pow_mul] at this
    rw [this]; linear_combination ((1)*x^0+(1)*x^1+(1)*x^2+(1)*x^6) * hx + ((-1)*x^1+(-1)*x^2+(-1)*x^3+(-1)*x^5+(-1)*x^6+(-1)*x^9+(-1)*x^10+(1)*x^11) * h2
  have e6 : b^128 + b^64 = ((1)*x^1+(1)*x^3+(1)*x^4+(1)*x^7) := by
    have := sq _ _ _ e5
    rw [← pow_mul, ← pow_mul] at this
    rw [this]; linear_combination ((1)*x^1+(1)*x^2+(1)*x^6) * hx + ((-1)*x^1+(-1)*x^2+(-1)*x^3+(-1)*x^4+(-1)*x^5+(-1)*x^6+(-1)*x^7+(-1)*x^9+(-1)*x^10) * h2
  have e7 : b^256 + b^128 = ((1)*x^0+(1)*x^2+(1)*x^6+(1)*x^7) := by
    have := sq _ _ _ e6
    rw [← pow_mul, ← pow_mul] at this
    rw [this]; linear_combination ((1)*x^0+(1)*x^1+(1)*x^2+(1)*x^6) * hx + ((-1)*x^0+(-1)*x^1+(-1)*x^2+(-1)*x^3+(-1)*x^6+(1)*x^8+(-1)*x^9+(1)*x^11) * h2
  have hc := FiniteField.pow_card b
  rw [hB] at hc
  rw [hc] at e7
  have : (1:B) = 0 := by
    linear_combination -(e0+e1+e2+e3+e4+e5+e6+e7) + (b+b^2+b^4+b^8+b^16+b^32+b^64+b^128 - ((1)*x^0+(1)*x^1+(2)*x^2+(1)*x^3+(2)*x^4+(1)*x^5+(1)*x^6+(3)*x^7)) * h2
  exact one_ne_zero this

/-- The zero bit over GF(256), with y a root of Y^2+Y+x^5 and x a root of the AES polynomial. -/
theorem zero_bit_aes_field {B E : Type*} [Field B] [Field E] [Algebra B E] [Fintype B]
    (hB : Fintype.card B = 256) (x : B) (hx : x^8 + x^4 + x^3 + x + 1 = 0) (y : E)
    (hy : y^2 + y + algebraMap B E (x^5) = 0) (s t z : B) (hz : z = 0 ∨ z = 1) :
    (algebraMap B E s + algebraMap B E z) *
      (algebraMap B E t + algebraMap B E z + y * algebraMap B E z) = 1 + y * algebraMap B E z
    ↔ t = s ^ 254 ∧ (z = 1 ↔ s = 0) :=
  zero_bit_256 hB hy (aes_no_root hB x hx) s t z hz

/-! ## Linear hash with keys from an injective family -/
open Classical in
theorem lin_hash {K κ ρ : Type*} [Field K] [Fintype κ] [Fintype ρ] (g : κ → K)
    (hg : Function.Injective g) (mu : K) (row : ρ → K) (h : mu ≠ 0 ∨ row ≠ 0) :
    (univ.filter fun k : ρ → κ => mu + ∑ r, g (k r) * row r = 0).card * Fintype.card κ
      ≤ Fintype.card (ρ → κ) := by
  by_cases hr : row = 0
  · have hmu : mu ≠ 0 := h.resolve_right (not_not.mpr hr)
    simp [hr, hmu]
  obtain ⟨r0, hr0⟩ := Function.ne_iff.mp hr
  rw [← card_univ (α := κ), ← card_product, ← card_univ]
  apply card_le_card_of_injOn (fun p => Function.update p.1 r0 p.2) (fun _ _ => by simp)
  rintro ⟨k, a⟩ hk ⟨k', a'⟩ hk' e
  simp only [coe_product, Set.mem_prod, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hk hk'
  have ha : a = a' := by simpa using congrFun e r0
  have ho : ∀ r, r ≠ r0 → k r = k' r := fun r hr => by
    simpa [Function.update_of_ne hr] using congrFun e r
  have h1 := hk.1
  have h2 := hk'.1
  rw [← add_sum_erase _ _ (mem_univ r0)] at h1 h2
  have h3 : ∑ r ∈ univ.erase r0, g (k r) * row r = ∑ r ∈ univ.erase r0, g (k' r) * row r :=
    sum_congr rfl fun r hr => by rw [ho r (ne_of_mem_erase hr)]
  have h4 : g (k r0) = g (k' r0) := mul_right_cancel₀ hr0 (by linear_combination h1 - h2 - h3)
  refine Prod.ext (funext fun r => ?_) ha
  by_cases hr : r = r0
  · subst hr; exact hg h4
  · exact ho r hr

/-! ## Local challenges -/
section Local
open Classical

/-- fraction of a finite coin space -/
noncomputable def frac {α : Type} [Fintype α] (p : α → Prop) : ℝ :=
  ((univ.filter p).card : ℝ) / Fintype.card α

theorem frac_nonneg {α : Type} [Fintype α] (p : α → Prop) : 0 ≤ frac p := by
  unfold frac; positivity

theorem frac_pi {ι : Type} [Fintype ι] {L : ι → Type} [∀ g, Fintype (L g)] (p : ∀ g, L g → Prop) :
    frac (fun l : (∀ g, L g) => ∀ g, p g (l g)) = ∏ g, frac (p g) := by
  unfold frac
  rw [prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod, Fintype.card_pi, ← Fintype.card_piFinset]
  congr 3
  ext l; simp

/-- A public-coin protocol on a fixed instance, with round-by-round knowledge soundness data.
S: transcript prefixes; an inner move is a message m and a coin in C m; the last move is a
message in ML, a coin in L and an answer in A. -/
structure RBR {W : Type} (Rel : W → Prop) where
  S : Type
  M : Type
  C : M → Type
  ML : Type
  L : Type
  A : Type
  [fC : ∀ m, Fintype (C m)]
  [fL : Fintype L]
  init : S
  allowed : S → M → Prop
  step : S → (m : M) → C m → S
  ready : S → Prop
  accept : S → ML → L → A → Prop
  doomed : S → Prop
  doomedL : S → ML → L → Prop
  err : S → M → ℝ
  errL : ℝ
  ext : S → M → W
  extL : S → ML → W
  h0 : doomed init
  hin : ∀ s m, doomed s → allowed s m → err s m < frac (fun c => ¬ doomed (step s m c)) →
    Rel (ext s m)
  hlast : ∀ s m, doomed s → ready s → errL < frac (fun l => ¬ doomedL s m l) → Rel (extL s m)
  hfin : ∀ s m l a, doomedL s m l → ¬ accept s m l a

attribute [instance] RBR.fC RBR.fL

/-- Copies P g move one at a time in their inner rounds (any schedule sched), all last
coins are drawn at once, acceptance needs every copy. State: AND before the last coin, OR after.
The last extractor tries every copy and keeps a valid witness. -/
noncomputable def compose {W ι : Type} [Fintype ι] [Inhabited ι] {Rel : W → Prop}
    (P : ι → RBR Rel) (sched : (∀ g, (P g).S) → ι → Prop) : RBR Rel where
  S := ∀ g, (P g).S
  M := Σ g, (P g).M
  C := fun m => (P m.1).C m.2
  ML := ∀ g, (P g).ML
  L := ∀ g, (P g).L
  A := ∀ g, (P g).A
  init := fun g => (P g).init
  allowed := fun s m => sched s m.1 ∧ (P m.1).allowed (s m.1) m.2
  step := fun s m c => Function.update s m.1 ((P m.1).step (s m.1) m.2 c)
  ready := fun s => ∀ g, (P g).ready (s g)
  accept := fun s m l a => ∀ g, (P g).accept (s g) (m g) (l g) (a g)
  doomed := fun s => ∀ g, (P g).doomed (s g)
  doomedL := fun s m l => ∃ g, (P g).doomedL (s g) (m g) (l g)
  err := fun s m => (P m.1).err (s m.1) m.2
  errL := ∏ g, (P g).errL
  ext := fun s m => (P m.1).ext (s m.1) m.2
  extL := fun s m =>
    if h : ∃ g, Rel ((P g).extL (s g) (m g)) then (P h.choose).extL (s h.choose) (m h.choose)
    else (P default).extL (s default) (m default)
  h0 := fun g => (P g).h0
  hin := by
    rintro s ⟨g, m⟩ hd ⟨-, ha⟩ h
    apply (P g).hin (s g) m (hd g) ha
    refine h.trans_le (le_of_eq ?_)
    congr 1
    funext c
    apply propext
    apply not_congr
    constructor
    · intro H; simpa using H g
    · intro H g'
      by_cases hg : g' = g
      · subst hg; simpa using H
      · simpa [Function.update_of_ne hg] using hd g'
  hlast := by
    intro s m hd hr h
    have hex : ∃ g, Rel ((P g).extL (s g) (m g)) := by
      by_contra hn
      have hle : ∀ g, frac (fun l => ¬ (P g).doomedL (s g) (m g) l) ≤ (P g).errL := fun g =>
        not_lt.mp fun hlt => hn ⟨g, (P g).hlast _ _ (hd g) (hr g) hlt⟩
      have := frac_pi (fun g l => ¬ (P g).doomedL (s g) (m g) l)
      simp only [not_exists] at h
      refine absurd h (not_lt.mpr ?_)
      refine (le_of_eq this).trans ?_
      exact prod_le_prod₀ (fun g _ => frac_nonneg _) (fun g _ => hle g)
    rw [dif_pos hex]
    exact hex.choose_spec
  hfin := by
    rintro s m l a ⟨g, hg⟩ h
    exact (P g).hfin _ _ _ _ hg (h g)

/-- The schedule and errors used: G+1 equal copies, copy g moves after all earlier are ready. -/
noncomputable def seq {W : Type} {Rel : W → Prop} (P : RBR Rel) (G : ℕ) : RBR Rel :=
  compose (fun _ : Fin (G+1) => P) (fun s g => ∀ h, h < g → P.ready (s h))

theorem local_challenge_errors {W : Type} {Rel : W → Prop} (P : RBR Rel) (G : ℕ) :
    (seq P G).errL = P.errL ^ (G+1) ∧ ∀ s m, (seq P G).err s m = P.err (s m.1) m.2 := by
  refine ⟨?_, fun _ _ => rfl⟩
  show ∏ _g : Fin (G+1), P.errL = _
  simp

/-- State-restoring prover: each query names a known prefix and gets a fresh coin. -/
inductive Adv {W : Type} {Rel : W → Prop} (P : RBR Rel) : Type
  | stop : Adv P
  | move (s : P.S) (m : P.M) (k : P.C m → Adv P) : Adv P
  | last (s : P.S) (m : P.ML) (a : P.L → P.A) (k : P.L → Adv P) : Adv P

noncomputable def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ := (∑ x, f x) / Fintype.card α

/-- Probability of reaching acceptance before any query hands the extractor a witness. -/
noncomputable def win {W : Type} {Rel : W → Prop} {P : RBR Rel} : Adv P → Set P.S → ℝ
  | .stop, _ => 0
  | .move s m k, K => if s ∈ K ∧ P.allowed s m ∧ ¬ Rel (P.ext s m) then
      avg fun c => win (k c) (insert (P.step s m c) K) else 0
  | .last s m a k, K => if s ∈ K ∧ P.ready s ∧ ¬ Rel (P.extL s m) then
      avg fun l => if P.accept s m l (a l) then 1 else win (k l) K else 0

/-- at most qi inner and ql last queries on every branch -/
def Bd {W : Type} {Rel : W → Prop} {P : RBR Rel} : Adv P → ℕ → ℕ → Prop
  | .stop, _, _ => True
  | .move _ _ k, qi, ql => 0 < qi ∧ ∀ c, Bd (k c) (qi - 1) ql
  | .last _ _ _ k, qi, ql => 0 < ql ∧ ∀ l, Bd (k l) qi (ql - 1)

theorem avg_le {α : Type} [Fintype α] (f : α → ℝ) (p : α → Prop) (b : ℝ) (hb : 0 ≤ b)
    (h1 : ∀ x, p x → f x ≤ 1) (h2 : ∀ x, ¬ p x → f x ≤ b) : avg f ≤ frac p + b := by
  unfold avg frac
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · simp [h, hb]
  have hc : (0:ℝ) < Fintype.card α := by exact_mod_cast h
  rw [div_le_iff₀ hc, add_mul, div_mul_cancel₀ _ hc.ne']
  calc ∑ x, f x ≤ ∑ x, ((if p x then 1 else 0) + b) := by
        refine sum_le_sum fun x _ => ?_
        by_cases hp : p x
        · have := h1 x hp; simp [hp]; linarith
        · simpa [hp] using h2 x hp
    _ = _ := by rw [sum_add_distrib]; simp [mul_comm]

theorem win_le_one {W : Type} {Rel : W → Prop} {P : RBR Rel} (T : Adv P) :
    ∀ K, win T K ≤ 1 := by
  have key : ∀ {α : Type} [Fintype α] (f : α → ℝ), (∀ x, f x ≤ 1) → avg f ≤ 1 := by
    intro α _ f hf
    have := avg_le f (fun _ => False) 1 zero_le_one (by simp) (fun x _ => hf x)
    simpa [frac] using this
  induction T with
  | stop => intro K; simp [win]
  | move s m k ih =>
    intro K; unfold win; split_ifs
    · exact key _ fun c => ih c _
    · simp
  | last s m a k ih =>
    intro K; unfold win; split_ifs
    · refine key _ fun l => ?_
      split_ifs
      · simp
      · exact ih l _
    · simp

theorem sr_bound {W : Type} {Rel : W → Prop} {P : RBR Rel} (e : ℝ) (he0 : 0 ≤ e)
    (hL : 0 ≤ P.errL) (he : ∀ s m, P.allowed s m → P.err s m ≤ e) (T : Adv P) :
    ∀ K qi ql, (∀ s ∈ K, P.doomed s) → Bd T qi ql → win T K ≤ qi * e + ql * P.errL := by
  induction T with
  | stop => intro K qi ql _ _; simp only [win]; positivity
  | move s m k ih =>
    rintro K qi ql hK ⟨hq, hb⟩
    obtain ⟨q, rfl⟩ : ∃ q, qi = q + 1 := ⟨qi - 1, by omega⟩
    unfold win; split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := h
      have hf : frac (fun c => ¬ P.doomed (P.step s m c)) ≤ e :=
        (not_lt.mp fun hlt => h3 (P.hin s m (hK s h1) h2 hlt)).trans (he s m h2)
      have := avg_le (fun c => win (k c) (insert (P.step s m c) K))
        (fun c => ¬ P.doomed (P.step s m c)) (q * e + ql * P.errL) (by positivity)
        (fun c _ => win_le_one _ _) (fun c hc => ih c _ q ql (by
          rintro s' (rfl | hs')
          · exact not_not.mp hc
          · exact hK _ hs') (hb c))
      push_cast; linarith
    · positivity
  | last s m a k ih =>
    rintro K qi ql hK ⟨hq, hb⟩
    obtain ⟨q, rfl⟩ : ∃ q, ql = q + 1 := ⟨ql - 1, by omega⟩
    unfold win; split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := h
      have hf : frac (fun l => ¬ P.doomedL s m l) ≤ P.errL :=
        not_lt.mp fun hlt => h3 (P.hlast s m (hK s h1) h2 hlt)
      have := avg_le (fun l => if P.accept s m l (a l) then 1 else win (k l) K)
        (fun l => ¬ P.doomedL s m l) (qi * e + q * P.errL) (by positivity)
        (fun l _ => by
          split_ifs
          · simp
          · exact win_le_one _ _) (fun l hl => by
          rw [if_neg (P.hfin s m l _ (not_not.mp hl))]
          exact ih l K qi q hK (hb l))
      push_cast; linarith
    · positivity

/-- Local-challenge error bound: qi * e + ql * prod_g e_r,g for any schedule. -/
theorem local_challenge_bound {W ι : Type} [Fintype ι] [Inhabited ι] {Rel : W → Prop}
    (P : ι → RBR Rel) (sched : (∀ g, (P g).S) → ι → Prop) (e : ℝ) (he0 : 0 ≤ e)
    (hL : ∀ g, 0 ≤ (P g).errL) (he : ∀ g s m, (P g).allowed s m → (P g).err s m ≤ e)
    (T : Adv (compose P sched)) (qi ql : ℕ) (hT : Bd T qi ql) :
    win T {(compose P sched).init} ≤ qi * e + ql * ∏ g, (P g).errL :=
  sr_bound (P := compose P sched) e he0 (prod_nonneg fun g _ => hL g)
    (fun s m h => he m.1 _ _ h.2) T _ qi ql
    (by rintro s rfl; exact (compose P sched).h0) hT
/-- An instance with no witness: the prover names a value, and wins if the last challenge equals it. -/
noncomputable def guess (n : ℕ) : RBR (W := Unit) (fun _ => False) where
  S := Unit
  M := Empty
  C := fun _ => Unit
  ML := Fin (n+1)
  L := Fin (n+1)
  A := Unit
  init := ()
  allowed := fun _ _ => False
  step := fun _ _ _ => ()
  ready := fun _ => True
  accept := fun _ m l _ => l = m
  doomed := fun _ => True
  doomedL := fun _ m l => l ≠ m
  err := fun _ _ => 0
  errL := 1 / (n+1)
  ext := fun _ _ => ()
  extL := fun _ _ => ()
  h0 := trivial
  hin := fun _ m => m.elim
  hlast := by
    intro _ m _ _ h
    simp [frac, Finset.filter_eq'] at h
  hfin := fun _ _ _ _ h => h

/-- The product of the last errors is attained: one query against G+1 copies wins with exactly that probability. -/
theorem product_attained (n G : ℕ) :
    win (P := seq (guess n) G) (.last (fun _ => ()) (fun _ => (0 : Fin (n+1))) (fun _ _ => ()) fun _ => .stop)
      {(seq (guess n) G).init} = (seq (guess n) G).errL := by
  rw [(local_challenge_errors (guess n) G).1]
  refine (if_pos ⟨rfl, fun _ => trivial, not_false⟩).trans ?_
  have e : ∀ l : Fin (G+1) → Fin (n+1), (∀ g, l g = 0) ↔ l = 0 := fun l => funext_iff.symm
  have s : (∑ l : Fin (G+1) → Fin (n+1), if l = 0 then (1:ℝ) else 0)
      / Fintype.card (Fin (G+1) → Fin (n+1)) = (1 / ((n:ℝ)+1)) ^ (G+1) := by simp
  refine Eq.trans ?_ s
  unfold avg
  congr 1
  · refine Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun l _ => ?_
    by_cases h : l = (0 : Fin (G+1) → Fin (n+1))
    · exact (if_pos ((e l).2 h)).trans (if_pos h).symm
    · exact (if_neg (mt (e l).1 h)).trans (if_neg h).symm
  · congr; exact Subsingleton.elim _ _

theorem avg_pick (n : ℕ) (f : Fin (n+1) → ℝ) (a b : ℝ) (h0 : f 0 = a) (h1 : ∀ c, c ≠ 0 → f c = b) :
    avg f = 1 / (n+1) * a + (1 - 1 / (n+1)) * b := by
  unfold avg
  rw [Fin.sum_univ_succ, h0, sum_congr rfl fun c _ => h1 _ (Fin.succ_ne_zero c)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp; ring

theorem avg_one {α : Type} {i : Fintype α} [Nonempty α] (f : α → ℝ) (h : ∀ x, f x = 1) : avg f = 1 := by
  simp [avg, h]

/-- Asking for the last challenge again and again. -/
noncomputable def guessAgain (n : ℕ) : ℕ → Adv (guess n)
  | 0 => .stop
  | q + 1 => .last () (0 : Fin (n+1)) (fun _ => ()) fun _ => guessAgain n q

/-- Every last query counts: q of them win with probability 1 - (1 - e)^q. -/
theorem last_retries (n q : ℕ) :
    Bd (guessAgain n q) 0 q ∧ win (guessAgain n q) {()} = 1 - (1 - 1 / ((n:ℝ)+1)) ^ q := by
  induction q with
  | zero => simp [guessAgain, Bd, win]
  | succ q ih =>
    refine ⟨⟨q.succ_pos, fun _ => ih.1⟩, ?_⟩
    refine (if_pos ⟨rfl, trivial, not_false⟩).trans ?_
    refine (avg_pick n _ 1 _ (if_pos rfl) fun c hc => (if_neg hc).trans ih.2).trans ?_
    ring

/-- An instance with no witness and a weak inner round: the challenge 0 lets the prover through. -/
noncomputable def lucky (n : ℕ) : RBR (W := Unit) (fun _ => False) where
  S := Option Bool
  M := Unit
  C := fun _ => Fin (n+1)
  ML := Unit
  L := Unit
  A := Unit
  init := none
  allowed := fun s _ => s = none
  step := fun _ _ c => some (decide (c = 0))
  ready := fun s => s ≠ none
  accept := fun s _ _ _ => s = some true
  doomed := fun s => s ≠ some true
  doomedL := fun s _ _ => s ≠ some true
  err := fun _ _ => 1 / (n+1)
  errL := 0
  ext := fun _ _ => ()
  extL := fun _ _ => ()
  h0 := by simp
  hin := by
    intro _ _ _ _ h
    simp [frac, Finset.filter_eq'] at h
  hlast := by
    intro s _ hd _ h
    simp [frac, hd] at h
  hfin := fun _ _ _ _ h => h

variable {ι : Type} [Fintype ι] [Inhabited ι]

/-- Retry copy g from the state s up to k times, and go on with T once it is through. -/
noncomputable def retry (n : ℕ) (g : ι) (s : ι → Option Bool) (T : Adv (compose (fun _ : ι => lucky n) fun _ _ => True)) :
    ℕ → Adv (compose (fun _ : ι => lucky n) fun _ _ => True)
  | 0 => .stop
  | k + 1 => .move s ⟨g, ()⟩ fun c => if c = (0 : Fin (n+1)) then T else retry n g s T k

/-- One copy after another, q tries each. -/
noncomputable def oneByOne (n q : ℕ) : List ι → (ι → Option Bool) → Adv (compose (fun _ : ι => lucky n) fun _ _ => True)
  | [], s => .last s (fun _ => ()) (fun _ _ => ()) fun _ => .stop
  | g :: l, s => retry n g s (oneByOne n q l (Function.update s g (some true))) q

theorem Bd_mono {W : Type} {Rel : W → Prop} {P : RBR Rel} (T : Adv P) :
    ∀ a b c, Bd T a c → a ≤ b → Bd T b c := by
  induction T with
  | stop => intros; trivial
  | move s m k ih => exact fun a b c h hab => ⟨h.1.trans_le hab, fun x => ih x _ _ _ (h.2 x) (by omega)⟩
  | last s m a k ih => exact fun a b c h hab => ⟨h.1, fun x => ih x _ _ _ (h.2 x) hab⟩

theorem oneByOne_Bd (n q : ℕ) (l : List ι) (s : ι → Option Bool) : Bd (oneByOne n q l s) (l.length * q) 1 := by
  induction l generalizing s with
  | nil => exact ⟨one_pos, fun _ => trivial⟩
  | cons g l ih =>
    have : ∀ k, Bd (retry n g s (oneByOne n q l (Function.update s g (some true))) k) (l.length * q + k) 1 := by
      intro k
      induction k with
      | zero => trivial
      | succ k ihk =>
        refine ⟨by omega, fun c => ?_⟩
        dsimp only
        split_ifs
        · exact Bd_mono _ _ _ _ (ih _) (by omega)
        · exact ihk
    rw [List.length_cons, add_mul, one_mul]
    exact this q

theorem oneByOne_win (n q : ℕ) (l : List ι) (hl : l.Nodup) (s : ι → Option Bool) (h1 : ∀ g ∈ l, s g = none)
    (h2 : ∀ g ∉ l, s g = some true) (K : Set (ι → Option Bool)) (hK : s ∈ K) :
    win (oneByOne n q l s) K = (1 - (1 - 1 / ((n:ℝ)+1)) ^ q) ^ l.length := by
  induction l generalizing s K with
  | nil =>
    have hs : ∀ g, s g = some true := fun g => h2 g (by simp)
    refine (if_pos ⟨hK, fun g => by show s g ≠ none; simp [hs g], not_false⟩).trans ?_
    have : ∀ x : ι → Unit, (compose (fun _ : ι => lucky n) fun _ _ => True).accept s (fun _ => ()) x (fun _ => ()) := fun _ => hs
    exact avg_one (α := ι → Unit) _ fun x => if_pos (this x)
  | cons g l ih =>
    obtain ⟨hg, hl⟩ := List.nodup_cons.1 hl
    have key : ∀ k (K : Set (ι → Option Bool)), s ∈ K →
        win (retry n g s (oneByOne n q l (Function.update s g (some true))) k) K
          = (1 - (1 - 1 / ((n:ℝ)+1)) ^ k) * (1 - (1 - 1 / ((n:ℝ)+1)) ^ q) ^ l.length := by
      intro k
      induction k with
      | zero => intro K _; simp [retry, win]
      | succ k ihk =>
        intro K hK
        refine (if_pos ⟨hK, ⟨trivial, h1 g (by simp)⟩, not_false⟩).trans ?_
        refine (avg_pick n _ ((1 - (1 - 1 / ((n:ℝ)+1)) ^ q) ^ l.length)
          ((1 - (1 - 1 / ((n:ℝ)+1)) ^ k) * (1 - (1 - 1 / ((n:ℝ)+1)) ^ q) ^ l.length) ?_ fun c hc => ?_).trans ?_
        rotate_left
        · refine (congrArg (fun T => win T _) (if_neg hc)).trans ?_
          exact ihk _ (Set.mem_insert_of_mem _ hK)
        · ring
        · refine (congrArg (fun T => win T _) (if_pos rfl)).trans ?_
          refine ih hl _ (fun g' hg' => ?_) (fun g' hg' => ?_) _ (Set.mem_insert_iff.2 (.inl ?_))
          · rw [Function.update_of_ne (by rintro rfl; exact hg hg')]; exact h1 g' (by simp [hg'])
          · by_cases e : g' = g
            · subst e; simp
            · rw [Function.update_of_ne e]; exact h2 g' (by simp [e, hg'])
          · rfl
    rw [oneByOne, key q K hK, List.length_cons, pow_succ']

/-- The inner errors do not multiply: with q tries at each of G copies, so G q inner queries in all, a prover that returns
to earlier states wins with probability (1 - (1 - e)^q)^G. -/
theorem inner_errors_add (n q : ℕ) : ∃ T : Adv (compose (fun _ : ι => lucky n) fun _ _ => True),
    Bd T (Fintype.card ι * q) 1 ∧ win T {fun _ => none} = (1 - (1 - 1 / ((n:ℝ)+1)) ^ q) ^ Fintype.card ι := by
  refine ⟨oneByOne n q univ.toList fun _ => none, ?_, ?_⟩
  · simpa using oneByOne_Bd n q univ.toList fun _ => none
  · have := oneByOne_win n q (univ : Finset ι).toList (nodup_toList _) (fun _ => none) (fun _ _ => rfl) (by simp) {fun _ => none} rfl
    rw [length_toList, card_univ] at this
    exact this

/-- The last extractor of the composition returns the output of one copy's extractor. -/
theorem compose_extL {W : Type} {Rel : W → Prop} (P : ι → RBR Rel) (sched : (∀ g, (P g).S) → ι → Prop)
    (s : ∀ g, (P g).S) (m : ∀ g, (P g).ML) : ∃ g, (compose P sched).extL s m = (P g).extL (s g) (m g) := by
  simp only [compose]
  split_ifs
  all_goals exact ⟨_, rfl⟩

end Local

/-! ## The masks of one group -/
/-- (mu,m) -> (R, m + g R) with R = mu + f m is a bijection, although the second part reads R. -/
theorem mask_bij {G H : Type*} [AddCommGroup G] [AddCommGroup H] (f : H → G) (g : G → H) :
    Function.Bijective fun p : G × H => (p.1 + f p.2, p.2 + g (p.1 + f p.2)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun q => (q.1 - f (q.2 - g q.1), q.2 - g q.1), fun p => by simp, fun q => by simp⟩

#print axioms indep
#print axioms y_outside
#print axioms zero_bit
#print axioms inv_eq_pow254
#print axioms zero_bit_256
#print axioms zero_bit_needs_bit
#print axioms inj_roots
#print axioms last_coin_two
#print axioms aes_no_root
#print axioms zero_bit_aes_field
#print axioms lin_hash
#print axioms frac
#print axioms frac_nonneg
#print axioms frac_pi
#print axioms compose
#print axioms seq
#print axioms local_challenge_errors
#print axioms avg
#print axioms win
#print axioms avg_le
#print axioms win_le_one
#print axioms sr_bound
#print axioms local_challenge_bound
#print axioms product_attained
#print axioms mask_bij
#print axioms last_retries
#print axioms inner_errors_add
#print axioms compose_extL
end LocalChallengeSteps
