import RedrawFloors.LateRedrawForger
import RedrawFloors.LevelFloorStatements
/-!
Checks on the model.
(1) A scheme meets every hypothesis of Theorem 8.
(2) The game is not trivially won, and the hypotheses on |M| and on key generation are needed.
(3) The lazily sampled game (a table with Query and Sample) has the same value.
-/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors

variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

/-! ## Tables -/

/-- Fill the empty cells of the table c from f. -/
def fill (c : X → Option Y) (f : X → Y) : X → Y := fun x => (c x).getD (f x)

lemma fill_update (c : X → Option Y) (f : X → Y) (x : X) (y : Y) :
    Function.update (fill c f) x y = fill (Function.update c x (some y)) f := by
  funext z; by_cases h : z = x
  · subst h; simp [fill]
  · simp [fill, h]

lemma fill_some {c : X → Option Y} {x : X} {y : Y} (h : c x = some y) (f : X → Y) :
    fill c f x = y := by simp [fill, h]

lemma fill_none (μ : X → Law Y) {c : X → Option Y} {x : X} (h : c x = none)
    (F : Y → (X → Y) → ℝ) :
    ((Law.pi μ).E fun f => F (fill c f x) (fill c f)) =
      (μ x).E fun y => (Law.pi μ).E fun f => F y (fill (Function.update c x (some y)) f) := by
  rw [pi_update μ x]
  congr 1; funext y; congr 1; funext f
  have : fill c (Function.update f x y) = fill (Function.update c x (some y)) f := by
    funext z; by_cases hz : z = x
    · subst hz; simp [fill, h]
    · simp [fill, hz]
  rw [this, fill_some (c := Function.update c x (some y)) (x := x) (y := y) (by simp)]

lemma unif_ind {Ω : Type} [Fintype Ω] [Nonempty Ω] (a : Ω) :
    (Law.unif Ω).E (fun z => ind (z = a)) = 1 / Fintype.card Ω := by
  simp [Law.E, Law.unif, ind]

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

lemma winLate_le_one (pk : PK) (sg : List M) (a : Late X Y M S) :
    ∀ f, sc.winLate pk sg a f ≤ 1 := by
  induction a with
  | giveup => intro f; exact zero_le_one
  | out m s => intro f; exact ind_le_one _
  | query x k ih => intro f; exact ih _ _
  | sample x k ih => intro f; exact Law.E_le _ fun y => ih _ _
  | coin Ω L k ih => intro f; exact Law.E_le _ fun y => ih _ _

lemma winLate_zero (pk : PK) {sg : List M} (h : ∀ m, m ∈ sg) (a : Late X Y M S) :
    ∀ f, sc.winLate pk sg a f = 0 := by
  induction a with
  | giveup => intro f; rfl
  | out m s => intro f; exact ind_neg fun H => H.1 (h m)
  | query x k ih => intro f; exact ih _ _
  | sample x k ih => intro f; simp [winLate, ih]
  | coin Ω L k ih => intro f; simp [winLate, ih]

lemma winEarly_zero (sk : SK) (pk : PK) (f : X → Y) (a : Early X Y M S) :
    ∀ sg : List M, (∀ m, m ∈ sg) → sc.winEarly sk pk f a sg = 0 := by
  induction a with
  | late a => intro sg h; exact sc.winLate_zero pk h a f
  | query x k ih => intro sg h; exact ih _ _ h
  | sign m k ih =>
      intro sg h
      have : ∀ s, sc.winEarly sk pk f (k s) (m :: sg) = 0 :=
        fun s => ih s _ fun m' => List.mem_cons_of_mem _ (h m')
      simp [winEarly, this]
  | coin Ω L k ih => intro sg h; simp [winEarly, ih _ sg h]
end Scheme

/-- Give up at the first signing call. -/
def Early.noSign : Early X Y M S → Late X Y M S
  | .late a => a
  | .query x k => .query x fun y => (k y).noSign
  | .sign _ _ => .giveup
  | @Early.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).noSign

lemma Early.noSign_calls (a : Early X Y M S) : ∀ N T, a.Calls N T → a.noSign.Calls T := by
  induction a with
  | late a => intro N T h; exact h
  | query x k ih => intro N T h; exact ⟨h.1, fun y => ih y _ _ (h.2 y)⟩
  | sign m k ih => intro N T h; trivial
  | coin Ω L k ih => intro N T h ω; exact ih ω _ _ (h ω)

lemma Scheme.winEarly_unit (sc : Scheme X Y Unit R0 R SK PK S) (sk : SK) (pk : PK) (f : X → Y)
    (a : Early X Y Unit S) : sc.winEarly sk pk f a [] = sc.winLate pk [] a.noSign f := by
  induction a with
  | late a => rfl
  | query x k ih => exact ih _
  | sign m k ih =>
      have : ∀ s, sc.winEarly sk pk f (k s) [m] = 0 :=
        fun s => sc.winEarly_zero sk pk f _ _ fun m' => by simp
      simp [Scheme.winEarly, Early.noSign, Scheme.winLate, this]
  | coin Ω L k ih => simp [Scheme.winEarly, Early.noSign, Scheme.winLate, ih]

/-! ## The scheme: sk a uniform cell, pk its value, the signature is sk -/

def ow (X Y M : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    Scheme X Y M X Unit X Y X where
  μ _ := Law.unif Y
  coin0 := Law.unif X
  coin := Law.unif Unit
  Gen z := .ask z fun y => .ret (z, y)
  Sign z _ _ := .ret z
  Ver y _ s := .ask s fun y' => .ret (decide (y' = y))

variable [Nonempty X] [Nonempty Y]

theorem ow_bounds : (ow X Y M).Bounds 1 0 1 :=
  ⟨fun _ => ⟨le_refl _, fun _ => trivial⟩, fun _ _ _ => trivial,
    fun _ _ _ => ⟨le_refl _, fun _ => trivial⟩⟩

theorem ow_alpha : (ow X Y M).alpha = 1 := by
  have : ∀ r0 f ρ, ind ((ow X Y M).Acc r0 f ρ f) = 1 := fun r0 f ρ =>
    ind_pos (by simp [Scheme.Acc, Scheme.verT, Scheme.pk, Scheme.sk, ow, Q.run])
  simp [Scheme.alpha, Scheme.EW, this]

/-- (1) All hypotheses of NoRewindFloorEndToEnd hold together. -/
theorem hyps_satisfiable : ∃ n : ℕ, ∃ (Q0 qS v J t0 : ℕ) (q : ℝ),
    (ow X Y (Fin (n + 1))).Bounds Q0 qS v ∧ 1 ≤ v ∧ (qS : ℝ) ≤ q ∧ (v : ℝ) ≤ q ∧
    1 ≤ J ∧ 1 ≤ t0 ∧ (Q0 : ℝ) ≤ q * t0 ∧ 0 < (ow X Y (Fin (n + 1))).alpha ∧
    2 * (t0 * 2 ^ J : ℕ) * Real.exp (Scheme.hPrime (ow X Y (Fin (n + 1))).alpha q v J + 1)
      ≤ Fintype.card (Fin (n + 1)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * (1 * 2 ^ 1 : ℕ) * Real.exp (Scheme.hPrime 1 1 1 1 + 1))
  refine ⟨n, 1, 0, 1, 1, 1, 1, ow_bounds, le_refl _, by norm_num, by norm_num, le_refl _,
    le_refl _, by norm_num, by rw [ow_alpha]; norm_num, ?_⟩
  rw [ow_alpha, Fintype.card_fin]
  push_cast at hn ⊢; linarith

lemma cast_pred {T : ℕ} (h : 1 ≤ T) : ((T - 1 : ℕ) : ℝ) + 1 = T := by
  rw [Nat.cast_sub h]; simp

/-- Identical until the hidden cell is touched. -/
lemma ow_hidden (y : Y) (sg : List M) (a : Late X Y M X) :
    ∀ (T : ℕ) (f : X → Y) (g : X → X → Y), a.Calls T → (∀ z x, z ≠ x → g z x = f x) →
      ((Law.unif X).E fun z => (ow X Y M).winLate y sg a (g z))
        ≤ (ow X Y M).winLate y sg a f + (T + 1) * (1 / Fintype.card X) := by
  have hc : (0 : ℝ) ≤ 1 / Fintype.card X := by positivity
  induction a with
  | giveup => intro T f g _ _; simp [Scheme.winLate]; positivity
  | out m s =>
      intro T f g _ hg
      have h1 : ∀ z, (ow X Y M).winLate y sg (.out m s) (g z)
          ≤ (ow X Y M).winLate y sg (.out m s) f + ind (z = s) := by
        intro z
        by_cases hz : z = s
        · rw [ind_pos hz]
          linarith [(ow X Y M).winLate_le_one y sg (.out m s) (g z),
            (ow X Y M).winLate_nonneg y sg (.out m s) f]
        · rw [ind_neg hz]; simp [Scheme.winLate, ow, Q.run, hg z s hz]
      refine (Law.E_mono _ h1).trans ?_
      rw [Law.E_add, Law.E_const, unif_ind]
      have : (0 : ℝ) ≤ T * (1 / Fintype.card X) := by positivity
      linarith
  | query x k ih =>
      intro T f g h hg
      have h1 : ∀ z, (ow X Y M).winLate y sg (.query x k) (g z)
          ≤ (ow X Y M).winLate y sg (k (f x)) (g z) + ind (z = x) := by
        intro z
        by_cases hz : z = x
        · rw [ind_pos hz]
          linarith [(ow X Y M).winLate_le_one y sg (.query x k) (g z),
            (ow X Y M).winLate_nonneg y sg (k (f x)) (g z)]
        · rw [ind_neg hz]; simp [Scheme.winLate, hg z x hz]
      refine (Law.E_mono _ h1).trans ?_
      rw [Law.E_add, unif_ind]
      have h2 := ih (f x) (T - 1) f g (h.2 _) hg
      rw [cast_pred h.1] at h2
      simp only [Scheme.winLate]; linarith
  | sample x k ih =>
      intro T f g h hg
      simp only [Scheme.winLate]
      rw [Law.E_comm, ← Law.E_const ((ow X Y M).μ x) ((T + 1 : ℝ) * _), ← Law.E_add]
      refine Law.E_mono _ fun u => ?_
      have h2 := ih u (T - 1) (Function.update f x u) (fun z => Function.update (g z) x u) (h.2 _)
        fun z w hz => by
          by_cases hw : w = x
          · subst hw; simp
          · simp [hw, hg z w hz]
      rw [cast_pred h.1] at h2
      linarith
  | coin Ω L k ih =>
      intro T f g h hg
      simp only [Scheme.winLate]
      rw [Law.E_comm, ← Law.E_const L ((T + 1 : ℝ) * _), ← Law.E_add]
      exact Law.E_mono _ fun u => ih u T f g (h u) hg

/-- A target value that is independent of the oracle is hit with chance 1/|Y| a call. -/
lemma ow_ideal (y : Y) (sg : List M) (a : Late X Y M X) :
    ∀ (T : ℕ) (c : X → Option Y), a.Calls T → (∀ x, c x ≠ some y) →
      ((Law.pi (ow X Y M).μ).E fun f => (ow X Y M).winLate y sg a (fill c f))
        ≤ (T + 1) * (1 / Fintype.card Y) := by
  have hc : (0 : ℝ) ≤ 1 / Fintype.card Y := by positivity
  have step : ∀ (T : ℕ) (c : X → Option Y) (x : X) (k : Y → Late X Y M X), (∀ x, c x ≠ some y) →
      (∀ u (c : X → Option Y), (∀ x, c x ≠ some y) →
        ((Law.pi (ow X Y M).μ).E fun f => (ow X Y M).winLate y sg (k u) (fill c f))
          ≤ T * (1 / Fintype.card Y)) →
      (((ow X Y M).μ x).E fun u => (Law.pi (ow X Y M).μ).E fun f =>
        (ow X Y M).winLate y sg (k u) (fill (Function.update c x (some u)) f))
          ≤ (T + 1) * (1 / Fintype.card Y) := by
    intro T c x k hcy H
    have h0 : (0 : ℝ) ≤ T * (1 / Fintype.card Y) := by positivity
    refine (Law.E_mono _ (h := fun u => T * (1 / Fintype.card Y) + ind (u = y)) fun u => ?_).trans ?_
    · by_cases hu : u = y
      · rw [ind_pos hu]
        refine (Law.E_le _ fun f => (ow X Y M).winLate_le_one _ _ _ _).trans (by linarith)
      · rw [ind_neg hu, add_zero]
        refine H u _ fun w => ?_
        by_cases hw : w = x
        · subst hw; simpa using hu
        · simpa [hw] using hcy w
    · rw [Law.E_add, Law.E_const]
      have := unif_ind y
      simp only [ow]; rw [this]; linarith
  induction a with
  | giveup => intro T c _ _; simp [Scheme.winLate]; positivity
  | out m s =>
      intro T c _ hcy
      have h0 : (0 : ℝ) ≤ T * (1 / Fintype.card Y) := by positivity
      have h1 : ∀ f, (ow X Y M).winLate y sg (.out m s) (fill c f) ≤ ind (fill c f s = y) :=
        fun f => ind_mono fun H => by simpa [ow, Q.run] using H.2
      refine (Law.E_mono _ h1).trans ?_
      cases hs : c s with
      | some u =>
          have : u ≠ y := fun e => hcy s (by rw [hs, e])
          simp only [fill_some hs, ind_neg this, Law.E_const]; positivity
      | none =>
          rw [fill_none _ hs fun u _ => ind (u = y)]
          simp only [Law.E_const]
          have := unif_ind y
          simp only [ow]; rw [this]; linarith
  | query x k ih =>
      intro T c h hcy
      have H := fun u c hc => ih u (T - 1) c (h.2 u) hc
      rw [cast_pred h.1] at H
      simp only [Scheme.winLate]
      cases hs : c x with
      | some u =>
          simp only [fill_some hs]
          linarith [H u c hcy]
      | none =>
          rw [fill_none _ hs fun u g => (ow X Y M).winLate y sg (k u) g]
          exact step T c x k hcy H
  | sample x k ih =>
      intro T c h hcy
      have H := fun u c hc => ih u (T - 1) c (h.2 u) hc
      rw [cast_pred h.1] at H
      simp only [Scheme.winLate, fill_update]
      rw [Law.E_comm]
      exact step T c x k hcy H
  | coin Ω L k ih =>
      intro T c h hcy
      simp only [Scheme.winLate]
      rw [Law.E_comm]
      exact Law.E_le _ fun u => ih u T c (h u) hcy

/-- (2a) With one message the scheme is late-redraw sound (Rewind-free game), for any N. -/
theorem ow_sound (A : Y → Early X Y Unit X) (N T : ℕ) (hA : ∀ k, (A k).Calls N T) :
    (ow X Y Unit).adv A ≤ (T + 1) * (1 / Fintype.card X + 1 / Fintype.card Y) := by
  have e1 : (ow X Y Unit).adv A = (Law.unif X).E fun z => (Law.unif Y).E fun y =>
      (Law.pi (ow X Y Unit).μ).E fun f =>
        (ow X Y Unit).winLate y [] (A y).noSign (Function.update f z y) := by
    simp only [Scheme.adv, Scheme.EW, Scheme.winEarly_unit]
    congr 1; funext z
    rw [pi_update _ z]
    congr 1; funext y; congr 1; funext f
    have : (ow X Y Unit).pk z (Function.update f z y) = y := by simp [Scheme.pk, ow, Q.run]
    rw [this]
  rw [e1, Law.E_comm]
  refine Law.E_le _ fun y => ?_
  rw [Law.E_comm]
  have hT := (A y).noSign_calls N T (hA y)
  refine (Law.E_mono _ fun f => ow_hidden y [] _ T f (fun z => Function.update f z y) hT
    fun z x h => Function.update_of_ne (Ne.symm h) _ _).trans ?_
  rw [Law.E_add, Law.E_const]
  have h2 := ow_ideal y [] (A y).noSign T (fun _ => none) hT (by simp)
  have : ∀ f : X → Y, fill (fun _ => none) f = f := fun f => rfl
  simp only [this] at h2
  linarith

/-- NoRewindFloorEndToEnd without the hypothesis on |M|. -/
def Scheme.NoRewindDropMsgHyp (sc : Scheme X Y M R0 R SK PK S) : Prop :=
  ∀ (Q0 qS v J t0 : ℕ) (q : ℝ), sc.Bounds Q0 qS v → 1 ≤ v → (qS : ℝ) ≤ q → (v : ℝ) ≤ q →
    1 ≤ J → 1 ≤ t0 → (Q0 : ℝ) ≤ q * t0 → 0 < sc.alpha →
    ∃ A : PK → Early X Y M S,
      (∀ k, (A k).Calls (t0 * 2 ^ J)
        (t0 * 2 ^ J * v + ⌈2 * Real.exp (Scheme.hPrime sc.alpha q v J + 1)⌉₊ * (qS + v))) ∧
      0.63 * sc.alpha / (Scheme.hPrime sc.alpha q v J + 1) ≤ sc.adv A

/-- (2b) Some hypothesis on |M| is needed. -/
theorem noM_false : ∃ n : ℕ, ¬ (ow (Fin (n + 1)) (Fin (n + 1)) Unit).NoRewindDropMsgHyp := by
  have hh : 0 ≤ Scheme.hPrime 1 1 1 1 := by
    have := Real.log_pos (x := 2) (by norm_num)
    unfold Scheme.hPrime
    rw [div_one 1, Real.log_one, add_zero]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((((1 * 2 ^ 1 * 1 + ⌈2 * Real.exp (Scheme.hPrime 1 1 1 1 + 1)⌉₊ * (0 + 1) : ℕ) : ℝ) + 1) * 2
      * (Scheme.hPrime 1 1 1 1 + 1) / 0.63)
  refine ⟨n, fun H => ?_⟩
  obtain ⟨A, hA, hw⟩ := H 1 0 1 1 1 1 ow_bounds (le_refl _) (by norm_num) (by norm_num)
    (le_refl _) (le_refl _) (by norm_num) (by rw [ow_alpha]; norm_num)
  rw [ow_alpha] at hA hw
  have hs := ow_sound A _ _ hA
  rw [Fintype.card_fin] at hs
  generalize ((1 * 2 ^ 1 * 1 + ⌈2 * Real.exp (Scheme.hPrime 1 1 1 1 + 1)⌉₊ * (0 + 1) : ℕ) : ℝ) = T
    at hn hs
  generalize Scheme.hPrime 1 1 1 1 = h at *
  have h3 := hw.trans hs
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [← add_div, ← mul_div_assoc, div_le_div_iff₀ (by linarith) hn1] at h3
  rw [div_lt_iff₀ (by norm_num)] at hn
  push_cast at h3
  nlinarith

/-! ## (2c) A key table: sound for any number of signatures; Q0 ≤ q t0 is needed -/

def readAll (sk : M → X) : List M → (M → Y) → Q X Y ((M → X) × (M → Y))
  | [], acc => .ret (sk, acc)
  | m :: l, acc => .ask (sk m) fun y => readAll sk l (Function.update acc m y)

lemma readAll_depth (sk : M → X) : ∀ (l : List M) (acc : M → Y), (readAll sk l acc).Depth l.length
  | [], _ => trivial
  | _ :: l, _ => ⟨by simp, fun _ => readAll_depth sk l _⟩

lemma readAll_run (sk : M → X) (f : X → Y) : ∀ (l : List M) (acc : M → Y),
    (readAll sk l acc).run f = (sk, fun m => if m ∈ l then f (sk m) else acc m)
  | [], _ => by simp [readAll, Q.run]
  | m :: l, acc => by
      simp only [readAll, Q.run, readAll_run sk f l]
      congr 1; funext m'
      by_cases h : m' = m
      · subst h; simp
      · simp [h]

/-- One secret cell for each message. -/
def tb (X Y M : Type) [Fintype X] [Fintype Y] [Fintype M] [Nonempty X] [Nonempty Y] :
    Scheme X Y M (M → X) Unit (M → X) (M → Y) X where
  μ _ := Law.unif Y
  coin0 := Law.pi fun _ => Law.unif X
  coin := Law.unif Unit
  Gen sk := readAll sk univ.toList fun _ => Classical.arbitrary Y
  Sign sk m _ := .ret (sk m)
  Ver pk m s := .ask s fun y' => .ret (decide (y' = pk m))

lemma tb_gen (sk : M → X) (f : X → Y) :
    ((tb X Y M).Gen sk).run f = (sk, fun m => f (sk m)) := by
  simp [tb, readAll_run]

theorem tb_bounds : (tb X Y M).Bounds (Fintype.card M) 0 1 :=
  ⟨fun sk => by simpa [tb] using readAll_depth sk univ.toList fun _ => Classical.arbitrary Y,
    fun _ _ _ => trivial, fun _ _ _ => ⟨le_refl _, fun _ => trivial⟩⟩

theorem tb_alpha : (tb X Y M).alpha = 1 := by
  have : ∀ r0 f ρ, ind ((tb X Y M).Acc r0 f ρ f) = 1 := fun r0 f ρ =>
    ind_pos (by simp only [Scheme.Acc, Scheme.verT, Scheme.pk, Scheme.sk, tb_gen]; simp [tb, Q.run])
  simp [Scheme.alpha, Scheme.EW, this]

def Late.ofQ {α : Type} : Q X Y α → (α → Late X Y M S) → Late X Y M S
  | .ret a, k => k a
  | .ask x t, k => .query x fun y => Late.ofQ (t y) k

lemma Late.ofQ_calls {α : Type} (k : α → Late X Y M S) (T : ℕ) (hk : ∀ a, (k a).Calls T)
    (t : Q X Y α) : ∀ n, t.Depth n → (Late.ofQ t k).Calls (T + n) := by
  induction t with
  | ret a => intro n _; exact Late.Calls.mono (hk a) (by omega)
  | ask x t ih =>
      intro n h
      have := h.1
      exact ⟨by omega, fun y => Late.Calls.mono (ih y _ (h.2 y)) (by omega)⟩

lemma Scheme.win_ofQ (sc : Scheme X Y M R0 R SK PK S) (pk : PK) (sg : List M) {α : Type}
    (k : α → Late X Y M S) (f : X → Y) (t : Q X Y α) :
    sc.winLate pk sg (Late.ofQ t k) f = sc.winLate pk sg (k (t.run f)) f := by
  induction t with
  | ret a => rfl
  | ask x t ih => exact ih _

def Late.only (m0 : M) : Late X Y M S → Late X Y Unit S
  | .giveup => .giveup
  | .out m s => if m = m0 then .out () s else .giveup
  | .query x k => .query x fun y => (k y).only m0
  | .sample x k => .sample x fun y => (k y).only m0
  | @Late.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).only m0

def Early.only (m0 : M) (sk : M → S) : Early X Y M S → Late X Y Unit S
  | .late a => a.only m0
  | .query x k => .query x fun y => (k y).only m0 sk
  | .sign m k => if m = m0 then .giveup else (k (sk m)).only m0 sk
  | @Early.coin _ _ _ _ Ω _ L k => .coin Ω L fun ω => (k ω).only m0 sk

lemma Late.only_calls (m0 : M) (a : Late X Y M S) : ∀ T, a.Calls T → (a.only m0).Calls T := by
  induction a with
  | giveup => intros; trivial
  | out m s => intro T _; simp only [Late.only]; split_ifs <;> trivial
  | query x k ih => intro T h; exact ⟨h.1, fun y => ih y _ (h.2 y)⟩
  | sample x k ih => intro T h; exact ⟨h.1, fun y => ih y _ (h.2 y)⟩
  | coin Ω L k ih => intro T h ω; exact ih ω _ (h ω)

lemma Early.only_calls (m0 : M) (sk : M → S) (a : Early X Y M S) :
    ∀ N T, a.Calls N T → (a.only m0 sk).Calls T := by
  induction a with
  | late a => intro N T h; exact a.only_calls m0 T h
  | query x k ih => intro N T h; exact ⟨h.1, fun y => ih y _ _ (h.2 y)⟩
  | sign m k ih =>
      intro N T h; simp only [Early.only]; split_ifs
      · trivial
      · exact ih _ _ _ (h.2 _)
  | coin Ω L k ih => intro N T h ω; exact ih ω _ _ (h ω)

lemma Early.only_update (m0 : M) (sk : M → S) (z : S) (a : Early X Y M S) :
    a.only m0 (Function.update sk m0 z) = a.only m0 sk := by
  induction a with
  | late a => rfl
  | query x k ih => simp only [Early.only, ih]
  | sign m k ih =>
      simp only [Early.only, ih]; split_ifs with h
      · rfl
      · rw [Function.update_of_ne h]
  | coin Ω L k ih => simp only [Early.only, ih]

lemma tb_late (pk : M → Y) (sg : List M) (a : Late X Y M X) : ∀ f,
    (tb X Y M).winLate pk sg a f
      ≤ ∑ m0, ind (m0 ∉ sg) * (ow X Y Unit).winLate (pk m0) [] (a.only m0) f := by
  induction a with
  | giveup => intro f; simp [Scheme.winLate, Late.only]
  | out m s =>
      intro f
      refine le_trans ?_ (single_le_sum (fun m0 _ => mul_nonneg (ind_nonneg _)
        ((ow X Y Unit).winLate_nonneg _ _ _ _)) (mem_univ m))
      by_cases h : m ∈ sg <;> simp [Scheme.winLate, Late.only, tb, ow, ind, h]
  | query x k ih => intro f; exact ih _ _
  | sample x k ih =>
      intro f
      simp only [Scheme.winLate, Late.only, ← Law.E_mul, ← Law.E_sum]
      exact Law.E_mono _ fun y => ih _ _
  | coin Ω L k ih =>
      intro f
      simp only [Scheme.winLate, Late.only, ← Law.E_mul, ← Law.E_sum]
      exact Law.E_mono _ fun y => ih _ _

lemma tb_early (sk : M → X) (pk : M → Y) (f : X → Y) (a : Early X Y M X) : ∀ sg,
    (tb X Y M).winEarly sk pk f a sg
      ≤ ∑ m0, ind (m0 ∉ sg) * (ow X Y Unit).winLate (pk m0) [] (a.only m0 sk) f := by
  induction a with
  | late a => intro sg; exact tb_late pk sg a f
  | query x k ih => intro sg; exact ih _ _
  | sign m k ih =>
      intro sg
      refine Law.E_le _ fun r => (ih (sk m) (m :: sg)).trans (sum_le_sum fun m0 _ => ?_)
      by_cases h : m = m0
      · subst h; simp [Early.only, Scheme.winLate, ind]
      · simp [Early.only, h, Ne.symm h]
  | coin Ω L k ih =>
      intro sg
      simp only [Scheme.winEarly, Scheme.winLate, Early.only, ← Law.E_mul, ← Law.E_sum]
      exact Law.E_mono _ fun y => ih _ _

/-- The table scheme is late-redraw sound (Rewind-free game) for any number of signatures
(a crude bound). -/
theorem tb_sound (A : (M → Y) → Early X Y M X) (N T : ℕ) (hA : ∀ k, (A k).Calls N T) :
    (tb X Y M).adv A ≤ Fintype.card M * (((T + Fintype.card M : ℕ) + 1)
      * (1 / Fintype.card X + 1 / Fintype.card Y)) := by
  simp only [Scheme.adv, Scheme.EW, Scheme.sk, Scheme.pk, tb_gen]
  refine (Law.E_mono _ fun sk => Law.E_mono _ fun f => tb_early sk _ f _ []).trans ?_
  simp only [Law.E_sum]
  rw [← nsmul_eq_mul, ← card_univ]
  refine sum_le_card_nsmul _ _ _ fun m0 _ => ?_
  have hc : (tb X Y M).coin0 = Law.pi fun _ => Law.unif X := rfl
  rw [hc, pi_update _ m0, Law.E_comm]
  refine Law.E_le _ fun sk => ?_
  refine le_trans (le_of_eq ?_) (ow_sound (fun y => .late (Late.ofQ ((tb X Y M).Gen sk) fun kp =>
      (A (Function.update kp.2 m0 y)).only m0 sk)) 0 _ fun y =>
    Late.ofQ_calls _ T (fun kp => Early.only_calls _ _ _ N T (hA _)) _ _ (tb_bounds.gen sk))
  simp only [Scheme.adv, Scheme.EW, Scheme.winEarly, Scheme.win_ofQ, tb_gen]
  congr 1; funext z; congr 1; funext f
  have h1 : (ow X Y Unit).pk z f = f z := rfl
  have h2 : (fun m => f (Function.update sk m0 z m)) = Function.update (fun m => f (sk m)) m0 (f z) := by
    funext m; by_cases h : m = m0
    · subst h; simp
    · simp [h]
  rw [h1, h2, Early.only_update, ind_pos (by simp), one_mul, Function.update_self]

/-- NoRewindFloorEndToEnd without the hypothesis Q0 ≤ q t0. -/
def Scheme.NoRewindDropQ0Hyp (sc : Scheme X Y M R0 R SK PK S) : Prop :=
  ∀ (Q0 qS v J t0 : ℕ) (q : ℝ), sc.Bounds Q0 qS v → 1 ≤ v → (qS : ℝ) ≤ q → (v : ℝ) ≤ q →
    1 ≤ J → 1 ≤ t0 → 0 < sc.alpha →
    2 * (t0 * 2 ^ J : ℕ) * Real.exp (Scheme.hPrime sc.alpha q v J + 1) ≤ Fintype.card M →
    ∃ A : PK → Early X Y M S,
      (∀ k, (A k).Calls (t0 * 2 ^ J)
        (t0 * 2 ^ J * v + ⌈2 * Real.exp (Scheme.hPrime sc.alpha q v J + 1)⌉₊ * (qS + v))) ∧
      0.63 * sc.alpha / (Scheme.hPrime sc.alpha q v J + 1) ≤ sc.adv A

lemma noQ0_aux (M : Type) [Fintype M] [Nonempty M]
    (hM : 2 * (1 * 2 ^ 1 : ℕ) * Real.exp (Scheme.hPrime 1 1 1 1 + 1) ≤ Fintype.card M) :
    ∃ n : ℕ, ¬ (tb (Fin (n + 1)) (Fin (n + 1)) M).NoRewindDropQ0Hyp := by
  have hh : 0 ≤ Scheme.hPrime 1 1 1 1 := by
    have := Real.log_pos (x := 2) (by norm_num)
    unfold Scheme.hPrime
    rw [div_one 1, Real.log_one, add_zero]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt
    (Fintype.card M * (((1 * 2 ^ 1 * 1 + ⌈2 * Real.exp (Scheme.hPrime 1 1 1 1 + 1)⌉₊ * (0 + 1)
      + Fintype.card M : ℕ) : ℝ) + 1) * 2 * (Scheme.hPrime 1 1 1 1 + 1) / 0.63)
  refine ⟨n, fun H => ?_⟩
  obtain ⟨A, hA, hw⟩ := H _ 0 1 1 1 1 tb_bounds (le_refl _) (by norm_num) (by norm_num)
    (le_refl _) (le_refl _) (by rw [tb_alpha]; norm_num) (by rw [tb_alpha]; exact hM)
  rw [tb_alpha] at hA hw
  have hs := tb_sound A _ _ hA
  rw [Fintype.card_fin, ← mul_assoc] at hs
  generalize (Fintype.card M : ℝ) * (((1 * 2 ^ 1 * 1
      + ⌈2 * Real.exp (Scheme.hPrime 1 1 1 1 + 1)⌉₊ * (0 + 1) + Fintype.card M : ℕ) : ℝ) + 1) = T
    at hn hs
  generalize Scheme.hPrime 1 1 1 1 = h at *
  have h3 := hw.trans hs
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [← add_div, ← mul_div_assoc, div_le_div_iff₀ (by linarith) hn1] at h3
  rw [div_lt_iff₀ (by norm_num)] at hn
  push_cast at h3
  nlinarith

/-- (2c) Some hypothesis on Q0 is needed. -/
theorem noQ0_false : ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (n : ℕ),
    ¬ (tb (Fin (n + 1)) (Fin (n + 1)) M).NoRewindDropQ0Hyp := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * (1 * 2 ^ 1 : ℕ) * Real.exp (Scheme.hPrime 1 1 1 1 + 1))
  refine ⟨Fin (n + 1), inferInstance, inferInstance, noQ0_aux _ ?_⟩
  rw [Fintype.card_fin]; push_cast at hn ⊢; linarith

/-- With unbounded key generation, one verifier call and no signer call reach every level for any
number of signatures.  So parts (a) and (b) of the main theorem need their hypothesis on Q0. -/
theorem table_level (M : Type) [Fintype M] [Nonempty M] (lam : ℝ) (qs : ℕ) : ∃ n : ℕ,
    (tb (Fin (n + 1)) (Fin (n + 1)) M).Bounds (Fintype.card M) 0 1 ∧
    (tb (Fin (n + 1)) (Fin (n + 1)) M).alpha = 1 ∧ (tb (Fin (n + 1)) (Fin (n + 1)) M).Level lam qs := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * (Fintype.card M * (Fintype.card M + 2)) / (2 : ℝ) ^ (-lam))
  refine ⟨n, tb_bounds, tb_alpha, fun A T hT hA => (tb_sound A _ _ hA).trans ?_⟩
  have T1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have c0 : (0 : ℝ) ≤ Fintype.card M := by positivity
  have p : (0 : ℝ) < 2 ^ (-lam) := by positivity
  rw [div_le_iff₀ p] at hn
  rw [Fintype.card_fin, ← add_div, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  push_cast
  generalize (Fintype.card M : ℝ) = c at *
  have a := mul_le_mul_of_nonneg_left hn (show (0 : ℝ) ≤ T by linarith)
  have b := mul_le_mul_of_nonneg_right T1 (show 0 ≤ c * (c + 1) by positivity)
  have d := mul_pos (show (0 : ℝ) < T by linarith) p
  linarith

/-! ## (3) Lazy sampling -/

/-- Run a tree by Query on the table c; φ sees the result and the new table. -/
def Q.lazy {α : Type} (μ : X → Law Y) :
    Q X Y α → (X → Option Y) → (α → (X → Option Y) → ℝ) → ℝ
  | .ret a, c, φ => φ a c
  | .ask x k, c, φ =>
      match c x with
      | some y => (k y).lazy μ c φ
      | none => (μ x).E fun y => (k y).lazy μ (Function.update c x (some y)) φ

omit [Nonempty X] [Nonempty Y] in
lemma Q.lazy_eq {α : Type} (μ : X → Law Y) (F : α → (X → Y) → ℝ) (t : Q X Y α) :
    ∀ c, t.lazy μ c (fun a c' => (Law.pi μ).E fun f => F a (fill c' f))
      = (Law.pi μ).E fun f => F (t.run (fill c f)) (fill c f) := by
  induction t with
  | ret a => intro c; rfl
  | ask x k ih =>
      intro c
      simp only [Q.lazy, Q.run]
      cases hs : c x with
      | some u => simp only [fill_some hs, ih]
      | none => simp only [ih]; rw [fill_none μ hs fun u g => F ((k u).run g) g]

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

def lazyLate (pk : PK) (signed : List M) : Late X Y M S → (X → Option Y) → ℝ
  | .giveup, _ => 0
  | .out m s, c => (sc.Ver pk m s).lazy sc.μ c fun b _ => ind (m ∉ signed ∧ b = true)
  | .query x k, c =>
      match c x with
      | some y => lazyLate pk signed (k y) c
      | none => (sc.μ x).E fun y => lazyLate pk signed (k y) (Function.update c x (some y))
  | .sample x k, c => (sc.μ x).E fun y => lazyLate pk signed (k y) (Function.update c x (some y))
  | @Late.coin _ _ _ _ _ _ L k, c => L.E fun ω => lazyLate pk signed (k ω) c

def lazyEarly (sk : SK) (pk : PK) : Early X Y M S → List M → (X → Option Y) → ℝ
  | .late a, signed, c => sc.lazyLate pk signed a c
  | .query x k, signed, c =>
      match c x with
      | some y => lazyEarly sk pk (k y) signed c
      | none => (sc.μ x).E fun y => lazyEarly sk pk (k y) signed (Function.update c x (some y))
  | .sign m k, signed, c => sc.coin.E fun r =>
      (sc.Sign sk m r).lazy sc.μ c fun s c' => lazyEarly sk pk (k s) (m :: signed) c'
  | @Early.coin _ _ _ _ _ _ L k, signed, c => L.E fun ω => lazyEarly sk pk (k ω) signed c

/-- The game with a table that starts empty (late Sample, no Rewind). -/
def advLazy (A : PK → Early X Y M S) : ℝ :=
  sc.coin0.E fun r0 => (sc.Gen r0).lazy sc.μ (fun _ => none) fun kp c =>
    sc.lazyEarly kp.1 kp.2 (A kp.2) [] c

omit [Nonempty X] [Nonempty Y] in
lemma lazyLate_eq (pk : PK) (sg : List M) (a : Late X Y M S) :
    ∀ c, sc.lazyLate pk sg a c = (Law.pi sc.μ).E fun f => sc.winLate pk sg a (fill c f) := by
  induction a with
  | giveup => intro c; simp [lazyLate, winLate]
  | out m s =>
      intro c
      have := Q.lazy_eq sc.μ (fun b _ => ind (m ∉ sg ∧ b = true)) (sc.Ver pk m s) c
      simpa only [Law.E_const, lazyLate, winLate] using this
  | query x k ih =>
      intro c
      simp only [lazyLate, winLate]
      cases hs : c x with
      | some u => simp only [fill_some hs, ih]
      | none => simp only [ih]; rw [fill_none sc.μ hs fun u g => sc.winLate pk sg (k u) g]
  | sample x k ih => intro c; simp only [lazyLate, winLate, ih, fill_update]; rw [Law.E_comm]
  | coin Ω L k ih => intro c; simp only [lazyLate, winLate, ih]; rw [Law.E_comm]

omit [Nonempty X] [Nonempty Y] in
lemma lazyEarly_eq (sk : SK) (pk : PK) (a : Early X Y M S) : ∀ sg c,
    sc.lazyEarly sk pk a sg c = (Law.pi sc.μ).E fun f => sc.winEarly sk pk (fill c f) a sg := by
  induction a with
  | late a => intro sg c; exact sc.lazyLate_eq pk sg a c
  | query x k ih =>
      intro sg c
      simp only [lazyEarly, winEarly]
      cases hs : c x with
      | some u => simp only [fill_some hs, ih]
      | none => simp only [ih]; rw [fill_none sc.μ hs fun u g => sc.winEarly sk pk g (k u) sg]
  | sign m k ih =>
      intro sg c
      simp only [lazyEarly, winEarly, ih]
      rw [Law.E_comm (Law.pi sc.μ)]
      congr 1; funext r
      exact Q.lazy_eq sc.μ (fun s g => sc.winEarly sk pk g (k s) (m :: sg)) _ c
  | coin Ω L k ih => intro sg c; simp only [lazyEarly, winEarly, ih]; rw [Law.E_comm]

omit [Nonempty X] [Nonempty Y] in
/-- (3) Lazy = eager. -/
theorem advLazy_eq (A : PK → Early X Y M S) : sc.advLazy A = sc.adv A := by
  simp only [advLazy, adv, EW, lazyEarly_eq]
  congr 1; funext r0
  exact Q.lazy_eq sc.μ (fun (kp : SK × PK) g => sc.winEarly kp.1 kp.2 g (A kp.2) []) _ _
end Scheme

#print axioms hyps_satisfiable
#print axioms ow_sound
#print axioms noM_false
#print axioms tb_sound
#print axioms noQ0_false
#print axioms table_level
#print axioms Scheme.advLazy_eq
end PlainSigFloors
