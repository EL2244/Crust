import SumOfPermutations.Procedures.Budgets

/-!
# Sampling a permutation lazily, in bounded time

A new value is drawn by rejection. Each new query earns credit for two draws, as in condition (i) of Procedure 9.4. While
at most a third of the values are taken, `(1/2) ^ (credit + 2)` bounds the probability that the credit ever runs out.
-/

noncomputable section
namespace SumOfPermutations
open Cryptography Function
open scoped Classical

/-- The known values of a permutation (at `true`) and of its inverse (at `false`). -/
abbrev Known (G : Type) : Type := Bool → G → Option G

variable {G : Type}

theorem bothWays_not {π : Equiv.Perm G} {b : Bool} {x y : G} : bothWays π (!b, y) = x ↔ bothWays π (b, x) = y := by
  cases b
  exacts [eq_comm.trans π.symm_apply_eq.symm, π.symm_apply_eq.trans eq_comm]

namespace Known
variable (k : Known G)

def record (b : Bool) (x y : G) : Known G := fun b' => if b' = b then update (k b') x (some y) else update (k b') y (some x)

def Fits (π : Equiv.Perm G) : Prop := ∀ b x y, k b x = some y → bothWays π (b, x) = y

structure Valid : Prop where
  possible : ∃ π, k.Fits π
  symm : ∀ b x y, k b x = some y → k (!b) y = some x

variable {k} {b : Bool} {x y : G} {π : Equiv.Perm G}

theorem record_eq_some (new : k b x = none) (free : k (!b) y = none) {b' : Bool} {x' y' : G} :
    k.record b x y b' x' = some y' ↔ k b' x' = some y' ∨ (b' = b ∧ x' = x ∧ y' = y) ∨ (b' = (!b) ∧ x' = y ∧ y' = x) := by
  cases b <;> cases b' <;> simp [record, update_apply] at * <;> grind

theorem fits_record (new : k b x = none) (free : k (!b) y = none) :
    (k.record b x y).Fits π ↔ k.Fits π ∧ bothWays π (b, x) = y := by
  simp only [Fits, record_eq_some new free]
  refine ⟨fun h => ⟨fun _ _ _ old => h _ _ _ (.inl old), h _ _ _ (by simp)⟩, ?_⟩
  rintro ⟨fits, value⟩ b' x' y' (old | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
  exacts [fits _ _ _ old, value, bothWays_not.2 value]

namespace Valid
variable (hk : k.Valid)
include hk

/-- The value at a new point is not taken. -/
theorem free_value (fits : k.Fits π) (new : k b x = none) : k (!b) (bothWays π (b, x)) = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun x' taken => ?_
  obtain rfl : x' = x := (fits _ _ _ taken).symm.trans (bothWays_not.2 rfl)
  simpa [new] using hk.symm _ _ _ taken

theorem fits_iff (b : Bool) : k.Fits π ↔ ∀ x y, k b x = some y → bothWays π (b, x) = y := by
  refine ⟨fun h => h b, fun h b' x y known => ?_⟩
  obtain rfl | rfl : b = b' ∨ b = !b' := by cases b <;> cases b' <;> simp
  exacts [h x y known, bothWays_not.1 (h y x (hk.symm _ _ _ known))]

/-- All values that are not taken are equally likely, because any two can be exchanged. -/
theorem pr_value_eq [Fintype G] {y' : G} (free : k (!b) y = none) (free' : k (!b) y' = none) :
    ((unif (Equiv.Perm G)).pr fun π => k.Fits π ∧ bothWays π (b, x) = y) =
      (unif (Equiv.Perm G)).pr fun π => k.Fits π ∧ bothWays π (b, x) = y' := by
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm G ≃ Equiv.Perm G, ∀ π x, bothWays (e π) (b, x) = Equiv.swap y y' (bothWays π (b, x)) := by
    cases b
    exacts [⟨Equiv.mulRight (Equiv.swap y y'), fun _ _ => rfl⟩, ⟨Equiv.mulLeft (Equiv.swap y y'), fun _ _ => rfl⟩]
  rw [← pr_unif_equiv e]
  refine Law.pr_congr _ fun π => ?_
  simp only [hk.fits_iff b, he, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  refine and_congr_left' (forall₂_congr fun x' z => forall_congr' fun known => ?_)
  have taken := hk.symm _ _ _ known
  rw [Equiv.swap_apply_of_ne_of_ne (by grind) (by grind)]

theorem pr_value_pos [Fintype G] (new : k b x = none) (free : k (!b) y = none) :
    0 < (unif (Equiv.Perm G)).pr fun π => k.Fits π ∧ bothWays π (b, x) = y := by
  obtain ⟨π, fits⟩ := hk.possible
  rw [hk.pr_value_eq free (hk.free_value fits new)]
  exact pr_unif_pos ⟨π, fits, rfl⟩

theorem record [Fintype G] (new : k b x = none) (free : k (!b) y = none) : (k.record b x y).Valid where
  possible := (Law.exists_of_pr_pos _ (hk.pr_value_pos new free)).imp fun _ => (fits_record new free).2
  symm b' x' y' := by
    simp only [record_eq_some new free]
    rintro (old | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    exacts [.inl (hk.symm _ _ _ old), by simp, by simp]

end Valid

variable [Fintype G]

/-- The law of a uniform permutation, given the known values. -/
def posterior (k : Known G) : Law (Equiv.Perm G) := (unif _).cond k.Fits

/-- The posterior is the average, over the values `y` that are not taken, of the posteriors after `x ↦ y` is recorded. -/
theorem Valid.sum_record (hk : k.Valid) (new : k b x = none) (u : G → Equiv.Perm G → ℝ) :
    ∑ y, (if k (!b) y = none then (k.record b x y).posterior.ex (u y) - k.posterior.ex fun π => u (bothWays π (b, x)) π else 0)
      = 0 := by
  obtain ⟨π₀, fits₀⟩ := hk.possible
  have free₀ := hk.free_value fits₀ new
  generalize ht : (k.posterior.ex fun π => u (bothWays π (b, x)) π) = t
  refine (mul_eq_zero.1 ?_).resolve_left (hk.pr_value_pos new free₀).ne'
  have total := (unif _).pr_mul_ex_cond k.Fits fun π => u (bothWays π (b, x)) π - t
  rw [Law.ex_sub, Law.ex_const, ← posterior, ht, sub_self, mul_zero] at total
  calc _ = ∑ y, (unif (Equiv.Perm G)).ex fun π => if k.Fits π ∧ bothWays π (b, x) = y then u y π - t else 0 := ?_
    _ = 0 := by
      rw [← Law.ex_sum]
      exact (Law.ex_congr _ fun π => by by_cases h : k.Fits π <;> simp [h]).trans total.symm
  refine (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun y _ => ?_)
  split_ifs with free
  · rw [hk.pr_value_eq free₀ free, ← Law.pr_mul_ex_cond, Law.ex_sub, Law.ex_const, posterior,
      show (k.record b x y).Fits = _ from funext fun _ => propext (fits_record new free)]
  · rw [mul_zero, Law.ex_congr _ fun π => ite_eq_right fun h => free (by rw [← h.2]; exact hk.free_value h.1 new), Law.ex_const]

theorem pr_record_le [Nonempty G] (b' : Bool) :
    (unif G).pr (k.record b x y b' · ≠ none) ≤ (unif G).pr (k b' · ≠ none) + 1 / Fintype.card G := by
  rw [← pr_unif_eq (if b' = b then x else y)]
  refine Law.pr_le_add _ fun z => ?_
  rw [record]
  split_ifs <;> rw [update_apply] <;> grind

end Known

/-- The memory of the lazy sampler. -/
structure Sampler (G : Type) where
  known : Known G
  credit : ℕ

namespace Sampler
variable [AddGroup G] [Fintype G]

/-- Draw values until one is not taken, or until the credit runs out. -/
def drawFree (taken : G → Option G) (credit : ℕ) : Proc G G (ℕ × Option G) :=
  Proc.loop (fun found => !found.isSome)
    (fun _ => do let y ← Proc.sample (unif G); pure (if (taken y).isSome then none else some y)) credit none

/-- The value at `x` of the permutation or of its inverse. If the credit runs out, the answer is arbitrary. -/
def ask (s : Sampler G) (b : Bool) (x : G) : Proc G G (G × Sampler G) :=
  match s.known b x with
  | some y => pure (y, s)
  | none => do
    let r ← drawFree (s.known (!b)) (s.credit + 2)
    match r.2 with
    | some y => pure (y, ⟨s.known.record b x y, r.1⟩)
    | none => pure (0, ⟨s.known, r.1⟩)

/-- A query to the sampler costs two ticks, whether they are spent or saved. -/
theorem within_ask {a a' : ℝ} (ha : 0 ≤ a) (s : Sampler G) (b : Bool) (x : G) :
    (s.ask b x).Within a a' (fun r => a * r.2.credit) (a * s.credit + 2 * a) := by
  rw [ask]
  split
  · exact Proc.within_pure.2 (by linarith)
  · refine (Proc.within_loop (reserve := fun _ => 0) (cost := 0) (by exact fun _ _ => (add_zero 0).ge) _ _ le_rfl).bind
      fun r left le => ?_
    push_cast at le
    split <;> exact Proc.within_pure.2 (by linarith)

/-- Rejection sampling attains the average `t` of `u` over the free values, up to the reserve against running out of
credit. -/
theorem le_ex_drawFree (F : G → G) {taken : G → Option G} (few : (unif G).pr (taken · ≠ none) ≤ 1 / 3) {u : G → ℝ} {t : ℝ}
    (ht : t ≤ 1) (average : ∑ y, (if taken y = none then u y - t else 0) = 0) {v : ℕ × Option G → ℝ} (failed : 0 ≤ v (0, none))
    (found : ∀ c y, taken y = none → u y - (1 / 2) ^ (c + 2) ≤ v (c, some y)) (c : ℕ) :
    t - (1 / 2) ^ c ≤ ((drawFree taken c).run F).ex v := by
  induction c with
  | zero => exact le_trans (by linarith) failed
  | succ c ih =>
    rw [drawFree, Proc.loop_succ, ite_eq_left (by rfl)]
    simp only [Proc.run_tick, Proc.run_bind, Proc.run_sample, Proc.run_pure, Law.ex_bind, Law.ex_pure]
    refine le_trans ?_ (Law.ex_mono _ (φ := fun y => t - (1 / 2) ^ (c + 2) + (if taken y = none then u y - t else 0) -
      3 / 4 * (1 / 2) ^ c * if taken y ≠ none then 1 else 0) fun y => ?_)
    · rw [Law.ex_sub, Law.ex_add, Law.ex_const, Law.ex_const_mul, ← Law.pr_eq, ex_unif, average, zero_div, pow_add, pow_add]
      linarith [mul_le_mul_of_nonneg_left few (by positivity : (0 : ℝ) ≤ (1 / 2) ^ c)]
    · cases h : taken y with
      | none => exact le_trans (by simp) (by cases c <;> exact found _ y h : u y - (1 / 2) ^ (c + 2) ≤ _)
      | some _ => exact le_trans (by simp [pow_add]; linarith) ih

/-- Compare a game that pays `u π` with a uniform permutation `π` and a game that pays `v s` with the sampler in the state
`s`. The second pays as much, up to the reserve, whenever there is room for `r` more values. -/
structure Covers (r : ℝ) (u : Equiv.Perm G → ℝ) (v : Sampler G → ℝ) : Prop where
  room_nonneg : 0 ≤ r
  le_one : ∀ π, u π ≤ 1
  nonneg : ∀ s, 0 ≤ v s
  le : ∀ s : Sampler G, s.known.Valid → (∀ b, (unif G).pr (s.known b · ≠ none) + r / Fintype.card G ≤ 1 / 3) →
    s.known.posterior.ex u - (1 / 2) ^ (s.credit + 2) ≤ v s

namespace Covers
variable {r r' : ℝ}

theorem const (hr : 0 ≤ r) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : Covers r (fun _ : Equiv.Perm G => p) fun _ => p :=
  ⟨hr, fun _ => h1, fun _ => h0, fun s _ _ => by rw [Law.ex_const]; exact sub_le_self _ (by positivity)⟩

theorem mono {u : Equiv.Perm G → ℝ} {v : Sampler G → ℝ} (h : Covers r u v) (le : r ≤ r') : Covers r' u v :=
  ⟨h.room_nonneg.trans le, h.le_one, h.nonneg, fun s valid room => h.le s valid fun b =>
    (add_le_add le_rfl (div_le_div_of_nonneg_right le (Nat.cast_nonneg _))).trans (room b)⟩

theorem ex {α : Type} (μ : Law α) {u : α → Equiv.Perm G → ℝ} {v : α → Sampler G → ℝ} (h : ∀ a, Covers r (u a) (v a)) :
    Covers r (fun π => μ.ex (u · π)) fun s => μ.ex (v · s) := by
  refine ⟨(h μ.nonempty.some).room_nonneg, fun π => μ.ex_le_const fun a => (h a).le_one π,
    fun s => μ.ex_nonneg _ fun a => (h a).nonneg s, fun s valid room => ?_⟩
  have := μ.ex_mono fun a => (h a).le s valid room
  rwa [Law.ex_sub, Law.ex_const, Law.ex_comm] at this

/-- One query to the permutation is matched by one query to the sampler. -/
theorem ask (F : G → G) (b : Bool) (x : G) {u : G → Equiv.Perm G → ℝ} {v : G → Sampler G → ℝ} (h : ∀ y, Covers r (u y) (v y)) :
    Covers (r + 1) (fun π => u (bothWays π (b, x)) π) fun s => ((s.ask b x).run F).ex fun out => v out.1 out.2 := by
  refine ⟨by linarith [(h 0).room_nonneg], fun π => (h _).le_one π, fun s => Law.ex_nonneg _ _ fun _ => (h _).nonneg _,
    fun s valid room => ?_⟩
  rw [Sampler.ask]
  split <;> rename_i old
  · rw [Law.ex_congr_support _ fun π hπ => by rw [((Law.mem_support_cond (pr_unif_pos valid.possible)).1 hπ).2 _ _ _ old]]
    exact ((h _).mono (le_add_of_nonneg_right zero_le_one)).le s valid room
  · rw [Proc.run_bind, Law.ex_bind]
    have spare : 0 ≤ (r + 1) / Fintype.card G := div_nonneg (by linarith [(h 0).room_nonneg]) (Nat.cast_nonneg _)
    refine le_ex_drawFree F (by linarith [room (!b)]) (Law.ex_le_const _ fun π => (h _).le_one π) (valid.sum_record old u)
      ((h 0).nonneg _) (fun c y free => (h y).le ⟨_, c⟩ (valid.record old free) fun b' => ?_) _
    exact (add_le_add (Known.pr_record_le b') le_rfl).trans (by linarith [room b', add_div r 1 (Fintype.card G : ℝ)])

/-- At the start nothing is known. -/
theorem start {u : Equiv.Perm G → ℝ} {v : Sampler G → ℝ} (h : Covers r u v) (room : r ≤ Fintype.card G / 3) (c : ℕ) :
    (unif _).ex u - (1 / 2) ^ (c + 2) ≤ v ⟨fun _ _ => none, c⟩ := by
  have fits (π : Equiv.Perm G) : Known.Fits (fun _ _ => none) π := by simp [Known.Fits]
  have := h.le ⟨fun _ _ => none, c⟩ ⟨⟨1, fits 1⟩, by simp⟩ fun _ => by
    simpa using (div_le_iff₀ (Nat.cast_pos.2 (Fintype.card_pos (α := G)))).2 (by linarith : r ≤ 3⁻¹ * Fintype.card G)
  rwa [Known.posterior, Law.cond_eq_self fun π _ => fits π] at this

end Covers
end Sampler
end SumOfPermutations
