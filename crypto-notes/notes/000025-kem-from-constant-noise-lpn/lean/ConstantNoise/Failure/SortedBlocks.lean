import ConstantNoise.Failure.Fluctuation
import ConstantNoise.Failure.Profiles

/-!
# Sorted blocks that show a profile

The recursion of `Profiles.lean` bounds the probability that independent blocks come in the order of their levels and
show a profile. Of each class we know only upper bounds on its tails. These suffice, because a higher class in one
block makes it easier for the others to complete a profile.
-/

noncomputable section
namespace ConstantNoise.Failure
open Real Classical
variable {Θ B : Type}

/-- What is asked of the block at one position of the order. -/
structure Role (B : Type) where
  classOf : B → ℕ
  /-- A further condition on the block. -/
  also : B → Prop
  table : Table
  /-- The probability that an entry 1 of the table stands for. -/
  unit : ℝ

/-- There are `count` blocks. Given the shared noise θ, they are independent and have the law `block θ`. The level of a
block lies in one of `N` ranges. -/
structure Blocks (Θ B : Type) where
  noise : Law Θ
  typical : Θ → Prop
  count : ℕ
  block : Θ → Law B
  N : ℕ
  range : B → ℕ
  range_lt : ∀ b, range b < N

variable (S : Blocks Θ B)

abbrev Blocks.Mean (r : ℕ) (f : Θ → ℝ) (v : ℝ) : Prop := MeanAtMost S.noise S.typical S.count r f v

/-- The table of a role is right, up to a tame factor. -/
structure Blocks.Fits (role : Role B) : Prop where
  unit_nonneg : 0 ≤ role.unit
  class_lt : ∀ b, role.classOf b < 33
  bound : ∀ j < S.N, ∃ Λ, Tame S.noise S.count Λ ∧ ∀ θ, S.typical θ → ∀ c,
    ((S.block θ).pr fun b => (S.range b = j ∧ role.also b) ∧ c ≤ role.classOf b) ≤
      role.unit * entry (role.table c) j * exp (Λ θ)

/-- The blocks are sorted, play their roles and show a profile. -/
def Blocks.Sorted {r : ℕ} (roles : Fin r → Role B) (ps : Profiles) (x : Fin r → B) : Prop :=
  (Monotone fun i => S.range (x i)) ∧ (∀ i, (roles i).also (x i)) ∧ Shows ps (List.ofFn fun i => (roles i).classOf (x i))

variable {S} {r j : ℕ}

/-- Summation by parts over the class of one block. A block of class c is worth `G θ (c + 1)`. -/
theorem Blocks.Fits.overClasses {role : Role B} (fits : S.Fits role) (hj : j < S.N) {G : Θ → ℕ → ℝ} {unit : ℝ}
    {value : ℕ → List ℕ} (mono : ∀ θ, Monotone (G θ)) (zero : ∀ θ, G θ 0 = 0)
    (worth : ∀ h, S.Mean r (G · h) (unit * entry (value h) j)) {cuts : List ℕ} (sorted : cuts.Pairwise (· ≤ ·))
    (small : ∀ h ∈ cuts, h ≤ 33) :
    S.Mean (r + 1) (fun θ => (S.block θ).ex fun b => if S.range b = j ∧ role.also b then G θ (role.classOf b + 1) else 0)
      (role.unit * unit * entry (overClasses role.table value 0 cuts) j) := by
  obtain ⟨Λ, tame, bound⟩ := fits.bound j hj
  have unit0 := fits.unit_nonneg
  have G0 (θ h) : 0 ≤ G θ h := zero θ ▸ mono θ h.zero_le
  -- What the classes from `lo` on are worth, beyond the worth of the lower ones.
  let excess (θ : Θ) (lo : ℕ) : ℝ := (S.block θ).ex fun b =>
    if (S.range b = j ∧ role.also b) ∧ lo ≤ role.classOf b then G θ (role.classOf b + 1) - G θ lo else 0
  let term (θ : Θ) (weight h : ℕ) : ℝ := role.unit * weight * (exp (Λ θ) * G θ h)
  have step (θ) (hθ : S.typical θ) (lo h) (le : lo ≤ h) :
      excess θ lo + term θ (entry (role.table lo) j) lo ≤ excess θ h + term θ (entry (role.table lo) j) h := by
    have split : excess θ lo ≤
        excess θ h + ((S.block θ).pr fun b => (S.range b = j ∧ role.also b) ∧ lo ≤ role.classOf b) * (G θ h - G θ lo) := by
      rw [Law.pr_eq, ← Law.ex_mul_const, ← Law.ex_add]
      refine Law.ex_mono _ fun b => ?_
      by_cases here : S.range b = j ∧ role.also b
      · simp only [here, true_and]
        split_ifs with low high high
        exacts [by linarith, by linarith [mono θ (show role.classOf b + 1 ≤ h by omega)], by omega, by linarith]
      · simp [here]
    have := mul_le_mul_of_nonneg_right (bound θ hθ lo) (sub_nonneg.2 (mono θ le))
    simp only [term]
    linarith
  have terms (weight h : ℕ) : S.Mean (r + 1) (term · weight h) (role.unit * unit * (entry (value h) j * weight : ℕ)) :=
    ((worth h).factor tame (u := role.unit * weight) (by positivity)).mono (fun _ _ => le_rfl) (le_of_eq (by push_cast; ring))
  have main (lo) (first : ∀ h ∈ cuts, lo ≤ h) (hlo : lo ≤ 33) :
      S.Mean (r + 1) (fun θ => excess θ lo + term θ (entry (role.table lo) j) lo)
        (role.unit * unit * entry (Failure.overClasses role.table value lo cuts) j) := by
    induction cuts generalizing lo with
    | nil =>
      rw [Failure.overClasses, entry_product]
      refine (terms _ 33).mono (fun θ hθ => (step θ hθ lo 33 hlo).trans ?_) le_rfl
      simp [excess, fun b => not_le.2 (fits.class_lt b)]
    | cons h cuts ih =>
      rw [List.pairwise_cons] at sorted
      rw [List.forall_mem_cons] at first small
      rw [Failure.overClasses, entry_plus, entry_product, entry_minus, Nat.cast_add, mul_add]
      refine ((terms _ h).add (ih sorted.2 small.2 h sorted.1 small.1)).mono
        (fun θ hθ => (step θ hθ lo h first.1).trans ?_) le_rfl
      have weights : (entry (role.table lo) j : ℝ) ≤
          (entry (role.table lo) j - entry (role.table h) j : ℕ) + entry (role.table h) j := by
        exact_mod_cast le_tsub_add
      have := mul_le_mul_of_nonneg_right weights (mul_nonneg unit0 (mul_nonneg (exp_pos (Λ θ)).le (G0 θ h)))
      simp only [term]
      linarith
  exact (main 0 (fun _ _ => Nat.zero_le _) (by omega)).mono (fun θ _ => by simp [excess, term, zero]) le_rfl

/-- The probability that the blocks are sorted and show a profile, and that none of them is above the range `j`. -/
def Blocks.below (S : Blocks Θ B) (roles : Fin r → Role B) (ps : Profiles) (j : ℕ) (θ : Θ) : ℝ :=
  ((S.block θ).iid (Fin r)).pr fun x => (∀ i, j ≤ S.range (x i)) ∧ S.Sorted roles ps x

/-- One step of the recursion: put a block in front of `r` sorted ones. -/
theorem Blocks.first_of_rest {roles : Fin (r + 1) → Role B} (fits : S.Fits (roles 0)) (hj : j < S.N)
    {rest : Profiles → List ℕ}
    (h : ∀ ps, S.Mean r (S.below (fun i : Fin r => roles i.succ) ps j) ((∏ i : Fin r, (roles i.succ).unit) * entry (rest ps) j))
    (ps : Profiles) :
    S.Mean (r + 1) (fun θ => ((S.block θ).iid (Fin (r + 1))).pr fun x => S.range (x 0) = j ∧ S.Sorted roles ps x)
      ((∏ i, (roles i).unit) * entry (byFirstBlock (roles 0).table rest ps) j) := by
  rw [Fin.prod_univ_succ, byFirstBlock]
  simp only [withProfiles_eq]
  refine (fits.overClasses hj (G := fun θ c => S.below (fun i : Fin r => roles i.succ) (remaining ps c) j θ) ?_ ?_
    (fun c => h _) (List.pairwise_le_range.filter _) fun c hc => (List.mem_range.1 (List.mem_filter.1 hc).1).le).mono
    (fun θ _ => ?_) le_rfl
  · refine fun θ c c' le => Law.pr_mono _ fun x ⟨low, sorted, also, shows⟩ => ⟨low, sorted, also, ?_⟩
    exact shows_remaining.2 ((shows_remaining.1 shows).imp fun _ h => ⟨h.1.trans_le le, h.2⟩)
  · exact fun θ => Law.pr_eq_zero _ fun x hx => by simpa using shows_remaining.1 hx.2.2.2
  have split (b : B) (x : Fin r → B) (hx : S.range b = j ∧ S.Sorted roles ps (Fin.cons b x)) :
      (S.range b = j ∧ (roles 0).also b) ∧ (∀ i, j ≤ S.range (x i)) ∧
        S.Sorted (fun i : Fin r => roles i.succ) (remaining ps ((roles 0).classOf b + 1)) x := by
    obtain ⟨rfl, sorted, also, shows⟩ := hx
    rw [List.ofFn_succ] at shows
    exact ⟨⟨rfl, also 0⟩, fun i => sorted (Fin.zero_le i.succ), fun i i' le => sorted (Fin.succ_le_succ_iff.2 le),
      fun i => also i.succ, shows_remaining.2 ⟨_, Nat.lt_succ_self _, shows⟩⟩
  rw [Law.iid, Law.pi_finCons, Law.pr_bind]
  refine Law.ex_mono _ fun b => ?_
  rw [Law.pr_map]
  split_ifs with here
  · exact Law.pr_mono _ fun x hx => (split b x hx).2
  · exact (Law.pr_eq_zero _ fun x hx => here (split b x hx).1).le

/-- `sortedWeight` is an upper bound, by induction on the blocks and on the ranges. -/
theorem Blocks.mean_below {roles : Fin r → Role B} (fits : ∀ i, S.Fits (roles i)) (hj : j < S.N) (ps : Profiles) :
    S.Mean r (S.below roles ps j)
      ((∏ i, (roles i).unit) * entry (sortedWeight S.N (List.ofFn fun i => (roles i).table) ps) j) := by
  have nothing {r j} (roles : Fin r → Role B) : S.Mean r (S.below roles [] j) 0 :=
    (MeanAtMost.const le_rfl).mono (fun θ _ => (Law.pr_eq_zero _ fun x ⟨_, _, _, _, mem, _⟩ => by cases mem).le) le_rfl
  induction r generalizing j ps with
  | zero =>
    cases ps with
    | nil => simpa [sortedWeight] using nothing roles
    | cons p ps => exact (MeanAtMost.const zero_le_one).mono (fun θ _ => Law.pr_le_one _ _) (by simp [sortedWeight, entry_eq, hj])
  | succ r ih =>
    rw [List.ofFn_succ, sortedWeight]
    cases ps with
    | nil => simpa using nothing roles
    | cons p ps =>
    rw [List.isEmpty_cons, Bool.cond_false]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj.le
    clear hj
    induction d generalizing j with
    | zero =>
      refine (MeanAtMost.const le_rfl).mono (fun θ _ => (Law.pr_eq_zero _ fun x hx => ?_).le)
        (mul_nonneg (Finset.prod_nonneg fun i _ => (fits i).unit_nonneg) (Nat.cast_nonneg _))
      have := (hx.1 0).trans_lt (S.range_lt _)
      omega
    | succ d lower =>
      have hj : j < S.N := by omega
      rw [entry_suffixSums, Nat.cast_add, mul_add]
      refine ((S.first_of_rest (fits 0) hj (ih (fun i => fits i.succ) hj) _).add (lower (by omega))).mono
        (fun θ _ => Law.pr_le_add _ fun x ⟨low, sorted⟩ => ?_) le_rfl
      exact (low 0).eq_or_lt.imp (fun e => ⟨e.symm, sorted⟩) fun lt => ⟨fun i => lt.trans_le (sorted.1 i.zero_le), sorted⟩

/-- The bound by the range of the first block. -/
theorem Blocks.mean_first {roles : Fin (r + 1) → Role B} (fits : ∀ i, S.Fits (roles i)) (hj : j < S.N) (ps : Profiles) :
    S.Mean (r + 1) (fun θ => ((S.block θ).iid (Fin (r + 1))).pr fun x => S.range (x 0) = j ∧ S.Sorted roles ps x)
      ((∏ i, (roles i).unit) *
        entry (byFirstBlock (roles 0).table (sortedWeight S.N (List.ofFn fun i : Fin r => (roles i.succ).table)) ps) j) :=
  S.first_of_rest (fits 0) hj (S.mean_below (fun i => fits i.succ) hj) ps

end ConstantNoise.Failure
