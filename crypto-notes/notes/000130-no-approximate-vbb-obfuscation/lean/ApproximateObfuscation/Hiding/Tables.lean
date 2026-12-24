import ApproximateObfuscation.Background.Queries
import ApproximateObfuscation.Construction

/-!
# Tables of labelled expressions

In the symbolic experiment of Lemma 5.1, three tables give labels to formal expressions, in place of `π₁`, `π₂` and `π₃`. This
file shows that if the tables are *clean*, then random secrets explain them about as often as a random function would, whatever
`π₄` is.

The paper couples the two experiments by lazy sampling, and we count instead. So that all rows can be treated alike, every label
comes with a masked bit, although only `Hom` ever shows one.
-/

set_option synthInstance.maxSize 2048

noncomputable section

namespace ApproximateObfuscation.Hiding

open Complexity Cryptography Finset
open scoped Classical Matrix

variable {n : ℕ}

/-! ## Expressions -/

/-- The indeterminate `(i, u)` stands for the preimage of `u` under permutation number `i`. -/
abbrev Unknown (n : ℕ) : Type := Fin 3 × Str n

/-- A pair `(a, t)`, and a linear combination of indeterminates. -/
abbrev Expression (n : ℕ) : Type := (Instruction n × Str n) × (Unknown n → F2)

/-- The value of an expression, given the matrix and an assignment to the indeterminates. -/
def evaluate (M : HashMatrix n) (X : Unknown n → Str n) (e : Expression n) : Str n := M.hash e.1 + ∑ u, e.2 u • X u

/-- The indeterminates that occur in an expression. -/
def unknowns (e : Expression n) : Finset (Unknown n) := {u | e.2 u ≠ 0}

/-- The expression that consists of one indeterminate. -/
def indeterminate (u : Unknown n) : Expression n := (0, Pi.single u 1)

@[simp] theorem mem_unknowns {e : Expression n} {u : Unknown n} : u ∈ unknowns e ↔ e.2 u ≠ 0 := by simp [unknowns]

section
variable (M : HashMatrix n) (X : Unknown n → Str n)

theorem evaluate_add (e e' : Expression n) : evaluate M X (e + e') = evaluate M X e + evaluate M X e' := by
  simp only [evaluate, Prod.fst_add, Prod.snd_add, M.hash_add, Pi.add_apply, add_smul, sum_add_distrib]
  exact add_add_add_comm ..

theorem evaluate_indeterminate (u : Unknown n) : evaluate M X (indeterminate u) = X u := by
  have zero : M.hash 0 = 0 := by simpa using M.hash_add 0 0
  simp [evaluate, indeterminate, zero, Pi.single_apply]

theorem evaluate_congr {X X' : Unknown n → Str n} {e : Expression n} (h : ∀ u ∈ unknowns e, X u = X' u) :
    evaluate M X e = evaluate M X' e := congrArg (_ + ·) <| sum_congr rfl fun u _ => by
  by_cases zero : e.2 u = 0
  · rw [zero, zero_smul, zero_smul]
  · rw [h u (mem_unknowns.2 zero)]

end

/-- The difference of two distinct expressions evaluates to a nonzero constant or to a uniform string. -/
theorem pr_evaluate_eq_le {e e' : Expression n} (ne : e ≠ e') :
    ((unif (HashMatrix n × (Unknown n → Str n))).pr fun θ => evaluate θ.1 θ.2 e = evaluate θ.1 θ.2 e') ≤ 1 / 2 ^ n := by
  obtain ⟨⟨⟨a, t⟩, ξ⟩, rfl⟩ : ∃ d, e = d + e' := ⟨e - e', (sub_add_cancel _ _).symm⟩
  let linear : HashMatrix n × (Unknown n → Str n) →+ Str n :=
    .mk' (fun θ => θ.1 *ᵥ bits a + ∑ u, ξ u • θ.2 u) fun θ θ' => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.add_mulVec, smul_add, sum_add_distrib]
      abel
  have value (θ : HashMatrix n × (Unknown n → Str n)) : evaluate θ.1 θ.2 ((a, t), ξ) = linear θ + t :=
    add_right_comm (θ.1 *ᵥ bits a) t _
  simp only [evaluate_add, add_eq_right, value, LinearBits.add_eq_zero]
  by_cases constant : a = 0 ∧ ξ = 0
  · obtain ⟨rfl, rfl⟩ := constant
    have zero (θ) : linear θ = 0 := funext fun i => by simp [linear, Matrix.mulVec, dotProduct, bits, bit_zero]
    rw [Law.pr_eq_zero _ fun θ h => ne (by rw [← h, zero]; exact zero_add e')]
    positivity
  have onto : Function.Surjective linear := fun y => by
    rcases not_and_or.1 constant with h | h
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 (Faithful.inj.ne h)
      have one : bits a j = 1 := F2.eq_one_of_ne_zero (by simpa only [bits, bit_zero] using hj)
      exact ⟨(.of fun i => Pi.single j (y i), 0), funext fun i => by simp [linear, Matrix.mulVec, one]⟩
    · obtain ⟨u, hu⟩ := Function.ne_iff.1 h
      exact ⟨(0, Pi.single u y), by simp [linear, Pi.single_apply, F2.eq_one_of_ne_zero hu]⟩
  exact (pr_eq_of_unif (law_of_surjective linear onto) t).trans_le (by simp)

/-! ## Clean tables -/

/-- The number of a table, and an expression in it. -/
abbrev Entry (n : ℕ) : Type := Fin 3 × Expression n

/-- The rows of all three tables, newest first. A row gives an entry a label and a masked bit. -/
abbrev Tables (n : ℕ) : Type := List (Entry n × Ciphertext n)

/-- The six nonces in an instruction. -/
def nonces (q : Instruction n) : Finset (Str n) := (univ.image fun j => (q.2.2.2.1 j).1) ∪ univ.image fun j => (q.2.2.2.2 j).1

/-- The strings that an expression mentions, as nonces or in indeterminates. -/
def mentions (e : Expression n) : Finset (Str n) := nonces e.1.1 ∪ (unknowns e).image Prod.snd

/-- The strings that occur in the tables. -/
def seen (T : Tables n) : Finset (Str n) := T.toFinset.biUnion fun row => insert row.2.1 (mentions row.1.2)

/-- An entry has at most two indeterminates. They belong to other tables, and stand for strings that are not labels there. -/
def Admissible (T : Tables n) (x : Entry n) : Prop :=
  #(unknowns x.2) ≤ 2 ∧ ∀ u ∈ unknowns x.2, u.1 ≠ x.1 ∧ ∀ row ∈ T, (row.1.1, row.2.1) ≠ u

/-- When each row was added, its entry was new and admissible, and its label had not occurred anywhere. -/
def Clean : Tables n → Prop
  | [] => True
  | row :: T => Clean T ∧ (∀ old ∈ T, old.1 ≠ row.1) ∧ Admissible T row.1 ∧ row.2.1 ∉ mentions row.1.2 ∪ seen T

theorem notMem_seen {T : Tables n} {r : Str n} : r ∉ seen T ↔ ∀ row ∈ T, r ≠ row.2.1 ∧ r ∉ mentions row.1.2 := by
  simp only [seen, mem_biUnion, List.mem_toFinset, mem_insert, not_exists, not_and, not_or]

namespace Clean

variable {T : Tables n}

/-- No two rows have the same entry or the same label. -/
theorem distinct (h : Clean T) : ∀ p ∈ T, ∀ p' ∈ T, p.1 = p'.1 ∨ p.2.1 = p'.2.1 → p = p' := by
  induction T with
  | nil => nofun
  | cons row T ih =>
    obtain ⟨h, new, -, fresh⟩ := h
    rw [mem_union, not_or, notMem_seen] at fresh
    simp only [List.forall_mem_cons]
    exact ⟨⟨fun _ => trivial, fun p hp eq => (eq.elim (new p hp ·.symm) (fresh.2 p hp).1).elim⟩,
      fun p hp => ⟨fun eq => (eq.elim (new p hp) ((fresh.2 p hp).1 ·.symm)).elim, ih h p hp⟩⟩

/-- Entries stay admissible. -/
theorem admissible (h : Clean T) : ∀ p ∈ T, Admissible T p.1 := by
  induction T with
  | nil => nofun
  | cons row T ih =>
    obtain ⟨h, -, first, fresh⟩ := h
    rw [mem_union, not_or, notMem_seen] at fresh
    have stays {x : Entry n} (hx : Admissible T x) (avoids : row.2.1 ∉ mentions x.2) : Admissible (row :: T) x :=
      ⟨hx.1, fun u hu => ⟨(hx.2 u hu).1, List.forall_mem_cons.2
        ⟨fun eq => avoids (mem_union_right _ (mem_image.2 ⟨u, hu, by rw [← eq]⟩)), (hx.2 u hu).2⟩⟩⟩
    exact List.forall_mem_cons.2 ⟨stays first fresh.1, fun p hp => stays (ih h p hp) (fresh.2 p hp).2⟩

end Clean

/-! ## The chance that random secrets explain the tables -/

/-- What is random in Lemma 5.1: the matrix `M`, the permutations `π₁`, `π₂`, `π₃`, and the function `H`. -/
abbrev Ideal (n : ℕ) : Type := (HashMatrix n × (Fin 3 → Equiv.Perm (Str n))) × (Str n → F2)

/-- The secrets that consist of these and two further permutations. -/
def Ideal.secrets (ω : Ideal n) (π₄ π₅ : Equiv.Perm (Str n)) : Secrets n := ⟨ω.2, ω.1.2 0, ω.1.2 1, ω.1.2 2, π₄, π₅, ω.1.1⟩

/-- The true label of an entry. -/
def label (M : HashMatrix n) (π : Fin 3 → Equiv.Perm (Str n)) (x : Entry n) : Str n :=
  π x.1 (evaluate M (fun u => (π u.1).symm u.2) x.2)

/-- The true row of an entry is an encryption of the value of its instruction, with its label as the nonce. -/
def Ideal.row (ω : Ideal n) (π₄ π₅ : Equiv.Perm (Str n)) (x : Entry n) : Ciphertext n :=
  (label ω.1.1 ω.1.2 x, ω.2 (label ω.1.1 ω.1.2 x) + (ω.secrets π₄ π₅).val x.2.1.1)

variable {T : Tables n}

/-- The indeterminates that occur in the tables. -/
def allUnknowns (T : Tables n) : Finset (Unknown n) := T.toFinset.biUnion fun p => unknowns p.1.2

/-- What the tables ask of the permutations: the label of each row, and the label of each indeterminate. -/
def constraints (T : Tables n) : Finset (Entry n × Str n) :=
  (T.toFinset.image fun p => (p.1, p.2.1)) ∪ (allUnknowns T).image fun u => ((u.1, indeterminate u), u.2)

theorem mem_allUnknowns {u : Unknown n} : u ∈ allUnknowns T ↔ ∃ p ∈ T, u ∈ unknowns p.1.2 := by
  simp only [allUnknowns, mem_biUnion, List.mem_toFinset]

theorem forall_mem_constraints {P : Entry n × Str n → Prop} :
    (∀ j ∈ constraints T, P j) ↔ (∀ p ∈ T, P (p.1, p.2.1)) ∧ ∀ u ∈ allUnknowns T, P ((u.1, indeterminate u), u.2) := by
  simp only [constraints, forall_mem_union, forall_mem_image, List.mem_toFinset]

/-- The constraints have distinct entries, and within each table they have distinct labels. -/
theorem Clean.constraints_distinct (h : Clean T) :
    ∀ j ∈ constraints T, ∀ j' ∈ constraints T, j.1 = j'.1 ∨ (j.1.1, j.2) = (j'.1.1, j'.2) → j = j' := by
  have apart : ∀ p ∈ T, ∀ u ∈ allUnknowns T, ¬(p.1 = (u.1, indeterminate u) ∨ (p.1.1, p.2.1) = u) := by
    rintro p hp u hu (eq | eq)
    · exact ((h.admissible p hp).2 u (by simp [eq, indeterminate])).1 (by rw [eq])
    · obtain ⟨p', hp', hu⟩ := mem_allUnknowns.1 hu
      exact ((h.admissible p' hp').2 u hu).2 p hp eq
  simp only [forall_mem_constraints]
  refine ⟨fun p hp => ⟨fun p' hp' eq => ?_, fun u hu eq => (apart p hp u hu eq).elim⟩,
    fun u hu => ⟨fun p hp eq => (apart p hp u hu (eq.imp .symm .symm)).elim, fun u' _ eq => ?_⟩⟩
  · rw [h.distinct p hp p' hp' (eq.imp_right (congrArg Prod.snd))]
  · obtain rfl : u = u' := eq.elim (fun eq => by simpa [indeterminate, Pi.single_apply] using (congrArg (·.2.2 u) eq).symm) id
    rfl

/-- The permutations meet all the constraints, when the indeterminates have the values `X`. -/
def Meets (T : Tables n) (M : HashMatrix n) (X : Unknown n → Str n) (π : Fin 3 → Equiv.Perm (Str n)) : Prop :=
  ∀ j ∈ constraints T, π j.1.1 (evaluate M X j.1.2) = j.2

/-- Unless two expressions collide, each constraint costs at most a factor `2 ^ n`. -/
theorem Clean.le_pr_meets (h : Clean T) {k : ℕ} (hk : #(constraints T) ≤ k) : (1 - k ^ 2 / 2 ^ n : ℝ) ≤
    (2 ^ n) ^ k * (unif (HashMatrix n × (Unknown n → Str n))).ex fun θ => (unif _).pr (Meets T θ.1 θ.2) := by
  have collision := pr_not_injOn_le (unif (HashMatrix n × (Unknown n → Str n))) (constraints T)
    (fun θ j => (j.1.1, evaluate θ.1 θ.2 j.1.2)) (p := 1 / 2 ^ n) fun j hj j' hj' ne => by
      by_cases table : j.1.1 = j'.1.1
      · exact (Law.pr_mono _ fun _ eq => (Prod.mk.inj eq).2).trans
          (pr_evaluate_eq_le fun eq => ne (h.constraints_distinct j hj j' hj' (.inl (Prod.ext table eq))))
      · rw [Law.pr_eq_zero _ fun _ eq => table (Prod.mk.inj eq).1]
        positivity
  have pairs : ((#(constraints T)).choose 2 * (1 / 2 ^ n) : ℝ) ≤ k ^ 2 / 2 ^ n := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.choose_le_pow _ 2).trans (Nat.pow_le_pow_left hk 2)) (by positivity)
  rw [Law.pr_not] at collision
  refine (sub_le_comm.1 (collision.trans pairs)).trans ?_
  rw [← Law.ex_const_mul]
  refine Law.pr_le_ex _ (fun _ => mul_nonneg (by positivity) (Law.pr_nonneg _ _)) fun θ apart => ?_
  have all := le_pr_permutations (constraints T) (·.1.1) (fun j => evaluate θ.1 θ.2 j.1.2) (·.2) apart
    fun j hj j' hj' eq => h.constraints_distinct j hj j' hj' (.inr eq)
  rw [show (Fintype.card (Str n) : ℝ) = 2 ^ n by simp, one_div_pow, div_le_iff₀' (pow_pos (by positivity) _)] at all
  exact all.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ one_le_two) hk) (Law.pr_nonneg _ _))

/-- The constraints are met only if the labels are the true ones, and every indeterminate has been given its true value. -/
theorem pr_meets_le (M : HashMatrix n) (π : Fin 3 → Equiv.Perm (Str n)) :
    (2 ^ n) ^ #(allUnknowns T) * (unif _).pr (Meets T M · π) ≤ if ∀ p ∈ T, label M π p.1 = p.2.1 then 1 else 0 := by
  have guessed {X} (h : Meets T M X π) : ∀ u ∈ allUnknowns T, X u = (π u.1).symm u.2 := fun u hu =>
    (Equiv.eq_symm_apply _).2 (by simpa only [evaluate_indeterminate] using (forall_mem_constraints.1 h).2 u hu)
  split_ifs with labels
  · rw [← le_div_iff₀' (pow_pos (by positivity) _)]
    exact (Law.pr_mono _ fun _ => guessed).trans
      ((pr_randomOracle_forall_eq (allUnknowns T) (Set.injOn_id _) fun u => (π u.1).symm u.2).trans_le (by simp))
  · rw [Law.pr_eq_zero _ fun X h => labels fun p hp => ?_, mul_zero]
    rw [label, ← evaluate_congr M fun u hu => guessed h u (mem_allUnknowns.2 ⟨p, hp, hu⟩)]
    exact (forall_mem_constraints.1 h).1 p hp

/-- **Step 1 of Lemma 5.1: the labels.** Each row costs a factor `2 ^ n`. The indeterminates cost nothing, since what they cost
above is the price of guessing their values. -/
theorem Clean.le_pr_labels (h : Clean T) : (1 - 9 * T.length ^ 2 / 2 ^ n : ℝ) ≤ (2 ^ n) ^ T.length *
    (unif (HashMatrix n × (Fin 3 → Equiv.Perm (Str n)))).pr fun ω => ∀ p ∈ T, label ω.1 ω.2 p.1 = p.2.1 := by
  have few : #(allUnknowns T) ≤ T.length * 2 :=
    (card_biUnion_le_card_mul _ _ 2 fun p hp => (h.admissible p (List.mem_toFinset.1 hp)).1).trans
      (Nat.mul_le_mul_right 2 T.toFinset_card_le)
  have square : (T.length + #(allUnknowns T)) ^ 2 ≤ 9 * T.length ^ 2 :=
    (Nat.pow_le_pow_left (Nat.add_le_add_left few _) 2).trans_eq (by ring)
  refine le_trans (sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast square) (by positivity)) 1)
    ((h.le_pr_meets (k := T.length + #(allUnknowns T))
      ((card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans T.toFinset_card_le) card_image_le))).trans ?_)
  rw [pow_add, mul_assoc, Law.pr_eq, ex_unif_pair, ex_unif_pair, ← Law.ex_const_mul _ (_ ^ #(allUnknowns T))]
  refine mul_le_mul_of_nonneg_left (Law.ex_mono _ fun M => ?_) (by positivity)
  rw [ex_pr_comm, ← Law.ex_const_mul]
  exact Law.ex_mono _ (pr_meets_le M)

/-- **Step 2 of Lemma 5.1: the masked bits.** Each is masked by a value of `H` on which nothing earlier depends. -/
theorem Clean.pr_bits (h : Clean T) (s : Secrets n) :
    ((unif (Str n → F2)).pr fun H => ∀ p ∈ T, H p.2.1 + { s with H }.val p.1.2.1.1 = p.2.2) = 1 / 2 ^ T.length := by
  have val (H : Str n → F2) {r : Str n} (b : F2) {e : Expression n} (fresh : r ∉ mentions e) :
      { s with H := Function.update H r b }.val e.1.1 = { s with H }.val e.1.1 := by
    simp only [mentions, nonces, mem_union, mem_image, mem_univ, true_and, not_or, not_exists] at fresh
    simp only [Secrets.val, Secrets.decrypt, Function.update_of_ne (fresh.1.1 _), Function.update_of_ne (fresh.1.2 _)]
  induction T with
  | nil => simp
  | cons row T ih =>
    obtain ⟨h, -, -, fresh⟩ := h
    rw [mem_union, not_or, notMem_seen] at fresh
    rw [List.length_cons, pow_succ, ← div_div, ← ih h, unif_fun, Law.pr_pi_update _ row.2.1, Law.pr_eq (Law.iid _ _),
      ← Law.ex_div_const]
    refine Law.ex_congr _ fun H => ?_
    have old (b : F2) : (∀ p ∈ T, Function.update H row.2.1 b p.2.1 +
        { s with H := Function.update H row.2.1 b }.val p.1.2.1.1 = p.2.2) ↔
          ∀ p ∈ T, H p.2.1 + { s with H }.val p.1.2.1.1 = p.2.2 :=
      forall₂_congr fun p hp => by rw [val H b (fresh.2 p hp).2, Function.update_of_ne (fresh.2 p hp).1.symm]
    simp only [List.forall_mem_cons, old, val H _ fresh.1, Function.update_self]
    split_ifs with earlier
    · exact (Law.pr_congr _ fun b => (and_iff_left earlier).trans eq_sub_iff_add_eq.symm).trans ((pr_unif_eq _).trans (by simp))
    · rw [Law.pr_eq_zero _ fun _ both => earlier both.2, zero_div]

/-- Random secrets give all the rows of clean tables nearly as often as a random function does. -/
theorem Clean.le_pr_agrees (h : Clean T) (π₄ π₅ : Equiv.Perm (Str n)) :
    (1 - 9 * T.length ^ 2 / 2 ^ n : ℝ) ≤ (2 ^ n * 2) ^ T.length * (unif (Ideal n)).pr fun ω => Agrees (ω.row π₄ π₅) T := by
  refine h.le_pr_labels.trans ?_
  rw [mul_pow, mul_assoc, pr_unif_prod (Ω := Str n → F2), Law.pr_eq, ← Law.ex_const_mul _ (2 ^ T.length)]
  refine mul_le_mul_of_nonneg_left (Law.ex_mono _ fun ω => ?_) (by positivity)
  split_ifs with labels
  · rw [← div_le_iff₀' (by positivity), ← h.pr_bits (Ideal.secrets (ω, 0) π₄ π₅)]
    exact Law.pr_mono _ fun H bits p hp => by simp only [Ideal.row, labels p hp]; exact Prod.ext rfl (bits p hp)
  · exact mul_nonneg (by positivity) (Law.pr_nonneg _ _)

end ApproximateObfuscation.Hiding
