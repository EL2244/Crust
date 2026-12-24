import LearningDnf.Main
import Shared.Cryptography.OneWay.FromKeyAgreement

/-! # Examples that meet the definitions, and examples that fail them -/

noncomputable section
namespace LearningDnf.Sanity
open Complexity Cryptography Filter BlockCiphers.Standard

variable {N K : ℕ}

/-! ## The classes -/

/-- A junta on log N variables is a narrow formula and a small decision tree. -/
theorem log_juntas_subset (pos : N ≠ 0) : juntas (Nat.log 2 N) N ⊆ narrowDnfs N ∩ decisionTrees N := by
  intro f junta
  obtain ⟨F, few, narrow, eval⟩ := exists_dnf_of_junta junta
  obtain ⟨S, small, depends⟩ := junta
  obtain ⟨T, depth, same⟩ := (HasDecisionTree.of_dependsOn S depends).mono small
  exact ⟨⟨F, few.trans (Nat.pow_log_le_self 2 pos), fun T mem => (narrow T mem).trans (by omega), eval⟩, T,
    T.size_le_two_pow_depth.trans ((Nat.pow_le_pow_right two_pos depth).trans (Nat.pow_log_le_self 2 pos)), same⟩

/-- The AND of all the variables. -/
def allTrue (x : Point N) : Bool := decide (∀ i, x i = true)

theorem allTrue_mem_dnfs (pos : 0 < N) : allTrue ∈ dnfs N :=
  ⟨[(List.finRange N).map (·, true)], pos, funext fun x => Bool.eq_iff_iff.2 (by simp [DNF.eval, allTrue])⟩

theorem allTrue_mem_juntas_iff : allTrue ∈ juntas K N ↔ N ≤ K := by
  refine ⟨fun ⟨S, few, depends⟩ => ?_, fun le => ⟨Finset.univ, by simpa using le, fun x y same => ?_⟩⟩
  · by_contra lt
    obtain ⟨i, -, unread⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := Finset.univ) (by simp; omega)
    have same := depends (x := fun _ => true) (y := Function.update (fun _ => true) i false) fun j mem => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem mem unread)]
    simpa [allTrue] using (of_decide_eq_true (same.symm.trans (by simp [allTrue]))) i
  · rw [funext fun i => same i (by simp)]

/-- A term that holds at x still holds after a change of a variable that it does not read. -/
private theorem eval_update {F : DNF (Fin N)} {T : List (Fin N × Bool)} (mem : T ∈ F) {x : Point N}
    (holds : ∀ l ∈ T, x l.1 = l.2) {i : Fin N} (unread : ∀ l ∈ T, l.1 ≠ i) (b : Bool) :
    F.eval (Function.update x i b) = true := by
  simp only [DNF.eval, List.any_eq_true, List.all_eq_true, beq_iff_eq]
  exact ⟨T, mem, fun l h => (Function.update_of_ne (unread l h) ..).trans (holds l h)⟩

theorem allTrue_not_mem_narrowDnfs (wide : 4 * Nat.log 2 N < N) : allTrue ∉ narrowDnfs N := by
  rintro ⟨F, -, narrow, eval⟩
  have one : F.eval (fun _ => true) = true := by rw [eval]; simp [allTrue]
  simp only [DNF.eval, List.any_eq_true, List.all_eq_true, beq_iff_eq] at one
  obtain ⟨T, mem, holds⟩ := one
  obtain ⟨i, -, unread⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := (T.map Prod.fst).toFinset) (t := Finset.univ) <|
    (List.toFinset_card_le _).trans_lt (by simpa using (narrow T mem).trans_lt wide)
  have wrong := eval_update (x := fun _ => true) mem holds (i := i)
    (fun l h eq => unread (List.mem_toFinset.2 (List.mem_map.2 ⟨l, h, eq⟩))) false
  rw [eval] at wrong
  simpa using (of_decide_eq_true wrong) i

/-- The parity of all the variables. -/
def parity (x : Point N) : Bool := decide (∑ i, F2.ofBool (x i) = 1)

/-- Parity needs a term for each of the 2^(N-1) points at which it holds. -/
theorem parity_not_mem_dnfs (three : 3 ≤ N) : parity ∉ dnfs N := by
  rintro ⟨F, few, eval⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  let point (y : Point n) : Point (n + 1) := Fin.cons (!parity y) y
  have odd (y) : ∑ i, F2.ofBool (point y i) = 1 := by
    simp only [Fin.sum_univ_succ, point, Fin.cons_zero, Fin.cons_succ, parity]
    generalize ∑ i, F2.ofBool (y i) = c
    decide +revert
  have term (y) : ∃ k : Fin F.length, ∀ l ∈ F[k], point y l.1 = l.2 := by
    have one : F.eval (point y) = true := by rw [eval]; exact decide_eq_true (odd y)
    simp only [DNF.eval, List.any_eq_true, List.all_eq_true, beq_iff_eq] at one
    obtain ⟨T, mem, holds⟩ := one
    obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem mem
    exact ⟨⟨k, lt⟩, holds⟩
  choose k holds using term
  have distinct : Function.Injective k := fun y y' same => funext fun i => by_contra fun differ => by
    have wrong := eval_update (List.getElem_mem (k y).2) (holds y) (i := i.succ) (fun l mem eq =>
      differ (by simpa [point, eq] using (holds y l mem).trans (holds y' l (same ▸ mem)).symm)) (!point y i.succ)
    rw [eval] at wrong
    have flipped := of_decide_eq_true wrong
    have before := odd y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ)] at flipped before
    rw [Finset.sum_congr rfl fun j mem => congrArg F2.ofBool (Function.update_of_ne (Finset.ne_of_mem_erase mem) ..),
      Function.update_self] at flipped
    revert flipped before
    generalize ∑ j ∈ Finset.univ.erase i.succ, F2.ofBool (point y j) = c
    generalize point y i.succ = b
    decide +revert
  have many : 2 ^ n ≤ F.length := by simpa using Fintype.card_le_of_injective k distinct
  have : n + 1 < 2 ^ n := Nat.le_induction (by decide) (fun n _ ih => by rw [pow_succ]; omega) n (show 2 ≤ n by omega)
  omega

/-! ## The hypotheses -/

private theorem not_hard {C : ∀ N, Set (Point N → Bool)} {𝒟 : ∀ N, Set (Law (Point N))} {e : ℕ → ℝ} {k : ℕ → ℕ}
    (learns : ∀ m, 0 < m → Learnable (C (2 ^ m)) (𝒟 (2 ^ m)) ((2 ^ m) ^ k m)) (large : ∀ᶠ m in atTop, k m ≤ e m) :
    ¬HardToLearn C 𝒟 e := fun hard => by
  obtain ⟨m, hard, pos, le⟩ := (Eventually.and hard ((eventually_gt_atTop 0).and large)).exists
  refine hard (CanLearn.mono (learns m pos) (fun _ _ h => h) ?_ le_rfl)
  rw [← pow_mul]
  exact two_pow_le_size (by push_cast; exact mul_le_mul_of_nonneg_left le m.cast_nonneg)

/-- The hypotheses of the three theorems fail when ε or δ is above 1. -/
theorem hypotheses_fail_above_one {ε : ℝ} (one_lt : 1 < ε) :
    (¬HardToLearn dnfs uniformOnly fun m => (m : ℝ) ^ ε) ∧ (¬HardToLearn narrowDnfs allDistributions fun m => (m : ℝ) ^ ε) ∧
      {K : ℕ | HardToLearn (juntas K) allDistributions fun _ => (K : ℝ) ^ ε}.Finite := by
  obtain ⟨c, learns⟩ := trying_all_terms_learns
  have large : ∀ᶠ m : ℕ in atTop, 0 < m ∧ (2 * c * m : ℝ) ≤ (m : ℝ) ^ ε :=
    (eventually_gt_atTop 0).and ((Pke.eventually_mul_rpow_le (2 * c) one_lt).mono fun m h => by rwa [Real.rpow_one] at h)
  have nonneg (m : ℕ) : (0 : ℝ) ≤ c * m := by positivity
  have linear : ∀ᶠ m : ℕ in atTop, ((c * m : ℕ) : ℝ) ≤ (m : ℝ) ^ ε := large.mono fun m h => by
    push_cast
    linarith [nonneg m]
  refine ⟨not_hard (fun m pos => (learns m pos).1) linear, not_hard (fun m pos => (learns m pos).2.1) linear, ?_⟩
  rw [← Set.not_infinite, ← Nat.frequently_atTop_iff_infinite, not_frequently]
  refine large.mono fun K ⟨pos, le⟩ => not_hard (k := fun _ => c * (K + 1)) (fun m pos => (learns m pos).2.2 K) ?_
  have : (1 : ℝ) ≤ K := by exact_mod_cast pos
  exact .of_forall fun _ => by push_cast; nlinarith [c.cast_nonneg (α := ℝ)]

/-- The value of a random function at a new point is a coin toss, whatever the examples are. -/
private theorem error_on_random_function {s : ℕ} (A : BlockCiphers.Standard.Learner (Point N) Bool s) :
    (1 - s / 2 ^ N) / 2 ≤ (unif (Point N → Bool)).ex fun f => predictionError A f (unif (Point N)) := by
  classical
  have guesses (x : Fin s → Point N) (new : Point N) (fresh : ¬∃ i, new = x i) :
      ((unif (Point N → Bool)).pr fun f => A (fun i => (x i, f (x i)), new) ≠ f new) = 1 / 2 := by
    have flip : Function.Involutive fun f : Point N → Bool => Function.update f new (!f new) := fun f => by simp
    have same (f : Point N → Bool) (i) : Function.update f new (!f new) (x i) = f (x i) :=
      Function.update_of_ne (fun eq => fresh ⟨i, eq.symm⟩) ..
    have flipped := pr_unif_comp (law_bijective flip.bijective) fun f => A (fun i => (x i, f (x i)), new) ≠ f new
    simp only [same, Function.update_self] at flipped
    rw [Law.pr_congr _ (F := fun f => ¬A (fun i => (x i, f (x i)), new) ≠ f new) fun f => by simp, Law.pr_not] at flipped
    linarith
  unfold predictionError
  simp only [Law.pr_eq]
  rw [Law.ex_comm, Law.ex_prod]
  refine Law.const_le_ex _ fun x => ?_
  have seen : ((unif (Point N)).pr fun new => ∃ i, new = x i) ≤ s / 2 ^ N := by
    simpa [div_eq_mul_inv] using (unif (Point N)).pr_exists_le_card_mul_const fun i => (pr_unif_eq (x i)).le
  calc (1 - s / 2 ^ N) / 2 ≤ ((unif (Point N)).pr fun new => ¬∃ i, new = x i) / 2 := by rw [Law.pr_not]; linarith
    _ ≤ _ := by
      rw [Law.pr_eq, ← Law.ex_div_const]
      refine Law.ex_mono _ fun new => ?_
      split_ifs with seen
      · simpa using Law.ex_nonneg _ _ fun _ => by positivity
      · rw [← guesses x new seen, Law.pr_eq]

/-- Examples are counted: to learn all functions, a learner needs half as many examples as there are points. -/
theorem examples_of_learner {s : ℕ} (four : 4 ≤ N) (h : Learnable Set.univ (uniformOnly N) s) : 2 ^ N ≤ 2 * s := by
  obtain ⟨r, A, -, learns⟩ := h
  have total := ((unif (Fin (r + 1))).const_le_ex fun j => error_on_random_function (A j)).trans
    ((Law.ex_comm ..).trans_le (Law.ex_le_const _ fun f => learns f _ ⟨trivial, rfl⟩))
  have quarter : (1 / N : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le four_pos (by exact_mod_cast four)
  have half : (1 / 2 : ℝ) ≤ s / 2 ^ N := by linarith
  rw [div_le_div_iff₀ two_pos (by positivity), one_mul, mul_comm] at half
  exact_mod_cast half

/-- So hardness at the sizes of the theorems is met by the class of all functions. -/
theorem all_functions_are_hard (ε : ℝ) : HardToLearn (fun _ => Set.univ) uniformOnly fun m => (m : ℝ) ^ ε := by
  obtain ⟨k, le⟩ := exists_nat_ge ε
  filter_upwards [Pke.eventually_mul_pow_le_two_pow_div 3 (k + 1) one_pos, eventually_ge_atTop 2] with m small two learns
  have many := examples_of_learner (Nat.pow_le_pow_right (n := 2) two_pos two) learns
  have one : (1 : ℝ) ≤ m := by exact_mod_cast one_le_two.trans two
  have few : ⌊((2 : ℝ) ^ m) ^ (m : ℝ) ^ ε⌋₊ ≤ 2 ^ m ^ (k + 1) := Nat.floor_le_of_le <| by
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (Real.rpow_le_rpow_of_exponent_le one le)).trans_eq ?_
    rw [Real.rpow_natCast, ← Nat.cast_pow, Real.rpow_natCast, ← pow_mul, ← pow_succ']
    push_cast
    rfl
  have room : m ^ (k + 1) + 1 < 2 ^ m := by
    have : m ^ (k + 1) < (m + 1) ^ (k + 1) := Nat.pow_lt_pow_left m.lt_succ_self k.succ_ne_zero
    rw [Nat.div_one] at small
    omega
  exact (many.trans (Nat.mul_le_mul_left 2 few)).not_gt (pow_succ' 2 _ ▸ Nat.pow_lt_pow_right one_lt_two room)

/-- For juntas it is enough that learning is hard under one distribution for each K and N. -/
theorem encryption_from_one_distribution {δ : ℝ} (pos : 0 < δ) (D : ℕ → ∀ N, Law (Point N))
    (hard : ∃ᶠ K : ℕ in atTop, HardToLearn (juntas K) (fun N => {D K N}) fun _ => (K : ℝ) ^ δ) : PassiveEncryptionExists :=
  encryption_from_juntas δ pos <| Nat.frequently_atTop_iff_infinite.1 <| hard.mono fun _ hard =>
    Eventually.mono hard fun _ hard learns => hard (CanLearn.mono learns (fun _ _ h => ⟨h.1, trivial⟩) le_rfl le_rfl)

/-! ## The conclusions -/

section
variable {PK SK C : Type} [Bits PK] [Bits C] {E : Encryption PK SK F2 C} {S : ℕ} {δ ε : ℝ}

omit [Bits PK] [Bits C] in
/-- If the ciphertext does not depend on the message, then every key errs. -/
theorem one_le_of_message_ignored (correct : E.CorrectForMostKeys δ) (ignores : ∀ pk, E.enc pk 0 = E.enc pk 1) : 1 ≤ δ := by
  refine le_trans (E.gen.pr_eq_one fun k => by_contra fun good => ?_).ge correct
  have right (m) : ∀ c ∈ (E.enc k.1 m).support, ¬E.dec k.2 c ≠ some m :=
    Law.pr_eq_zero_iff.1 (not_not.1 fun h => good ⟨m, h⟩)
  obtain ⟨c, mem⟩ := (E.enc k.1 0).support_nonempty
  simpa using (not_not.1 (right 0 c mem)).symm.trans (not_not.1 (right 1 c (ignores k.1 ▸ mem)))

/-- If a small circuit decrypts without the secret key, then a correct scheme is broken. -/
theorem broken_of_public_decryption (correct : E.CorrectForMostKeys δ) (secure : E.CPA S ε) {D : PK × C → F2}
    (small : HasCirc D S) (decrypts : ∀ pk sk c m, E.dec sk c = some m → D (pk, c) = m) : 1 ≤ ε + 2 * δ := by
  have wrong (m) : ((E.view fun _ => m).pr fun p => D p ≠ m) ≤ δ :=
    le_trans (E.gen.ex_mono fun k => (E.enc k.1 m).pr_mono fun c h eq => h (decrypts _ k.2 _ _ eq)) (correct.correct m)
  have one := wrong 1
  have zero : ((E.view fun _ => 0).pr fun p => D p = 1) ≤ δ :=
    le_trans (Law.pr_mono _ fun p h => h ▸ one_ne_zero) (wrong 0)
  rw [Law.pr_not] at one
  linarith [(abs_le.1 (secure.hides 1 0 D small)).2]

end

/-- Neither conclusion comes for free. For β > 1 the first includes the second, which gives key agreement and one-way
functions. -/
theorem conclusions_give_key_agreement :
    (∀ β : ℝ, 1 < β → PKE β → PassiveEncryptionExists) ∧
      (PassiveEncryptionExists → KeyAgreementExists Polynomially ∧ OneWayFunctionExists Polynomially) := by
  refine ⟨fun β one_lt h => ?_, fun h =>
    ⟨(conclusions_are_standard.2 h).keyAgreementExists, (conclusions_are_standard.2 h).oneWayFunctionExists⟩⟩
  obtain ⟨p, s, c, E, efficient, secure⟩ := conclusions_are_standard.1 β one_lt h
  refine ⟨p, s, c, E, efficient, Level.of_reduces secure <|
    .linear (by monotonic) (by monotonic) (.const 2) (.const 0) (.const 1) <| .of_forall fun _ _ _ _ h => ?_⟩
  rw [Nat.cast_one, one_mul]
  exact ⟨h.1, h.2.cpa⟩

/-! ## The objects inside the proof

The statements do not mention them. -/

/-- For the class of all functions, Lemma 8.1 gives labels that look random at levels up to about N/300. -/
theorem hard_labels_exist {m L : ℕ} (two : 2 ≤ m) (m_le : m ≤ L) (small : 300 * L + 1 < 2 ^ m) :
    Nonempty (HardLabels (N := 2 ^ m) (fun _ => True) L) :=
  (labels_of_uniform (C := Set.univ) (fun _ _ => trivial) (fun learns => by
    have := (examples_of_learner (Nat.pow_le_pow_right (n := 2) two_pos two) learns).trans_lt
      (pow_succ' 2 _ ▸ Nat.pow_lt_pow_right one_lt_two small)
    omega) (by omega) m_le le_rfl).nonempty

section
open Pke

private theorem half_le {Ω α β : Type} [Finite Ω] [Nonempty Ω] [Pke.Bits α] [Pke.Bits β] [Finite β] [Nonempty β] {s : ℕ} {ε : ℝ}
    {X : Ω → α} {Y : Ω → β} (random : PseudorandomGiven s ε X Y) {guess : α → Pke.F2} {read : β → Pke.F2}
    (small : Pke.HasCirc (fun p : α × β => guess p.1 + read p.2) s) (right : ∀ ω, guess (X ω) + read (Y ω) = 0)
    (fair : Pke.law read = Pke.unif _) : 1 / 2 ≤ ε := by
  have gap := random _ small
  have half : ((Pke.unif (Ω × β)).pr fun p => guess (X p.1) + read p.2 = 1) = 1 / 2 := by
    rw [Pke.pr_unif_prod]
    exact (Chance.ex_congr (ψ := fun _ => 1 / 2) _ fun ω => (Pke.pr_eq_of_unif ((Pke.law_comp fair _).trans (Pke.law_add_left (guess (X ω)))) 1).trans
      (by simp)).trans (by simp)
  rw [Pke.pr_law, Pke.pr_law, half, Chance.pr_never _ fun ω => by simp [right]] at gap
  simpa using gap

private theorem lt_half {L : ℕ} (two : 2 ≤ L) : (1 / 2 ^ L : ℝ) < 1 / 2 :=
  one_div_lt_one_div_of_lt two_pos (lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ one_le_two two))

/-- At level 0 nothing is asked of the labels, and the formula that is always true is a draw. -/
def trivialDraw (m : ℕ) : Draw m 0 where
  Ω := .of Unit
  Ξ := .of Unit
  f _ _ := 1
  point _ _ := 0
  mem _ := ⟨[[]], m.two_pow_pos, fun _ => by simp [Holds]⟩
  random _ _ _ _ _ := (abs_sub_le_of_nonneg_of_le (Pke.Law.pr_nonneg ..) (Pke.Law.pr_le_one ..) (Pke.Law.pr_nonneg ..)
    (Pke.Law.pr_le_one ..)).trans_eq (by simp)
  term _ _ := (none, 1)
  never_errs _ _ _ := rfl
  often_good := by
    have : (1 / (8 * 2 ^ m) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [one_le_pow₀ (n := m) (one_le_two (α := ℝ))])
    simp only [termValue, Name.value, Option.elim_none, zero_add, Finset.prod_const_one, Pke.Law.pr, ite_true, Pke.Law.ex_const, this]
    norm_num

/-- The labels of a function of a known variable do not look random. -/
theorem known_variable_is_not_hard {L : ℕ} (i : Fin N) (two : 2 ≤ L) : IsEmpty (HardLabels (· = fun x => x i) L) :=
  ⟨fun d => (lt_half two).not_ge <| half_le (d.random Unit L.two_pow_pos) (guess := fun X => X () i) (read := fun y => y ())
    ((Pke.HasCirc.op (· + ·) (IsProj.hasCirc (s := 0) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop))).mono L.two_pow_pos)
    (fun ω => by rw [d.mem ω.1]; exact CharTwo.add_self_eq_zero _) (Pke.law_bijective (Equiv.funUnique Unit _).bijective)⟩

/-- With one address, a uniform pointer into the table (0, 1) is a perfect generator. The content of a lookup generator is that
the addresses far outnumber the bits of the key. -/
def oneAddress (L : ℕ) : LookupGenerator Unit Unit Unit Pke.F2 L where
  Ω := .of (Unit → Pke.F2)
  pointer ω _ _ := ω ()
  table _ _ _ _ q := q
  random := (Pke.Indist.of_eq (by
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton]
    exact (Pke.law_snd (Ξ := Unit → Pke.F2) fun y : Unit → Pke.F2 => (fun _ _ _ q => q, y)).symm)).mono le_rfl (by positivity)

theorem examples_exist (m L : ℕ) : Nonempty (Draw m 0) ∧ Nonempty (LookupGenerator Unit Unit Unit Pke.F2 L) :=
  ⟨⟨trivialDraw m⟩, ⟨oneAddress L⟩⟩

/-- With no choice of pointer, the output can be read from the table. -/
theorem no_generator_without_key {L : ℕ} (two : 2 ≤ L) : IsEmpty (LookupGenerator Unit Unit Unit Unit L) :=
  ⟨fun G => (lt_half two).not_ge <| half_le G.random (guess := fun S => S () () () ()) (read := fun y => y ())
    ((Pke.HasCirc.op (· + ·) (IsProj.hasCirc (s := 0) (by fun_prop)) (IsProj.hasCirc (s := 0) (by fun_prop))).mono L.two_pow_pos)
    (fun ω => by simpa using CharTwo.add_self_eq_zero (G.table ω () () () ())) (Pke.law_bijective (Equiv.funUnique Unit _).bijective)⟩

end

end LearningDnf.Sanity
