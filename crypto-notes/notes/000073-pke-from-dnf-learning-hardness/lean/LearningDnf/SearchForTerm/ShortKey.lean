import LearningDnf.Background.Chance
import LearningDnf.Equations.ShortKeys
import LearningDnf.Labels.Defs

/-! # A generator with a very short key

The key consists of the terms of a few draws, and each of them is used at many points. A bit μ is sent by adding it to all
these labels, with no switch to zeros. The receiver needs an OR, which a branching program can compute. -/

noncomputable section
namespace LearningDnf.SearchForTerm
open Pke Finset Chance
open CircuitMinimization (Generator)

variable {m L : ℕ} (d : Draw m L)

/-- The term of a draw holds at one of 8N points with probability at least 1/8. -/
theorem term_is_missed_le : ((unif d.Ω).ex fun ω => (unif (Fin (8 * 2 ^ m) → d.Ξ)).pr fun ξ =>
    ∀ i, ¬termValue (d.term ω) (d.point ω (ξ i)) = 1) ≤ 1 - 1 / 8 := by
  classical
  have often := d.often_good
  rw [Law.pr_eq] at often
  refine le_trans (Law.ex_mono _ (ψ := fun ω => 1 - 1 / 2 *
    if 1 / (8 * 2 ^ m) ≤ (law (d.point ω)).pr fun x => termValue (d.term ω) x = 1 then 1 else 0) fun ω => ?_) ?_
  · rw [pr_unif_forall fun ξ => ¬termValue (d.term ω) (d.point ω ξ) = 1, Law.pr_not, Fintype.card_fin]
    split_ifs with good
    · rw [pr_law, div_le_iff₀ (by positivity)] at good
      exact (missed_le (k := 1) (Law.pr_le_one ..) (by push_cast; linarith)).trans (by norm_num)
    · exact (missed_le (k := 0) (Law.pr_le_one ..)
        (Nat.cast_zero.trans_le (mul_nonneg (Nat.cast_nonneg _) (Law.pr_nonneg ..)))).trans (by norm_num)
  · rw [Law.ex_sub, Law.ex_const, Law.ex_const_mul]
    linarith

/-- Each factor is the bit μ if its term holds, and 1 otherwise. -/
theorem product_is_message {ι : Type} [Fintype ι] {label term : ι → F2} (never_errs : ∀ i, term i = 1 → label i = 1)
    (holds : ∃ i, term i = 1) (μ : F2) : ∏ i, ((label i + μ) * term i + 1) = μ := by
  have factor (i) : (label i + μ) * term i + 1 = if term i = 1 then μ else 1 :=
    (by decide : ∀ l t μ : F2, (t = 1 → l = 1) → (l + μ) * t + 1 = if t = 1 then μ else 1) _ _ _ (never_errs i)
  simp only [factor]
  rcases F2.eq_zero_or_one μ with rfl | rfl
  · exact prod_eq_zero (mem_univ holds.choose) (ite_eq_left holds.choose_spec)
  · simp

/-! ## Sending M bits with J draws -/

variable {J M : ℕ}

/-- In each list, each bit of the message has 8N positions of its own. -/
abbrev Position (m M : ℕ) : Type := Fin M × Fin (8 * 2 ^ m)

/-- The coins of one draw with its list of points. -/
abbrev ListCoins (M : ℕ) : Type := d.Ω × (Position m M → d.Ξ)

/-- The points of one list, and their labels with the message added. -/
def send (μ : V M) (c : ListCoins d M) : (Position m M → V (2 ^ m)) × (Position m M → F2) :=
  (fun a => d.point c.1 (c.2 a), (fun a => d.f c.1 (d.point c.1 (c.2 a))) + fun a => μ a.1)

/-- At each of its positions in each list, an output looks up the published bit and the 4m names of the term. -/
abbrev Lookup (m J : ℕ) : Type := (Fin J × Fin (8 * 2 ^ m)) × Option (Fin (4 * m))

def tables (sent : Fin J → (Position m M → V (2 ^ m)) × (Position m M → F2)) (r : Fin M) (j : Lookup m J)
    (q : Name (2 ^ m)) : F2 :=
  j.2.elim ((sent j.1.1).2 (r, j.1.2)) fun _ => q.value ((sent j.1.1).1 (r, j.1.2))

def pointers (c : Fin J → ListCoins d M) (i : Fin J × Option (Fin (4 * m))) : Name (2 ^ m) :=
    i.2.elim (none, 0) (d.term (c i.1).1)

def combine (z : Lookup m J → F2) : F2 := ∏ p, (∏ o, z (p, o) + 1)

def receive (μ : V M) (c : Fin J → ListCoins d M) : V M :=
  fun r => combine fun j => tables (fun t => send d μ (c t)) r j (pointers d c (j.1.1, j.2))

theorem isShift_tables : IsShift (tables (m := m) (J := J) (M := M)) := .pi fun r => .pi fun ⟨p, o⟩ => .pi fun ⟨i, b⟩ => by
  cases o <;> cases i <;> simp only [tables, Option.elim, Name.value] <;> fun_prop

theorem hasProg_combine : HasProg (combine (m := m) (J := J)) (J * (8 * 2 ^ m) * (4 * m + 1 + 1)) :=
  (HasProg.prod_const univ fun p _ => (HasProg.prod_const univ fun o _ =>
    IsAffine.hasProg (f := fun z : Lookup m J → F2 => z (p, o)) (by fun_prop)).add_const 1).mono (by simp)

/-- The labels hide the message. -/
theorem send_hides (few : M * (8 * 2 ^ m) ≤ 2 ^ L) (μ : V M) : law (send d μ) ≈[2 ^ L, 1 / 2 ^ L]
    law fun p : ListCoins d M × (Position m M → F2) => (fun a => d.point p.1.1 (p.1.2 a), p.2) := by
  have shifted := Indist.map_shift (d.random (Position m M) (by simpa using few))
    (f := fun p => (p.1, p.2 + fun a : Position m M => μ a.1)) (by fun_prop)
  rw [law_map, law_map] at shifted
  rw [← law_comp_snd (Ξ := ListCoins d M) fun _ => law_add_right fun a : Position m M => μ a.1]
  exact shifted

/-- With 8k draws, a bit is lost with probability at most 2^-k. -/
theorem receive_is_correct (k : ℕ) (μ : V M) :
    ((unif (Fin (8 * k) → ListCoins d M)).pr fun c => receive d μ c ≠ μ) ≤ M * (1 / 2 ^ k) := by
  let Missed (r : Fin M) (c : ListCoins d M) : Prop := ∀ i, ¬termValue (d.term c.1) (d.point c.1 (c.2 (r, i))) = 1
  have once (r) : (unif _).pr (Missed r) ≤ 1 - 1 / 8 := by
    refine le_of_eq_of_le ?_ (term_is_missed_le d)
    rw [pr_unif_prod, ← law_restrict (Ω := d.Ξ) (e := fun i => ((r, i) : Position m M)) fun _ _ e => (Prod.mk.inj e).2]
    simp only [pr_law, Missed]
  have always (r) : ((unif (Fin (8 * k) → ListCoins d M)).pr fun c => ∀ t, Missed r (c t)) ≤ 1 / 2 ^ k := by
    rw [pr_unif_forall (Missed r), Fintype.card_fin]
    exact (pow_le_pow_left₀ (Law.pr_nonneg ..) (once r) _).trans (missed_le (by norm_num) (by push_cast; linarith))
  have union := Law.pr_exists_le_card_mul_const _ always
  rw [Fintype.card_fin] at union
  refine le_trans (Law.pr_mono _ fun c wrong => by_contra fun none => wrong (funext fun r => ?_)) union
  simp only [receive, combine, Fintype.prod_option]
  exact product_is_message (ι := Fin (8 * k) × Fin (8 * 2 ^ m))
    (label := fun p => d.f (c p.1).1 (d.point (c p.1).1 ((c p.1).2 (r, p.2))))
    (term := fun p => termValue (d.term (c p.1).1) (d.point (c p.1).1 ((c p.1).2 (r, p.2))))
    (fun p => d.never_errs _ _) (by_contra fun h => none ⟨r, fun t i holds => h ⟨(t, i), holds⟩⟩) (μ r)

theorem received_is_pseudorandom {ℓ : ℕ} (level : 2 * ℓ + m + 6 ≤ L) : PseudorandomGiven (2 ^ ℓ) (1 / 2 ^ ℓ)
    (fun p : V (2 ^ ℓ) × (Fin (8 * (ℓ + (ℓ + 2))) → ListCoins d (2 ^ ℓ)) => tables fun t => send d p.1 (p.2 t))
    fun p => receive d p.1 p.2 := by
  have up {i : ℕ} (h : i ≤ L) : 2 ^ i ≤ 2 ^ L := Nat.pow_le_pow_right two_pos h
  have few : 2 ^ ℓ * (8 * 2 ^ m) ≤ 2 ^ L := le_of_eq_of_le (by ring) (up (show ℓ + m + 3 ≤ L by omega))
  have hides (μ) := (Indist.pi fun _ : Fin (8 * (ℓ + (ℓ + 2))) => send_hides d few μ).map_shift isShift_tables
  simp only [law_map, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hides
  have random := pseudorandomGiven_of_hidden (dec := receive d) hides fun μ =>
    close_of_agree (receive_is_correct d _ μ) fun c right => by rw [not_not.1 right]
  have draws : ((8 * (ℓ + (ℓ + 2)) : ℕ) * (1 / 2 ^ L) : ℝ) ≤ 1 / 2 ^ ℓ / 4 := by
    have count : 8 * (ℓ + (ℓ + 2)) * (2 ^ ℓ * 4) ≤ 2 ^ L := calc
      _ ≤ 16 * 2 ^ ℓ * (2 ^ ℓ * 4) := Nat.mul_le_mul_right _ (by have : ℓ < 2 ^ ℓ := ℓ.lt_two_pow_self; omega)
      _ = 2 ^ (2 * ℓ + 6) := by ring
      _ ≤ 2 ^ L := up (by omega)
    rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast count
  have errors : ((2 ^ ℓ : ℕ) * (1 / 2 ^ (ℓ + (ℓ + 2))) : ℝ) = 1 / 2 ^ ℓ / 4 := by
    rw [pow_add, pow_add]; push_cast; field_simp; norm_num
  refine Indist.mono random (up (by omega)) ?_
  linarith only [draws, errors, show (0 : ℝ) < 1 / 2 ^ ℓ by positivity]

/-- **The short key.** The terms of O(ℓ) draws are the key of a generator at level ℓ, of size polynomial in N. -/
theorem short_key {ℓ lam : ℕ} (d : Draw m L) (level : 2 * ℓ + m + 6 ≤ L) (long : 8 * (ℓ + (ℓ + 2)) * (4 * m + 1) * (m + 2) ≤ lam)
    (short : lam ≤ 2 ^ m) : Nonempty (Generator lam (2 ^ ((2 * m + 4) * 20)) ℓ) := by
  have up {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have random := received_is_pseudorandom d level
  generalize 8 * (ℓ + (ℓ + 2)) = J at long random
  have lookups : J * (8 * 2 ^ m) * (4 * m + 1 + 1) ≤ 2 ^ (2 * m + 4) := calc
    _ ≤ J * (8 * 2 ^ m) * ((4 * m + 1) * (m + 2)) := Nat.mul_le_mul_left _ (by linarith only [m.zero_le, (m ^ 2).zero_le])
    _ = 8 * 2 ^ m * (J * (4 * m + 1) * (m + 2)) := by ring
    _ ≤ 16 * 2 ^ m * 2 ^ m := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (long.trans short)
    _ = _ := by ring
  rw [pow_mul]
  refine Equations.generator_of_lookups (Ω := V (2 ^ ℓ) × (Fin J → ListCoins d (2 ^ ℓ))) (fun p => pointers d p.2)
    (fun p => tables fun t => send d p.1 (p.2 t)) (fun j => (j.1.1, j.2))
      (hasProg_combine.mono lookups) random (Name.fits_in_bits m)
    (by simpa using long) (up (i := 1) (by omega)) (le_trans ?_ lookups) (up (by omega)) (short.trans (up (by omega)))
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

end LearningDnf.SearchForTerm
