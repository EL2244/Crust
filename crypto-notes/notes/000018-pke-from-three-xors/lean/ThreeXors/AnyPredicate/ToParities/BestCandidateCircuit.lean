import ThreeXors.AnyPredicate.ToParities.ScoreOfCandidate
import ThreeXors.ThreeObjects.InvertingToDistinguishing.CircuitForPredictor

/-! # A circuit for the best candidate

The score `candidateScore` of a candidate key is the number of samples that count against it. The function
`bestCandidate` selects from a list a candidate with the lowest score, and `hasCirc_bestCandidate` shows that it has a
circuit of polynomial size.

The main theorem does not need this file. -/

set_option synthInstance.maxSize 4096
noncomputable section
namespace NoisyPredicate
open Pke KeySearch Finset Classical
open AnyPredicate (Hyperedge)

variable {u k n τ : ℕ} {T : Type} [Finite T] [Nonempty T] {α : Type} [Bits α]

/-- Every function of the output y of one sample and of the bits of a candidate x at its positions a has a small
circuit. -/
theorem hasCirc_test_of_sample (hu : u ≤ τ) (hk : k ≤ τ) (q : V k × F2 → F2) {a : α → Hyperedge u k} {y : α → F2}
    {x : α → Key u} (ha : IsProj a) (hy : IsProj y) (hx : IsProj x) :
    HasCirc (fun w => q (fun l => x w (a w l), y w)) (2 ^ (3 * τ + 4)) := by
  -- Look up the k bits of the candidate, and then look up the result in the table of q.
  have look {b : α → V u} (hb : IsProj b) : HasCirc (fun w => x w (b w)) (2 ^ u * (u + 2)) :=
    (HasCirc.lookup (s := 0) (t := 0) hx.hasCirc hb.hasCirc).mono (by simp)
  have tq : HasCirc q (2 ^ k * 2 * (k + 1 + 2)) := (HasCirc.table q).mono (by simp)
  have l := HasCirc.pi_const (δ := fun _ : Fin k => F2) (f := fun w j => x w (a w j)) fun j =>
    look (b := fun w => a w j) (by fun_prop)
  rw [Fintype.card_fin] at l
  refine (tq.comp (l.prodMk (hy.hasCirc (s := 0)))).mono ?_
  have p0 := Nat.two_pow_pos τ
  have k2 : k + 1 + 2 ≤ 2 ^ (2 + τ) := absorb_factor 2 (c := 4) (by have := le_two_pow_of_le hk; omega)
  have u2 : u + 2 ≤ 2 ^ (2 + τ) := absorb_factor 2 (c := 4) (by have := le_two_pow_of_le hu; omega)
  have a1 := raise_exponent (3 * τ + 3)
    (mul_le_two_pow_add (mul_le_two_pow_add (Nat.pow_le_pow_right two_pos hk) (show 2 ≤ 2 ^ 1 by decide)) k2)
  have a2 := raise_exponent (3 * τ + 3)
    (mul_le_two_pow_add (le_two_pow_of_le hk) (mul_le_two_pow_add (Nat.pow_le_pow_right two_pos hu) u2))
  exact raise_exponent _ (absorb_factor 1 (c := 2) (x := 3 * τ + 3) (by omega))

/-- Bounds the size of a circuit that runs up to 2 · 2^τ such tests and counts the results. -/
theorem score_circuit_size_le {N : ℕ} (h : N ≤ 2 * 2 ^ τ) :
    N * (2 ^ (3 * τ + 4) + 3 * (N + 1) + 2) + 1 ≤ 2 ^ (4 * τ + 10) := by
  have h1 := absorb_factor 1 h
  have h2 := raise_exponent (3 * τ + 4) h1
  have p0 := Nat.two_pow_pos (3 * τ + 4)
  have h3 : 2 ^ (3 * τ + 4) + 3 * (N + 1) + 2 ≤ 2 ^ (4 + (3 * τ + 4)) := absorb_factor 4 (c := 16) (by omega)
  have h4 := raise_exponent (4 * τ + 9) (mul_le_two_pow_add h1 h3)
  have p1 := Nat.two_pow_pos (4 * τ + 9)
  exact raise_exponent _ (absorb_factor 1 (c := 2) (x := 4 * τ + 9) (by omega))

/-- The score of the candidate x: the number of samples in vw that count against it, with the coins θ. -/
def candidateScore (P : V k → T → F2) (θ : Fin n → T × T) (vw : View u k n) (x : Key u) : ℕ :=
  ptNum fun r => ptSc P (meanAt P x (vw.1 r)) (vw.2 r) (θ r)

theorem indicator_bit_eq_one_iff (p : Prop) : ((if p then (1 : F2) else 0) = 1) ↔ p := by
  by_cases h : p
  · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]; exact ⟨fun c => absurd c (by decide), fun c => absurd c h⟩

/-- For fixed coins, every function of the score has a small circuit in the samples and the candidate. -/
theorem hasCirc_fun_of_candidateScore (hu : u ≤ τ) (hk : k ≤ τ) (hn : n ≤ 2 ^ τ) (P : V k → T → F2) (θ : Fin n → T × T)
    (φ : ℕ → F2) :
    HasCirc (fun w : View u k n × Key u => φ (candidateScore P θ w.1 w.2)) (2 ^ (4 * τ + 10)) := by
  have hb (r : Fin n) := hasCirc_test_of_sample (α := View u k n × Key u) hu hk
    (fun q => if ptSc P (mean P q.1) q.2 (θ r) then 1 else 0)
    (a := fun w => w.1.1 r) (y := fun w => w.1.2 r) (x := fun w => w.2) (by fun_prop) (by fun_prop) (by fun_prop)
  have S := Prediction.symm hb φ (fun w => candidateScore P θ w.1 w.2) fun w => by
    unfold candidateScore ptNum
    refine congrArg Finset.card (Finset.ext fun r => ?_)
    rw [mem_filter, mem_filter]
    exact and_congr Iff.rfl (indicator_bit_eq_one_iff _).symm
  rw [Fintype.card_fin] at S
  exact S.mono (score_circuit_size_le (by omega))

/-- A holds less often than B exactly if more than half of the 2n bits "B holds" and "A fails" are 1. So comparing two
scores is one majority. -/
theorem count_lt_count_iff_majority (A B : Fin n → Prop) (b : Fin n ⊕ Fin n → F2) (h1 : ∀ r, b (.inl r) = 1 ↔ B r)
    (h0 : ∀ r, b (.inr r) = 1 ↔ ¬A r) :
    ptNum A < ptNum B ↔ n < (univ.filter fun i => b i = 1).card := by
  have e : (univ.filter fun i => b i = 1).card = ptNum B + #{r | ¬A r} := by
    unfold ptNum
    rw [card_filter, card_filter, card_filter, Fintype.sum_sum_type]
    congr 1
    · exact sum_congr rfl fun r _ => if_congr (h1 r) rfl rfl
    · exact sum_congr rfl fun r _ => if_congr (h0 r) rfl rfl
  have t := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) A
  rw [card_univ, Fintype.card_fin] at t
  have t' : ptNum A + #{r | ¬A r} = n := t
  omega

/-- A small circuit compares the scores of two candidates. -/
theorem hasCirc_candidateScore_lt (hu : u ≤ τ) (hk : k ≤ τ) (hn : n ≤ 2 ^ τ) (P : V k → T → F2) (θ : Fin n → T × T) :
    HasCirc (fun w : View u k n × Key u × Key u =>
      if candidateScore P θ w.1 w.2.1 < candidateScore P θ w.1 w.2.2 then (1 : F2) else 0) (2 ^ (4 * τ + 10)) := by
  let b (i : Fin n ⊕ Fin n) (w : View u k n × Key u × Key u) : F2 :=
    i.elim (fun r => if ptSc P (meanAt P w.2.2 (w.1.1 r)) (w.1.2 r) (θ r) then 1 else 0)
      fun r => @ite _ (¬ptSc P (meanAt P w.2.1 (w.1.1 r)) (w.1.2 r) (θ r)) (propDecidable _) 1 0
  have hb (i) : HasCirc (b i) (2 ^ (3 * τ + 4)) := by
    rcases i with r | r
    · exact hasCirc_test_of_sample (α := View u k n × Key u × Key u) hu hk
        (fun q => if ptSc P (mean P q.1) q.2 (θ r) then 1 else 0) (a := fun w => w.1.1 r) (y := fun w => w.1.2 r)
        (x := fun w => w.2.2) (by fun_prop) (by fun_prop) (by fun_prop)
    · exact hasCirc_test_of_sample (α := View u k n × Key u × Key u) hu hk
        (fun q => @ite _ (¬ptSc P (mean P q.1) q.2 (θ r)) (propDecidable _) 1 0) (a := fun w => w.1.1 r)
        (y := fun w => w.1.2 r) (x := fun w => w.2.1) (by fun_prop) (by fun_prop) (by fun_prop)
  have S := Prediction.symm hb (fun z => if n < z then (1 : F2) else 0) _ fun _ => rfl
  rw [show Fintype.card (Fin n ⊕ Fin n) = n + n by simp] at S
  refine (S.mono (score_circuit_size_le (by omega))).congr fun w => ?_
  exact if_congr
    (count_lt_count_iff_majority _ _ (fun i => b i w) (fun r => indicator_bit_eq_one_iff _)
      fun r => indicator_bit_eq_one_iff _) rfl rfl

variable {L : Type} [Fintype L]

/-- A candidate whose score is at most that of every candidate with an index in the given list. Here w consists of the
samples and the candidates. -/
def bestCandidate (P : V k → T → F2) (θ : Fin n → T × T) (w : View u k n × (L → Key u)) : List L → Key u
  | [] => if h : Nonempty L then w.2 h.some else 0
  | l :: t =>
    if candidateScore P θ w.1 (w.2 l) < candidateScore P θ w.1 (bestCandidate P θ w t) then w.2 l
    else bestCandidate P θ w t

/-- The best candidate is one of the candidates. -/
theorem bestCandidate_mem (P : V k → T → F2) (θ : Fin n → T × T) (w : View u k n × (L → Key u)) (h : Nonempty L) :
    ∀ t, ∃ l, bestCandidate P θ w t = w.2 l
  | [] => ⟨h.some, dite_eq_left h⟩
  | l :: t => by
    unfold bestCandidate
    split
    · exact ⟨l, rfl⟩
    · exact bestCandidate_mem P θ w h t

theorem candidateScore_bestCandidate_le (P : V k → T → F2) (θ : Fin n → T × T) (w : View u k n × (L → Key u)) (l : L) :
    ∀ t, l ∈ t → candidateScore P θ w.1 (bestCandidate P θ w t) ≤ candidateScore P θ w.1 (w.2 l)
  | [], h => absurd h List.not_mem_nil
  | l' :: t, h => by
    unfold bestCandidate
    rcases List.mem_cons.1 h with e | e
    · subst e
      split
      · exact le_rfl
      · omega
    · have := candidateScore_bestCandidate_le P θ w l t e
      split
      · omega
      · exact this

/-- The best candidate is found with one comparison for each entry of the list. -/
theorem hasCirc_bestCandidate (hu : u ≤ τ) (hk : k ≤ τ) (hn : n ≤ 2 ^ τ) (P : V k → T → F2) (θ : Fin n → T × T) :
    ∀ t : List L, HasCirc (fun w : View u k n × (L → Key u) => bestCandidate P θ w t) (t.length * 2 ^ (4 * τ + 12))
  | [] => by
    by_cases h : Nonempty L
    · exact (IsProj.hasCirc (f := fun w : View u k n × (L → Key u) => w.2 h.some) (by fun_prop)).congr
        fun w => dite_eq_left h
    · exact ((IsProj.const (0 : Key u)).hasCirc).congr fun w => dite_eq_right h
  | l :: t => by
    -- Compute the best candidate of the tail once, compare it with candidate l, and keep the better of the two.
    have ih := hasCirc_bestCandidate hu hk hn P θ t
    have c := (hasCirc_candidateScore_lt hu hk hn P θ).comp_proj
        (f := fun w : (View u k n × (L → Key u)) × Key u => (w.1.1, w.1.2 l, w.2)) (by fun_prop)
    have r := HasCirc.ite c
      (IsProj.hasCirc (s := 0) (f := fun w : (View u k n × (L → Key u)) × Key u => w.1.2 l) (by fun_prop))
      (IsProj.hasCirc (s := 0) (f := fun w : (View u k n × (L → Key u)) × Key u => w.2) (by fun_prop))
    have l2 : len (Key u) = 2 ^ u := by simp
    rw [l2] at r
    refine ((HasCirc.share ih r).congr fun w => ?_).mono ?_
    · by_cases e : candidateScore P θ w.1 (w.2 l) < candidateScore P θ w.1 (bestCandidate P θ w t)
      · exact (ite_eq_left e).trans (ite_eq_left (ite_eq_left e)).symm
      · exact (ite_eq_right e).trans (ite_eq_right fun q => absurd ((ite_eq_right e).symm.trans q) (by decide)).symm
    · have a := raise_exponent (4 * τ + 10) (Nat.pow_le_pow_right two_pos hu)
      have b : 2 ^ (4 * τ + 10) + 0 + 0 + 3 * 2 ^ u ≤ 2 ^ (4 * τ + 12) :=
        raise_exponent _ (absorb_factor 2 (c := 4) (x := 4 * τ + 10) (by omega))
      rw [List.length_cons, Nat.add_mul, one_mul]
      omega

end NoisyPredicate
