import NikeParties.Attack.Eavesdropper
import NikeParties.Fixed.Concentration

/-!
# Insecurity for more than `k` parties (Section 7.3)

The repeated experiment is an execution followed by an attack. Eve simulates a sequence of these, and treats the real
execution as a random member of it. Her running time is not considered here.

The paper uses the attack of Theorem 6.1. We use one that is at least as good as any with that number of queries. This
spares her from knowing the list size, which a protocol may respect relative to some oracles and not to others: her one
attack meets the bound for each of the protocols whose lists are cut down to `1, …, N` keys.
-/

noncomputable section

namespace NikeParties

open Cryptography (Possible given)
open Cryptography.QueryAlg

/-- The lists of `P` have at most `s` keys, and yet `E` misses the bound `(ρ / s) ^ (k / d)` by more than `ε`. -/
def FallsShort (k d : ℕ) (ε : ℝ) (P : Protocol (k + d) (List Word))
    (E : Transcript (k + d) → Law (Fin (k + d) × Word)) : Prop :=
  ∃ s, (∀ e ∈ P.execution.support, ∀ i, e.2 i ≠ [] ∧ (e.2 i).length ≤ s) ∧ P.success E < φ k d s P.agreement - ε

namespace Fixed

variable {k d m N q : ℕ}

/-! ## One attack for all list sizes -/

/-- An empty list is replaced by a default one. -/
def orDefault (list : List Word) : List Word := if list = [] then [[]] else list

/-- Some key is among the first `s` of every list. -/
def AgreeWithin (s : ℕ) (e : Outcome m) : Prop := ∃ z, ∀ i, z ∈ (orDefault (e.2 i)).take s

/-- The guessed key is on the list of the named party. -/
def Hits (e : Outcome m) (guess : Fin m × Word) : Prop := guess.2 ∈ orDefault (e.2 guess.1)

/-- A deterministic eavesdropper. -/
abbrev Attacker (m : ℕ) : Type := Transcript m → Alg (Fin m × Word)

/-- Her probability of success relative to one oracle. -/
def hitRate (P : OracleProtocol m) (E : Attacker m) (T : Table) : ℝ :=
  (P.withTable T).execution.pr fun e => Hits e ((E e.1).run T.answer)

/-- With an oracle drawn from `μ`, the attack comes within `1 / N` of the bound for each list size up to `N`. -/
def MeetsBounds (N : ℕ) (P : OracleProtocol (k + d)) (μ : Law Table) (E : Attacker (k + d)) : Prop :=
  ∀ s : Fin N,
    φ k d (s + 1) (μ.ex fun T => (P.withTable T).execution.pr (AgreeWithin (s + 1))) - 1 / N ≤ μ.ex (hitRate P E)

/-- With an oracle drawn from `μ`, no attack with `q` queries on one of the first `d` parties does better than `E`. -/
def IsBest (q : ℕ) (P : OracleProtocol (k + d)) (μ : Law Table) (E : Attacker (k + d)) : Prop :=
  ∀ (j : Fin d) (A : Transcript (k + d) → Alg Word), (∀ τ, (A τ).AtMost q) →
    μ.ex (hitRate P fun τ => (A τ).map (alice k j, ·)) ≤ μ.ex (hitRate P E)

/-- Theorem 6.1 with `γ = 1 / N`, for all list sizes at once. -/
theorem IsBest.meetsBounds [NeZero d] {L : ℕ} {P : OracleProtocol (k + d)} {fixed : View} {E : Attacker (k + d)}
    (best : IsBest (attackQueries k (N ^ 2)) P (given (randomTable k L) fixed) E) (hdk : d ≤ k) (few : P.AsksAtMost N)
    (possible : Possible (randomTable k L) fixed) : MeetsBounds N P (given (randomTable k L) fixed) E := by
  let cut (s : ℕ) : OracleProtocol (k + d) :=
    { P with derive := fun i state τ => (P.derive i state τ).map fun list => (orDefault list).take (s + 1) }
  have asks (s) : (cut s).AsksAtMost N :=
    let ⟨a, b, c, total, setup, gen, derive⟩ := few
    ⟨a, b, c, total, setup, gen, fun i state τ => (derive i state τ).map _⟩
  have size (s T) : ((cut s).withTable T).HasListSize (s + 1) := fun i state τ => by
    simp only [cut, OracleProtocol.withTable, run_map, orDefault]
    split_ifs with h <;> simp [h]
  have execution (s T) : ((cut s).withTable T).execution =
      (P.withTable T).execution.map fun e => (e.1, fun i => (orDefault (e.2 i)).take (s + 1)) := by
    simp only [cut, Protocol.execution, OracleProtocol.withTable, run_map, Law.bind_map, Law.map_map]
  intro s
  obtain ⟨j, A, cheap, wins⟩ :=
    exists_eavesdropper hdk s.pos (Nat.le_self_pow two_ne_zero N) possible (asks s) (size s)
  rw [Nat.cast_pow, sq (N : ℝ), div_self_mul_self', ← one_div] at wins
  simp only [Protocol.agreement, execution] at wins
  refine (wins.trans (Law.ex_mono _ fun T => ?_)).trans (best j A cheap)
  simp only [OracleProtocol.hitRate, Protocol.success, execution, hitRate, run_map]
  exact (P.withTable T).execution.pr_mono fun e => List.mem_of_mem_take

/-! ## The eavesdropper -/

/-- The repeated experiment: execute the protocol, and run the attack that belongs to the partial oracle. -/
def attempt (P : OracleProtocol m) (E : View → Attacker m) (fixed : View) (tapes : Word × (Fin m → Word)) :
    Alg (Outcome m × Fin m × Word) :=
  (execute P tapes).bind fun e => (E fixed e.1).map (e, ·)

/-- Eve makes a random number of attempts of her own, fewer than `t`, and then attacks the real transcript. -/
def eavesdropper (P : OracleProtocol m) (E : View → Attacker m) (t : ℕ) [NeZero t] : Law (Attacker m) :=
  (earlierCoins (allTapes P) t).map fun tapes τ => (repetitions (attempt P E) tapes []).bind (E · τ)

theorem atMost_attempt {P : OracleProtocol m} {E : View → Attacker m} (few : P.AsksAtMost N)
    (cheap : ∀ fixed τ, (E fixed τ).AtMost q) (fixed tapes) : (attempt P E fixed tapes).AtMost (N + q) :=
  (atMost_execute few tapes).bind fun _ => (cheap _ _).map _

variable {P : OracleProtocol (k + d)} {E : View → Attacker (k + d)} {μ : Law Table} {t : ℕ} [NeZero t]

/-- **Inequality (7.2).** Lemma 7.1 concerns expectations, so we apply it to the tangent of `φ` at `β`. It follows that
there are few oracles relative to which the parties agree with probability `β` and Eve stays `2 / N` below `φ β`. -/
theorem pr_below_tangent_le (hd : 1 ≤ d) (hdk : d ≤ k) (few : ∀ fixed tapes, (attempt P E fixed tapes).AtMost q)
    (meets : ∀ fixed, Possible μ fixed → MeetsBounds N P (given μ fixed) (E fixed)) (ht : 2 * (k + 1) ^ 2 * N ^ 3 ≤ t)
    (s : Fin N) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    (μ.pr fun T => β ≤ (P.withTable T).execution.pr (AgreeWithin (s + 1)) ∧
      (eavesdropper P E t).ex (hitRate P · T) ≤ φ k d (s + 1) β - 2 / N) ≤ 1 / 4 ^ (2 * N) := by
  classical
  have N0 : (0 : ℝ) < N := by exact_mod_cast s.pos
  obtain ⟨a, a0, ak, tangent⟩ := exists_tangent hd hdk (s + 1) h0 h1
  let ρ (T : Table) := (P.withTable T).execution.pr (AgreeWithin (s + 1))
  let score (w : Outcome (k + d) × Fin (k + d) × Word) : ℝ :=
    (if Hits w.1 w.2 then 1 else 0) - (φ k d (s + 1) β + a * ((if AgreeWithin (s + 1) w.1 then 1 else 0) - β))
  have mean (fixed : View) : meanScore (allTapes P) (attempt P E) score fixed =
      fun T => hitRate P (E fixed) T - (φ k d (s + 1) β + a * (ρ T - β)) := funext fun T => by
    simp only [meanScore, attempt, score, run_bind, run_map, hitRate, ρ, execution_eq_execute, Law.pr_eq, Law.ex_map,
      Law.ex_sub, Law.ex_add, Law.ex_const_mul, Law.ex_const]
  have fair (fixed : View) (possible : Possible μ fixed) :
      -(1 / N) ≤ (given μ fixed).ex (meanScore (allTapes P) (attempt P E) score fixed) := by
    simp only [mean, Law.ex_sub, Law.ex_add, Law.ex_const_mul, Law.ex_const]
    linarith [meets fixed possible s, tangent ((given μ fixed).ex ρ) (Law.ex_nonneg _ _ fun _ => Law.pr_nonneg ..)]
  have bounded (v w) : score v - score w ≤ k + 1 := by
    simp only [score]
    split_ifs <;> linarith
  have rare := concentration (γ := 1 / N) t few bounded (by positivity) (by positivity)
    fun fixed possible _ => fair fixed possible
  refine le_trans (μ.pr_mono ?_) (rare.trans (exp_neg_two_mul_le ?_))
  · rintro T ⟨agree, low⟩
    simp only [eavesdropper, Law.ex_map, hitRate, run_bind, div_eq_mul_one_div (2 : ℝ)] at low
    simp only [mean, hitRate, Law.ex_sub, Law.ex_const]
    linarith [mul_nonneg a0 (sub_nonneg.2 agree)]
  · calc ((2 * N : ℕ) : ℝ) = (1 / N) ^ 2 * (2 * (k + 1) ^ 2 * N ^ 3 : ℕ) / (k + 1) ^ 2 := by push_cast; field_simp
      _ ≤ _ := by gcongr

/-- The bound is at most `1 / s`, so long lists can be ignored. -/
theorem φ_le_one_div (hd : 1 ≤ d) (hdk : d ≤ k) (s : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : φ k d s ρ ≤ 1 / s := by
  have p1 : (1 : ℝ) ≤ k / d := (one_le_div (Nat.cast_pos.2 hd)).2 (Nat.cast_le.2 hdk)
  have le : ρ / s ≤ 1 / s := div_le_div_of_nonneg_right h1 s.cast_nonneg
  exact (Real.rpow_le_self_of_le_one (div_nonneg h0 s.cast_nonneg)
    (le.trans (by simpa using s.cast_inv_le_one)) p1).trans le

theorem exists_multiple_below (hN : 1 ≤ N) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∃ i : Fin (N + 1), (i / N : ℝ) ≤ ρ ∧ ρ - 1 / N ≤ (i / N : ℝ) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨⟨⌊ρ * N⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (mul_le_of_le_one_left N0.le h1))⟩,
    (div_le_iff₀ N0).2 (Nat.floor_le (by positivity)), ?_⟩
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ N0]
  exact (Nat.lt_floor_add_one _).le

/-- If Eve falls short, then she does so by `2 / N` at a multiple of `1 / N` just below the agreement probability. -/
theorem exists_grid_point (hd : 1 ≤ d) (hdk : d ≤ k) (hN : 1 ≤ N) {Eve : Law (Attacker (k + d))} {T : Table}
    (h : FallsShort k d ((k + 2) / N) (P.withTable T) fun τ => Eve.map fun E => (E τ).run T.answer) :
    ∃ (s : Fin N) (i : Fin (N + 1)), (i / N : ℝ) ≤ (P.withTable T).execution.pr (AgreeWithin (s + 1)) ∧
      Eve.ex (hitRate P · T) ≤ φ k d (s + 1) (i / N) - 2 / N := by
  obtain ⟨s, size, short⟩ := h
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have agreement : (P.withTable T).agreement = (P.withTable T).execution.pr (AgreeWithin s) :=
    Law.pr_congr_support _ fun e he => by
      simp only [AgreeWithin, orDefault, (size e he _).1, ite_false, List.take_of_length_le (size e he _).2]
  have success : ((P.withTable T).success fun τ => Eve.map fun E => (E τ).run T.answer) = Eve.ex (hitRate P · T) :=
    (Law.ex_comm ..).trans <| Eve.ex_congr fun E =>
      Law.pr_congr_support (E := fun e : Outcome (k + d) => ((E e.1).run T.answer).2 ∈ e.2 ((E e.1).run T.answer).1) _
        fun e he => by simp only [Hits, orDefault, (size e he _).1, ite_false]
  rw [agreement, success, add_div, div_eq_mul_one_div (k : ℝ)] at short
  have hit0 : 0 ≤ Eve.ex (hitRate P · T) := Eve.ex_nonneg _ fun _ => Law.pr_nonneg ..
  obtain _ | s := s
  · obtain ⟨e, he⟩ := (P.withTable T).execution.support_nonempty
    simpa using size e he ⟨0, by omega⟩
  have ρ0 := (P.withTable T).execution.pr_nonneg (AgreeWithin (s + 1))
  have ρ1 := (P.withTable T).execution.pr_le_one (AgreeWithin (s + 1))
  have small : s < N := by
    by_contra! large
    have := (φ_le_one_div hd hdk (s + 1) ρ0 ρ1).trans (one_div_le_one_div_of_le N0 (Nat.cast_le.2 (by omega)))
    have : (0 : ℝ) ≤ k * (1 / N) ∧ (1 / N : ℝ) ≤ 2 / N := ⟨by positivity, by gcongr; norm_num⟩
    linarith [this.1, this.2]
  obtain ⟨i, below, near⟩ := exists_multiple_below hN ρ0 ρ1
  have slope := φ_le_ex hd hdk (s + 1) ρ0 ρ1 (.pure ()) (X := fun _ => i / N) (fun _ => by positivity)
    (δ := 1 / N) (by positivity) near
  exact ⟨⟨s, small⟩, i, below, by rw [Law.ex_pure] at slope; linarith⟩

/-- **Proposition 7.3,** for one protocol: Eve meets the bound relative to all but a tiny fraction of the oracles. This
is a union bound over the list sizes and the tangents. -/
theorem pr_fallsShort_le (hd : 1 ≤ d) (hdk : d ≤ k) (hN : 1 ≤ N)
    (few : ∀ fixed tapes, (attempt P E fixed tapes).AtMost q)
    (meets : ∀ fixed, Possible μ fixed → MeetsBounds N P (given μ fixed) (E fixed)) (ht : 2 * (k + 1) ^ 2 * N ^ 3 ≤ t) :
    (μ.pr fun T => FallsShort k d ((k + 2) / N) (P.withTable T) fun τ =>
      (eavesdropper P E t).map fun A => (A τ).run T.answer) ≤ 1 / 4 ^ N := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have grid : ((N + 1 : ℕ) : ℝ) ≤ 2 ^ N := by exact_mod_cast N.lt_two_pow_self
  calc _ ≤ Fintype.card (Fin N) * (Fintype.card (Fin (N + 1)) * (1 / 4 ^ (2 * N) : ℝ)) :=
        (μ.pr_mono fun T => exists_grid_point hd hdk hN).trans <| μ.pr_exists_le_card_mul_const fun s =>
          μ.pr_exists_le_card_mul_const fun i => pr_below_tangent_le hd hdk few meets ht s (by positivity)
            ((div_le_one N0).2 (Nat.cast_le.2 i.is_le))
    _ ≤ 2 ^ N * (2 ^ N * (1 / 4 ^ (2 * N) : ℝ)) := by
        rw [Fintype.card_fin, Fintype.card_fin]
        gcongr
        exact (Nat.cast_le.2 N.le_succ).trans grid
    _ = _ := by rw [← mul_assoc, ← mul_pow, two_mul N, pow_add]; norm_num

end Fixed

end NikeParties
