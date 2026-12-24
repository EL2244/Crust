import NikeParties.Statements
import NikeParties.Attack.Imitate
import NikeParties.Basic.Infinite

/-!
# The whole attack (Section 6.5)

Eve tries the short private keys and rehearses. Then she invents a first phase for Bob and runs him on the real
messages. Where she has no key to open a secret, she makes the secret up.
-/

noncomputable section

namespace NikeParties

open Cryptography (Agrees Possible given)
open Cryptography.QueryAlg

variable {k N : ℕ} {μ : Law Table} {fixed : View} {ε : ℝ}

/-- **All four steps,** for an oracle whose short private keys are known. The loss is `N / R`. Eve's choice `c` consists
of a pair of an Alice and a Bob, and a position on Bob's list. -/
theorem exists_eavesdroppers {d s R : ℕ} [NeZero d] [NeZero s] {P : OracleProtocol (k + d)} (hdk : d ≤ k) (hN : 1 ≤ N)
    (hR : N ≤ R) (hμ : IsIdeal k μ fixed ε) (hε : ε ≤ 1 / (16 * k ^ 2 * R)) (hP : P.AsksAtMost N)
    (size : ∀ T, (P.withTable T).HasListSize s) :
    ∃ Eve : Fin d × Fin s → Transcript (k + d) → Alg Word, (∀ c τ, (Eve c τ).AtMost (2489 * (k * R) ^ 3)) ∧
      φ k d s (μ.ex fun T => (P.withTable T).agreement) - N / R ≤
        (unif (Fin d × Fin s)).ex fun c => μ.ex (P.hitRate (alice k c.1) (Eve c)) := by
  have hk : 0 < k := (NeZero.pos d).trans_le hdk
  have R0 : 0 < R := hN.trans hR
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  let t := 32 * k ^ 2 * R
  let δ : ℝ := N / (8 * k * R)
  -- Step 1: the bad events are rare.
  have intersect (T) : (P.randomTapes t).pr (·.Intersect T) ≤ δ :=
    calc _ ≤ ((k + k : ℕ) : ℝ) * ((2 * N : ℕ) * (1 / t)) := (pr_intersect_le hP (by positivity) T).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (by positivity))
      _ = δ := by simp only [t, δ]; push_cast; field_simp; ring
  have luck : (N * 2 : ℕ) * (k * ε) ≤ δ :=
    calc _ ≤ (N * 2 : ℕ) * (k * (1 / (16 * k ^ 2 * R) : ℝ)) := by gcongr
      _ = δ := by simp only [δ]; push_cast; field_simp; ring
  -- Step 2: a Bob who makes up the hidden secrets finds Alice's key.
  have madeUp := φ_le_madeUpSuccess hdk hμ.product size (by positivity) intersect
    fun ω => (ω.pr_collide_le hk.ne' hμ hP).trans luck
  -- Steps 3 and 4: Eve can run that Bob.
  choose Eve cheap good using fun c : Fin d × Fin s => P.exists_imitator (r := 9 * R) (η := N / (4 * R)) hμ hP
    (bob_ne_alice hk.ne' c.1) c.2 intersect (fun ω => (ω.pr_guess_le hμ hP _).trans luck) (by
      rw [show ((9 * R : ℕ) : ℝ) * (N / (4 * R)) = 9 / 4 * N by push_cast; field_simp]
      push_cast
      linarith)
  refine ⟨Eve, fun c τ => (cheap c τ).mono ?_, le_trans ?_ (Law.ex_mono _ good)⟩
  · have one : 0 < k ^ 3 * R := by positivity
    have rehearsals : 2 * (k + d) * t ≤ 128 * (k ^ 3 * R) :=
      (Nat.mul_le_mul_right t (by omega : 2 * (k + d) ≤ 4 * k)).trans_eq (by simp only [t]; ring)
    calc _ ≤ 19 * R * (131 * (k ^ 3 * R) * R) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hR)
      _ = _ := by ring
  · have losses : (N / R : ℝ) = k * (2 * δ) + k * (2 * δ) + 2 * (N / (4 * R)) := by simp only [δ]; field_simp; ring
    have : 2 * δ ≤ k * (2 * δ) := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk)
    simp only [Law.ex_sub, Law.ex_const]
    linarith

/-- The private keys of fewer than `n` bits can all be tried with `2 ^ n` queries. -/
theorem exists_try_short_keys (n : ℕ) :
    ∃ A : Alg Unit, A.AtMost (2 ^ n) ∧ ∀ T (x : Word), x.length < n → .g x ∈ reads A T := by
  induction n with
  | zero => exact ⟨ret (), atMost_ret _, nofun⟩
  | succ n ih =>
    obtain ⟨A, cheap, shorter⟩ := ih
    let next := each fun i => (query (.pub ((words n).equivFin.symm i)) : Alg Word)
    refine ⟨next.bind fun _ => A, ((atMost_each_const fun _ => atMost_query (n := 0) _).bind fun _ => cheap).mono
      (by simp [pow_succ]; omega), fun T x hx => ?_⟩
    rw [reads_bind, Finset.mem_union, mem_reads_each]
    exact (Nat.lt_succ_iff_lt_or_eq.1 hx).symm.imp
      (fun length => ⟨(words n).equivFin ⟨x, mem_words.2 length⟩, by simp [query]⟩) (shorter T x)

/-- The number of queries with which Eve loses only `N / R` against a protocol with `N` queries. -/
def attackQueries (k R : ℕ) : ℕ := 2553 * (k * R) ^ 3

/-- Eve first tries the short private keys. Whatever she sees, the oracle is then of the kind that the four steps need,
and `φ` is convex. -/
theorem exists_eavesdropper {d s R L : ℕ} [NeZero d] [NeZero s] {P : OracleProtocol (k + d)} (hdk : d ≤ k) (hN : 1 ≤ N)
    (hR : N ≤ R) (possible : Possible (randomTable k L) fixed) (hP : P.AsksAtMost N)
    (size : ∀ T, (P.withTable T).HasListSize s) :
    ∃ (j : Fin d) (Eve : Transcript (k + d) → Alg Word), (∀ τ, (Eve τ).AtMost (attackQueries k R)) ∧
      φ k d s ((given (randomTable k L) fixed).ex fun T => (P.withTable T).agreement) - N / R ≤
        (given (randomTable k L) fixed).ex (P.hitRate (alice k j) Eve) := by
  have hk : 0 < k := (NeZero.pos d).trans_le hdk
  have R0 : 0 < R := hN.trans hR
  obtain ⟨n, long, few⟩ : ∃ n, 16 * k ^ 2 * R ≤ 2 ^ n ∧ 2 ^ n ≤ 16 * k ^ 2 * R * 2 :=
    ⟨_, Nat.lt_log2_self.le, Nat.mul_le_mul_right 2 (Nat.log2_self_le (by positivity))⟩
  obtain ⟨A, cheapA, short⟩ := exists_try_short_keys n
  set Ω := given (randomTable k L) fixed
  have ideal (seen) (h : ∃ T ∈ Ω.support, viewOf A T = seen) :
      IsIdeal k (given Ω seen) (fixed ++ seen) (1 / 2 ^ n) := by
    obtain ⟨T, hT, rfl⟩ := h
    obtain ⟨hT, agrees⟩ := possible.mem_support.1 hT
    have both : Possible (randomTable k L) (fixed ++ viewOf A T) :=
      ⟨T, hT, Cryptography.agrees_append.2 ⟨agrees, agrees_viewOf A T⟩⟩
    rw [given_given both]
    exact isIdeal_given both fun x hx => by simp [dom_append, dom_viewOf, short T x hx]
  let ρ (μ : Law Table) := μ.ex fun T => (P.withTable T).agreement
  have ρ0 (μ) : 0 ≤ ρ μ := μ.ex_nonneg _ fun _ => Law.pr_nonneg ..
  -- The rest of the attack is chosen for the oracle as it is distributed given what she has seen.
  have rest (seen) : ∃ Eve : Fin d × Fin s → Transcript (k + d) → Alg Word,
      (∀ c τ, (Eve c τ).AtMost (2489 * (k * R) ^ 3)) ∧ ((∃ T ∈ Ω.support, viewOf A T = seen) →
        φ k d s (ρ (given Ω seen)) - N / R ≤
          (unif _).ex fun c => (given Ω seen).ex (P.hitRate (alice k c.1) (Eve c))) := by
    by_cases h : ∃ T ∈ Ω.support, viewOf A T = seen
    · exact (exists_eavesdroppers hdk hN hR (ideal seen h)
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast long)) hP size).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨fun _ _ => ret [], fun _ _ => atMost_ret _, h.elim⟩
  choose after cheap good using rest
  let Eve (c τ) := (record A).bind fun seen => after seen c τ
  obtain ⟨c, best⟩ := (unif (Fin d × Fin s)).exists_ex_le fun c => Ω.ex (P.hitRate (alice k c.1) (Eve c))
  have tower (X : View → Table → ℝ) :
      (Ω.ex fun T => X (viewOf A T) T) = Ω.ex fun T => (given Ω (viewOf A T)).ex (X (viewOf A T)) := by
    simpa only [viewOf, run_record] using (byPoints A).ex_given_trace Ω fun _ => X
  refine ⟨c.1, Eve c, fun τ => ((atMost_record cheapA).bind fun _ => cheap ..).mono ?_, le_trans ?_ best⟩
  · have : k ^ 2 * R ≤ (k * R) ^ 3 :=
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < k * R ^ 2)).trans_eq (by ring)
    rw [mul_assoc 16] at few
    unfold attackQueries
    omega
  calc φ k d s (ρ Ω) - N / R ≤ Ω.ex fun T => φ k d s (ρ (given Ω (viewOf A T))) - N / R := by
        simpa [Law.ex_sub] using φ_le_ex (NeZero.pos d) hdk s (ρ0 Ω) (Ω.ex_le_const fun _ => Law.pr_le_one ..) Ω
          (fun T => ρ0 (given Ω (viewOf A T))) le_rfl
          ((sub_zero _).trans (tower fun _ T => (P.withTable T).agreement)).le
    _ ≤ _ := Ω.ex_mono_support fun T hT => good _ ⟨T, hT, rfl⟩
    _ = _ := by
      rw [Law.ex_comm]
      refine Law.ex_congr _ fun c => (tower fun seen => P.hitRate _ (after seen c)).symm.trans (Ω.ex_congr fun T => ?_)
      simp only [OracleProtocol.hitRate, Eve, run_bind, viewOf]

/-- **Theorem 6.1.** The protocol and the prescribed values concern a finite part of the table, and Eve keeps to that
part. -/
theorem queryAttack : QueryAttack := by
  refine ⟨2553 * 2 ^ 3, fun k d s N γ fixed P hd hdk hN γ0 γ1 possible hP size => ?_⟩
  obtain ⟨L, sameFixed, sameRun⟩ :=
    (Filter.Eventually.and (isFinitary_agrees fixed) (isFinitary_execution (k := k) P)).exists
  obtain ⟨possible, finite⟩ := integral_cond_eq (E := (Agrees · fixed)) sameFixed possible
  dsimp only at sameRun
  have : NeZero d := .of_pos hd
  have : NeZero s :=
    have list := size (fun _ => []) 0 [] ([], fun _ => [])
    .of_pos ((List.length_pos_of_ne_nil list.1).trans_le list.2)
  let R := ⌈N / γ⌉₊
  have above : N / γ ≤ R := Nat.le_ceil _
  have large : (N : ℝ) ≤ N / γ := le_div_self N.cast_nonneg γ0 γ1
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have below : (R : ℝ) ≤ 2 * (N / γ) := by linarith [Nat.ceil_lt_add_one (N.cast_nonneg.trans large)]
  obtain ⟨j, Eve, cheap, good⟩ := exists_eavesdropper hdk hN (Nat.cast_le.1 (large.trans above))
    (Law.pr_pos_iff.1 possible) hP size
  refine ⟨alice k j, fun τ => confine L (Eve τ), _, j.2, fun τ => atMost_confine (cheap τ), ?_, ?_⟩
  · calc _ ≤ 2553 * (k * (2 * (N / γ))) ^ 3 := by push_cast [attackQueries]; gcongr
      _ = _ := by ring
  · dsimp only
    rw [finite _ (fun T => (P.withTable T).agreement) fun T hT => by simp only [Protocol.agreement, sameRun T hT],
      finite _ (P.hitRate (alice k j) Eve) fun T hT => by
        simp only [OracleProtocol.hitRate, Protocol.success, sameRun T hT, run_confine hT]]
    exact (sub_le_sub_left ((div_le_comm₀ γ0 (by linarith)).1 above) _).trans good

end NikeParties
