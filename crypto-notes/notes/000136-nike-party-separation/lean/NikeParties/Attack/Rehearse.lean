import NikeParties.Basic.Reads
import Shared.LinearAlgebra.Estimates

/-!
# Step 1: Eve rehearses (Section 6.1)

A party sends its message before it has heard from anyone, so it cannot favour the real parties over copies of them. Eve
runs many copies against each real message. Then she has very probably read whatever one real party will read of
another's first phase (`pr_intersect_le`).
-/

noncomputable section

namespace NikeParties

open Cryptography.QueryAlg Function

variable {m N t : ℕ} {P : OracleProtocol m}

namespace OracleProtocol

/-- Run both phases of all the parties but `j`, against the message `msg` of party `j`. -/
def others (P : OracleProtocol m) (j : Fin m) (crs msg : Word) (tapes : Fin m → Word) :
    Alg (Transcript m × (Fin m → List Word)) :=
  (each fun i => if i = j then ret (msg, []) else P.gen i crs (tapes i)).bind fun first =>
    let τ : Transcript m := (crs, fun i => (first i).1)
    (each fun i => if i = j then ret [] else P.derive i (first i).2 τ).map fun lists => (τ, lists)

/-- **Algorithm 6.2,** once the short private keys have been tried. Hold `t` rehearsals against each real message,
where the paper holds a random number. -/
def learn (P : OracleProtocol m) (τ : Transcript m) (tapes : Fin t → Fin m → Word) : Alg Unit :=
  (each fun j => each fun r => P.others j τ.1 (τ.2 j) (tapes r)).map fun _ => ()

theorem others_update (j : Fin m) (crs msg tape : Word) (tapes : Fin m → Word) :
    P.others j crs msg (update tapes j tape) = P.others j crs msg tapes := by
  unfold others
  congr 2
  exact funext fun i => by by_cases h : i = j <;> simp [h]

namespace AsksAtMost

theorem others (h : P.AsksAtMost N) (j crs msg tapes) : (P.others j crs msg tapes).AtMost N := by
  obtain ⟨a, b, c, total, -, gen, derive⟩ := h
  refine (AtMost.bind (atMost_each (q := b) fun i => ?_) fun first => (atMost_each (q := c) fun i => ?_).map _).mono
    (by rw [Finset.sum_add_distrib] at total; omega)
  all_goals split_ifs <;> simp [gen, derive]

theorem learn (h : P.AsksAtMost N) (τ) (tapes : Fin t → Fin m → Word) : (P.learn τ tapes).AtMost (m * (t * N)) :=
  (atMost_each_const fun _ => atMost_each_const fun _ => h.others ..).map _

/-- The bounds that concern one party. -/
theorem party (h : P.AsksAtMost N) (i : Fin m) : ∃ a b, a + b ≤ N ∧ (∀ tape, (P.setup tape).AtMost a) ∧
    (∀ crs tape, (P.gen i crs tape).AtMost b) ∧ ∀ state τ, (P.derive i state τ).AtMost N := by
  obtain ⟨a, b, c, total, setup, gen, derive⟩ := h
  have := Finset.single_le_sum (f := fun i => b i + c i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact ⟨a, b i, by omega, setup, gen i, fun _ _ => (derive ..).mono (by omega)⟩

theorem derive (h : P.AsksAtMost N) (i state τ) : (P.derive i state τ).AtMost N :=
  let ⟨_, _, _, _, _, derive⟩ := h.party i
  derive ..

end AsksAtMost

/-- The random tapes of an execution that is accompanied by `t` rehearsals. -/
structure Tapes (P : OracleProtocol m) (t : ℕ) where
  setup : Word
  gen : Fin m → Word
  rehearsals : Fin t → Fin m → Word

/-- One tape for each party. -/
def genTapes (P : OracleProtocol m) : Law (Fin m → Word) := (randomWord P.coins).iid (Fin m)

def randomTapes (P : OracleProtocol m) (t : ℕ) : Law (P.Tapes t) :=
  (randomWord P.coins).bind fun setup => P.genTapes.bind fun gen => (P.genTapes.iid (Fin t)).map (⟨setup, gen, ·⟩)

/-- The tapes of the trusted party and of party `j` can be drawn first. -/
theorem randomTapes_eq (j : Fin m) : P.randomTapes t = ((randomWord P.coins).prod (randomWord P.coins)).bind fun a =>
    (P.genTapes.prod (P.genTapes.iid (Fin t))).map fun b => ⟨a.1, update b.1 j a.2, b.2⟩ := by
  refine Law.ext' fun F => Law.ex_congr (randomWord _) fun setup => ?_
  exact (Law.ex_pi_update _ j _).trans (Law.ex_comm ..)

/-! ## The real execution, as a function of the tapes and the oracle -/

namespace Tapes
variable (ω : P.Tapes t) (T : Table)

def crs : Word := (P.setup ω.setup).run T.answer

/-- The message and the state of party `i`. -/
def first (i : Fin m) : Word × Word := (P.gen i (ω.crs T) (ω.gen i)).run T.answer

def transcript : Transcript m := (ω.crs T, fun i => (ω.first T i).1)

/-- The algorithm that party `i` runs in the second phase. -/
def second (i : Fin m) : Alg (List Word) := P.derive i (ω.first T i).2 (ω.transcript T)

def list (i : Fin m) : List Word := (ω.second T i).run T.answer

/-- The points that the trusted party and party `i` read in the first phase. -/
def own (i : Fin m) : Finset Point := reads (P.setup ω.setup) T ∪ reads (P.gen i (ω.crs T) (ω.gen i)) T

/-- The points that Eve reads in her rehearsals. -/
def learned : Finset Point := reads (P.learn (ω.transcript T) ω.rehearsals) T

/-- In the second phase, a party reads a point from another's first phase that Eve has not read. -/
def Intersect : Prop := ∃ j, ∃ p ∈ ω.own T j, p ∉ ω.learned T ∧ ∃ i ≠ j, p ∈ reads (ω.second T i) T

theorem others_first (j : Fin m) :
    (each fun i => if i = j then ret ((ω.first T j).1, []) else P.gen i (ω.crs T) (ω.gen i)).run T.answer =
      fun i => ((ω.first T i).1, if i = j then [] else (ω.first T i).2) := by
  rw [run_each]
  exact funext fun i => by by_cases h : i = j <;> simp [h, first]

/-- The real parties other than `j` are like one more rehearsal. -/
theorem run_others (j : Fin m) : (P.others j (ω.crs T) (ω.first T j).1 ω.gen).run T.answer =
    (ω.transcript T, fun i => if i = j then [] else ω.list T i) := by
  rw [others, run_bind, others_first]
  simp only [run_map, run_each]
  exact Prod.ext rfl (funext fun i => by by_cases h : i = j <;> simp [h, list, second, transcript])

theorem reads_second_subset {i j : Fin m} (h : i ≠ j) :
    reads (ω.second T i) T ⊆ reads (P.others j (ω.crs T) (ω.first T j).1 ω.gen) T := fun p hp => by
  rw [others, reads_bind, others_first]
  simp only [reads_map, Finset.mem_union, mem_reads_each]
  exact .inr ⟨i, by simpa [h, second, transcript] using hp⟩

end Tapes

theorem execution_withTable (t : ℕ) (T : Table) :
    (P.withTable T).execution = (P.randomTapes t).map fun ω => (ω.transcript T, ω.list T) := by
  simp only [Protocol.execution, withTable, Law.pi_map]
  exact Law.ext' fun F => Law.ex_congr (randomWord _) fun _ => Law.ex_congr P.genTapes fun _ =>
    (Law.ex_const (P.genTapes.iid (Fin t)) _).symm

end OracleProtocol

open OracleProtocol

/-- An event is unlikely to occur in one trial and fail in `t` others. -/
theorem mul_one_sub_pow_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (ht : 0 < t) : q * (1 - q) ^ t ≤ 1 / t := by
  refine (mul_le_mul_of_nonneg_left (Real.one_sub_pow_le_inv h0 h1 t) h0).trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- One more run is unlikely to read a point of `S` that `t` earlier runs have all missed. -/
theorem pr_new_le {Ω α : Type} (ν : Law Ω) (S : Finset α) (R : Ω → Finset α) (ht : 0 < t) :
    ((ν.prod (ν.iid (Fin t))).pr fun w => ∃ p ∈ S, p ∈ R w.1 ∧ ∀ r, p ∉ R (w.2 r)) ≤ S.card * (1 / t) := by
  refine Law.pr_exists_mem_le_card_mul _ S fun p _ => ?_
  rw [Law.pr_prod_and ν _ (p ∈ R ·) fun runs : Fin t → Ω => ∀ r, p ∉ R (runs r), Law.pr_iid_forall ν (p ∉ R ·),
    Law.pr_not, Fintype.card_fin]
  exact mul_one_sub_pow_le (ν.pr_nonneg _) (ν.pr_le_one _) ht

theorem card_own_le (h : P.AsksAtMost N) (ω : P.Tapes t) (T : Table) (i : Fin m) : (ω.own T i).card ≤ 2 * N := by
  obtain ⟨a, b, total, setup, gen, -⟩ := h.party i
  exact (Finset.card_union_le ..).trans ((Nat.add_le_add (card_reads_le (setup _) T) (card_reads_le (gen ..) T)).trans
    (by omega))

/-- **Lemma 6.3, for Intersect.** This holds for every oracle. -/
theorem pr_intersect_le (h : P.AsksAtMost N) (ht : 0 < t) (T : Table) :
    (P.randomTapes t).pr (·.Intersect T) ≤ m * ((2 * N : ℕ) * (1 / t)) := by
  refine (Law.pr_exists_le_card_mul_const _ fun j => ?_).trans_eq (by rw [Fintype.card_fin])
  rw [P.randomTapes_eq j, Law.pr_bind]
  refine Law.ex_le_const _ fun a => ?_
  -- The tapes `a` fix the first phase of party `j`.
  let ω₀ : P.Tapes t := ⟨a.1, fun _ => a.2, fun _ _ => []⟩
  let rehearsal (tapes) := reads (P.others j (ω₀.crs T) (ω₀.first T j).1 tapes) T
  refine le_trans ?_ ((pr_new_le P.genTapes (ω₀.own T j) rehearsal ht).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_own_le h ..)) (by positivity)))
  rw [Law.pr_map]
  refine Law.pr_mono _ fun b ⟨p, own, new, i, hij, read⟩ => ⟨p, ?_, ?_, fun r old => new ?_⟩
  · simpa only [ω₀, Tapes.own, Tapes.crs, update_self] using own
  · simpa only [rehearsal, ω₀, Tapes.first, Tapes.crs, update_self, others_update] using
      Tapes.reads_second_subset _ T hij read
  · simp only [Tapes.learned, learn, reads_map, mem_reads_each, Tapes.transcript, Tapes.first]
    exact ⟨j, r, by rwa [update_self]⟩

end NikeParties
