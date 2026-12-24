import Concrete.Supply
import Concrete.Product
import Extraction.RealExample
import Extraction.LevelToWork
/-!
# The statements about the real authority game and the concrete parameters

Definitions to read first: Approver, Foe, play and real; Answered, Within, Fresh and Passes; Work, RowS and RowA; L, tx, sys and game
in Concrete.
-/
open Finset BigOperators Classical MeasureTheory
set_option exponentiation.threshold 1024
namespace TapeTheorems.MainResultsModel
variable {S : Sys} [Fintype S.Nonce] [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash]

/-- The simulation lemma from (Z1), (Z2) and (Z3), for at most w queries by the other parties and nA approvals, whose first-round tries
pass with probability at least 1/m. -/
theorem simulation_full (P : Prover S) (z : S.Stmt × S.Port → P.Chals → (P.View → ℝ) → ℝ)
    (Z1 : ∀ e ρ g, P.Answered ρ → z (P.x e, P.y e) ρ g = (P.coins e).E fun r => g (P.view r ρ)) (A : P.Adv) {w nA : ℕ} {γ δ m : ℝ}
    (within : P.Within A w nA) (δ0 : 0 ≤ δ) (m0 : 0 < m) (passes : P.Passes m)
    (Z2 : |P.val 1 (P.mid P.hashLeaf) A (fun _ => none) - P.val 1 (P.mid fun _ => Law.uniform S.Hash) A fun _ => none| ≤ γ)
    (Z3 : P.Fresh δ) :
    |P.val 1 (P.real none) A (fun _ => none) - P.val 1 (P.sim z) A fun _ => none| ≤ nA * m * δ * (w + nA * m) + γ :=
  P.simulation z Z1 A _ Z2 ((Prover.stops Z3 passes δ0 m0 A w nA _ [] within fun _ _ _ h => absurd rfl h).trans_eq (by simp))

variable {L : Ledger S.Hash} [Fintype L.Key] [Nonempty L.Key] {U : ℕ} [Inhabited (Approver.Claim S L U)]
  (A : Approver S L) (F : (Fin U → S.Hash) → A.Foe U)
/-- (Z1) to (Z3) for the game of F, and the rate at which first-round tries pass. -/
structure ZeroKnowledge (w nA : ℕ) (γ δ m : ℝ) : Prop where
  Z1 : ∀ e ρ g, A.prover.Answered ρ → A.z (A.prover.x e, A.prover.y e) ρ g = (A.prover.coins e).E fun r => g (A.prover.view r ρ)
  within : A.prover.Within (A.whole A.Read F) w nA
  Z2 : |A.prover.val 1 (A.prover.mid A.prover.hashLeaf) (A.whole A.Read F) (fun _ => none) -
    A.prover.val 1 (A.prover.mid fun _ => Law.uniform S.Hash) (A.whole A.Read F) fun _ => none| ≤ γ
  δ0 : 0 ≤ δ
  Z3 : A.prover.Fresh δ
  m0 : 0 < m
  passes : A.prover.Passes m

/-- The authority theorem in the real game, with adaptive Reveal. κ is paid in the real game. The query bound and the
work factors are those of the simulated main line A.game F, in which the reader's success is part of acceptance. -/
theorem authority_real {w nA Q : ℕ} {γ δ t κ T Wc m W' W1 : ℝ} {W : S.Ty → ℕ → ℝ} (zk : ZeroKnowledge A F w nA γ δ t)
    (hκ : A.real (fun c => ¬ A.Read c) F ≤ κ)
    (h : (A.game F).Hyp ((A.data F).toBreak fun _ _ => none) Q 0 T Wc m W)
    (h' : (A.game F).line.law.P (A.data F).CutColl ≤ T / W') (h1 : (A.game F).line.law.P (A.data F).DigColl ≤ T / W1) :
    A.real (fun _ => True) F ≤ nA * t * δ * (w + nA * t) + γ + κ + Q / Fintype.card S.Link +
      (T / W' + T / W1 + U ^ 2 / Fintype.card L.Key) + U * (Fintype.card S.Hash / Fintype.card L.Key) + Q * m +
      S.sumKinds (fun id i => T / W id i) + 2 * T / Wc := by
  have a := A.to_sim F zk.Z1 hκ zk.Z2
    ((Prover.stops zk.Z3 zk.passes zk.δ0 zk.m0 _ w nA _ [] zk.within fun _ _ _ h => absurd rfl h).trans_eq
      (by simp : _ = nA * t * δ * (w + nA * t)))
  have b := authority_bound (A.rules F) h h' h1
  linarith

/-- Theorem 4 at row 112 A, with 64-byte hashes, 128-byte keys, 32-byte nullifiers and links, and up to 2^127 keys. -/
theorem authority_112 {w nA Q : ℕ} {γ δ T : ℝ} (zk : ZeroKnowledge A F w nA γ δ 64) (row : ∀ id, RowA S id)
    (types : Fintype.card S.Ty ≤ 2 ^ 32) (link : 2 ^ 256 ≤ Fintype.card S.Link) (hash : Fintype.card S.Hash ≤ 2 ^ 512)
    (key : 2 ^ 1024 ≤ Fintype.card L.Key) (keys : U ≤ 2 ^ 127) (hQ : ∀ H, (A.simTree F).nq H ≤ Q) (QT : Q ≤ T)
    (hκ : A.real (fun c => ¬ A.Read c) F ≤ T / 2 ^ 128 + 4 * T ^ 2 / 2 ^ 256)
    (work : (A.game F).Work ((A.data F).toBreak fun _ _ => none) T (2 ^ 255) fun _ => levelA)
    (h' : (A.game F).line.law.P (A.data F).CutColl ≤ T / (2 ^ 128 / √2))
    (h1 : (A.game F).line.law.P (A.data F).DigColl ≤ T / (2 ^ 220 / √2)) :
    A.real (fun _ => True) F ≤ nA * 64 * δ * (w + nA * 64) + γ + 1 / 2 ^ 384 +
      (T / 2 ^ 118 + T ^ 2 / 2 ^ 253 + 1.43 * Q * T / 2 ^ 226) := by
  have Q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have T0 : 0 ≤ T := Q0.trans QT
  have h := authority_real A F zk hκ (m := 1 / 2 ^ 119 + 1.43 * T / 2 ^ 226)
    ⟨⟨hQ, (Law.P_mono _ fun _ h => h.2 trivial).trans (Law.P_false _).le, T0, fun id => ((row id).one 0).ge, by positivity,
      fun id i _ => (row id).term T0 (by
        have : ((S.iop id).ℓ : ℝ) ≤ 6400 := by exact_mod_cast (row id).cols
        linarith) i⟩, fun _ => levelA_pos, by positivity, work.hW, work.hWc⟩ h' h1
  have k := kinds_le T0 types (fun id => (row id).last) (W := fun _ => levelA) fun _ => levelA_le T0
  have l : (Q : ℝ) / Fintype.card S.Link ≤ T / 2 ^ 256 := by gcongr; exact_mod_cast link
  have u : (U : ℝ) ≤ 2 ^ 127 := by exact_mod_cast keys
  have ky : (2 : ℝ) ^ 1024 ≤ Fintype.card L.Key := by exact_mod_cast key
  have e1 : (U : ℝ) ^ 2 / Fintype.card L.Key ≤ (2 ^ 127) ^ 2 / 2 ^ 1024 := by gcongr
  have e2 : (U : ℝ) * (Fintype.card S.Hash / Fintype.card L.Key) ≤ 2 ^ 127 * (2 ^ 512 / 2 ^ 1024) := by
    gcongr; exact_mod_cast hash
  have a := div_level T0 (c := 2 ^ 128) (by positivity)
  have b := div_level T0 (c := 2 ^ 220) (by positivity)
  have := sq_nonneg T
  generalize (nA : ℝ) * 64 * δ * (w + nA * 64) = ζ at *
  norm_num at *; nlinarith
omit [Fintype L.Key] [Nonempty L.Key] [Inhabited (Approver.Claim S L U)] in
/-- At row 112 A a prover that refuses no first challenge passes a first-round try with probability 1/64. -/
theorem passes_112 (row : RowA S A.id) (first : ∀ ρ, ¬ A.no [] ρ) : A.prover.Passes 64 := fun x ds lk => by
  rw [A.pass_first first]
  change 1 ≤ 64 * (1 / 2 : ℝ) ^ S.b A.id 0
  rw [row.grind]; norm_num
/-- The term for stops at row 112 A: if the other parties' queries fit in the time T, each approval takes 6,400 units of it, and at most eight
32-byte nonces share a first digest, it is at most T^2 2^-259, which is 2^-35 at T = 2^112. -/
theorem stops_112 {w nA δ T : ℝ} (w0 : 0 ≤ w) (n0 : 0 ≤ nA) (δ0 : 0 ≤ δ) (wT : w ≤ T) (nT : 6400 * nA ≤ T) (hδ : δ ≤ 8 / 2 ^ 256) :
    nA * 64 * δ * (w + nA * 64) ≤ T ^ 2 / 2 ^ 259 := by
  have T0 := w0.trans wT
  calc _ ≤ T / 100 * (8 / 2 ^ 256) * (T + T / 100) := by gcongr <;> linarith
    _ ≤ _ := by have := sq_nonneg T; norm_num; nlinarith
omit [Fintype S.Nonce] [Fintype S.Salt] [Nonempty S.Hash] [Inhabited (Approver.Claim S L U)] in
/-- Lemma 9 at rows 112 S and 112 A, for n_T = 2, n_S ≤ 2^13 (D.mult = 1 for uniform keys) and five
truncations in Short, each of at least 32 bytes. -/
theorem hidden_112 {nx : Keys L U → Tree S.Query S.Ans} {G : Game S (keyTree nx)} (D : Signers G) (b : Break S G.line.Run)
    (Win Short : G.line.Run → Prop) (hw : D.Witnessed b Win Short) (rowA : ∀ id, D.Appr id → RowA S id)
    (rowS : ∀ id, ¬ D.Appr id → RowS S id) (tied : D.nT ≤ 2) (named : D.nS * D.mult ≤ 2 ^ 13)
    (types : Fintype.card S.Ty ≤ 2 ^ 32) (link : 2 ^ 256 ≤ Fintype.card S.Link) (hash : Fintype.card S.Hash ≤ 2 ^ 512)
    (key : 2 ^ 1024 ≤ Fintype.card L.Key) (keys : U ≤ 2 ^ 127) {Q : ℕ} {T : ℝ} (hQ : ∀ H, (keyTree nx).nq H ≤ Q) (QT : Q ≤ T)
    (hκ : G.line.law.P (fun H => G.Acc H ∧ ¬ G.Reader H) ≤ T / 2 ^ 128 + 4 * T ^ 2 / 2 ^ 256)
    (short : G.line.law.P Short ≤ 5 * (T / (2 ^ 128 / √2)))
    (hW : ∀ id, ∀ i ≤ (S.iop id).last, G.line.PP.real (G.line.Ev (G.line.FWin id i)) ≤
      T * (G.line.MeanU fun H tp => G.line.FRuns id i H tp).toReal / if D.Appr id then levelA i else levelS i)
    (hWc : LimitWork (2 ^ 255) (fun n => G.line.Mean3 n fun H x => ind (b.Solved (D.extBrk b H x)))
      fun n => T * (2 + G.line.Mean3 n fun H x => D.time H x)) :
    G.line.law.P Win ≤ 1 / 2 ^ 372 + (T / 2 ^ 118 + T ^ 2 / 2 ^ 253 + 1.43 * Q * T / 2 ^ 226) := by
  have Q0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have T0 : 0 ≤ T := Q0.trans QT
  have h := hidden_signer D b Win Short hw (m := 1 / 2 ^ 119 + 1.43 * T / 2 ^ 226)
    (W := fun id i => if D.Appr id then levelA i else levelS i) hQ hκ T0
    (fun id => by by_cases c : D.Appr id; exacts [((rowA id c).one 0).ge, ((rowS id c).one 0).ge]) (by positivity)
    (fun id i _ => by
      by_cases c : D.Appr id <;> simp only [Hidden.factor, c, if_true, if_false]
      · refine (rowA id c).term T0 ?_ i
        have : ((S.iop id).ℓ : ℝ) ≤ 6400 := by exact_mod_cast (rowA id c).cols
        linarith
      · refine ((rowS id c).term T0 ?_ i).trans (by gcongr <;> norm_num)
        have : ((S.iop id).ℓ : ℝ) ≤ 2 ^ 16 := by exact_mod_cast (rowS id c).cols
        have : (D.nT : ℝ) ≤ 2 := by exact_mod_cast tied
        nlinarith [Nat.cast_nonneg (α := ℝ) D.nT, Nat.cast_nonneg (α := ℝ) (S.iop id).ℓ])
    (fun id i => by split_ifs; exacts [levelA_pos i, levelS_pos i]) hW hWc
  have k := kinds_le T0 types (fun id => by by_cases c : D.Appr id; exacts [(rowA id c).last, (rowS id c).last])
    (W := fun id i => if D.Appr id then levelA i else levelS i) fun id i => by
      split_ifs; exacts [levelA_le T0 i, levelS_le T0 i]
  have l : (Q : ℝ) / Fintype.card S.Link ≤ T / 2 ^ 256 := by gcongr; exact_mod_cast link
  have e : (U : ℝ) * (D.nS * Fintype.card S.Hash * D.mult / Fintype.card L.Key) ≤ 2 ^ 127 * (2 ^ 13 * 2 ^ 512 / 2 ^ 1024) := by
    rw [mul_right_comm, ← Nat.cast_mul]
    gcongr <;> assumption_mod_cast
  have a := div_level T0 (c := 2 ^ 128) (by positivity)
  have := sq_nonneg T
  norm_num at *; nlinarith
/-- At T = 2^112 the terms in T sum to less than 0.38. -/
theorem authority_112_level {Q T : ℝ} (QT : Q ≤ T) (hT : T = 2 ^ 112) :
    T / 2 ^ 118 + T ^ 2 / 2 ^ 253 + 1.43 * Q * T / 2 ^ 226 < 0.38 := by
  subst hT; norm_num at *; linarith

omit [Fintype S.Nonce] [Fintype S.Salt] [Fintype S.Hash] [Nonempty S.Hash] in
/-- The mean times in Hyp are finite, and a level L + 1 for the repeated finders gives the work factors of Hyp.
Level E f says that the program of Lemma 4(ii), built from the finder with success E and f runs of time T, succeeds
with probability at most 1/2. -/
theorem levels_give_work {t : Tree S.Query S.Ans} (G : Game S t) (b : Break S t.Run) (K1 : ∀ id, 1 ≤ S.K id 0) (T : ℕ)
    (T1 : 1 ≤ T) (Lc : ℕ) (Ld : S.Ty → ℕ → ℕ) :
    let Level := fun (L : ℕ) E f => (Law.uniform (Fin (L + 1))).E (fun n =>
      1 - (1 - succ G.line.PP (· ∈ G.line.Ev E) (G.line.steps T f) (L + 1) (L - n)) *
        (1 - succ G.line.PP (· ∈ G.line.Ev E) (G.line.steps T f) (L + 1) n)) ≤ 1 / 2
    (∀ id, ∀ i ≤ (S.iop id).last, G.line.MeanU (fun H tp => G.line.FRuns id i H tp) ≠ ⊤) ∧
    G.line.MeanU G.line.ExtBrkTime ≠ ⊤ ∧
    ((∀ id, ∀ i ≤ (S.iop id).last, Level (Ld id i) (G.line.FWin id i) fun H tp => G.line.FRuns id i H tp) →
      Level Lc (fun H tp => b.Solved (G.line.ExtBrk b H tp)) G.line.ExtBrkTime →
      G.Work b T ((Lc + 1) / √2) fun id i => (Ld id i + 1) / √2) := by
  have e1 : ∀ H tp, 1 ≤ G.line.ExtBrkTime H tp := fun H tp => by
    unfold MainLine.ExtBrkTime; have := Nat.cast_nonneg (α := ℝ); linarith [this (G.line.ExtRuns H tp), this #(G.line.Out H)]
  have a := fun id i hi => ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((all_witnesses G.line).2.1 id i hi)
  have c := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (G.line.MeanU_le (fun H tp => zero_le_one.trans (e1 H tp)) (G.cost_ExtBrk K1))
  exact ⟨a, c, fun h h' => ⟨fun id i hi => G.line.work_of_level _ _ (fun _ _ => by exact_mod_cast Nat.le_add_right _ _)
    (a id i hi) T _ T1 (h id i hi), G.line.work_of_level _ _ e1 c T _ T1 h'⟩⟩

/-- Theorem 3 at row 112 S, and its value at T = 2^113. -/
alias supply_at_112 := supply_112
alias supply_at_112_level := supply_112_level
/-- A game on TurboSHAKE256 that meets the hypotheses of supply_at_112. -/
alias supply_instance := Concrete.supply_instance
alias turboshake_vectors := TurboShake.vectors
/-- A real authority game in which the adversary uses the answers of Reveal and Approve, and steals. -/
alias toy5 := Toy.toy_real
/-- The Reed–Solomon IOP has (CK+) with Δ = k. -/
alias rs_ck_plus := RS.ck_plus
/-- The Reed–Solomon IOP rs512, with (CK), (CK+) and all errors proved. -/
alias product_instance := Concrete.product_instance

#print axioms authority_112
#print axioms hidden_112
#print axioms supply_instance
end TapeTheorems.MainResultsModel
