import NikeParties.BlackBox
import NikeParties.Oracle.RandomOracle
import NikeParties.Oracle.Reuse
import NikeParties.Tight.Exponent

/-!
# Tests of the definitions

The statements both assert and deny each of `IsNIKE` and `EavesdroppingBound`. Three more tests are elsewhere.
* Black-box constructions exist, since a party can be removed (`blackBoxConstruction_dropLast`).
* "Almost every" means with probability 1 (`isProbabilityMeasure_idealTable`, `isProbabilityMeasure_randomOracle`).
* There is a second oracle of the kind that Section 7 asks for (`exists_complete`).
-/

noncomputable section

namespace NikeParties

open Complexity Filter MeasureTheory
open scoped ProbabilityTheory
open Cryptography (Agrees Negligible QueryAlg)

/-! ## Key exchange -/

/-- The key exchange for `k` parties relative to the oracle of Section 7 is Protocol 5.4. -/
theorem ae_isNIKE_baseProtocol (k : ℕ) [NeZero k] (H : Oracle) :
    ∀ᵐ T ∂idealTable k, Plain (baseProtocol k T) ∧ ∀ M, IsNIKE (world T H) M (baseProtocol k T) := by
  filter_upwards [ae_isFull k, ae_looksUniform k H] with T hT secure
  exact ⟨plain_baseProtocol hT, isNIKE_baseProtocol hT (hT.computes_answer H) secure⟩

/-- The trusted party publishes the key. -/
def publishedKey (m n : ℕ) : Protocol m Word where
  setup := randomWord n
  gen _ _ := .pure ([], [])
  derive _ _ τ := τ.1.takeD n false

/-- For any number of parties there are efficient and correct protocols, so it is security that fails in the
separation. -/
theorem publishedKey_insecure (O : Oracle) (M : Model) (m : ℕ) [NeZero m] :
    Protocol.IsEfficient O M.parties (publishedKey m) ∧ Correct (publishedKey m) ∧ ¬IsNIKE O M (publishedKey m) := by
  refine ⟨⟨.randomWord fun n _ => n, fun _ => .pure (.of_ptime (.const _)), fun _ => .of_ptime ?_⟩,
    ⟨fun _ _ _ _ => List.takeD_length .., ?_⟩, fun ⟨_, _, secure⟩ => ?_⟩
  · unfold publishedKey
    polytime
  · simpa [Protocol.error, Protocol.execution, publishedKey, Law.pr_pure] using Negligible.zero
  · let E (n : ℕ) (τ : Transcript m) : Law (Fin m × Word) := .pure (0, τ.1.takeD n false)
    have hE : PPT O M.attackers E := .pure (.of_ptime (by polytime))
    have hidden := not_not.1 <| secure _ <|
      (hE.pull fun _ (p : Transcript m × Word) => p.1).map fun _ p guess => decide (guess.2 = p.2)
    have wins (n : ℕ) : (publishedKey m n).withLists.success (E n) = 1 := by
      simp [Protocol.success, Protocol.withLists, Protocol.execution, publishedKey, E, Law.pr_pure]
    have limit : (1 : ℝ) - 0 ≤ 0 := le_of_tendsto_of_tendsto'
      ((tendsto_of_negligible .inv_two_pow).const_sub 1) (tendsto_of_negligible hidden) fun n =>
        wins n ▸ (publishedKey m n).success_le_advantage n (E := E n) (by simp [E])
    norm_num at limit

/-- A construction need not use the random oracle, so there are constructions of this kind too. -/
theorem BlackBoxConstruction.withRandomOracle {M : Model} {k m : ℕ} [NeZero k] [NeZero m]
    (h : BlackBoxConstruction M k m) : BlackBoxConstructionWithRandomOracle M k m :=
  fun F P efficient correct plain => .of_forall fun R => h (F.join R) P (efficient.of_oracle .left) correct plain

/-- **Example 4.1** is the case `k = q = 2`, `d = r = 1` of Proposition 8.1. -/
theorem parity_example (O : Oracle) (M : Model) (h : NIKEExists O M 2) :
    ∃ P : ℕ → Protocol 3 (List Word), Protocol.IsEfficient O M.parties P ∧ (∀ n, (P n).HasListSize 1) ∧
      (Negligible fun n => (P n).agreement - 1 / 2) ∧
      ∀ E, PPT O M.attackers E → ∃ ε, Negligible ε ∧ ∀ n, (P n).success (E n) ≤ 1 / 4 + ε n := by
  have := tightness O M 2 1 1 (fun _ => 2) le_rfl one_le_two le_rfl (PTime.const 2).polyTime (fun _ => ⟨0, rfl⟩)
    (.inl rfl) h
  norm_num at this ⊢
  exact this

/-- In Proposition 8.1 the size of the field may grow. -/
theorem growing_field_size : PolyTime fun n : ℕ => 2 ^ (n.log2 + 1) := by
  have small : PBound enc fun n : ℕ => 2 ^ (n.log2 + 1) :=
    (PTime.self.pbound.two_pow_of_le_log 1 fun _ => (one_mul _).ge).mul (.const 2)
  polytime

/-! ## Keys that are used again -/

/-- A passive attacker is an active one that makes no request. -/
theorem PPT.active {O : Oracle} {u : Uniformity} {m : ℕ} [NeZero m] {D : ℕ → Transcript m × Word → Law Bool}
    (h : PPT O u D) : (ActivePPT O u fun n _ => D n) ∧
      ∀ (P : Protocol m Word) n, P.activeAdvantage n (fun _ => D n) = P.advantage n (D n) := by
  obtain ⟨g, c, hg, eq⟩ := h
  refine ⟨⟨fun n => ⟨fun _ => 0, fun _ _ => default, fun x _ => g n x⟩, c, .of_ptime (.const _), .of_ptime (.const _),
    hg.pull fun _ (p : _ × List Word) => p.1, fun n _ x => eq n x⟩, fun P n => ?_⟩
  simp only [Protocol.activeAdvantage, Protocol.advantage, Protocol.execution, Law.bind_bind, Law.map_bind,
    Law.pure_bind]

/-- So every construction of the first kind is one of these, and Remark 7.5 implies the title. -/
theorem BlackBoxConstruction.fromReusable {M : Model} {k m : ℕ} [NeZero k] [NeZero m]
    (h : BlackBoxConstruction M k m) : BlackBoxConstructionFromReusable M k m := by
  intro F P efficient correct plain
  obtain ⟨P', efficient', correct', reduction⟩ := h F P efficient correct plain
  refine ⟨P', efficient', correct', fun A D hD breaks => ?_⟩
  obtain ⟨S, hS, breaks⟩ := reduction A D hD breaks
  exact ⟨_, hS.active.1, by simpa only [ActivelyBreaks, Breaks, hS.active.2] using breaks⟩

/-- Every message gets a first bit, which the parties ignore. -/
def Protocol.tagged {m : ℕ} (P : Protocol m Word) : Protocol m Word where
  setup := P.setup
  gen i crs := (P.gen i crs).map fun first => (false :: first.1, first.2)
  derive i state τ := P.derive i state (τ.1, fun j => (τ.2 j).tail)

/-- **Requests matter.** With tags, a key exchange remains one, but an attacker who changes the tags and asks the first
party is told the key. -/
theorem tagged_not_reusable {O : Oracle} {M : Model} {m : ℕ} {P : ℕ → Protocol (m + 2) Word} (h : IsNIKE O M P) :
    (IsNIKE O M fun n => (P n).tagged) ∧ ¬IsReusable O M fun n => (P n).tagged := by
  obtain ⟨efficient, ⟨length, rare⟩, secure⟩ := h
  let tag (τ : Transcript (m + 2)) : Transcript (m + 2) := (τ.1, fun j => false :: τ.2 j)
  have execution (n : ℕ) : (P n).tagged.execution = (P n).execution.map fun run => (tag run.1, run.2) := by
    simp only [Protocol.execution, Protocol.tagged, Law.pi_map, Law.map_map, Law.bind_map, List.tail_cons, tag]
  refine ⟨⟨⟨efficient.setup, fun i => (efficient.gen i).map fun _ _ first => (false :: first.1, first.2),
    fun i => (efficient.derive i).pull fun _ (p : Word × Transcript (m + 2)) => (p.1, p.2.1, fun j => (p.2.2 j).tail)⟩,
    ⟨fun _ _ _ _ => length .., by simpa only [Protocol.error, execution, Law.pr_map] using rare⟩,
    fun D hD breaks => ?_⟩, fun reusable => ?_⟩
  · refine secure _ (hD.pull fun _ (p : Transcript (m + 2) × Word) => (tag p.1, p.2)) ?_
    simpa only [Breaks, Protocol.advantage, execution, Law.map_bind] using breaks
  · let ask (τ : Transcript (m + 2)) : KeyRequest (m + 2) := (0, fun j => true :: (τ.2 j).tail)
    have hidden := not_not.1 <| reusable (fun _ R x => .pure (decide (R (ask x.1) = x.2)))
      ⟨fun _ => ⟨fun _ => 1, fun x _ => ask x.1.1, fun x l => decide (l = [x.1.2])⟩, 0, .of_ptime (.const _),
        .of_ptime (by polytime), .of_ptime (by polytime), fun n R x => by
          simp [OracleAlgorithm.run, OracleAlgorithm.answers]⟩
    have told (n crs) (first : Fin (m + 2) → Word × Word) :
        (P n).tagged.reveal crs (fun i => (false :: (first i).1, (first i).2))
          (ask (crs, fun i => false :: (first i).1)) = (P n).derive 0 (first 0).2 (crs, fun i => (first i).1) := by
      refine (ite_eq_right fun same => ?_).trans
        (congrArg (fun y => (P n).derive 0 (first 0).2 (crs, y)) (funext fun j => ?_))
      · obtain ⟨j, -, e⟩ := Finset.mem_image.1 (same ▸ Finset.mem_image_of_mem _ (Finset.mem_univ 1))
        simp at e
      · obtain rfl | ne := eq_or_ne j 0 <;> simp [*]
    have wins (n : ℕ) :
        1 - 1 / 2 ^ n ≤ (P n).tagged.activeAdvantage n fun R x => .pure (decide (R (ask x.1) = x.2)) := by
      refine (sub_le_sub (ge_of_eq ?_) ?_).trans (le_abs_self _)
      · have gen (crs) : (Law.pi fun i => (P n).tagged.gen i crs) =
            (Law.pi fun i => (P n).gen i crs).map fun first i => (false :: (first i).1, (first i).2) := Law.pi_map ..
        simp only [gen, Law.map_bind, Law.pure_bind, told]
        simp [Protocol.tagged, Law.pr_pure]
      · rw [Law.pr_bind]
        refine Law.ex_le_const _ fun crs => (Law.pr_bind ..).trans_le (Law.ex_le_const _ fun first => ?_)
        refine le_trans ((randomWord n).pr_mono fun z h => ?_)
          (Fixed.mass_randomWord_le n ((P n).tagged.reveal crs first (ask (crs, fun i => (first i).1))))
        exact (of_decide_eq_true h).symm
    have limit : (1 : ℝ) - 0 ≤ 0 := le_of_tendsto_of_tendsto'
      ((tendsto_of_negligible .inv_two_pow).const_sub 1) (tendsto_of_negligible hidden) wins
    norm_num at limit

/-! ## Theorem 6.1 -/

/-- Protocol 5.4 among `m` parties, with private keys of `n` bits, as a protocol that queries the table. -/
def baseQueries (m n : ℕ) : OracleProtocol m where
  coins := n
  setup _ := .ret []
  gen _ _ x := .ask (.pub x) fun y => .ret (y, x)
  derive i x τ := .ask (.key x ((Finset.univ.erase i).image τ.2)) fun z => .ret [z]

/-- It makes two queries for each party, however long the keys are, and its lists have one key. -/
theorem baseQueries_bounded (m n : ℕ) :
    (baseQueries m n).AsksAtMost (2 * m) ∧ ∀ T, ((baseQueries m n).withTable T).HasListSize 1 :=
  ⟨⟨0, fun _ => 1, fun _ => 1, by simp [mul_comm], fun _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩,
    fun _ _ _ _ => ⟨List.cons_ne_nil _ _, le_rfl⟩⟩

/-- An execution gives the public keys and the common key, whatever the table is. -/
theorem execution_baseQueries (m n : ℕ) (T : Table) : ((baseQueries m n).withTable T).execution =
    (realSession m n T).map fun s => (([], s.1), fun _ => [s.2]) := by
  simp only [Protocol.execution, OracleProtocol.withTable, baseQueries, QueryAlg.run, Law.map_const, Law.pure_bind,
    Law.pi_map, realSession, Law.map_map]
  refine Law.map_congr _ fun x => congrArg _ (funext fun i => ?_)
  simp only [Table.answer, Table.session]
  rw [← Finset.image_insert (fun j => T (.g (x j))), Finset.insert_erase (Finset.mem_univ i)]

/-- **Theorem 6.1 needs the extra parties.** Among `k` parties the lists always meet, and an eavesdropper with `q`
queries rarely finds the key. -/
theorem baseQueries_secure (k n q : ℕ) [NeZero k] (hn : 1 ≤ n) (j : Fin k) (Eve : Transcript k → Alg Word)
    (few : ∀ τ, (Eve τ).AtMost q) :
    (∀ T, ((baseQueries k n).withTable T).agreement = 1) ∧
      ∫ T, ((baseQueries k n).withTable T).success (fun τ => .pure (j, (Eve τ).run T.answer)) ∂idealTable k ≤
        (k * (k + 2 * q + 1) + 1) / 2 ^ n := by
  refine ⟨fun T => by simp [Protocol.agreement, execution_baseQueries], ?_⟩
  let D (s : Session k) : Alg Bool := (Eve ([], s.1)).map fun z => decide (z = s.2)
  let G (T : Table) := (realSession k n T).pr fun s => (D s).run T.answer = true
  obtain ⟨L, hL, same⟩ := ((eventually_ge_atTop n).and <| (eventually_all_finset (uniformSession k n).support).2
    fun s _ => isFinitary_run (k := k) (byPoints (D s))).exists
  have finite : ∀ᵐ T ∂idealTable k, ((baseQueries k n).withTable T).success
      (fun τ => .pure (j, (Eve τ).run T.answer)) = G (T.upTo k L) := (ae_isFull k).mono fun T hT => by
    simp only [G, realSession_upTo hT hL, Protocol.success, execution_baseQueries, Law.ex_map]
    refine Law.ex_congr_support _ fun s hs => ?_
    have := same s (support_realSession_subset hT n hs) T hT
    simp only [run_byPoints] at this
    simp [this, D, Law.pr_pure]
  rw [integral_congr_ae finite, integral_upTo]
  have real := Fixed.pr_real_le_pr_uniform (NeZero.pos k) hn hL (Cryptography.possible_nil _) (D := D)
    (fun s => (few _).map _) true
  have uniform (T : Table) : ((uniformSession k n).pr fun s => (D s).run T.answer = true) ≤ 1 / 2 ^ n := by
    rw [uniformSession, Law.pr_prod]
    refine Law.ex_le_const _ fun y => le_of_eq_of_le ?_ (Fixed.mass_randomWord_le n ((Eve ([], y)).run T.answer))
    exact Law.pr_congr _ fun z => by simp [D, eq_comm]
  simp only [Cryptography.given_nil, List.length_nil, Nat.cast_zero, zero_add] at real
  exact real.trans ((add_le_add (Law.ex_le_const _ uniform) le_rfl).trans_eq (by ring))

/-- Theorem 6.1 applies to every partial oracle: any values of a table with the right lengths can be prescribed. -/
theorem idealTable_agrees_ne_zero {k : ℕ} {T : Table} (lengths : ∀ p, (T p).length = p.width k)
    {fixed : List (Point × Word)} (h : Agrees T fixed) : idealTable k {T | Agrees T fixed} ≠ 0 := by
  obtain ⟨L, same⟩ := Filter.Eventually.exists (isFinitary_agrees (k := k) fixed)
  have pos :=
    (Law.pr_pos_iff (E := (Agrees · fixed))).2 ⟨_, Table.IsFull.upTo_mem_support lengths L, (same T lengths).mpr h⟩
  rw [← measureReal_eq same] at pos
  exact (ENNReal.toReal_pos_iff.1 pos).1.ne'

/-- The agreement probability of Theorem 6.1 is a true mean. (An integral that does not exist would count as 0.) -/
theorem integrable_agreement {k m : ℕ} (P : OracleProtocol m) {S : Set Table} (h : idealTable k S ≠ 0) :
    Integrable (fun T => (P.withTable T).agreement) (idealTable k)[|S] := by
  obtain ⟨L, same⟩ := Filter.Eventually.exists (isFinitary_execution (k := k) P)
  refine (Integrable.restrict ?_).smul_measure (ENNReal.inv_ne_top.2 h)
  refine .of_mem_Icc 0 1 ((measurable_upTo (fun T => (P.withTable T).agreement) k L).aemeasurable.congr ?_)
    (.of_forall fun T => ⟨Law.pr_nonneg .., Law.pr_le_one ..⟩)
  exact (ae_isFull k).mono fun T hT => congrArg (Law.pr · _) (same T hT)

/-- The probability of success in Theorem 6.1 is a true mean too. -/
theorem integrable_success {k m : ℕ} (P : OracleProtocol m) (j : Fin m) (Eve : Transcript m → Alg Word) {S : Set Table}
    (h : idealTable k S ≠ 0) :
    Integrable (fun T => (P.withTable T).success fun τ => .pure (j, (Eve τ).run T.answer)) (idealTable k)[|S] := by
  let G (μ : Law (Transcript m × (Fin m → List Word))) (T : Table) : ℝ :=
    μ.ex fun run => (Law.pure (j, (Eve run.1).run T.answer)).pr fun guess => guess.2 ∈ run.2 guess.1
  have finite (μ) : IsFinitary k (G μ) := ((eventually_all_finset μ.support).2 fun run _ =>
    isFinitary_run (k := k) (byPoints (Eve run.1))).mono fun L same T hT => μ.ex_congr_support fun run mem => by
      simpa only [run_byPoints] using congrArg (fun z => (Law.pure (j, z)).pr fun guess => guess.2 ∈ run.2 guess.1)
        (same run mem T hT)
  obtain ⟨L, same⟩ := Filter.Eventually.exists ((isFinitary_execution (k := k) P).bind G finite)
  refine (Integrable.restrict ?_).smul_measure (ENNReal.inv_ne_top.2 h)
  refine .of_mem_Icc 0 1 ((measurable_upTo (fun T => G (P.withTable T).execution T) k L).aemeasurable.congr ?_)
    (.of_forall fun T => ⟨Law.ex_nonneg _ _ fun _ => Law.pr_nonneg .., Law.ex_le_const _ fun _ => Law.pr_le_one ..⟩)
  exact (ae_isFull k).mono same

end NikeParties
