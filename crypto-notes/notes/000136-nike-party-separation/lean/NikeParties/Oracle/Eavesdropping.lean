import NikeParties.Oracle.BestAttack

/-!
# Every efficient protocol for `k + 1` to `2k` parties has an efficient eavesdropper

There is one eavesdropper, who is given the description of a protocol. With an oracle for PSPACE she runs in polynomial
time. Against each description she works on all but a tiny fraction of the tables, so by a union bound almost every
table is good for all long descriptions at once. This is Proposition 7.3.
-/

noncomputable section

namespace NikeParties

open Complexity Filter Fixed
open Cryptography (PSample)
open Cryptography.QueryAlg

variable {k d : ℕ} {H : Oracle} {T : Table}

/-- Fair coins can draw a uniform number below a power of two. -/
theorem psample_unif_two_pow {α : Type} {e : α → Complexity.Tree} {l : α → ℕ} (hl : PTime e l)
    (small : PBound e fun a => 2 ^ l a) : PSample e fun a => unif (Fin (2 ^ l a)) := by
  refine ⟨l, fun _ bits => finFunctionFinEquiv (m := 2) bits, hl, ?_,
    fun _ => (law_bijective (Ω := Fin _ → ZMod 2) finFunctionFinEquiv.bijective).symm⟩
  exact BTime.ptime (n := fun p : Σ a, Fin (l a) → ZMod 2 => ∑ i, (p.2 i).val * 2 ^ i.val) (by polytime)
    ((small.pull _ ptree_ext).of_le fun p => (finFunctionFinEquiv (m := 2) p.2).2.le)

theorem psample_earlierCoins {α Ω : Type} [Coded Ω] {e : α → Complexity.Tree} {coins : α → Law Ω} {t : α → ℕ}
    (h : PSample e coins) (ht : PTime e t) : PSample e fun a => earlierCoins (coins a) (2 ^ ((t a).log2 + 1)) :=
  .bind (psample_unif_two_pow ht.log2.succ ((ht.pbound.two_pow_of_le_log 1 fun _ => (one_mul _).ge).mul (.const 2)))
    (by ptime)

/-- A bound on the queries of an execution in which each algorithm has the budget `N`. -/
def allQueries (m N : ℕ) : ℕ := N + m * (N + N) + 1

/-- Eve makes fewer than `2 ^ logAttempts k N` attempts of her own against a protocol with `N` queries. -/
def logAttempts (k N : ℕ) : ℕ := (2 * (k + 1) ^ 2 * N ^ 3).log2 + 1

/-- **The eavesdropper of Proposition 7.3.** She is given a budget and a description, and then the transcript. -/
def BestAttack.eve {q : ℕ → ℕ} (B : BestAttack k d H q) (T : Table) (x : ℕ × Description (k + d))
    (τ : Transcript (k + d)) : Law (Fin (k + d) × Word) :=
  (eavesdropper (x.2.protocol H x.1) (B.attack x) (2 ^ logAttempts k (allQueries (k + d) x.1))).map fun A =>
    (A τ).run (T.upTo k x.1).answer

theorem run_repetitions {Ω β : Type} (M : View → Ω → Alg β) (coins : List Ω) (P : View) :
    (repetitions M coins P).run T.answer = coins.foldl (fun P ω => P ++ pointsRead T ((M P ω).asked T.answer)) P := by
  induction coins generalizing P with
  | nil => rfl
  | cons ω rest ih => rw [repetitions, run_bind, ih, run_record_eq, List.foldl_cons]

/-- Repetitions are efficient if each adds a short piece to the partial oracle, however large that has become. -/
theorem computes_repetitions {X Ω β : Type} [Coded X] [Coded Ω] [Inhabited Ω] [Coded β] {O : Oracle} (T : X → Table)
    (hT : O.Computes fun p : X × Query => (T p.1).answer p.2) (hH : O.Computes H) (M : X → View → Ω → Alg β)
    (runs : Runs H fun p : X × View × Ω => M p.1 p.2.1 p.2.2) (a b : X → ℕ) (few : ∀ x P ω, (M x P ω).AtMost (a x))
    (short : ∀ x P ω, AsksShort (M x P ω) (b x)) (ha : PolyTime a := by polytime) (hb : PolyTime b := by polytime) :
    O.Computes fun p : X × List Ω => (repetitions (M p.1) p.2 []).run (T p.1).answer := by
  have note := computes_pointsRead hT
  have one := ((runs T hT hH).pull fun p : X × View × Ω => (p.1, p)).bind
    (note.pull fun p : (X × View × Ω) × β × List Query => (p.1.1, p.2.2))
  obtain ⟨size, polynomial, small⟩ := PBound.uniform (e := enc) (m := fun x l => (enc (pointsRead (T x) l)).size)
    (k := fun x => a x * (b x + 1) + 1)
    (PBound.pull (OTime.size note) (fun p : Σ _ : X, List Query => (p.1, p.2)) .self) (PTime.pbound (by polytime))
  simp only [run_repetitions]
  exact one.foldl_append (g := fun x P ω => pointsRead (T x) ((M x P ω).asked (T x).answer)) polynomial fun x P ω =>
    small x _ <| (size_enc_list_le fun q hq => (codeLength_eq q).ge.trans (short x P ω _ q hq)).trans <|
      Nat.succ_le_succ (Nat.mul_le_mul_right _ ((few x P ω).length_le _))

/-- So Eve can make her own attempts. -/
theorem BestAttack.computes_attempts {q : ℕ → ℕ} (B : BestAttack k d H q) (hT : T.IsFull k) :
    (world T H).Computes fun p : (ℕ × Description (k + d)) × List (Word × (Fin (k + d) → Word)) =>
      (repetitions (attempt (p.1.2.protocol H p.1.1) (B.attack p.1)) p.2 []).run (T.upTo k p.1.1).answer := by
  have cost := B.polyTime_cost
  have execution := (runs_execute H (k + d)).pull
    fun p : (ℕ × Description (k + d)) × View × Word × (Fin (k + d) → Word) => (p.1, p.2.2)
  have runs := execution.bind ((B.runs.pull fun p => (p.1.1, p.1.2.1, p.2.1)).map fun p guess => (p.2, guess))
  have answer := (hT.computes_answer_upTo H).pull fun p : (ℕ × Description (k + d)) × Query => (p.1.1, p.2)
  exact computes_repetitions (fun x : ℕ × Description (k + d) => T.upTo k x.1) answer .right
    (fun x => attempt (x.2.protocol H x.1) (B.attack x)) runs (fun x => x.1 + (k + d) * (x.1 + x.1) + B.cost x.1)
    (fun x => x.1 + B.cost x.1) (fun x => atMost_attempt (x.2.asksAtMost H le_rfl) (B.few x)) fun x P ω =>
      ((x.2.asksShort H x.1 ω).mono (Nat.le_add_right ..)).bind fun e =>
        ((B.short x P e.1).mono (Nat.le_add_left ..)).map _

/-- **Proposition 7.3, the running time.** Eve runs in polynomial time, given the table and the oracle for PSPACE. -/
theorem efficient_eve [NeZero d] {q : ℕ → ℕ} (B : BestAttack k d H q) (hT : T.IsFull k) (u : Uniformity) :
    PPT (world T H) u fun _ (p : (ℕ × Description (k + d)) × Transcript (k + d)) => B.eve T p.1 p.2 := by
  let X := (ℕ × Description (k + d)) × Transcript (k + d)
  let Coins := List (Word × (Fin (k + d) → Word))
  have count : PTime enc fun p : X => 2 * (k + 1) ^ 2 * allQueries (k + d) p.1.1 ^ 3 := by polytime
  have coins : PSample enc fun p : X =>
      earlierCoins (allTapes (p.1.2.protocol H p.1.1)) (2 ^ logAttempts k (allQueries (k + d) p.1.1)) :=
    psample_earlierCoins ((psample_allTapes H (k + d)).pull Prod.fst PTree.self.fst) count
  have attack := ((B.computes_attempts hT).pull fun p : X × Coins => (p.1.1, p.2)).bind
    (((B.runs (T.upTo k) (hT.computes_answer_upTo H) .right).pull
      fun p : (X × Coins) × View => (p.1.1.1.1, p.1.1.1, p.2, p.1.1.2)).map fun _ out => out.1)
  refine ((PPT.of_psample coins).bind (.pure (.of_computes attack))).congr fun _ p => ?_
  simp only [BestAttack.eve, eavesdropper, Law.map_map, run_bind, Law.bind_pure_comp]

/-- **Proposition 7.3, the probability of success.** For almost every table and all large `N`, Eve comes within
`(k + 2) / N` of the bound against every protocol that has a description of `N` bits. -/
theorem ae_eve_succeeds [NeZero d] (hdk : d ≤ k)
    (B : BestAttack k d H fun N => attackQueries k (allQueries (k + d) N ^ 2)) :
    ∀ᵐ T ∂idealTable k, ∀ᶠ N in atTop, ∀ D : Description (k + d), codeLength D ≤ N →
      ¬FallsShort k d ((k + 2) / N) ((D.protocol H N).withTable (T.upTo k N)) (B.eve T (N, D)) := by
  have le (N : ℕ) : N ≤ allQueries (k + d) N := (Nat.le_add_right ..).trans (Nat.le_succ _)
  have asks (N : ℕ) (D : Description (k + d)) := D.asksAtMost H (N := N) (N' := allQueries (k + d) N) (Nat.le_succ _)
  have rare (N D) := pr_fallsShort_le (t := 2 ^ logAttempts k (allQueries (k + d) N)) (N := allQueries (k + d) N)
    (NeZero.pos d) hdk (Nat.succ_pos _) (atMost_attempt (asks N D) (B.few (N, D)))
    (fun fixed possible => (B.isBest N D fixed possible).meetsBounds hdk (asks N D) possible) Nat.lt_log2_self.le
  filter_upwards [ae_eventually_not <| .of_forall fun N => pr_exists_short_le _ fun D =>
    (rare N D).trans (one_div_pow_le_one_div_pow_of_le (by norm_num) (le N))] with T good
  filter_upwards [good, eventually_gt_atTop 0] with N good pos D short ⟨s, size, lt⟩
  exact good ⟨D, short, s, size, lt.trans_le <| sub_le_sub_left
    (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast pos) (by exact_mod_cast le N)) _⟩

/-- Beside an oracle for PSPACE, the bound of Theorem 5.3 holds for almost every table. -/
theorem ae_eavesdroppingBound (hH : CompleteFor PSPACE {w | H w}) (hd : 1 ≤ d) (hdk : d ≤ k) :
    ∀ᵐ T ∂idealTable k, ∀ M, EavesdroppingBound (world T H) M (k + d) d (k / d : ℝ) := by
  have : NeZero d := .of_pos hd
  obtain ⟨B⟩ := BestAttack.nonempty (k := k) (d := d) hH fun N => attackQueries k (allQueries (k + d) N ^ 2)
  filter_upwards [ae_isFull k, ae_eve_succeeds hdk B] with T hT succeeds M P s c hP size
  obtain ⟨D, hD, same⟩ := hP.exists_descriptions hT
  obtain ⟨N, hN, grows, enough⟩ := exists_budget <| same.and <| (hD.short short_unit).and <|
    padded_ge ((PBound.const (k + 2)).mul (PTime.self.pbound.pow c))
  refine ⟨fun n => B.eve T (N n, D n), ?_, ?_, ?_⟩
  · have budget := hN.polyTime
    exact (PPT.pure (hD.attackers.pull fun _ (_ : Transcript (k + d)) => ())).bind
      ((efficient_eve B hT _).pull fun n (p : Transcript (k + d) × Description (k + d)) => ((N n, p.2), p.1))
  · simp only [BestAttack.eve, eavesdropper, Law.map_map, Law.mem_support_map, run_bind]
    rintro n τ _ ⟨coins, -, rfl⟩
    exact B.names ..
  filter_upwards [grows.eventually succeeds, eventually_gt_atTop 0] with n succeeds pos
  obtain ⟨same, short, large⟩ := enough n
  have bound := succeeds (D n) (short () trivial)
  dsimp only at same
  simp only [FallsShort, Protocol.success, Protocol.agreement, same, not_exists, not_and, not_lt] at bound
  have loss : (k + 2 : ℝ) / N n ≤ 1 / (n : ℝ) ^ c :=
    (div_le_div_of_nonneg_left (c := (k + 2) * (n : ℝ) ^ c) (by positivity) (by positivity)
      (by exact_mod_cast large)).trans_eq (by field_simp)
  refine (sub_le_sub_left loss _).trans (bound (s n) fun e he i => ?_)
  obtain ⟨crs, -, he⟩ := Law.mem_support_bind.1 he
  obtain ⟨first, -, rfl⟩ := Law.mem_support_map.1 he
  exact size n ..

end NikeParties
