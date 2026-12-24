import NikeParties.Fixed.Reuse
import NikeParties.Oracle.Separation

/-!
# Remark 7.5: keys that are used again

A union bound over programs shows that, for almost every table, Protocol 5.4 is secure against active attackers.
-/

noncomputable section

namespace NikeParties

open Complexity Filter
open Cryptography (Negligible QueryAlg)
open Cryptography.QueryAlg

variable {k : ℕ} [NeZero k] {T : Table} {α : Type}

/-- An algorithm that makes no request. -/
def passive (A : Alg α) : Active k α := A.subst fun q => query (.inl q)

/-- Make `j` requests, each chosen by `next` from the earlier answers. -/
def requests (next : List Word → Alg (KeyRequest k)) : ℕ → Active k (List Word)
  | 0 => ret []
  | j + 1 => (requests next j).bind fun l => (passive (next l)).bind fun r => (query (.inr r)).map fun w => l ++ [w]

omit [NeZero k] in
theorem run_passive (A : Alg α) (n : ℕ) (y : Fin k → Word) : (passive A).run (T.answerWith n y) = A.run T.answer := by
  simp [passive, Table.answerWith]

omit [NeZero k] in
theorem atMost_passive {A : Alg α} {N : ℕ} (h : A.AtMost N) : (passive A : Active k α).AtMost N := by
  simpa [passive] using h.subst (C := fun q => (query (.inl q) : Active k Word)) fun _ => atMost_query (n := 0) _

omit [NeZero k] in
theorem atMost_requests {next : List Word → Alg (KeyRequest k)} {N : ℕ} (h : ∀ l, (next l).AtMost N) :
    ∀ j, (requests next j).AtMost (j * (N + 1))
  | 0 => atMost_ret _
  | j + 1 => ((atMost_requests h j).bind fun l => (atMost_passive (h l)).bind fun _ =>
      (atMost_query (n := 0) _).map _).mono (by rw [Nat.succ_mul])

/-- The programs for the number of requests, for the next request and for the verdict. -/
abbrev ActiveProgram : Type := Program × Program × Program

/-- Run the programs on a session, with the budget `N`. -/
def ActiveProgram.alg (p : ActiveProgram) (H : Oracle) (N : ℕ) (s : Session k) (tape : Word) : Active k Bool :=
  let τ : Transcript k × Word := (([], s.1), s.2)
  let x := (τ, tape.take (poly p.1.degree (p.1.n + codeLength τ)))
  (passive (p.1.alg H N x : Alg ℕ)).bind fun j => (requests (fun l => p.2.1.alg H N (x, l)) (min j N)).bind fun l =>
    passive (p.2.2.alg H N (x, l))

/-- A bound on its queries and requests. -/
def activeCost (N : ℕ) : ℕ := N + (N * (N + 1) + N)

theorem ActiveProgram.atMost_alg (p : ActiveProgram) (H : Oracle) (N : ℕ) (s : Session k) (tape : Word) :
    (p.alg H N s tape).AtMost (activeCost N) :=
  (atMost_passive (Program.atMost_alg ..)).bind fun _ =>
    ((atMost_requests (fun _ => Program.atMost_alg ..) _).mono (Nat.mul_le_mul_right _ (min_le_right ..))).bind
      fun _ => atMost_passive (Program.atMost_alg ..)

/-- The gap that the programs achieve, with the budget `N`, when private keys have `n` bits. -/
def ActiveProgram.gap (p : ActiveProgram) (k : ℕ) [NeZero k] (n : ℕ) (H : Oracle) (N : ℕ) (T : Table) : ℝ :=
  keyGap k n T fun s => (randomWord N).map fun tape => (p.alg H N s tape).run (T.answerWith n s.1)

/-- Proposition 7.2 for active attackers. -/
theorem ae_abs_activeGap_lt (k : ℕ) [NeZero k] (H : Oracle) :
    ∀ᵐ T ∂idealTable k, ∀ᶠ N in atTop, ∀ (n : ℕ) (p : ActiveProgram), codeLength (n, p) ≤ N →
      activeCost N ^ 6 ≤ 2 ^ n → |p.gap k n H N (T.upTo k N)| < 4 / N := by
  let bad (N : ℕ) (x : ℕ × ActiveProgram) (T : Table) :=
    (x.1 ≤ N ∧ activeCost N ^ 6 ≤ 2 ^ x.1) ∧ 4 / N ≤ |x.2.gap k x.1 H N T|
  have rare : ∀ᶠ N in atTop, ((randomTable k N).pr fun T => ∃ x, codeLength x ≤ N ∧ bad N x T) ≤ 2 / 2 ^ N := by
    filter_upwards [eventually_ge_atTop (128 * k), eventually_gt_atTop 0] with N large pos
    have le : N ≤ activeCost N := Nat.le_add_right ..
    refine pr_exists_short_le _ fun x => ?_
    by_cases h : x.1 ≤ N ∧ activeCost N ^ 6 ≤ 2 ^ x.1
    · refine (Law.pr_mono _ fun _ h => le_trans ?_ h.2).trans ((pr_keyGap_ge (NeZero.pos k) (large.trans le) h.2 h.1
        (randomWord N) _ fun _ _ => x.2.atMost_alg ..).trans ?_)
      · gcongr
      · gcongr
        norm_num
    · exact (Law.pr_eq_zero _ fun _ h' => h h'.1).trans_le (by positivity)
  refine (ae_eventually_not rare).mono fun T h => h.mono fun N h n p short few => not_le.1 fun le => ?_
  refine h ⟨(n, p), short, ⟨?_, few⟩, le⟩
  rw [codeLength_pair, codeLength_nat] at short
  omega

omit [NeZero k] in
/-- The parties of Protocol 5.4 answer requests by looking up secrets. -/
theorem reveal_baseProtocol (n : ℕ) (x : Fin k → Word) :
    (baseProtocol k T n).reveal [] (fun i => (T.answer (.pub (x i)), x i)) =
      fun r => T.answerWith n (fun i => T (.g (x i))) (.inr r) := by
  funext ⟨i, others⟩
  have rest : (Finset.univ.erase i).image (Function.update others i (T (.g (x i)))) = KeyRequest.others (i, others) :=
    Finset.image_congr fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) ..
  have all : Finset.univ.image (Function.update others i (T (.g (x i)))) =
      insert (T (.g (x i))) (KeyRequest.others (i, others)) := by
    rw [← rest, ← Finset.insert_erase (Finset.mem_univ i), Finset.image_insert, Function.update_self,
      Finset.erase_insert (Finset.notMem_erase _ _)]
  simp only [Protocol.reveal, baseProtocol, Table.answerWith, Table.answer, rest, all]

theorem activeAdvantage_baseProtocol (hT : T.IsFull k) (n : ℕ) (D : ActiveAttacker k) :
    (baseProtocol k T n).activeAdvantage n D =
      |keyGap k n T fun s => D (fun r => T.answerWith n s.1 (.inr r)) (([], s.1), s.2)| := by
  have keys : (Law.pi fun i => (baseProtocol k T n).gen i []) =
      ((randomWord n).iid (Fin k)).map fun x i => (T.answer (.pub (x i)), x i) := Law.pi_map ..
  have setup : (baseProtocol k T n).setup = .pure [] := rfl
  simp only [Protocol.activeAdvantage, setup, Law.pure_bind, keys, Law.map_bind, reveal_baseProtocol, keyGap,
    realSession]
  congr 3
  exact Law.bind_congr_support _ fun x hx => congrArg (fun z => D _ (_, z)) (derive_baseProtocol hT hx 0)

/-- On the keys of a real session, a finite part of the table gives the same answers. -/
theorem answerWith_upTo (hT : T.IsFull k) {n N : ℕ} (le : n ≤ N) {s : Session k} (hs : s ∈ (realSession k n T).support)
    (r : KeyRequest k) : (T.upTo k N).answerWith n s.1 (.inr r) = T.answerWith n s.1 (.inr r) := by
  obtain ⟨x, hx, rfl⟩ := Law.mem_support_map.1 hs
  have short := (mem_support_randomWord.1 (Law.mem_support_pi.1 hx r.1)).trans_le le
  have pub : T.upTo k N (.g (x r.1)) = T (.g (x r.1)) := (hT.answer_upTo N (.pub _)).trans (ite_eq_left short)
  have key := (hT.answer_upTo N (.key (x r.1) r.others)).trans (ite_eq_left short)
  simp only [Table.answer, pub] at key
  exact if_congr .rfl rfl (congrArg (·.takeD n false) key)

omit [NeZero k] in
theorem length_answerWith_le (n : ℕ) (y : Fin k → Word) (r : KeyRequest k) :
    (T.answerWith n y (.inr r)).length ≤ n := by
  simp only [Table.answerWith]
  split_ifs <;> simp

/-- An input, followed by polynomially many words of at most `n` bits, is short. -/
theorem Short.withAnswers {X : Type} [Coded X] {S : ℕ → X → Prop} (h : Short S) {count : ℕ → X → ℕ}
    (few : ∀ᶠ p in padded, ∀ x, S p.1 x → count p.1 x ≤ p.2) :
    Short fun n (p : X × List Word) => S n p.1 ∧ p.2.length ≤ count n p.1 ∧ ∀ w ∈ p.2, w.length ≤ n := by
  obtain ⟨a, ha, short⟩ := h
  obtain ⟨b, hb, few⟩ := few
  refine ⟨fun n => a n + b n * (4 * n + 2) + 2, (ha.add (hb.mul
    (((PBound.const 4).mul PTime.self.pbound).add (.const 2)))).add (.const 2), fun n N big (x, l) ⟨hx, hl, hw⟩ => ?_⟩
  have size : (enc l).size ≤ l.length * (4 * n + 2) + 1 := size_enc_list_le fun w mem =>
    (codeLength_eq w).ge.trans ((codeLength_word_le w).trans (by have := hw w mem; omega))
  have count : l.length * (4 * n + 2) ≤ b n * (4 * n + 2) := Nat.mul_le_mul_right _ (hl.trans (few n _ le_rfl x hx))
  refine le_trans ?_ big
  linarith [short n _ le_rfl x hx, codeLength_pair x l, codeLength_eq l]

/-- The keys of Protocol 5.4 can be used again, in each of the three models. -/
theorem ae_isReusable (k : ℕ) [NeZero k] (H : Oracle) :
    ∀ᵐ T ∂idealTable k, ∀ M, IsReusable (world T H) M (baseProtocol k T) := by
  filter_upwards [ae_isFull k, ae_abs_activeGap_lt k H] with T hT secure
  rintro M D ⟨A, c, rounds, next, output, eq⟩
  refine not_not.2 (Cryptography.negligible_def.2 fun e => ?_)
  have inputs : PPT H M.attackers fun n (_ : Unit) =>
      (uniformSession k n).map fun s => ((([], s.1), s.2) : Transcript k × Word) :=
    ((PPT.pi fun _ => .randomWord fun n _ => 3 * n).prod (.randomWord fun n _ => n)).map fun _ _ s => (([], s.1), s.2)
  have first := inputs.short.withTape c
  have few : ∀ᶠ p in padded, ∀ x, _ → (A p.1).rounds x ≤ p.2 :=
    (rounds.short first).mono fun p h x hx => le_trans (by rw [codeLength_nat]; omega) (h x hx)
  have later := first.withAnswers (count := fun n => (A n).rounds) few
  obtain ⟨p₁, e₁, fields, same₁⟩ := rounds.exists_programs hT first c
  obtain ⟨p₂, e₂, -, same₂⟩ := next.exists_programs hT later c
  obtain ⟨p₃, e₃, -, same₃⟩ := output.exists_programs hT later c
  have coins : PTime enc fun p : ℕ × Transcript k × Word => poly c (p.1 + codeLength p.2) := by polytime
  obtain ⟨N, hN, grows, enough⟩ := exists_budget <| same₁.and <| same₂.and <| same₃.and <| few.and <|
    (inputs.short.bound coins.pbound).and <|
    (((e₁.pair (e₂.pair e₃)).map fun n _ p => (n, p)).short short_unit).and <|
    (padded_ge PTime.self.pbound).and (padded_ge ((PBound.const 4).mul (PTime.self.pbound.pow e)))
  have cost : PBound enc fun n => activeCost (N n) ^ 6 :=
    (hN.pbound.add ((hN.pbound.mul (hN.pbound.add (.const 1))).add hN.pbound)).pow 6
  filter_upwards [grows.eventually secure, eventually_le_two_pow cost, eventually_gt_atTop 0] with n secure small pos
  obtain ⟨same₁, same₂, same₃, few, tape, short, le, large⟩ := enough n
  dsimp only at same₁ same₂ same₃ few tape short le large
  -- The programs do what the attacker does, with real public keys and any key of the right length.
  have same (s) (hs : s ∈ (realSession k n T).support) (z : Word) (hz : z.length = n) :
      ((randomWord (N n)).map fun tape => (ActiveProgram.alg (p₁ n, p₂ n, p₃ n) H (N n) (s.1, z) tape).run
        ((T.upTo k (N n)).answerWith n s.1)) = D n (fun r => T.answerWith n s.1 (.inr r)) (([], s.1), z) := by
    have mem : ((([], s.1), z) : Transcript k × Word) ∈ ((uniformSession k n).map
        fun s => ((([], s.1), s.2) : Transcript k × Word)).support := Law.mem_support_map.2 ⟨(s.1, z),
      Law.mem_support_prod.2 ⟨(Law.mem_support_prod.1 (support_realSession_subset hT n hs)).1,
        mem_support_randomWord.2 hz⟩, rfl⟩
    rw [eq, ← randomWord_map_take (tape _ mem), Law.map_map]
    refine Law.map_congr _ fun coins => ?_
    simp only [ActiveProgram.alg, (fields _).1, (fields _).2]
    generalize hx : (((([], s.1), z) : Transcript k × Word), List.take _ coins) = x
    have good : x.1 ∈ ((uniformSession k n).map fun s => ((([], s.1), s.2) : Transcript k × Word)).support ∧
        x.2.length ≤ poly c (n + codeLength x.1) := hx ▸ ⟨mem, List.length_take_le ..⟩
    let R (r : KeyRequest k) := T.answerWith n s.1 (.inr r)
    have answers (j : ℕ) (hj : j ≤ (A n).rounds x) :
        (requests (fun l => (p₂ n).alg H (N n) (x, l)) j).run ((T.upTo k (N n)).answerWith n s.1) =
          (A n).answers R x j ∧ ((A n).answers R x j).length = j ∧ ∀ w ∈ (A n).answers R x j, w.length ≤ n := by
      induction j with
      | zero => exact ⟨rfl, rfl, nofun⟩
      | succ j ih =>
        obtain ⟨run, length, brief⟩ := ih (by omega)
        refine ⟨?_, by simp [OracleAlgorithm.answers, length], ?_⟩
        · simp only [requests, run_bind, run_map, run_query, run_passive, run, OracleAlgorithm.answers,
            same₂ (x, _) ⟨good, length.trans_le (Nat.le_of_succ_le hj), brief⟩, answerWith_upTo hT le hs]
          rfl
        · simp only [OracleAlgorithm.answers, List.mem_append, List.mem_singleton]
          rintro w (h | rfl)
          exacts [brief w h, length_answerWith_le ..]
    obtain ⟨run, length, brief⟩ := answers _ le_rfl
    simp only [run_bind, run_passive, same₁ x good, min_eq_left (few x good), run,
      same₃ (x, _) ⟨good, length.le, brief⟩, OracleAlgorithm.run]
    rfl
  calc _ = |ActiveProgram.gap (p₁ n, p₂ n, p₃ n) k n H (N n) (T.upTo k (N n))| := by
        rw [activeAdvantage_baseProtocol hT, abs_abs, ActiveProgram.gap, keyGap, keyGap, realSession_upTo hT le]
        congr 3
        · exact Law.bind_congr_support _ fun s hs => (same s hs _ (mem_support_randomWord.1
            (Law.mem_support_prod.1 (support_realSession_subset hT n hs)).2)).symm
        · exact Law.bind_congr_support _ fun s hs => Law.bind_congr_support _ fun z hz =>
            (same s hs z (mem_support_randomWord.1 hz)).symm
    _ ≤ 4 / N n := (secure n _ (short () trivial) small).le
    _ ≤ 4 / (4 * (n : ℝ) ^ e) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast large)
    _ = 1 / (n : ℝ) ^ e := by field_simp

theorem ActivePPT.of_oracle {O O' : Oracle} {u : Uniformity} {D : ℕ → ActiveAttacker k} (h : ActivePPT O u D)
    (computes : O'.Computes O) : ActivePPT O' u D :=
  let ⟨A, c, rounds, next, output, eq⟩ := h
  ⟨A, c, rounds.of_oracle computes, next.of_oracle computes, output.of_oracle computes, eq⟩

/-- **Remark 7.5.** -/
theorem separationWithReuse : SeparationWithReuse := fun k _ =>
  let ⟨H, hH⟩ := exists_complete
  let ⟨T, hT, secure, reusable, separates⟩ := ((ae_isFull k).and <| (ae_looksUniform k H).and <|
    (ae_isReusable k H).and (almostEveryOracle k H hH)).exists
  ⟨world T H, fun M => ⟨⟨_, plain_baseProtocol hT, isNIKE_baseProtocol hT (hT.computes_answer H) secure M, reusable M⟩,
    (separates.1 M).2⟩⟩

/-- **Remark 7.5,** for constructions. -/
theorem noBlackBoxConstructionFromReusable : NoBlackBoxConstructionFromReusable := by
  intro M k _ construction
  obtain ⟨O, separates⟩ := separationWithReuse k
  obtain ⟨⟨P, plain, ⟨efficient, correct, -⟩, reusable⟩, none⟩ := separates M
  obtain ⟨P', efficient', correct', reduction⟩ := construction O P efficient correct plain
  refine none ⟨P', efficient', correct', fun D hD breaks => ?_⟩
  obtain ⟨S, hS, breaks⟩ := reduction O D hD breaks
  exact reusable S (hS.of_oracle (.join .self .self)) breaks

end NikeParties
