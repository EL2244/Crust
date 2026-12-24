import BlackBoxHypothesis.Hard
import BlackBoxHypothesis.ImpagliazzoWigderson
import BlackBoxHypothesis.QueryAlgorithms
import BlackBoxHypothesis.RunningTests
import BlackBoxHypothesis.Satisfiability
import Shared.Complexity.Boolean.Counting
import Shared.Complexity.Circuit.PPoly
import Shared.Complexity.Classes.OracleClasses
import Shared.Complexity.Classes.Randomized
import Shared.Cryptography.Pseudorandom.LazyCircuits

/-!
# Checks on the definitions

Black-box algorithms can do what they should, and no more. They answer the question "is the output 1 on the all-zero
input?", and whatever they decide is in `BPP`, which is the converse of the hypothesis. An upper bound on the size is as
good as the size, and the length of the description is no better. The algorithms can ask many adaptive questions and use their
coins. Advice only helps, and lets them run circuits with oracle gates.

Satisfiability has exponential sensitivity, and so cannot be decided in few queries. The assumption on `E` asks for a hardness
that some language has. It separates `E` from `P/poly`, and gives `P = BPP` through the discrepancy sets. The constant
functions form a family as in Section 4, except that it hides nothing.
-/

noncomputable section

namespace BlackBoxHypothesis

open Complexity Cryptography Filter

variable {L : Set BoolCircuit}

/-! ## A question that one run answers -/

/-- The circuits that output 1 on the all-zero input. -/
def acceptsZero : Set BoolCircuit := circuitsWith {h | h.eval 0 = 1}

theorem mem_acceptsZero {C : BoolCircuit} : C ∈ acceptsZero ↔ C.fn.onString [] = 1 := Iff.rfl

theorem isSemantic_acceptsZero : IsSemantic acceptsZero := isSemantic_circuitsWith _

theorem acceptsZero_mem_P : language acceptsZero ∈ P :=
  ((PDec.eq (BoolCircuit.ptime_onString .self (.const [])) (.const 1)).congr fun _ => mem_acceptsZero).pIn.language_mem

theorem hasBlackBoxAlgorithm_acceptsZero : HasBlackBoxAlgorithm acceptsZero := by
  refine ⟨{ rounds := fun _ => 1, query := fun _ _ => [], output := fun _ answers => answers = [1] }, 0,
    ⟨by polytime, by polytime, by polytime, 0, fun _ _ _ => le_rfl⟩, fun C => ?_⟩
  rw [coinProb_eq_one fun coins => by simp [OracleAlgorithm.run, OracleAlgorithm.answers, mem_acceptsZero]]
  norm_num

/-! ## The converse of the hypothesis -/

/-- A randomized algorithm that takes circuits gives one that takes strings, since the codes of circuits can be recognized. -/
theorem language_mem_BPP (accepts : BoolCircuit → List Bool → Prop) (coins : BoolCircuit → ℕ)
    (fast : PDec (ext enc fun _ : BoolCircuit => List Bool) fun p => accepts p.1 p.2) (few : PTime enc coins)
    (right : ∀ C, 2 / 3 ≤ coinProb (coins C) fun r => accepts C r ↔ C ∈ L) : language L ∈ BPP := by
  let read (x : List Bool) : BoolCircuit := (ofPrefix BoolCircuit x).getD ⟨0, 0, nofun, nofun, nofun, fun _ => .inr (.inl 0)⟩
  have reads (C : BoolCircuit) : read (encode C) = C := by simp [read]
  have hread : PTime enc read := PTime.optionGetD (by ptime) (.const _)
  have test : PDec (ext enc fun _ : List Bool => List Bool) fun p => encode (read p.1) = p.1 ∧ accepts (read p.1) p.2 :=
    (PDec.eq hread.encode .self).weaken.and
      (fast.pull (fun p : Σ _ : List Bool, List Bool => ⟨read p.1, p.2⟩) (hread.weaken.pair PTime.var))
  refine PromiseProblem.inBPP_iff.2 <| .of_gap (fun x r => encode (read x) = x ∧ accepts (read x) r) test.pIn
    (few.pull read hread) (.const 3) (.const 1) (fun _ => three_pos) ?_ fun x (out : x ∉ language L) => ?_
  · rintro _ ⟨C, mem, rfl⟩
    simpa [reads, mem, one_add_one_eq_two] using right C
  · by_cases code : encode (read x) = x
    · have right := right (read x)
      simp only [show read x ∉ L from fun mem => out ⟨_, mem, code⟩, iff_false, coinProb_not] at right
      simp only [code, true_and, Nat.cast_one, Nat.cast_ofNat]
      linarith
    · exact (coinProb_eq_zero fun _ h => code h.1).trans_le (by norm_num)

/-- Whoever has the circuit can play the oracle. -/
theorem HasBlackBoxAlgorithm.mem_BPP (h : HasBlackBoxAlgorithm L) : language L ∈ BPP := by
  obtain ⟨S, c, fast, right⟩ := h
  refine language_mem_BPP (fun C coins => S.run C.fn.onString (C.1, C.size, coins) = true) (fun C => poly c C.size)
    (.eq ?_ (.const true)) (by ptime) fun C => (right C).le
  exact (fast.oTime (O := fun p : Σ _ : BoolCircuit, List Bool => p.1.fn.onString) (x := fun p => (p.1.1, p.1.size, p.2))
    (by ptime)).ptime (BoolCircuit.ptime_onString (by ptime) (by ptime))

/-! ## The measure of size does not matter -/

/-- A black-box algorithm for a semantic language works with any upper bound in place of the size, since circuits can be padded. -/
theorem hasBlackBoxAlgorithm_iff (semantic : IsSemantic L) : HasBlackBoxAlgorithm L ↔
    ∃ (S : OracleAlgorithm (ℕ × ℕ × List Bool) (List F2) F2 Bool) (c : ℕ), S.IsPolyTime ∧
      ∀ (C : BoolCircuit) (s : ℕ), C.fn.HasSize s → 2 / 3 < coinProb (poly c s) fun coins =>
        S.run C.fn.onString (C.fn.inputs, s, coins) = true ↔ C ∈ L := by
  refine exists₂_congr fun S c => and_congr_right' ⟨fun right C s small => ?_, fun right C => right C _ C.hasSize⟩
  obtain ⟨padded, same, rfl⟩ := BoolCircuit.exists_of_hasSize small
  simpa only [same, semantic padded C same] using right padded

private theorem exists_poly_sum {f : ℕ × ℕ → ℕ} (easy : PTime enc f) : ∃ c, ∀ p, f p ≤ poly c (p.1 + p.2) := by
  have sum : PTime (fun p : ℕ × ℕ => enc (p.1 + p.2)) fun p => p.1 + p.2 := PTree.self
  obtain ⟨c, -, le⟩ := (easy.pbound.pull_of_size id (PSize.pair (sum.pbound.of_le fun p => Nat.le_add_right ..).size_enc_nat
    (sum.pbound.of_le fun p => Nat.le_add_left ..).size_enc_nat)).exists_le_poly 0
  exact ⟨c, le⟩

private theorem exists_poly_length_le {length : ℕ × ℕ → ℕ} (easy : PolyTime length) (c : ℕ) :
    ∃ d, ∀ n s, n ≤ s → poly c (length (n, s)) ≤ poly d s := by
  have size : PTime (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} => enc p.1.2) fun p => p.1.2 := PTree.self
  have coins : PTime enc fun p => poly c (length p) := by polytime [easy]
  obtain ⟨d, -, le⟩ := (coins.pbound.pull_of_size (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} => p.1)
    (PSize.pair (size.pbound.of_le fun p => p.2).size_enc_nat size.size)).exists_le_poly 0
  exact ⟨d, fun n s le' => le ⟨(n, s), le'⟩⟩

/-- Nor does it help to be told the length of the description in place of the size, since descriptions can be padded too. -/
theorem hasBlackBoxAlgorithm_iff_codeLength (semantic : IsSemantic L) : HasBlackBoxAlgorithm L ↔
    ∃ (S : OracleAlgorithm (ℕ × ℕ × List Bool) (List F2) F2 Bool) (c : ℕ), S.IsPolyTime ∧
      ∀ C : BoolCircuit, 2 / 3 < coinProb (poly c (codeLength C)) fun coins =>
        S.run C.fn.onString (C.fn.inputs, codeLength C, coins) = true ↔ C ∈ L := by
  rw [hasBlackBoxAlgorithm_iff semantic]
  refine ⟨fun ⟨S, c, fast, right⟩ => ⟨S, c, fast, fun C => right C _ (C.hasSize.mono C.size_le_codeLength)⟩, ?_⟩
  rintro ⟨S, c, fast, right⟩
  obtain ⟨length, easy, common⟩ := exists_common_codeLength
  obtain ⟨d, enough⟩ := exists_poly_length_le easy c
  have told : PTime enc fun x : ℕ × ℕ × List Bool =>
      (x.1, length (x.1, x.2.1), coinBlock (poly c (length (x.1, x.2.1))) 0 x.2.2) := by
    unfold coinBlock
    polytime [easy]
  obtain ⟨S', fast', same⟩ := (fast.oTime (O := fun p : (ℕ × ℕ × List Bool) × (List F2 → F2) => p.2)
    (told.pull (e' := fun p => enc p.1) Prod.fst .self)).exists_algorithm (x := Prod.fst)
  refine ⟨S', d, fast', fun C s small => ?_⟩
  obtain ⟨padded, fn, eq⟩ := common _ _ small
  have right := right padded
  rw [fn, eq, semantic padded C fn, ← coinProb_coinBlock (enough _ s small.inputs_lt.le)] at right
  simpa only [fun x => same (x, C.fn.onString)] using right

/-- The same with advice, which may then depend on the length of the description. -/
theorem hasBlackBoxAlgorithmWithAdvice_of_codeLength (semantic : IsSemantic L)
    (S : OracleAlgorithm (ℕ × ℕ × List Bool × List Bool) (List F2) F2 Bool) (c : ℕ) (advice : ℕ → ℕ → List Bool)
    (fast : S.IsPolyTime) (short : ∃ d, ∀ n l, (advice n l).length ≤ poly d (n + l))
    (right : ∀ C : BoolCircuit, 2 / 3 < coinProb (poly c (codeLength C)) fun coins =>
      S.run C.fn.onString (C.fn.inputs, codeLength C, advice C.fn.inputs (codeLength C), coins) = true ↔ C ∈ L) :
    HasBlackBoxAlgorithmWithAdvice L := by
  obtain ⟨length, easy, common⟩ := exists_common_codeLength
  obtain ⟨d, enough⟩ := exists_poly_length_le easy c
  obtain ⟨a, short⟩ := short
  have told : PTime enc fun x : ℕ × ℕ × List Bool × List Bool =>
      (x.1, length (x.1, x.2.1), x.2.2.1, coinBlock (poly c (length (x.1, x.2.1))) 0 x.2.2.2) := by
    unfold coinBlock
    polytime [easy]
  obtain ⟨S', fast', same⟩ := (fast.oTime (O := fun p : (ℕ × ℕ × List Bool × List Bool) × (List F2 → F2) => p.2)
    (told.pull (e' := fun p => enc p.1) Prod.fst .self)).exists_algorithm (x := Prod.fst)
  obtain ⟨b, few⟩ := exists_poly_sum (f := fun p => poly a (p.1 + length p)) (by polytime [easy])
  refine ⟨S', d, fun n s => advice n (length (n, s)), fast', ⟨b, fun n s => (short ..).trans (few (n, s))⟩, fun C => ?_⟩
  obtain ⟨padded, fn, eq⟩ := common _ _ C.hasSize
  have right := right padded
  rw [fn, eq, semantic padded C fn, ← coinProb_coinBlock (enough _ _ C.hasSize.inputs_lt.le)] at right
  simpa only [fun x => same (x, C.fn.onString)] using right

/-! ## Advice only helps -/

theorem HasBlackBoxAlgorithm.withAdvice (h : HasBlackBoxAlgorithm L) : HasBlackBoxAlgorithmWithAdvice L := by
  obtain ⟨S, c, fast, right⟩ := h
  have ignore : PTime enc fun x : ℕ × ℕ × List Bool × List Bool => (x.1, x.2.1, x.2.2.2) := by ptime
  obtain ⟨S', fast', same⟩ := (fast.oTime (O := fun p : (ℕ × ℕ × List Bool × List Bool) × (List F2 → F2) => p.2)
    (ignore.pull (e' := fun p => enc p.1) Prod.fst .self)).exists_algorithm (x := Prod.fst)
  refine ⟨S', c, fun _ _ => [], fast', ⟨0, fun _ _ => Nat.zero_le _⟩, fun C => ?_⟩
  simpa only [fun x => same (x, C.fn.onString)] using right C

/-- One more question, chosen by `q` from the answers so far. -/
private def askNext {Q : Type} {m : ℕ} (q : ℕ → Str m → Q) (O : Q → F2) (l : List F2) : List F2 :=
  l ++ [O (q l.length fun i => l.getD i 0)]

private theorem exists_questions {Q Y X : Type} [Bits Q] [Bits Y] [Bits X] {c t m : ℕ} {T : X → QueryAlg Q F2 Y}
    (h : Stepwise c t X T) (q₀ : Str m → Q) (circ₀ : HasCirc q₀ c) {k : ℕ} (fits : k + t ≤ m) {x : Str m → X} (hx : IsProj x)
    (early : ∀ z z', (∀ i : Fin m, i.val < k → z i = z' i) → x z = x z') :
    ∃ (q : ℕ → Str m → Q) (out : Str m → Y), (∀ i, HasCirc (q i) c) ∧ HasCirc out c ∧ ∀ O (l : List F2), l.length = k →
      (T (x fun i => l.getD i 0)).run O = out fun i => ((askNext q O)^[t] l).getD i 0 := by
  induction h generalizing k with
  | @ret X _ f hf => exact ⟨fun _ => q₀, f ∘ x, fun _ => circ₀, hf.comp_proj hx, fun _ _ _ => rfl⟩
  | @ask X _ t q T hq _ ih =>
    obtain ⟨q', out, circ, circOut, run⟩ := ih (k := k + 1) (by omega) (x := fun z => (x z, z ⟨k, by omega⟩))
      (hx.prodMk (IsProj.apply _)) fun z z' same => Prod.ext (early z z' fun i lt => same i (by omega)) (same _ k.lt_succ_self)
    refine ⟨Function.update q' k (q ∘ x), out, fun i => ?_, circOut, fun O l length => ?_⟩
    · obtain rfl | ne := eq_or_ne i k
      · rw [Function.update_self]
        exact hq.comp_proj hx
      · simpa [ne] using circ i
    · have later (t : ℕ) (l : List F2) (long : k < l.length) :
          (askNext (Function.update q' k (q ∘ x)) O)^[t] l = (askNext q' O)^[t] l := by
        induction t generalizing l with
        | zero => rfl
        | succ t ih =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih _ (by simp [askNext]; omega), askNext, askNext,
            Function.update_of_ne long.ne']
      rw [Function.iterate_succ_apply, later _ _ (by simp [askNext, length]), ← run _ _ (by simp [askNext, length])]
      simp only [QueryAlg.run, askNext, length, Function.update_self, Function.comp_apply]
      congr 3
      · exact early _ _ fun i lt => by simp [List.getElem?_append_left (length ▸ lt)]
      · simp [← length]

/-- Advice can describe a circuit with oracle gates. So a family of such circuits of polynomial size, one for each number of inputs
and each size, is a black-box algorithm with advice. -/
theorem hasBlackBoxAlgorithmWithAdvice_of_oracleCircuits (D : ∀ n, ℕ → (Str n → F2) → F2) (c : ℕ)
    (small : ∀ n s, HasOracleCirc (fun O (_ : Unit) => D n s O) (poly c (n + s)))
    (right : ∀ C : BoolCircuit, D C.fn.inputs C.size C.fn.eval = 1 ↔ C ∈ L) : HasBlackBoxAlgorithmWithAdvice L := by
  obtain ⟨d, short⟩ := exists_codeLength_le
  let step (Q : List (List BoolCircuit)) (O : List F2 → F2) (l : List F2) : List F2 :=
    l ++ [O ((Q.getD l.length []).map fun C => C.fn.onString l)]
  have plan (n s : ℕ) : ∃ P : List (List BoolCircuit) × BoolCircuit, P.1.length ≤ poly c (n + s) ∧
      (∀ l ∈ P.1, l.length = n ∧ ∀ C ∈ l, C.size ≤ 2 * poly c (n + s) + 1) ∧ P.2.size ≤ 2 * poly c (n + s) + 1 ∧
      ∀ f : Str n → F2, D n s f = P.2.fn.onString ((step P.1 (BoolFun.onString ⟨n, f⟩))^[P.1.length] []) := by
    obtain ⟨t, few, T, steps, run⟩ := (small n s).exists_stepwise
    obtain ⟨q, out, circ, circOut, play⟩ := exists_questions steps (m := poly c (n + s)) (fun _ _ => 0)
      (IsProj.const _).hasCirc (k := 0) (by omega) (x := fun _ => ()) (IsProj.const _) fun _ _ _ => rfl
    have bit {ι : Type} [Finite ι] {g : Str (poly c (n + s)) → ι → F2} (hg : HasCirc g (poly c (n + s))) (j : ι) :
        BoolFun.HasSize ⟨_, fun z => g z j⟩ (2 * poly c (n + s) + 1) :=
      BoolFun.hasSize_iff.2 ⟨_, (IsProj.apply j).comp_circ hg, by simp only; omega⟩
    choose C computes size using fun (i : ℕ) (j : Fin n) => bit (circ i) ⟨j, ()⟩
    obtain ⟨C', computes', size'⟩ := bit circOut ()
    refine ⟨((List.range t).map fun i => List.ofFn (C i), C'), by simpa, by simp [List.forall_mem_ofFn_iff, size], size', fun f => ?_⟩
    have same (k : ℕ) (le : k ≤ t) : (step ((List.range t).map fun i => List.ofFn (C i)) (BoolFun.onString ⟨n, f⟩))^[k] [] =
        (askNext q fun v => f fun j => v ⟨j, ()⟩)^[k] [] ∧ ((askNext q fun v => f fun j => v ⟨j, ()⟩)^[k] []).length = k := by
      induction k with
      | zero => exact ⟨rfl, rfl⟩
      | succ k ih =>
        obtain ⟨eq, length⟩ := ih (by omega)
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eq]
        generalize (askNext q fun v => f fun j => v ⟨j, ()⟩)^[k] [] = l at length
        refine ⟨?_, by simp [askNext, length]⟩
        have lt : k < t := le
        have ask (j : Fin n) : (C k j).fn.onString l = q k (fun i => l.getD i 0) ⟨j, ()⟩ := by rw [computes]; rfl
        simp [step, askNext, length, lt, Function.comp_def, ask]
    simp only [List.length_map, List.length_range, (same t le_rfl).1, computes']
    exact (congrFun (run (fun v => f fun j => v ⟨j, ()⟩) ()) ()).symm.trans (congrFun (play _ [] rfl) ())
  choose P rounds questions last value using plan
  let read (a : List Bool) : List (List BoolCircuit) × BoolCircuit := (ofPrefix _ a).getD (P 0 0)
  have hread : PTime enc read := PTime.optionGetD (by ptime) (.const _)
  let S : OracleAlgorithm (ℕ × ℕ × List Bool × List Bool) (List F2) F2 Bool :=
    { rounds x := (read x.2.2.1).1.length
      query x l := ((read x.2.2.1).1.getD l.length []).map fun C => C.fn.onString l
      output x l := (read x.2.2.1).2.fn.onString l = 1 }
  have fast : S.IsPolyTime := by
    have given {α : Type} {e : α → Tree} {a : α → List Bool} (ha : PTime e a) : PTime e fun p => read (a p) := hread.pull a ha
    have table : PTime (fun p : (ℕ × ℕ × List Bool × List Bool) × List F2 => enc p.1) fun p => (read p.1.2.2.1).1 :=
      ((given (e := enc) (a := fun x : ℕ × ℕ × List Bool × List Bool => x.2.2.1) (by ptime)).pull Prod.fst .self).fst
    obtain ⟨b, le⟩ := (Bounded.const F2).psize_list (l := fun p => S.query p.1 p.2) (table.size.of_le fun p => by
      simp only [S, List.length_map, List.getD_eq_getElem?_getD]
      cases h : (read p.1.2.2.1).1[p.2.length]? with
      | none => exact Nat.zero_le _
      | some l => exact (length_lt_size_enc l).le.trans (size_enc_le_of_mem (List.mem_of_getElem? h)))
    refine ⟨PTime.polyTime ?_, PTime.polyTime ?_, PTime.polyTime ?_, b, fun x l _ => by simpa only [codeLength_eq] using le (x, l)⟩ <;>
      dsimp only [S] <;> ptime [given, BoolCircuit.ptime_onString]
  obtain ⟨b, few⟩ := exists_poly_sum (f := fun p => poly c (p.1 + p.2) * (p.1 * (poly d (2 * poly c (p.1 + p.2) + 1) + 1) + 1 + 1) + 1 +
    poly d (2 * poly c (p.1 + p.2) + 1) + 1) (by ptime)
  refine ⟨S, 0, fun n s => encode (P n s), fast, ⟨b, fun n s => le_trans ?_ (few (n, s))⟩, fun C => ?_⟩
  · have circuit (C : BoolCircuit) (le : C.size ≤ 2 * poly c (n + s) + 1) : (enc C).size ≤ poly d (2 * poly c (n + s) + 1) :=
      (codeLength_eq C).ge.trans ((short C).trans (Nat.add_le_add_right (Nat.pow_le_pow_left le d) d))
    have table := size_enc_list_le fun l hl => (size_enc_list_le fun C hC => circuit C ((questions n s l hl).2 C hC)).trans_eq
      (by rw [(questions n s l hl).1])
    exact (codeLength_eq (P n s)).trans_le (Nat.succ_le_succ (Nat.add_le_add (table.trans (by gcongr; exact rounds n s))
      (circuit _ (last n s))))
  · have answers (O : List F2 → F2) (x) (k : ℕ) : S.answers O x k = (step (read x.2.2.1).1 O)^[k] [] := by
      induction k with
      | zero => rfl
      | succ k ih => rw [OracleAlgorithm.answers, ih, Function.iterate_succ_apply']
    have reads (n s : ℕ) : read (encode (P n s)) = P n s := by simp [read]
    rw [coinProb_eq_one fun coins => by
      simp only [OracleAlgorithm.run, answers, ← right, value]
      simp only [S, reads, decide_eq_true_eq]]
    norm_num

/-! ## Many adaptive questions, with coins -/

/-- The answers to `k` questions, each of which is the string of the answers so far. -/
def BoolFun.chain (h : BoolFun) : ℕ → List F2
  | 0 => []
  | k + 1 => h.chain k ++ [h.onString (h.chain k)]

/-- The circuits for which these answers, one for each input, form a string in `K`. -/
def chainIn (K : Lang) : Set BoolCircuit := circuitsWith {h | (h.chain h.inputs).map F2.toBool ∈ K}

/-- The algorithm that asks these questions, and then computes `verdict`. -/
private def follow {X : Type} (verdict : (ℕ × X) × List F2 → Bool) : OracleAlgorithm (ℕ × X) (List F2) F2 Bool :=
  { rounds := Prod.fst, query := fun _ answers => answers, output := fun x answers => verdict (x, answers) }

private theorem run_follow {X : Type} (verdict : (ℕ × X) × List F2 → Bool) (h : BoolFun) (x : ℕ × X) :
    (follow verdict).run h.onString x = verdict (x, h.chain x.1) := by
  have answers (k : ℕ) : (follow verdict).answers h.onString x k = h.chain k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [OracleAlgorithm.answers, ih]; rfl
  exact congrArg (fun l => verdict (x, l)) (answers x.1)

private theorem isPolyTime_follow {X : Type} [Coded X] {verdict : (ℕ × X) × List F2 → Bool} (fast : PTime enc verdict) :
    (follow verdict).IsPolyTime := by
  let Partial := {p : (ℕ × X) × List F2 // p.2.length < p.1.1}
  have rounds : PTime (fun p : Partial => enc p.1.1) fun p => p.1.1.1 := PTree.self.fst
  obtain ⟨c, short⟩ := (Bounded.const F2).psize_list (l := fun p : Partial => p.1.2) (rounds.pbound.of_le fun p => p.2.le)
  exact ⟨PTime.self.fst.polyTime, PTime.self.snd.polyTime, fast.polyTime, c,
    fun x l lt => by simpa only [codeLength_eq, follow] using short ⟨(x, l), lt⟩⟩

private theorem length_chain (h : BoolFun) (k : ℕ) : (h.chain k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [BoolFun.chain, ih]

/-- Black-box algorithms can ask adaptively and use their coins. -/
theorem hasBlackBoxAlgorithm_chainIn {K : Lang} (easy : K ∈ BPP) : HasBlackBoxAlgorithm (chainIn K) := by
  classical
  obtain ⟨accepts, coins, fast, few, error⟩ := (PromiseProblem.inBPP_iff.1 easy).amplified (t := fun _ => 2) (.const 2)
  let word (C : BoolCircuit) := (C.fn.chain C.fn.inputs).map F2.toBool
  have size : PTime (fun C : BoolCircuit => enc C.size) fun C => C.size := PTree.self
  obtain ⟨c, -, enough⟩ := (few.pbound.pull_of_size word ((Bounded.const Bool).psize_list (size.pbound.of_le fun C => by
    simpa [word, length_chain] using C.hasSize.inputs_lt.le))).exists_le_poly 0
  refine ⟨follow fun p => decide (accepts (p.2.map F2.toBool) p.1.2.2), c, isPolyTime_follow (.decide ?_), fun C => ?_⟩
  · exact (pIn_P.1 fast).pull (fun p : (ℕ × ℕ × List Bool) × List F2 => ⟨p.2.map F2.toBool, p.1.2.2⟩)
      (show PTime _ fun p : (ℕ × ℕ × List Bool) × List F2 => (p.2.map F2.toBool, p.1.2.2) by ptime)
  · obtain ⟨yes, no⟩ := error (word C) _ (enough C)
    simp only [run_follow, decide_eq_true_eq]
    by_cases mem : word C ∈ K
    · simp only [show C ∈ chainIn K from mem, iff_true]
      exact lt_of_lt_of_le (by norm_num) (yes mem)
    · simp only [show C ∉ chainIn K from mem, iff_false, coinProb_not]
      linarith [no mem]

/-! ## Counting queries -/

theorem decidableInFewQueries_acceptsZero : DecidableInFewQueries {h | h.eval 0 = 1} := by
  refine ⟨{ rounds := fun _ => 1, query := fun _ _ => [], output := fun _ answers => answers = [1] }, 0, fun _ _ => rfl,
    TuringComputable.computable (by computable), TuringComputable.computable (by computable), fun h s _ => ?_⟩
  simp only [OracleAlgorithm.run, OracleAlgorithm.answers, List.nil_append, List.cons.injEq, and_true, decide_eq_true_eq]
  rfl

/-- Satisfiability is sensitive at every point of the zero function. -/
theorem sensitivity_zeroFunction (n : ℕ) : sensitivity {h | ∃ x, h.eval x = 1} (zeroFunction n) = 2 ^ n := by
  have all (x : Str (zeroFunction n).inputs) :
      ¬((∃ y, ((zeroFunction n).flip x).eval y = 1) ↔ ∃ y, (zeroFunction n).eval y = 1) := fun same => by
    obtain ⟨_, wrong⟩ := same.1 ⟨x, (Function.update_self ..).trans (zero_add 1)⟩
    exact zero_ne_one wrong
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv all)).trans (by simp [zeroFunction])

/-- So unlimited time does not make up for queries. -/
theorem not_decidableInFewQueries_satisfiable : ¬DecidableInFewQueries {h | ∃ x, h.eval x = 1} := fun few => by
  obtain ⟨c, low⟩ := few.sensitivity_le
  have large : ∀ᶠ n : ℕ in atTop, (2 * n + 1) ^ c + c < 2 ^ n := by growth
  obtain ⟨n, lt⟩ := large.exists
  exact lt.not_ge (sensitivity_zeroFunction n ▸ low _ _ (hasSize_zeroFunction n))

/-! ## The assumption on `E`, and the discrepancy sets -/

/-- Some language requires circuits of exponential size. The assumption is only that there is one in `E`. -/
theorem exists_language_requiring_exponential_circuits : ∃ (L : Lang) (c : ℝ), 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, InSize .binary (atLength L n) s → (2 : ℝ) ^ (c * n) ≤ s := by
  have hard (n : ℕ) : ∃ f : (Fin n → Bool) → Bool, 8 ≤ n → ¬InSize .binary f (2 ^ n / (2 * n)) := by
    by_cases large : 8 ≤ n
    · obtain ⟨f, hf⟩ := exists_hard_function (ι := Fin n) (by simpa)
      exact ⟨f, fun _ => by simpa using hf⟩
    · exact ⟨fun _ => false, fun h => absurd h large⟩
  choose f hard using hard
  have slice (n : ℕ) : atLength (Lang.ofFamily f) n = f n := funext fun x => by
    have same (l : List Bool) (eq : l.length = n) (hl : l = List.ofFn x) : f l.length l.get = f n x := by
      subst eq
      exact congrArg _ (List.ofFn_injective ((List.ofFn_get l).trans hl))
    simp [atLength, Lang.ofFamily, same _ List.length_ofFn rfl]
  have large : ∀ᶠ n : ℕ in atTop, ((2 * n : ℕ) : ℝ) ≤ 2 ^ (1 / 2 * n : ℝ) := by growth
  refine ⟨.ofFamily f, 1 / 2, one_half_pos, ?_⟩
  filter_upwards [large, eventually_ge_atTop 8] with n le long s small
  have lt : 2 ^ n / (2 * n) < s := not_le.1 fun le => hard n long ((slice n ▸ small).hasCirc.mono le).inSize
  have lt : ((2 ^ n : ℕ) : ℝ) < (s * (2 * n) : ℕ) := Nat.cast_lt.2 ((Nat.div_lt_iff_lt_mul (by omega)).1 lt)
  have square : ((2 ^ n : ℕ) : ℝ) = 2 ^ (1 / 2 * n : ℝ) * 2 ^ (1 / 2 * n : ℝ) := by
    rw [← Real.rpow_add two_pos, ← add_mul, add_halves, one_mul, Real.rpow_natCast]
    norm_cast
  rw [square, Nat.cast_mul s] at lt
  exact le_of_mul_le_mul_right (lt.le.trans (by gcongr)) (by positivity)

/-- The assumption separates `E` from `P/poly`. -/
theorem ERequiresExponentialCircuits.not_E_subset_PPoly (h : ERequiresExponentialCircuits) : ¬E ⊆ PPoly := fun easy => by
  obtain ⟨L, mem, c, pos, hard⟩ := h
  obtain ⟨d, small⟩ := easy mem
  have large : ∀ᶠ n : ℕ in atTop, ((n ^ d : ℕ) : ℝ) < 2 ^ (c * n) := by growth
  obtain ⟨n, hard, small, lt⟩ := (hard.and (Eventually.and small large)).exists
  exact lt.not_ge (hard _ small)

/-- Explicit discrepancy sets replace the coins of any randomized algorithm. -/
theorem DiscrepancySets.IsExplicit.BPP_subset_P {A : DiscrepancySets} (explicit : A.IsExplicit) : BPP ⊆ P := by
  classical
  rintro K ⟨V, c, fast, yes, no⟩
  let accepts (x : List Bool) : BoolFun :=
    ⟨poly c (codeLength x), fun r => if (x, List.ofFn fun i => F2.toBool (r i)) ∈ V then 1 else 0⟩
  have test {α : Type} {e : α → Tree} {x r : α → List Bool} (hx : PTime e x) (hr : PTime e r) :
      PDec e fun a => (x a, r a) ∈ V := fast.pdec.pull (fun a => (x a, r a)) (hx.pair hr)
  obtain ⟨d, small⟩ := exists_size_bound (P := fun s (x : List Bool) => codeLength x ≤ s)
    ⟨fun s => s, PTime.self.pbound, fun s x le => (codeLength_eq x).ge.trans le⟩ (fun x => (accepts x).eval)
    (PTime.self.codeLength.poly c) (by dsimp only [accepts]; ptime [test])
  let bound (x : List Bool) := poly d (codeLength x) + 8
  have hbound : PTime enc bound := by unfold bound; ptime
  let sample (x : List Bool) := A.set (DiscrepancySets.lastTest (bound x))
  have hsample : PTime enc sample := DiscrepancySets.ptime_set_lastTest hbound (explicit.ptime_upTo hbound)
  have vote : PDec enc fun x => (sample x).length < 2 * (sample x).countP fun r => (accepts x).onString r = 1 := by
    dsimp only [accepts, BoolFun.onString]
    ptime [test]
  refine mem_P_iff.2 (PDec.polyDecidable (vote.congr fun x => ?_))
  have long := DiscrepancySets.le_two_pow_lastTest (bound x)
  have accurate := abs_le.1 ((A.accurate _ (accepts x) ((small _ x le_rfl).mono (le_of_add_le_left long))).trans
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) (by exact_mod_cast le_of_add_le_right long)))
  have prob : (accepts x).acceptance = coinProb (poly c (codeLength x)) fun r => (x, r) ∈ V := by
    simp [Guesser.coinProb_eq_pr_str, BoolFun.acceptance, accepts]
  have nonempty : (0 : ℝ) < (sample x).length := Nat.cast_pos.2 (List.length_pos_iff.2 (A.nonempty _))
  have majority : ((sample x).length < 2 * (sample x).countP fun r => (accepts x).onString r = 1) ↔
      1 / 2 < (accepts x).averageOn (sample x) := by
    rw [BoolFun.averageOn, div_lt_div_iff₀ two_pos nonempty, one_mul, mul_comm]
    norm_cast
  rw [majority]
  refine ⟨fun mem => by linarith [yes x mem], fun often => by_contra fun out => by linarith [no x out]⟩

/-- **The theorem of Impagliazzo and Wigderson,** in the form of their title. -/
theorem ERequiresExponentialCircuits.P_eq_BPP (h : ERequiresExponentialCircuits) : P = BPP :=
  let ⟨_, explicit⟩ := exists_explicit_discrepancySets h
  P_subset_BPP.antisymm explicit.BPP_subset_P

/-! ## A family that hides nothing -/

/-- The constant functions whose value is the key have all the properties of Section 4 but the last. -/
def constantFamily : ExtractableFamily where
  rest _ := 0
  seed _ := 0
  inputs n := n
  outputs n := n
  eval _ k _ _ := k.1
  partner _ _ x := x
  errs _ k _ y _ := y ≠ k.1
  efficient := ⟨by efficient, by efficient, by efficient, by efficient, by efficient, by efficient, by efficient, strictMono_id⟩
  measures := ⟨fun n k ρ => by simp [ApproximateObfuscation.CheckedFamily.errorRate], fun n k g g' =>
    (Law.pr_mono _ fun x wrong => by by_cases same : g x = g' x <;> simp_all).trans (Law.pr_or_le ..)⟩
  q _ := 10
  q_pos _ := by norm_num
  q_efficient := by efficient
  coins C := C.1
  coins_efficient := by efficient
  extract C r := (C.2.run r, 0)
  extract_efficient := by efficient
  extracts n k C low := by
    have right : ((unif (Str n)).pr fun r => (C.run r, (0 : Str 0)) = k) = 1 - (unif (Str n)).pr fun r => C.run r ≠ k.1 := by
      rw [← Law.pr_not]
      exact Law.pr_congr _ fun r => by simp [Prod.ext_iff, Subsingleton.elim (0 : Str 0) k.2]
    simp only [ApproximateObfuscation.CheckedFamily.errorRate, decide_eq_true_eq, Nat.cast_ofNat] at low
    linarith

/-- One query gives the key away. -/
theorem not_hides_constantFamily : ¬constantFamily.Hides .uniform := by
  intro hides
  let ask (n : ℕ) : ApproximateObfuscation.OracleMachine (Str n) (Str n) (Str n) :=
    { coins := 0, rounds := 1, query := fun _ => 0, output := fun p => if p.2.2 = [p.1] then 1 else 0 }
  have accepts (n : ℕ) (w w' : Str n) : (ask n).accepts w' (fun _ => w) = if w' = w then 1 else 0 := by
    by_cases same : w' = w <;> simp [ask, ApproximateObfuscation.OracleMachine.accepts,
      ApproximateObfuscation.OracleMachine.answers, same, eq_comm (a := w)]
  have fast : ApproximateObfuscation.OracleMachine.IsEfficient ask := by
    refine ⟨PTime.polyTime (.const 0), PTime.polyTime (.const 1), efficient_iff.2 ?_, efficient_iff.2 ?_⟩ <;>
      dsimp only [ask] <;> ptime
  have vanishes := hides ask fast 0
  obtain ⟨n, small, pos⟩ := ((vanishes.eventually_lt_const one_half_pos).and (eventually_gt_atTop 0)).exists
  simp only [pow_zero, one_mul] at small
  refine small.not_ge (Law.const_le_ex _ fun w => ?_)
  have rare : ((unif (Str n)).ex fun w' => if w' = w then (1 : ℝ) else 0) ≤ 1 / 2 := by
    refine le_trans (le_of_eq ?_) ((pr_unif_eq w).trans_le ?_)
    · simp [Law.pr_eq]
    · simpa using inv_anti₀ two_pos (le_self_pow₀ one_le_two pos.ne')
  change _ ≤ (unif (Str n)).ex fun w' => (unif _).ex fun _ => (ask n).accepts w (fun _ => w) - (ask n).accepts w' fun _ => w
  simp only [accepts, ite_true, Law.ex_const, Law.ex_sub]
  linarith

/-! ## Deciding satisfiability from padded descriptions -/

/-- The lower bound in `SatisfiabilityIsThenHard` is about circuits that exist. -/
theorem exists_circuit_for_circuitSAT (t : ℕ) : ∃ (m s : ℕ) (D : (Fin m → Bool) → Bool), InSize .binary D s ∧
    ∀ C : BoolCircuit, C.size ≤ t → (D (fun i => (encode C).getD i false) = true ↔ C ∈ CircuitSAT) := by
  classical
  obtain ⟨c, short⟩ := exists_codeLength_le
  refine ⟨poly c t, _, fun w => decide (∃ C ∈ CircuitSAT, ofPrefix BoolCircuit (List.ofFn w) = some C),
    (HasCirc.table _).inSize, fun C small => ?_⟩
  have fits : (encode C).length ≤ poly c t := (short C).trans (by unfold poly; gcongr)
  have padded : (List.ofFn fun i : Fin (poly c t) => (encode C).getD i false) =
      encode C ++ List.replicate (poly c t - (encode C).length) false := by
    refine List.ext_getElem (by simp [fits]) fun i _ _ => ?_
    by_cases inside : i < (encode C).length <;> simp [List.getElem_append, inside]
  simp only [padded, ofPrefix_append, Option.some.injEq, exists_eq_right', decide_eq_true_eq]

end BlackBoxHypothesis
