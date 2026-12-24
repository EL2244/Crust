import PerfectCorrectness.Oracle.Attacks

/-!
# Oracle circuits can do whatever oracle machines can do

So the attackers in Theorem 5.1 include everything that runs in polynomial time with the oracle.
-/

noncomputable section
namespace PerfectCorrectness
open Complexity Cryptography Filter Oracle Separation Shared

variable {O : Oracle} {σ : Type} [Coded σ] {shape : ℕ → σ} {X : ℕ → Type} [∀ n, Coded (X n)] [∀ n, Bits (X n)]
  [∀ n, Coded (Idx (X n))]

/-- A circuit asks about all the prefixes of a string. -/
theorem hasCircWith_prefixes (U : ℕ) :
    HasCircWith O.gates (fun (v : Str U) (k : Fin (U + 1)) => F2.ofBool (O ((word v).take k))) ((U + 1) * U) := by
  refine (HasCircWith.pi_const (s := U) fun k => ?_).mono (by rw [Fintype.card_fin])
  have le : k.val ≤ U := Nat.le_of_lt_succ k.2
  refine ((hasCircWith_ask (v := fun (v : Str U) i => v (i.castLE le)) (by fun_prop)).mono le).congr fun v => ?_
  exact congrArg (F2.ofBool <| O ·) (List.ext_getElem (by simpa using le) fun i _ _ => by simp [word])

theorem getD_prefixes {U : ℕ} {w : List Bool} (fits : w.length ≤ U) :
    (word fun k : Fin (U + 1) => F2.ofBool (O ((word (firstBits U w)).take k))).getD w.length false = O w := by
  rw [List.getD_eq_getElem _ _ (by simpa [Nat.lt_succ_iff] using fits)]
  simp only [word, List.getElem_ofFn, F2.toBool_ofBool]
  exact congrArg O (word_firstBits fits)

/-- Each question is computed from the input and the earlier answers. Its length varies, so the circuit asks about all its
prefixes and keeps one answer. -/
theorem hasCircWith_of_polyTimeWith {D : (Σ n, X n) → F2} (h : PolyTimeWith O D) (dimensions : PSize enc shape)
    (bits : ∀ e, PTime e shape → PSpace e X ∧ Bounded e X) :
    ∃ c, ∀ᶠ n in atTop, HasCircWith O.gates (fun x => D ⟨n, x⟩) (n ^ c) := by
  obtain ⟨M, hM, rfl, -⟩ := h
  have short : Bounded enc X := let ⟨b, poly, le⟩ := (bits _ PTree.self).2; ⟨b, poly.pull_of_size id dimensions, le⟩
  obtain ⟨d, brief⟩ := hM.short
  obtain ⟨a, few, brief'⟩ := ((eventually_forall_le_pow hM.rounds.ptime.pbound short).and
    (eventually_forall_le_pow (k := fun x => ((enc x).size + 1) ^ d) ⟨d, fun _ => le_rfl⟩ short)).exists
  have query ⦃γ : Type⦄ ⦃e : γ → Tree⦄ ⦃x : γ → Σ n, X n⦄ ⦃l : γ → List Bool⦄ (hx : PTime e x) (hl : PTime e l) :
    PTime e fun c => M.query (x c) (l c) := hM.query.call (hx.pair hl)
  have output ⦃γ : Type⦄ ⦃e : γ → Tree⦄ ⦃x : γ → Σ n, X n⦄ ⦃l : γ → List Bool⦄ (hx : PTime e x) (hl : PTime e l) :
    PTime e fun c => M.output (x c) (l c) := hM.output.call (hx.pair hl)
  have rounds ⦃γ : Type⦄ ⦃e : γ → Tree⦄ ⦃x : γ → Σ n, X n⦄ (hx : PTime e x) :
    PTime e fun c => M.rounds (x c) := hM.rounds.call hx
  let e (n : ℕ) := enc (n, shape n)
  have hn : PTime e fun n => n := PTree.self.fst
  have space : PSpace e X := (bits e PTree.self.snd).1
  let ask (n : ℕ) (t : Fin (n ^ a)) (p : X n × Str (n ^ a)) := M.query ⟨n, p.1⟩ ((word p.2).take t)
  let next (n : ℕ) (t : Fin (n ^ a)) (p : (X n × Str (n ^ a)) × Str (n ^ a + 1)) : Str (n ^ a) :=
    if t.val < M.rounds ⟨n, p.1.1⟩ then
      firstBits _ ((word p.1.2).take t ++ [(word p.2).getD (ask n t p.1).length false]) else p.1.2
  have spaces : PSpace (ext e fun n => Fin (n ^ a)) fun p => X p.1 := space.pull _ ptree_ext
  obtain ⟨s₁, poly₁, asks⟩ := hasCirc_of_advice (e := e) (fun n t p => firstBits (n ^ a) (ask n t p))
    (by unfold firstBits; simp only [ask, word]; ptime [query])
  obtain ⟨s₂, poly₂, stores⟩ := hasCirc_of_advice (e := e) next
    (by simp only [next, ask, word]; unfold firstBits; ptime [query, rounds])
  obtain ⟨s₃, poly₃, ends⟩ := PTime.hasCirc (e := e)
    (f := fun n (p : X n × Str (n ^ a)) => M.output ⟨n, p.1⟩ ((word p.2).take (M.rounds ⟨n, p.1⟩)))
    (by simp only [word]; ptime [output, rounds]) (by ptime) (by ptime)
  have power : PBound enc fun n : ℕ => n ^ a := (show PTime enc fun n : ℕ => n ^ a by ptime).pbound
  have lift {s : ℕ → ℕ} (h : PBound e s) : PBound enc s := h.pull_of_size id (PTime.self.size.pair dimensions)
  obtain ⟨c, small⟩ := (eventually_le_pow ((power.mul ((((power.add (.const 1)).mul power).add (lift poly₁)).add
    (lift poly₂))).add (lift poly₃))).exists
  refine ⟨c, ?_⟩
  filter_upwards [few, brief', small] with n few brief' small
  let state (i : ℕ) (x : X n) : Str (n ^ a) := firstBits _ (M.answers O ⟨n, x⟩ (min i (M.rounds ⟨n, x⟩)))
  have known (x : X n) {i : ℕ} : (word (state i x)).take (min i (M.rounds ⟨n, x⟩)) =
      M.answers O ⟨n, x⟩ (min i (M.rounds ⟨n, x⟩)) := by
    simpa using word_firstBits (w := M.answers O ⟨n, x⟩ (min i (M.rounds ⟨n, x⟩)))
      (by simpa using .inr (few x))
  have circuit (i : ℕ) (hi : i ≤ n ^ a) : HasCircWith O.gates (state i) (i * ((n ^ a + 1) * n ^ a + s₁ n + s₂ n)) := by
    induction i with
    | zero => exact (IsProj.const (firstBits _ [])).with.congr fun x => by simp [state, OracleAlgorithm.answers]
    | succ i ih =>
      have step := ((hasCircWith_prefixes (O := O) _).comp (asks n ⟨i, hi⟩).with).share (stores n ⟨i, hi⟩).with
      refine (((ih (by omega)).share step).mono (le_of_eq (by ring))).congr fun x => ?_
      by_cases more : i < M.rounds ⟨n, x⟩
      · have old := known x (i := i)
        rw [min_eq_left more.le] at old
        have coded := brief ⟨n, x⟩ (M.answers O ⟨n, x⟩ i) (by simpa using more)
        simp only [codeLength_eq] at coded
        have fits := (length_lt_size_enc _).le.trans (coded.trans (brief' x))
        simp only [next, ask, more, ite_true, old]
        simp only [state, min_eq_left (Nat.succ_le_of_lt more), OracleAlgorithm.answers]
        rw [getD_prefixes fits]
      · simp only [next, more, ite_false, state, min_eq_right (not_lt.1 more), min_eq_right ((not_lt.1 more).trans i.le_succ)]
  refine (((circuit _ le_rfl).share (ends n).with).mono small).congr fun x => ?_
  have old := known x (i := n ^ a)
  rw [min_eq_right (few x)] at old
  rw [old]
  rfl

/-- **What an oracle machine computes in polynomial time, an oracle circuit of polynomial size computes too.** -/
theorem Oracle.Efficient.hasCircWith {m k : ℕ → ℕ} {f : ∀ n, Str (m n) → Str (k n)} (h : O.Efficient f)
    (short : ∃ d, ∀ᶠ n in atTop, m n ≤ n ^ d) : ∃ c, ∀ᶠ n in atTop, HasCircWith O.gates (f n) (n ^ c) := by
  have unary {k : ℕ → ℕ} (h : PBound enc k) : PSize enc k :=
    ((h.add h).add (.const 1)).of_le fun n => by rw [size_enc_nat]; omega
  have hm : PBound enc m := pbound_of_polyBounded
    (let ⟨d, le⟩ := short; (PolyBounded.id.pow d).of_eventually_le le)
  have dimensions : PSize enc fun n => (n, m n) := PTime.self.size.pair (unary hm)
  have hk : PBound enc k := by
    have : PTime (fun n => enc (n, m n)) m := PTree.self.snd
    exact ((h.call (e := fun n => enc (n, m n)) (x := fun _ => 0) (.of_ptime PTree.self.fst)
      (.of_ptime (by ptime))).length.pbound).pull_of_size id dimensions
  have input : PTime (ext enc fun n => Str (m n) × Str (k n)) fun p => p.2 := .var
  obtain ⟨c, circuit⟩ := hasCircWith_of_polyTimeWith (O := O) (shape := fun n => (m n, k n))
    (D := fun p : Σ n, Str (m n) × Str (k n) => f p.1 p.2.1 ⬝ᵥ p.2.2)
    (OTime.polyTimeWith <| ((h.call (a := Sigma.fst) (.of_ptime ptree_ext) (.of_ptime input.fst)).pair (.of_ptime input.snd)).post
      fun _ h => .dotProduct (by have := ptime_length h.snd; ptime) (by ptime) h.fst h.snd)
    ((unary hm).pair (unary hk)) fun e h => by
      have hm : PTime e m := h.fst
      have hk : PTime e k := h.snd
      exact ⟨by ptime, by ptime⟩
  obtain ⟨d, small⟩ := (eventually_le_pow (hk.mul (show PTime enc fun n : ℕ => n ^ c by ptime).pbound)).exists
  refine ⟨d, (circuit.and small).mono fun n ⟨circuit, small⟩ => ?_⟩
  refine (HasCircWith.pi_const (s := n ^ c) fun i => ?_).mono (by simpa using small)
  exact (circuit.comp_proj (f := fun x => (x, Pi.single i 1)) (by fun_prop)).congr fun x => by simp

end PerfectCorrectness
