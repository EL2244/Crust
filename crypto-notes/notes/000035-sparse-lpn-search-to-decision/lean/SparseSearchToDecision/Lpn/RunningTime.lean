import SparseSearchToDecision.Background.Calls
import SparseSearchToDecision.Lpn.Numbers

/-!
# The running time of the algorithm

The proof follows the algorithm from the inside out. Three things take more than polynomial time, and each of them takes
time `n ^ O(L)`: the search for small covers, the runs of a vote, and the enumeration of the advice.
-/

-- A sequence of batches is a table of tables of tables of samples, and so the instance for its code is a large term.
set_option synthInstance.maxSize 1024

noncomputable section
namespace SparseSearchToDecision.Lpn
open Complexity Cryptography Finset

variable {α : Type} {e : α → Tree} {β γ Q : α → Type} [∀ p, Coded (β p)] [∀ p, Coded (γ p)] [∀ p, Coded (Q p)]
  {k : ℕ} {n m b L ℓ K M N r d : α → ℕ} {a : ∀ p, Tuple (n p) k}

/-! ## The deterministic parts -/

@[ptime] theorem ptime_parity {x : ∀ p, Str (n p)} (hx : PTime e x) (ha : PTime e a) :
    PTime e fun p => parity (x p) (a p) := by
  polytime

@[ptime] theorem ptime_shift {Δ : ∀ p, Str (n p)} {z : ∀ p, Sample (n p) k} (hΔ : PTime e Δ) (hz : PTime e z) :
    PTime e fun p => shift (Δ p) (z p) := by
  polytime

@[ptime] theorem ptime_exchange {u v : ∀ p, Fin (n p)} {z : ∀ p, Sample (n p) k} (hu : PTime e u) (hv : PTime e v)
    (hz : PTime e z) : PTime e fun p => exchange (u p) (v p) (z p) := by
  simp only [exchange, Equiv.swap_apply_def]
  polytime

@[ptime] theorem ptime_seat {j i : ∀ p, Fin (m p)} (hj : PTime e j) (hi : PTime e i) :
    PTime e fun p => seat (j p) (i p) := by
  polytime

@[ptime] theorem ptime_question {j : ∀ p, Fin (m p)} {z : ∀ p, Fin (m p - 1) → Sample (n p) k} {y : α → F2}
    {fresh : ∀ p, Str (m p)} (hm : PTime e m) (hj : PTime e j) (ha : PTime e a) (hz : PTime e z) (hy : PTime e y)
    (hfresh : PTime e fresh) : PTime e fun p => question (j p) (a p) (z p) (y p) (fresh p) := by
  polytime

@[ptime] theorem ptime_firstOf {s : ∀ p, Finset (β p)} {y : ∀ p, β p} (hs : PTime e s) (hy : PTime e y) :
    PTime e fun p => firstOf (s p) (y p) :=
  hs.sorted.head?.optionGetD hy

@[ptime] theorem ptime_domain [∀ p, DecidableEq (β p)] {t : ∀ p, Table (β p) (γ p) (d p)} (ht : PTime e t) :
    PTime e fun p => (t p).domain := by
  polytime

@[ptime] theorem ptime_get [∀ p, DecidableEq (β p)] {t : ∀ p, Table (β p) (γ p) (d p)} {y : ∀ p, γ p} {i : ∀ p, β p}
    (ht : PTime e t) (hy : PTime e y) (hi : PTime e i) : PTime e fun p => (t p).get (y p) (i p) := by
  polytime

@[ptime] theorem ptime_blocks {fits : ∀ p, r p * M p ≤ N p} {Z : ∀ p, Fin (N p) → β p} {block : ∀ p, Fin (r p)}
    (hM : PTime e M) (hZ : PTime e Z) (hblock : PTime e block) : PTime e fun p => blocks (fits p) (Z p) (block p) := by
  unfold blocks
  polytime

@[ptime] theorem ptime_score {samples : ∀ p, Fin (M p) → Sample (n p) k} {y : ∀ p, Str (n p)}
    (hsamples : PTime e samples) (hy : PTime e y) : PTime e fun p => score (samples p) (y p) := by
  have indices := hsamples.listed
  polytime

@[ptime] theorem ptime_best [∀ p, Fintype (β p)] {samples : ∀ p, Fin (M p) → Sample (n p) k}
    {list : ∀ p, β p → Str (n p)} (hn : PTime e n) (hsamples : PTime e samples) (hlist : PTime e list) :
    PTime e fun p => best (samples p) (list p) := by
  have indices := hlist.listed
  polytime

/-! ## One run makes one call -/

/-- The test for covers goes through all small sets of tuples. -/
theorem oneCall_rejectCovers (hn : PTime e n) (sets : Listed e fun p => {I : Finset (Fin (m p)) // #I ≤ L p + 1}) :
    OneCall e fun p (D : Samples (n p) (m p) k → Law F2) seen => rejectCovers k (L p) D seen := by
  have search : PDec (ext e fun p => Samples (n p) (m p) k) fun q => ∀ I : {I : Finset (Fin (m q.1)) // #I ≤ L q.1 + 1},
      ¬(I.1.Nonempty ∧ ∀ v, Even (∑ i ∈ I.1, #{e | q.2.1 i e = v})) := by
    polytime
  classical
  refine OneCall.ask (passes := fun p (seen : Samples (n p) (m p) k) => GirthAbove k (L p + 1) seen.1)
    (search.congr fun q => ?_)
  simp only [← isCover_iff_even]
  exact ⟨fun above I cover => not_le.2 (above I.1 cover) I.2,
    fun none I cover => not_le.1 fun small => none ⟨I, small⟩ cover⟩

theorem oneCall_predictor {D' : ∀ p, (Q p → Law F2) → Samples (n p) (m p) k → Law F2} {j : ∀ p, Fin (m p)}
    (h : OneCall e D') (hm : PTime e m) (hj : PTime e j) (ha : PTime e a) :
    OneCall e fun p D z => predictor (unif F2) (D' p D) (j p) (a p) z := by
  unfold predictor
  refine .coins ?_ (.coins ?_ (.add (.comp h ?_) ?_)) <;> polytime

variable {A : ∀ p, (Q p → Law F2) → (Fin (ℓ p) → Sample (n p) k) → Law F2}

theorem oneCall_blind (h : OneCall e A) (hn : PTime e n) (hℓ : PTime e ℓ) (ha : PTime e a) :
    OneCall e fun p D z => blind (a p) (A p D) z := by
  unfold blind
  refine .coins ?_ (.add (.comp h ?_) ?_) <;> polytime

theorem oneCall_estimate [∀ p, NeZero (K p)] {S : ∀ p, Finset (Fin (ℓ p))} {z : ∀ p, Fin (ℓ p) → Sample (n p) k}
    (h : OneCall e A) (hℓ : PTime e ℓ) (pick : PSample e fun p => unif (Fin (K p))) (hS : PTime e S) (hz : PTime e z) :
    OneCall e fun p D (W : Fin (ℓ p) → Fin (K p) → Sample (n p) k) => estimate (A p D) (S p) (z p) W := by
  have picks : PSample e fun p => unif (Fin (ℓ p) → Fin (K p)) := (pick.iid (.fin hℓ)).congr fun p => unif_fun _ _
  unfold estimate
  refine .coins ?_ (.coins picks (.add (.comp h ?_) ?_)) <;> polytime

/-! ## The runs are independent -/

theorem manyCalls_vote {F : ∀ p, (Q p → Law F2) → β p → Law F2} (h : OneCall e F) (hr : PTime e r) :
    ManyCalls e fun p D x => vote (r p) (F p D x) :=
  (h.iid (.fin hr)).map (f := fun _ _ => majority) (by polytime)

variable {T : ∀ p, (Q p → Law F2) → (Fin (ℓ p) → Fin (K p) → Sample (n p) k) → Law F2} {u v : ∀ p, Fin (n p)}

@[ptime] theorem ptime_forGuess {ξ known : ∀ p, Str (n p)} {c : α → F2}
    {W : ∀ p, Fin (ℓ p) → Fin (K p) → Sample (n p) k} (hn : PTime e n) (hℓ : PTime e ℓ) (hK : PTime e K)
    (hu : PTime e u) (hξ : PTime e ξ) (hknown : PTime e known) (hv : PTime e v) (hc : PTime e c) (hW : PTime e W) :
    PTime e fun p => forGuess (u p) (ξ p) (known p) (v p) (c p) (W p) := by
  polytime

theorem manyCalls_readBit {ξ known : ∀ p, Str (n p)} (h : ManyCalls e T) (hn : PTime e n) (hℓ : PTime e ℓ)
    (hK : PTime e K) (hr : PTime e r) (hu : PTime e u) (hξ : PTime e ξ) (hknown : PTime e known) (hv : PTime e v) :
    ManyCalls e fun p D Z => readBit (r := r p) (T p D) (u p) (ξ p) (known p) (v p) Z := by
  unfold readBit
  refine .map (.pi (.fin hr) (.pi (.const F2) (.comp h.weaken.weaken ?_))) ?_ <;> polytime

theorem manyCalls_readKey {ξ known : ∀ p, Table (Fin (n p)) F2 (d p)} (h : ManyCalls e T) (hn : PTime e n)
    (hℓ : PTime e ℓ) (hK : PTime e K) (hr : PTime e r) (hu : PTime e u) (hξ : PTime e ξ) (hknown : PTime e known) :
    ManyCalls e fun p D Z => readKey (r := r p) (T p D) (u p) (ξ p) (known p) Z := by
  unfold readKey
  refine .map (.pi (.fin hn) ?_) (by polytime)
  apply manyCalls_readBit h.weaken <;> polytime

theorem manyCalls_selectFrom [∀ p, Fintype (β p)] {fits : ∀ p, 2 * M p ≤ N p}
    {makeList : ∀ p, (Q p → Law F2) → (Fin (M p) → Sample (n p) k) → Law (β p → Str (n p))}
    (h : ManyCalls e makeList) (hn : PTime e n) (hM : PTime e M) (hN : PTime e N) :
    ManyCalls e fun p D seen => selectFrom (fits p) (makeList p D) seen := by
  unfold selectFrom
  refine .map (.comp h ?_) ?_ <;> polytime

/-! ## The whole algorithm -/

/-- The parameters can be read from the code `e`, which is at least as long as some root of `n ^ L`. -/
structure Budget (e : α → Tree) (k : ℕ) (n m b L : α → ℕ) : Prop where
  computed : PTime e fun p => (n p, m p, b p, L p)
  padded : PBound e fun p => n p ^ L p
  inRange : ∀ p, InRange 1 k (n p) (m p) (b p) (L p)

namespace Budget

theorem weaken (h : Budget e k n m b L) :
    Budget (ext e β) k (fun q => n q.1) (fun q => m q.1) (fun q => b q.1) fun q => L q.1 :=
  ⟨h.computed.weaken, h.padded.pull _ ptree_ext, fun q => h.inRange q.1⟩

theorem parameters (h : Budget e k n m b L) : PTime e n ∧ PTime e m ∧ PTime e b ∧ PTime e L :=
  ⟨h.computed.fst, h.computed.snd.fst, h.computed.snd.snd.fst, h.computed.snd.snd.snd⟩

/-- There are `n ^ O(L)` sets of at most `L + 1` tuples. -/
theorem listed_sets (h : Budget e k n m b L) : Listed e fun p => {I : Finset (Fin (m p)) // #I ≤ L p + 1} := by
  obtain ⟨-, hm, -, hL⟩ := h.parameters
  refine Listed.card_le (.fin hm) (by ptime) ((h.padded.pow (2 * (k + 2))).of_le fun p => ?_)
  have two := (h.inRange p).two_le
  have m_le := (h.inRange p).m_le one_pos
  rw [Fintype.card_fin]
  calc _ ≤ (m p + 1) ^ (2 * L p) := Nat.pow_le_pow_right (m p).succ_pos (by linarith [(h.inRange p).L_pos])
    _ ≤ (n p ^ (k + 2)) ^ (2 * L p) := Nat.pow_le_pow_left (by pow_bound) _
    _ = _ := by rw [← pow_mul, ← pow_mul]; exact congrArg (n p ^ ·) (by ring)

/-- A vote has `n ^ O(L)` runs. -/
theorem ptime_voteSize (h : Budget e k n m b L) : PTime e fun p => voteSize (m p) (b p) (L p) := by
  obtain ⟨-, hm, hb, hL⟩ := h.parameters
  refine (PTime.const 32).mulNat (.powNat (by ptime) hL ((h.padded.pow (k + 5)).of_le fun p => ?_))
  have two := (h.inRange p).two_le
  have m_le := (h.inRange p).m_le one_pos
  have b_le := (h.inRange p).b_le
  rw [pow_right_comm]
  exact Nat.pow_le_pow_left (by pow_bound) _

/-- The advice has `n ^ O(L)` values. -/
theorem listed_advice (h : Budget e k n m b L) : Listed e fun p => Advice (n p) (m p) k (L p) := by
  obtain ⟨hn, hm, -, hL⟩ := h.parameters
  have tuples : Listed e fun p => Tuple (n p) k := .piConst (Fin k) (.fin hn)
  have written : Listed e fun p => Table (Fin (m p - 1)) (Sample (n p) k) (L p) :=
    .card_le ((Listed.fin hm.pred).prod (tuples.prod (.const F2))) hL
      ((h.padded.pow _).of_le fun p => written_count_le (h.inRange p).two_le ((h.inRange p).m_le one_pos))
  have bits : Listed e fun p => Table (Fin (n p)) F2 (2 * k * L p) :=
    .card_le ((Listed.fin hn).prod (.const F2)) (by ptime)
      ((h.padded.pow _).of_le fun p => bits_count_le (h.inRange p).two_le)
  exact (Listed.fin hm).prod (tuples.prod (written.prod ((Listed.fin hn).prod (bits.prod bits))))

end Budget

theorem manyCalls_candidate {advice : ∀ p, Advice (n p) (m p) k (L p)} (h : Budget e k n m b L) (hM : PTime e M)
    (hadvice : PTime e advice) : ManyCalls e fun p D Z => candidate (M := M p) (b p) (L p) D (advice p) Z := by
  obtain ⟨hn, hm, hb, hL⟩ := h.parameters
  have digits : PTime e fun p => Nat.log 2 (b p * L p) + 20 := by ptime
  have short : PBound e fun p => listLength (b p) (L p) :=
    (((PBound.const _).mul hb.pbound).mul hL.pbound).of_le fun p =>
      listLength_le (two_pos.trans_le (h.inRange p).two_le_b) (h.inRange p).L_pos
  have hK : PTime e fun p => listLength (b p) (L p) := .powNat (.const 2) digits short
  have pick : PSample e fun p => unif (Fin (listLength (b p) (L p))) := psample_unif_two_pow digits short
  have target := hadvice.snd.fst
  have predicts := oneCall_predictor (oneCall_rejectCovers hn h.listed_sets) hm hadvice.fst target
  have blinded := oneCall_blind predicts hn hm.pred target
  have estimates := oneCall_estimate (S := fun p => (advice p).2.2.1.domain)
    (z := fun p => (advice p).2.2.1.get ((advice p).2.1, 0)) blinded hm.pred pick (by polytime) (by polytime)
  have reads := manyCalls_readKey (r := fun p => M p / (m p * listLength (b p) (L p)))
    (manyCalls_vote estimates h.ptime_voteSize) hn hm.pred hK (by ptime) hadvice.snd.snd.snd.fst
    hadvice.snd.snd.snd.snd.fst hadvice.snd.snd.snd.snd.snd
  exact reads.comp (f := fun p => batches (m p) (listLength (b p) (L p))) (by polytime)

/-- The solver takes time polynomial in `n ^ L` and in the number of its samples. -/
theorem manyCalls_solver (h : Budget e k n m b L) (hN : PTime e N) :
    ManyCalls e fun p (D : Samples (n p) (m p) k → Law F2) (seen : Samples (n p) (N p) k) =>
      solver (b p) (L p) D seen := by
  have half : PTime e fun p => N p / 2 := by ptime
  unfold solver
  exact manyCalls_selectFrom (.pi h.listed_advice (manyCalls_candidate h.weaken half.weaken .var))
    h.parameters.1 half hN

theorem pdec_inRange (C : ℕ) (hn : PTime e n) (hm : PTime e m) (hb : PTime e b) (hL : PTime e L) :
    PDec e fun p => InRange C k (n p) (m p) (b p) (L p) := by
  have conditions : PDec e fun p =>
      C ≤ n p ∧ 0 < m p ∧ 0 < L p ∧ 2 ≤ b p ∧ b p ≤ n p ∧ C * L p ^ (k + 2) * m p ^ 2 ≤ n p ^ k := by ptime
  exact conditions.congr fun p => ⟨fun h => ⟨h.large, h.m_pos, h.L_pos, h.two_le_b, h.b_le, h.sparse⟩,
    fun ⟨large, m_pos, L_pos, two_le_b, b_le, sparse⟩ => ⟨large, m_pos, L_pos, two_le_b, b_le, sparse⟩⟩

/-- The solver is a single oracle algorithm that runs in time `n ^ O(L)`. It gives up if the parameters are out of
range. -/
theorem exists_oracleSolver (k : ℕ) : ∃ R : OracleSolver k, RunsIn (fun p => p.n ^ p.L) R ∧
    ∀ p : Parameters, InRange 1 k p.n p.m p.b p.L → ∀ D, (R p).run D = solver p.b p.L D := by
  classical
  let T (p : Parameters) := p.n ^ p.L
  have given : PTime enc fun p : Parameters => p := .self
  have padded : PTime (paddedBy T) fun p => p := .paddedBy_self
  have check : PDec (paddedBy T) fun p => InRange 1 k p.n p.m p.b p.L := by apply pdec_inRange <;> polytime
  have budget : Budget (sub (paddedBy T) fun p => InRange 1 k p.n p.m p.b p.L) k (·.1.n) (·.1.m) (·.1.b) (·.1.L) :=
    ⟨by polytime, (PTime.paddedBy_bound T).restrict.pbound, fun p => p.2⟩
  have total := ManyCalls.guard (y := fun p => (0 : Str p.n))
    (F := fun p (D : Samples p.n p.m k → Law F2) (seen : Samples p.n p.m' k) => solver p.b p.L D seen)
    check (manyCalls_solver (N := (·.1.m')) budget (by polytime)) (by polytime)
  obtain ⟨R, fast, same⟩ := total.exists_reduction (pdec_pow_le (by polytime) (by polytime)) (by polytime)
  exact ⟨R, fast, fun p inRange D => (same p D).trans (funext fun _ => ite_eq_left inRange)⟩

end SparseSearchToDecision.Lpn
