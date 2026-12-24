import ShannonKEM.Background.Circuits.GateCounts
import ShannonKEM.Bridge.Means
import ShannonKEM.Quantum.Solver.Batches
import ShannonKEM.Quantum.Solver.Columns
/-!
# Building a circuit that runs a test

The solver is built from its end. `Achieves c a value` says that, from the wires `a x`, a circuit of
cost `c` outputs `y` with probability `value x y`, on average over any given distribution of `x` and
`y`. In this form coins are free, since they can be fixed to their best values. The outcomes of a
batch arrive together, and the circuit reads them one at a time.
-/
noncomputable section
namespace ShannonKEM.KEM.Solver
open Sum Bridge
variable {X Y Ω ι ι' κ B : Type} {n m c : ℕ} {a : X → Bits ι} {b : X → Bits ι'}

/-! ## Gates -/

/-- `n` gates compute the wires `b` from the wires `a`. -/
def Computes (n : ℕ) (a : X → Bits ι) (b : X → Bits ι') : Prop := Cost n (vec a) (vec b)

theorem wire (a : X → Bits ι) (i : ι) : Has (vec a) fun x => a x i := .inl ⟨i, rfl⟩

theorem Computes.wires (a : X → Bits ι) (σ : ι' → ι) : Computes 0 a fun x i => a x (σ i) :=
  Cost.done (HasV.vec fun i => wire a (σ i))

theorem Computes.of_bits [Fintype ι'] (h : ∀ i, C1 n (vec a) fun x => b x i)
    (le : Fintype.card ι' * n ≤ m) : Computes m a b :=
  Cost.le (Cost.vec h) (by rwa [Nat.card_eq_fintype_card])

theorem Computes.trans {d : X → Bits κ} (h : Computes n a b) (h' : Computes m b d) :
    Computes (n + m) a d := Cost.bind h fun _ _ has => Cost.mono h' has

theorem Computes.append {d : X → Bits κ} (h : Computes n a b) (h' : Computes m a d) :
    Computes (n + m) a fun x => b x ⧺ d x := Cost.out (Cost.both h h') <| by
  rintro _ ⟨i | i, rfl⟩
  exacts [.inl (.inl ⟨i, rfl⟩), .inl (.inr ⟨i, rfl⟩)]

theorem select {W : Wires X} {p : X → Prop} [DecidablePred p] {g h : X → Bit} (hp : B1 m W p)
    (hg : C1 n W g) (hh : C1 n W h) : C1 (2 * m + 2 * n + 3) W fun x => if p x then g x else h x :=
  C1.le (C1.congr (C1.op (· + ·) (C1.op (fun s a => if s = 1 then a else 0) hp hg)
    (C1.op (fun s a => if s = 1 then 0 else a) hp hh))
    fun x => by by_cases h : p x <;> simp [bit_one, h]) (by omega)

/-! ## Gates and runs -/

variable (test : Bits B → ℝ) (batch : ℕ)

/-- From any wires that include `W`, a circuit of cost `c` outputs `y` with probability `r`. -/
def Reaches (c : ℕ) (W : Wires Ω) (μ : Law Ω) (y : Ω → Bits κ) (r : ℝ) : Prop :=
  ∀ (ι : Type) (w : Ω → Bits ι), (∀ g, Has W g → vec w g) → ∃ C : BatchCircuit B κ batch ι,
    C.cost ≤ c ∧ r ≤ μ.ex fun ω => C.outputs test (y ω) (w ω)

def Achieves (c : ℕ) (a : X → Bits ι) (value : X → Bits κ → ℝ) : Prop :=
  ∀ (Ω : Type) (μ : Law Ω) (x : Ω → X) (y : Ω → Bits κ),
    Reaches test batch c (vec fun ω => a (x ω)) μ y (μ.ex fun ω => value (x ω) (y ω))

/-- The cost of one batch, with the gates before, between and after its runs. -/
def batchCost : ℕ := (2 ^ 66 + 2 ^ 57) * batch + 5 * 2 ^ 57

/-- On an input that is computed from the wires, the test or its negation accepts with probability
`rate x`. -/
def Tosses (a : X → Bits ι) (rate : X → ℝ) : Prop :=
  ∃ (input : X → Bits B) (negate : Bool), Computes (5 * 2 ^ 57) a input ∧
    ∀ x, rate x = if negate then 1 - test (input x) else test (input x)

/-- The mean value after `n` runs that accept with probability `r`. Each of them changes the state, and
a rejection may use coins. -/
def afterRuns (r : ℝ) (μ : Law Ω) (accept : X → X) (reject : Ω → X → X) (value : X → ℝ) :
    ℕ → X → ℝ
  | 0, x => value x
  | n + 1, x => r * afterRuns r μ accept reject value n (accept x) +
      (1 - r) * μ.ex fun ω => afterRuns r μ accept reject value n (reject ω x)

variable {test batch} {value value' : X → Bits κ → ℝ}

theorem Reaches.gates {W T : Wires Ω} {μ : Law Ω} {y : Ω → Bits κ} {r : ℝ} (gates : Cost n W T) :
    Reaches test batch c T μ y r → Reaches test batch (n + c) W μ y r := by
  induction gates with
  | done has =>
    intro h ι w all
    obtain ⟨C, cost, good⟩ := h ι w fun g hg => all g (hg.up has)
    exact ⟨C, by omega, good⟩
  | gate op g g' hg hg' _ ih =>
    intro h ι w all
    obtain ⟨i, rfl⟩ := all g hg
    obtain ⟨j, rfl⟩ := all g' hg'
    obtain ⟨C, cost, good⟩ := ih h (Option ι) (fun ω o => o.elim (op (w ω i) (w ω j)) (w ω)) <| by
      rintro g ((old | rfl) | const)
      · exact (all g (.inl old)).elim fun i h => ⟨some i, h⟩
      · exact ⟨none, rfl⟩
      · exact (all g (.inr const)).elim fun i h => ⟨some i, h⟩
    exact ⟨.gate op i j C, by rw [BatchCircuit.cost]; omega, good⟩

theorem Achieves.mono (h : Achieves test batch c a value) (cost : c ≤ m)
    (le : ∀ x y, value' x y ≤ value x y) : Achieves test batch m a value' := fun Ω μ x y ι w all =>
  (h Ω μ x y ι w all).imp fun _ h => ⟨h.1.trans cost, (μ.ex_mono fun _ => le ..).trans h.2⟩

open Classical in
theorem Achieves.out (a : X → Bits ι) (σ : κ → ι) :
    Achieves test batch 0 a fun x y => if (fun k => a x (σ k)) = y then 1 else 0 := by
  intro Ω μ x y ι w all
  choose place same using fun k => all _ (wire (fun ω => a (x ω)) (σ k))
  refine ⟨.out place, le_rfl, μ.ex_mono fun ω => ?_⟩
  rw [BatchCircuit.outputs, show w ω ∘ place = fun k => a (x ω) (σ k) from
    funext fun k => (congrFun (same k) ω).symm]

theorem Achieves.gates {b : Y → Bits ι'} {value : Y → Bits κ → ℝ} (h : Achieves test batch c b value)
    (f : X → Y) (gates : Computes n a fun x => b (f x)) :
    Achieves test batch (n + c) a fun x => value (f x) := fun Ω μ x y =>
  Reaches.gates (Cost.pull x gates (by rintro _ ⟨i, rfl⟩; exact wire (fun ω => a (x ω)) i)
    (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)) (h Ω μ (fun ω => f (x ω)) y)

theorem Achieves.coins (ν : Law Ω) {value : Ω → X → Bits κ → ℝ}
    (h : ∀ ω, Achieves test batch c a (value ω)) :
    Achieves test batch c a fun x y => ν.ex (value · x y) := by
  intro Ω' μ x y ι w all
  obtain ⟨ω, best⟩ := ν.exists_ex_le fun ω => μ.ex fun s => value ω (x s) (y s)
  rw [ν.ex_comm] at best
  exact (h ω Ω' μ x y ι w all).imp fun _ h => ⟨h.1, best.trans h.2⟩

/-- The state takes in the outcomes of `n` runs, one after another. -/
theorem Achieves.outcomes [Fintype ι] (h : Achieves test batch c a value) (few : Fintype.card ι ≤ 2 ^ 39)
    (μ : Law Ω) {accept : X → X} {reject : Ω → X → X}
    (hAccept : ∀ i, C1 100000 (vec a) fun x => a (accept x) i)
    (hReject : ∀ ω i, C1 100000 (vec a) fun x => a (reject ω x) i) (yes : Bit) (n : ℕ) :
    ∃ given : X × Bits (Fin n) → Bits κ → ℝ,
      Achieves test batch (2 ^ 57 * n + c) (fun p => a p.1 ⧺ p.2) given ∧ ∀ r x y,
      ∑ o : Bits (Fin n), (∏ i, if o i = yes then r else 1 - r) * given (x, o) y =
        afterRuns r μ accept reject (value · y) n x := by
  induction n with
  | zero =>
    exact ⟨_, h.gates Prod.fst (Computes.wires (fun p : X × Bits (Fin 0) => a p.1 ⧺ p.2) inl),
      fun r x y => by simp [afterRuns]⟩
  | succ n ih =>
    obtain ⟨given, rest, mean⟩ := ih
    let a' (p : X × Bits (Fin (n + 1))) := a p.1 ⧺ p.2
    have old {g : X → Bit} (hg : C1 100000 (vec a) g) : C1 100000 (vec a') fun p => g p.1 :=
      Cost.pull Prod.fst hg (by rintro _ ⟨i, rfl⟩; exact wire a' (inl i)) fun _ h => ⟨g, rfl, h⟩
    have first : B1 1 (vec a') fun p => p.2 0 = yes :=
      C1.un (n := 0) (fun b => bit (b = yes)) (wire a' (inr 0)).c1
    have update (ω : Ω) :
        Computes (2 ^ 57) a' fun p => a (if p.2 0 = yes then accept p.1 else reject ω p.1) :=
      .of_bits (fun i => (select first (old (hAccept i)) (old (hReject ω i))).congr
        fun p => by split_ifs <;> rfl) (by omega)
    refine ⟨_, .coins μ fun ω => (rest.gates
      (fun p => (if p.2 0 = yes then accept p.1 else reject ω p.1, Fin.tail p.2))
      ((update ω).append (.wires a' fun i : Fin n => inr i.succ))).mono (le_of_eq (by ring))
      fun _ _ => le_rfl, fun r x y => ?_⟩
    have split (F : Bits (Fin (n + 1)) → ℝ) : ∑ o, F o = ∑ b, ∑ o : Bits (Fin n), F (Fin.cons b o) :=
      ((Fin.consEquiv fun _ => Bit).sum_comp F).symm.trans (Fintype.sum_prod_type _)
    have inner (x : Ω → X) : ∑ o : Bits (Fin n), (∏ i, if o i = yes then r else 1 - r) *
        (μ.ex fun ω => given (x ω, o) y) =
          μ.ex fun ω => afterRuns r μ accept reject (value · y) n (x ω) := by
      simp only [← mean, μ.ex_sum, μ.ex_const_mul]
    have two (F : Bit → ℝ) : ∑ b, F b = F 0 + F 1 := Fin.sum_univ_two F
    rw [split, two, afterRuns]
    rcases bit_cases yes with rfl | rfl <;>
      simp [Fin.prod_univ_succ, mul_assoc, ← Finset.mul_sum, μ.ex_const, add_comm] <;>
      exact congrArg₂ (r * · + (1 - r) * ·) (mean ..) (inner _)

variable (mem : ∀ x, 0 ≤ test x ∧ test x ≤ 1)
include mem

theorem Achieves.call (input : X → Bits B) {value : X × Bits (Fin batch) → Bits κ → ℝ}
    (h : Achieves test batch c (fun p => a p.1 ⧺ p.2) value) :
    Achieves test batch (2 ^ 66 * batch + c) (fun x => a x ⧺ input x) fun x y =>
      ∑ o : Bits (Fin batch),
        (∏ i, if o i = 1 then test (input x) else 1 - test (input x)) * value (x, o) y := by
  intro Ω μ x y ι' w all
  choose place same using fun k => all _ (wire (fun ω => a (x ω) ⧺ input (x ω)) k)
  let runs (b : Bits B) : Law (Bits (Fin batch)) :=
    .pi fun _ => (coin (test b)).map fun o => if o then 1 else 0
  have mean (b φ) : (runs b).ex φ = ∑ o, (∏ i, if o i = 1 then test b else 1 - test b) * φ o := by
    rw [Law.ex_eq_sum_mass]
    refine Finset.sum_congr rfl fun o _ => congrArg (· * φ o) ?_
    refine (Law.mass_pi _ _).trans (Finset.prod_congr rfl fun i _ => ?_)
    rw [Law.mass, Law.pr_eq, Law.ex_map, ex_coin (mem b).1 (mem b).2]
    rcases bit_cases (o i) with h | h <;> simp [h]
  obtain ⟨C, cost, good⟩ := h (Ω × Bits (Fin batch))
      (μ.bind fun ω => (runs (input (x ω))).map fun o => (ω, o))
      (fun p => (x p.1, p.2)) (fun p => y p.1) (ι' ⊕ Fin batch) (fun p => w p.1 ⧺ p.2) <| by
    rintro _ (⟨i | i, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨inl (place (inl i)), funext fun p => congrFun (same (inl i)) p.1⟩
    · exact ⟨inr i, rfl⟩
    · exact (all _ (Has.const b)).elim fun i h => ⟨inl i, funext fun p => congrFun h p.1⟩
  refine ⟨.call (place ∘ inr) C, ?_, ?_⟩
  · rw [BatchCircuit.cost, Nat.add_comm]
    exact Nat.add_le_add_left cost _
  have reads ω : w ω ∘ place ∘ inr = input (x ω) := funext fun k => (congrFun (same (inr k)) ω).symm
  simpa only [BatchCircuit.outputs, reads, Law.ex_bind, Law.ex_map, mean] using good

/-- **One batch.** All its runs have the input that the state has at the start. -/
theorem Achieves.runs [Fintype ι] (h : Achieves test batch c a value) (few : Fintype.card ι ≤ 2 ^ 39)
    {rate : X → ℝ} (tosses : Tosses test a rate) (μ : Law Ω) (accept : X → X)
    (reject : Ω → X → X) (hAccept : ∀ i, C1 100000 (vec a) fun x => a (accept x) i)
    (hReject : ∀ ω i, C1 100000 (vec a) fun x => a (reject ω x) i) :
    Achieves test batch (batchCost batch + c) a fun x y =>
      afterRuns (rate x) μ accept reject (value · y) batch x := by
  obtain ⟨input, negate, computes, hrate⟩ := tosses
  obtain ⟨given, rest, mean⟩ := h.outcomes few μ hAccept hReject (if negate then 0 else 1) batch
  refine ((Achieves.call mem input rest).gates id ((Computes.wires a id).append computes)).mono
    (le_of_eq (by rw [batchCost]; ring)) fun x y => le_of_eq ?_
  rw [← mean, hrate]
  refine Finset.sum_congr rfl fun o _ => congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
  cases negate <;> rcases bit_cases (o i) with h | h <;> simp [h]

omit mem in
/-- The finished circuit. Two more gates supply the constants. -/
theorem Achieves.circuit {value : Bits ι → Bits κ → ℝ} (h : Achieves test batch c id value) (i : ι)
    (μ : Law Ω) (x : Ω → Bits ι) (y : Ω → Bits κ) :
    ∃ C : BatchCircuit B κ batch ι, C.cost ≤ c + 2 ∧
      μ.ex (fun ω => value (x ω) (y ω)) ≤ μ.ex fun ω => C.outputs test (y ω) (x ω) := by
  obtain ⟨C, cost, good⟩ := h Ω μ x y (Option (Option ι))
      (fun ω o => o.elim 1 fun o => o.elim 0 (x ω)) <| by
    rintro _ (⟨j, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨some (some j), rfl⟩
    · rcases bit_cases b with rfl | rfl
      exacts [⟨some none, rfl⟩, ⟨none, rfl⟩]
  exact ⟨.gate (fun _ _ => 0) i i (.gate (fun _ _ => 1) none none C),
    by simp only [BatchCircuit.cost]; omega, good⟩

end ShannonKEM.KEM.Solver
