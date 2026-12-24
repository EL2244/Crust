import OilAndVinegar.Background.FieldCoins
import OilAndVinegar.SearchToDecision.Time

/-!
# The size of the solver's circuit (Section 6.2)

No call depends on the answer to another. So the solver prepares all its calls in polynomial time, runs a copy of the
distinguisher on each, and draws its conclusion from the answers in polynomial time. Its coins and its advice are wired
in.
-/

noncomputable section
namespace OilAndVinegar.Search
open Complexity Cryptography Finset Matrix

-- Samples and coins are long tuples of matrices, so their instances are large.
set_option synthInstance.maxSize 2000

variable {F : Type} [Field F] [Fintype F] (type : FormType)

/-! ## Before and after the calls -/

section Phases
variable {n o K v t k m : ℕ}

/-- A call belongs to an attempt, a column, an entry and a guess, and it is one of `m` repetitions. -/
abbrev Call (F : Type) (n o m : ℕ) : Type := Fin m × Fin o × Fin n × F × Fin m

/-- What the distinguisher is given in each call. -/
def prepare (layout : Layout o K t k) (M : Fin K → Matrix (Fin n) (Fin n) F) :
    SolverCoins F n o K v t k m → Call F n o m → Samples F (n + v) t k
  | (π, lifts, calls), (j, z, a, h, l) =>
    call type.sign layout.row a h (samplesOfForms type (π j) layout z M lifts) (calls l)

/-- The solver's output, given the answers. -/
def conclude (M : Fin K → Matrix (Fin n) (Fin n) F) (answers : Call F n o m → F2) : Fin o → Fin n → F :=
  firstSolution M fun j z a => winner fun h => #{l | answers (j, z, a, h, l) = 1}

theorem solver_eq_conclude (layout : Layout o K t k) (D : Samples F (n + v) t k → F2)
    (coins : SolverCoins F n o K v t k m) (M : Fin K → Matrix (Fin n) (Fin n) F) :
    solver type layout D coins M = conclude M fun c => D (prepare type layout M coins c) := rfl

end Phases

/-! ## Both parts take polynomial time -/

section Time
variable [Coded F] {α : Type} {e : α → Tree} {n o K v t k m : α → ℕ}
  {M : ∀ p, Fin (K p) → Matrix (Fin (n p)) (Fin (n p)) F}

@[ptime] theorem ptime_prepare {layout : ∀ p, Layout (o p) (K p) (t p) (k p)}
    {coins : ∀ p, SolverCoins F (n p) (o p) (K p) (v p) (t p) (k p) (m p)} {c : ∀ p, Call F (n p) (o p) (m p)}
    (hn : PTime e n) (ho : PTime e o) (hv : PTime e v) (ht : PTime e t) (hk : PTime e k) (h_layout : PTime e layout)
    (hM : PTime e M) (h_coins : PTime e coins) (hc : PTime e c) :
    PTime e fun p => prepare type (layout p) (M p) (coins p) (c p) := by
  have π := PTime.app _ _ h_coins.fst hc.fst
  have column := hc.snd.fst
  have entry := hc.snd.snd.fst
  have guess := hc.snd.snd.snd.fst
  have call_coins := PTime.app _ _ h_coins.snd.snd hc.snd.snd.snd.snd
  have samples := ptime_samplesOfForms type hn ho ht hk π h_layout column hM h_coins.snd.fst
  have guessed := ptime_applyGuess hn ht hk (Layout.ptime_fields h_layout).fst entry guess call_coins.fst samples
  have refreshed := ptime_refresh (type.sign : F) hn hv ht hk guessed call_coins.snd
  simpa only [prepare, call] using refreshed

@[ptime] theorem ptime_conclude {answers : ∀ p, Call F (n p) (o p) (m p) → F2} (hn : PTime e n) (ho : PTime e o)
    (hK : PTime e K) (hm : PTime e m) (hM : PTime e M) (h_answers : PTime e answers) :
    PTime e fun p => conclude (M p) (answers p) := by
  polytime

end Time

/-! ## The circuit -/

/-- All the sizes on which the solver depends. -/
structure Sizes where
  (n o K v t k m : ℕ)

instance : Coded Sizes :=
  .comap (fun s => (s.n, s.o, s.K, s.v, s.t, s.k, s.m)) fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ same => by
    cases same
    rfl

/-- What is wired into the circuit. -/
abbrev Advice (F : Type) (s : Sizes) : Type := Layout s.o s.K s.t s.k × SolverCoins F s.n s.o s.K s.v s.t s.k s.m

variable (F) [Bits F] [Faithful F]

/-- Preparing the calls takes polynomially many gates, whatever is wired in. -/
theorem exists_prepare_size : ∃ size : Sizes → ℕ, PBound enc size ∧
    ∀ s (advice : Advice F s), HasCirc (fun M c => prepare type advice.1 M advice.2 c) (size s) := by
  let _ : Coded F := .ofFinite F
  obtain ⟨size, small, circuit⟩ := PTime.hasCirc (e := ext enc (Advice F))
    (X := fun p => Fin p.1.K → Matrix (Fin p.1.n) (Fin p.1.n) F)
    (Y := fun p => Call F p.1.n p.1.o p.1.m → Samples F (p.1.n + p.1.v) p.1.t p.1.k)
    (f := fun p M c => prepare type p.2.1 M p.2.2 c) (by polytime) (by polytime) (by polytime)
  obtain ⟨bound, polynomial, le⟩ := small.exists_forall_le (by polytime)
  exact ⟨bound, polynomial, fun s advice => (circuit ⟨s, advice⟩).mono (le _)⟩

/-- So does drawing the conclusion. -/
theorem exists_conclude_size : ∃ size : Sizes → ℕ, PBound enc size ∧ ∀ s : Sizes,
    HasCirc (fun x : (Fin s.K → Matrix (Fin s.n) (Fin s.n) F) × (Call F s.n s.o s.m → F2) => conclude x.1 x.2)
      (size s) := by
  let _ : Coded F := .ofFinite F
  exact PTime.hasCirc (by polytime) (by polytime) (by polytime)

/-- **The solver has a circuit of size `poly · (S + 1)`,** if the distinguisher has one of size `S`. -/
theorem exists_solver_size : ∃ size : ℕ → ℕ, Shared.PolyBounded size ∧
    ∀ {n o K v t k m total S : ℕ} (layout : Layout o K t k) {D : Samples F (n + v) t k → F2}
      (coins : SolverCoins F n o K v t k m), n + o + K + v + t + k + m ≤ total → HasCirc D S →
        HasCirc (solver type layout D coins) (size total * (S + 1)) := by
  obtain ⟨before, before_small, preparing⟩ := exists_prepare_size F type
  obtain ⟨after, after_small, concluding⟩ := exists_conclude_size F
  let calls (s : Sizes) : ℕ := Fintype.card (Call F s.n s.o s.m)
  have calls_small : PBound enc calls := by
    let _ : Coded F := .ofFinite F
    exact (PTime.fintypeCard (by polytime)).pbound
  obtain ⟨c, bound⟩ := (before_small.add after_small).add calls_small
  refine ⟨fun total => (2 * total + 14) ^ c, by fun_prop, fun {n o K v t k m total S} layout D coins le small => ?_⟩
  let s : Sizes := ⟨n, o, K, v, t, k, m⟩
  have answering : HasCirc (fun (given : Call F n o m → Samples F (n + v) t k) c => D (given c)) (calls s * S) :=
    .pi_const fun c => small.comp_proj (.apply c)
  have circuit :=
    (concluding s).comp ((IsProj.id.hasCirc (s := 0)).prodMk (answering.comp (preparing s (layout, coins))))
  -- The bound is in terms of the code of the sizes, which are written in unary.
  have code_length : (enc s).size + 1 ≤ 2 * total + 14 := by
    have pair {X : Type} [Coded X] (a : ℕ) (x : X) : (enc (a, x)).size = (enc a).size + (enc x).size + 1 := rfl
    show (enc (n, o, K, v, t, k, m)).size + 1 ≤ _
    simp only [pair, size_enc_nat]
    omega
  refine (circuit.congr (solver_eq_conclude type layout D coins)).mono ?_
  calc _ ≤ (before s + after s + calls s) * (S + 1) := by
        simp only [add_mul, mul_add]
        omega
    _ ≤ _ := Nat.mul_le_mul_right _ ((bound s).trans (Nat.pow_le_pow_left code_length c))

end OilAndVinegar.Search
