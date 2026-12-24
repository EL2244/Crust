import SixRounds.Simulators.PolyTime

/-!
# From a convincing simulator to an efficient program

The program of `Simulators.Cache` finds each move by running its simulator again from the start. So it is efficient if the
simulator can answer any list of queries in polynomial time (`RunsInPolyTime.exists_program`). For that it is enough that one
query takes polynomial time and that the state stays small (`runsInPolyTime_of_step`).
-/

noncomputable section
namespace SixRounds
open Cryptography Complexity

/-! ## The parameters can be read -/

section
universe u
variable {α : Type u} {e : α → Tree} {p : α → Params}

theorem ptime_fields (h : PTime e p) : PTime e fun a => ((p a).n, (p a).κ, (p a).q, (p a).r, (p a).t) := h
@[ptime] theorem ptime_n (h : PTime e p) : PTime e fun a => (p a).n := (ptime_fields h).fst
@[ptime] theorem ptime_κ (h : PTime e p) : PTime e fun a => (p a).κ := (ptime_fields h).snd.fst
@[ptime] theorem ptime_q (h : PTime e p) : PTime e fun a => (p a).q := (ptime_fields h).snd.snd.fst
@[ptime] theorem ptime_r (h : PTime e p) : PTime e fun a => (p a).r := (ptime_fields h).snd.snd.snd.fst
@[ptime] theorem ptime_t (h : PTime e p) : PTime e fun a => (p a).t := (ptime_fields h).snd.snd.snd.snd
@[ptime] theorem ptime_params {n κ q r t : α → ℕ} (hn : PTime e n) (hκ : PTime e κ) (hq : PTime e q) (hr : PTime e r)
    (ht : PTime e t) : PTime e fun a => Params.mk (n a) (κ a) (q a) (r a) (t a) :=
  hn.pair (hκ.pair (hq.pair (hr.pair ht)))

end

/-! ## What `Simulates` asks of a program -/

section
variable {Q R K X : Type} [Finite K] [Finite X] {C : (Q → R) → K × Bool × X → X} {primitive : Law (Q → R)}
  {q q' qS qS' : ℕ} {ε ε' : ℝ} {S : Simulator Q R (K × Bool × X) X}

/-- The three bounds may be weakened. -/
theorem Simulates.mono (h : Simulates S C primitive q qS ε) (hq : q' ≤ q) (hS : qS ≤ qS') (hε : ε ≤ ε') :
    Simulates S C primitive q' qS' ε' := fun D hD =>
  ⟨fun E hE s hs => ((h D (hD.mono hq)).1 E hE s hs).trans hS, (h D (hD.mono hq)).2.trans hε⟩

/-- A program keeps to its budget, so only its advantage has to be bounded. -/
theorem Program.simulates {σ : Program Q R (K × Bool × X) X}
    (h : ∀ D, D.AtMost q → σ.simulator.advantage C primitive (idealCipher K X) D ≤ ε) :
    Simulates σ.simulator C primitive q σ.budget ε := fun D hD => ⟨fun E _ s _ => σ.queries_le E D s, h D hD⟩

end

/-! ## Efficient programs -/

variable {α α' : Type} [Coded α] [Coded α'] {Q R K X Y : α → Type} [∀ a, Coded (Q a)] [∀ a, Coded (R a)] [∀ a, Coded (K a)]
  [∀ a, Coded (X a)] [∀ a, Coded (Y a)]

/-- The parameters of an efficient program may be computed from other parameters. -/
theorem Program.IsEfficient.comp {σ : ∀ a, Program (Q a) (R a) (X a) (Y a)} (h : Program.IsEfficient σ) {φ : α' → α}
    (hφ : PTime enc φ) : Program.IsEfficient fun a => σ (φ a) where
  coins := (h.coins.ptime.pull φ hφ).polyTime
  budget := (h.budget.ptime.pull φ hφ).polyTime
  ask := efficient_iff.2 (h.ask.call hφ.weaken .var)
  answer := efficient_iff.2 (h.answer.call hφ.weaken .var)

/-- The simulators start from polynomially many fair coins, and compute their answers to any list of queries in polynomial
time. -/
def RunsInPolyTime (S : ∀ a, Simulator (Q a) (R a) (X a) (Y a)) : Prop :=
  ∃ (coins : α → ℕ) (start : ∀ a, Str (coins a) → (S a).State) (d : ∀ a, R a), PTime enc coins ∧ PTime enc d ∧
    (∀ a, (S a).init = law (start a)) ∧
    PQuery (ext enc fun a => Str (coins a) × List (Q a)) fun p =>
      (session (S p.1) (d p.1) (start p.1 p.2.1) p.2.2).map Prod.fst

/-- Simulators that run in polynomial time give an efficient program, which simulates wherever they convince. -/
theorem RunsInPolyTime.exists_program [∀ a, Finite (K a)] [∀ a, Finite (X a)]
    {S : ∀ a, Simulator (Q a) (R a) (K a × Bool × X a) (X a)} (h : RunsInPolyTime S) {qS : α → ℕ} (hqS : PTime enc qS) :
    ∃ σ : ∀ a, Program (Q a) (R a) (K a × Bool × X a) (X a), Program.IsEfficient σ ∧ ∀ a {C primitive q ε},
      Convinces (S a) C primitive (idealCipher (K a) (X a)) q (qS a) ε →
        Simulates (σ a).simulator C primitive q (qS a) ε := by
  obtain ⟨coins, start, d, hcoins, hd, init, time⟩ := h
  have move : PTime (ext enc fun a => Str (coins a) × List (Q a) × List ((K a × Bool × X a) × X a)) fun p =>
      replay p.2.2.2 ((session (S p.1) (d p.1) (start p.1 p.2.1) p.2.2.1).map Prod.fst) :=
    PTime.pull time (fun p : Σ a, Str (coins a) × List (Q a) × List ((K a × Bool × X a) × X a) =>
      ⟨⟨p.1, p.2.1, p.2.2.1⟩, p.2.2.2⟩) ((ptree_ext.node (PTime.var.fst.pair PTime.var.snd.fst)).node PTime.var.snd.snd)
  refine ⟨fun a => cached (S a) (start a) (qS a) (d a),
    ⟨hcoins.polyTime, hqS.polyTime, efficient_iff.2 (move.getLeft?.congr fun p => ?_),
      efficient_iff.2 ((move.getRight?.optionGetD hd.weaken).congr fun p => ?_)⟩,
    fun a _ _ _ _ h => Program.simulates fun D hD => h.cached_advantage_le (init a) (d a) hD⟩
  all_goals
    simp only [QueryAlg.map, replay_bind]
    cases replay p.2.2.2 (session (S p.1) (d p.1) (start p.1 p.2.1) p.2.2.1) <;> rfl

/-- Simulators run in polynomial time if their first state can be sampled, and each query answered, in polynomial time, and
the size of the state is polynomial in the number of queries so far. The last condition is given by an invariant `Inv a i` of
the state after `i` queries. -/
theorem runsInPolyTime_of_step [∀ a, Nonempty (Y a)] {σ : α → Type} [∀ a, Coded (σ a)] {init : ∀ a, Law (σ a)}
    {step : ∀ a, σ a → Q a → QueryAlg (X a) (Y a) (R a × σ a)} {d : ∀ a, R a} (hd : PTime enc d)
    (hX : Bounded enc X) (hR : Bounded enc R) (hinit : PSample enc init)
    (hstep : PQuery (ext enc fun a => σ a × Q a) fun p => step p.1 p.2.1 p.2.2) (Inv : ∀ a, ℕ → σ a → Prop)
    (first : ∀ a, ∀ s ∈ (init a).support, Inv a 0 s)
    (next : ∀ a i s z f, Inv a i s → Inv a (i + 1) ((step a s z).run f).2)
    (small : Bounded (ext enc fun _ : α => ℕ) fun p => {s // Inv p.1 p.2 s}) :
    RunsInPolyTime fun a => ⟨σ a, init a, step a⟩ := by
  obtain ⟨coins, start, hcoins, hstart, eq⟩ := hinit
  refine ⟨coins, start, d, hcoins, hd, eq, PQuery.map (β := fun p : Σ a, _ => R p.1 × σ p.1) ?_ PTime.var.fst⟩
  have inv (a ρ f) (zs : List (Q a)) : Inv a zs.length ((session ⟨σ a, init a, step a⟩ (d a) (start a ρ) zs).run f).2 := by
    induction zs using List.reverseRecOn with
    | nil => exact first a _ (eq a ▸ mem_support_law.2 ⟨ρ, rfl⟩)
    | append_singleton zs z ih => simpa [session_snoc] using next a _ _ z f ih
  obtain ⟨b, hb, le⟩ := Bounded.uniform (e := ext enc fun a => Str (coins a) × List (Q a))
    (β := fun p i => {s // Inv p.1 i s}) (b := fun p => p.2.2.length)
    (small.pull (fun p : Σ _ : Σ a, _, ℕ => ⟨p.1.1, p.2⟩) (ptree_ext.ext_map fun _ => ℕ)) (by ptime)
  obtain ⟨c, hc, short⟩ := hR
  refine (PQuery.recurrence (β := fun p : Σ a, Str (coins a) × List (Q a) => R p.1 × σ p.1)
    (A := fun p i => session ⟨σ p.1, init p.1, step p.1⟩ (d p.1) (start p.1 p.2.1) (p.2.2.take i))
    (body := fun p i s => p.2.2[i]?.elim (.ret s) (step p.1 s.2)) (n := fun p => p.2.2.length)
    (fun p i hi => ?_) (by ptime)
    (.ret (b := fun p : Σ a, Str (coins a) × List (Q a) => (d p.1, start p.1 p.2.1)) (by ptime)) (by ptime) (hX.pull _ ptree_ext)
    (((hc.pull _ ptree_ext).add hb).add (.const 1)) fun p f i hi => ?_).congr fun p => by simp
  · rw [← List.take_append_getElem hi, session_snoc, List.getElem?_eq_getElem hi]
    rfl
  · exact Nat.succ_le_succ (Nat.add_le_add (short _ _) (le p _ (by simp) ⟨_, inv p.1 p.2.1 f (p.2.2.take i)⟩))

end SixRounds
