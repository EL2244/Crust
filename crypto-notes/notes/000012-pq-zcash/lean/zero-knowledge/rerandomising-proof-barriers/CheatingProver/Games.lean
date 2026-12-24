import CheatingProver.Oracles
/-! The scheme, the games of Definitions 2, 4 and 11, the cheater of Sections C and D, and the two reductions. -/
open scoped ENNReal Classical
namespace RerandBarriers
noncomputable section
variable {X Y Crs St Wit In Out α : Type} [Fintype X] [Fintype Y] [Nonempty Y]

/-- The three public algorithms, for one reference string and statement. -/
structure Pubs (X Y In Out : Type) where
  cin : In → Alg X Y Bool
  rer : In → Alg X Y Out
  cout : Out → Alg X Y Bool

/-- A public run. -/
def Pubs.pub (v : Pubs X Y In Out) (o : In) : Alg X Y Bool :=
  (v.cin o).bind fun b => (v.rer o).bind fun o' => (v.cout o').bind fun c => .ret (b && c)
/-- n public runs. -/
def Pubs.pubs (v : Pubs X Y In Out) (o : In) : ℕ → Alg X Y Unit
  | 0 => .ret ()
  | n + 1 => (v.pubs o n).bind fun _ => (v.pub o).bind fun _ => .ret ()

structure Scheme (X Y Crs St Wit In Out : Type) where
  setup : PMF Crs
  inst : PMF (St × Wit)
  prove : Crs → St → Wit → Alg X Y In
  pubs : Crs → St → Pubs X Y In Out
  sim : Crs → St → Alg X Y (In × Tab X Y)

variable (s : Scheme X Y Crs St Wit In Out)

/-- The query bounds q_P and T. -/
structure Scheme.Bounds (qP T : ℕ) : Prop where
  prove : ∀ c x w, (s.prove c x w).Asks qP
  pub : ∀ c x o, ((s.pubs c x).pub o).Asks T
  rer : ∀ c x o, ((s.pubs c x).rer o).Asks T
  cout : ∀ c x o', ((s.pubs c x).cout o').Asks T

/-- The probability that A outputs b under H. -/
def Pr (A : Alg X Y Bool) (H : X → Y) (b : Bool) : ℝ≥0∞ := Ex (A.val H) fun a => ind (a = b)
/-- The mean over the string, the statement with its witness, and a uniform oracle. -/
def Scheme.mean (f : Crs → St → Wit → (X → Y) → ℝ≥0∞) : ℝ≥0∞ :=
  Ex s.setup fun c => Ex s.inst fun z => Ex (U (X → Y)) fun H => f c z.1 z.2 H
def Close (p q ε : ℝ≥0∞) : Prop := p ≤ q + ε ∧ q ≤ p + ε

/-- Definition 2. -/
def Scheme.gamma : ℝ≥0∞ := s.mean fun c x w H => Pr ((s.prove c x w).bind (s.pubs c x).pub) H false
/-- The probability that the output of a prover that is given no witness is accepted. -/
def Scheme.accept (P : Crs → St → Alg X Y Out) : ℝ≥0∞ :=
  s.mean fun c x _ G => Pr ((P c x).bind (s.pubs c x).cout) G true

/-- An adversary for Definition 4, in two parts that share a state. -/
structure Linker (X Y Crs St In Out : Type) : Type 1 where
  σ : Type
  make : Crs → Alg X Y (St × In × In × σ)
  guess : σ → Option Out → Alg X Y Bool
def Linker.Asks (A : Linker X Y Crs St In Out) (q : ℕ) : Prop :=
  ∃ p r, p + r ≤ q ∧ (∀ c, (A.make c).Asks p) ∧ ∀ z o, (A.guess z o).Asks r
def challenge (v : Pubs X Y In Out) (o0 o1 : In) (β : Bool) : Alg X Y (Option Out) :=
  (v.cin o0).bind fun b0 => (v.cin o1).bind fun b1 =>
    if b0 && b1 then (v.rer (if β then o1 else o0)).bind fun o' => .ret (some o') else .ret none
def Scheme.link (A : Linker X Y Crs St In Out) (β : Bool) : ℝ≥0∞ :=
  Ex s.setup fun c => Ex (U (X → Y)) fun O => Pr ((A.make c).bind fun z =>
    (challenge (s.pubs c z.1) z.2.1 z.2.2.1 β).bind (A.guess z.2.2.2)) O true
/-- Definition 4, for adversaries with q queries. -/
def Scheme.Unlinkable (q : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ A : Linker X Y Crs St In Out, A.Asks q → Close (s.link A false) (s.link A true) ε

/-- A way to make an input under an oracle: the input, and the oracle that later runs use. -/
abbrev Maker (X Y In : Type) := (X → Y) → PMF (In × (X → Y))
def real (P : Alg X Y In) : Maker X Y In := fun H => (P.val H).map fun o => (o, H)
def simulated (S : Alg X Y (In × Tab X Y)) : Maker X Y In := fun H => (S.val H).map fun r => (r.1, atop r.2 H)

/-- A distinguisher for Definition 11. -/
structure Tester (X Y Crs St Wit In : Type) : Type 1 where
  σ : Type
  before : Crs → St → Wit → Alg X Y σ
  after : σ → In → Alg X Y Bool
def Tester.Asks (D : Tester X Y Crs St Wit In) (q : ℕ) : Prop :=
  ∃ p r, p + r ≤ q ∧ (∀ c x w, (D.before c x w).Asks p) ∧ ∀ z o, (D.after z o).Asks r
def Scheme.zk (D : Tester X Y Crs St Wit In) (β : Bool) : ℝ≥0∞ :=
  s.mean fun c x w O => Ex ((D.before c x w).val O) fun z =>
    Ex ((if β then simulated (s.sim c x) else real (s.prove c x w)) O) fun r => Pr (D.after z r.1) r.2 true
/-- Definition 11, for distinguishers with q queries. -/
def Scheme.ZeroKnowledge (q : ℕ) (ε : ℝ≥0∞) : Prop :=
  ∀ D : Tester X Y Crs St Wit In, D.Asks q → Close (s.zk D false) (s.zk D true) ε

section cheater
variable (v : Pubs X Y In Out) (N : ℕ)
/-- A learning session: private oracle, input, N - 1 private public runs, and the lookup. -/
def session (mk : Maker X Y In) (k : Tab X Y) : Alg X Y (Tab X Y) :=
  .samp (U (X → Y)) fun F => .samp (mk (atop k F)) fun r => .samp ((v.pubs r.1 (N - 1)).pts r.2) fun P =>
    (lookup P.toList).bind fun t => .ret (join t k)
/-- Sessions a, a + 1, .., a + n - 1, from the table k. -/
def learn (mk : ℕ → Maker X Y In) (a : ℕ) (k : Tab X Y) : ℕ → Alg X Y (Tab X Y)
  | 0 => .ret k
  | n + 1 => (learn mk a k n).bind (session v N (mk (a + n)))
/-- The final session with i public runs, and the output. -/
def final (mk : Maker X Y In) (i : ℕ) (k : Tab X Y) : Alg X Y Out :=
  .samp (U (X → Y)) fun F => .samp (mk (atop k F)) fun r => .samp ((v.pubs r.1 i).pts r.2) fun D =>
    (v.rer r.1).patch (res r.2 D)
/-- j learning sessions and the final one; j = J - 1 and i = I - 1. -/
def body (mk : ℕ → Maker X Y In) (j i : ℕ) : Alg X Y Out :=
  (learn v N mk 0 (fun _ => none) j).bind (final v (mk j) i)
def cheat (M : ℕ) [NeZero M] [NeZero N] (mk : ℕ → Maker X Y In) : Alg X Y Out :=
  .samp (U (Fin M)) fun j => .samp (U (Fin N)) fun i => body v N mk j i
end cheater

variable (M N : ℕ) [NeZero M] [NeZero N]
/-- The prover of Theorem 1. It is given the string and the statement. -/
def Scheme.cheatS (c : Crs) (x : St) : Alg X Y Out :=
  cheat (s.pubs c x) N M fun _ => simulated (s.sim c x)

/-- Run A under an oracle of one's own. -/
def priv (G : X → Y) (A : Alg X Y α) : Alg X Y α := .samp (A.val G) .ret

/-- Check the reply, and watch whether the check touches a point of D outside K. -/
def watch (v : Pubs X Y In Out) (K D : Finset X) : Option Out → Alg X Y Bool
  | none => .ret false
  | some o' => (v.cout o').trace.bind fun r => .ret (r.1 && decide (dom r.2 ∩ D ⊆ K))

/-- The adversary of Claim 3. -/
def Scheme.linker : Linker X Y Crs St In Out where
  σ := Crs × St × Finset X × Finset X
  make c := .samp s.inst fun z => .samp (U (Fin M)) fun j => .samp (U (Fin N)) fun i =>
    (learn (s.pubs c z.1) N (fun _ => real (s.prove c z.1 z.2)) 0 (fun _ => none) j).bind fun k =>
    (s.prove c z.1 z.2).trace.bind fun o0 => ((s.pubs c z.1).pubs o0.1 i).trace.bind fun τ =>
    .samp (U (X → Y)) fun F =>
    ((s.prove c z.1 z.2).patch (res F ((dom o0.2 ∪ dom τ.2) \ dom k))).bind fun o1 =>
    .ret (z.1, o0.1, o1, c, z.1, dom k, dom τ.2)
  guess z := watch (s.pubs z.1 z.2.1) z.2.2.1 z.2.2.2

/-- What the distinguisher for session m does with its challenge. -/
def finish (v : Pubs X Y In Out) (N : ℕ) (sm re : Maker X Y In) (m j i : ℕ) (k : Tab X Y) (o : In) : Alg X Y Bool :=
  if j < m then .samp (U (X → Y)) fun G => priv G ((body v N (fun _ => sm) j i).bind v.cout)
  else if j = m then (v.pubs o i).trace.bind fun τ => .samp (U (X → Y)) fun F =>
    priv (atop k F) (((v.rer o).patch τ.2).bind v.cout)
  else (v.pubs o (N - 1)).trace.bind fun t => .samp (U (X → Y)) fun F =>
    priv (atop k F) ((lookup (dom t.2).toList).bind fun t' =>
      (learn v N (fun _ => re) (m + 1) (join t' k) (j - m - 1)).bind fun k' => (final v re i k').bind v.cout)

/-- The distinguisher of Theorem 1 for session m, counted from 0. -/
def Scheme.tester (m : ℕ) : Tester X Y Crs St Wit In where
  σ := Crs × St × Wit × Fin M × Fin N × Tab X Y
  before c x w := .samp (U (Fin M)) fun j => .samp (U (Fin N)) fun i =>
    (learn (s.pubs c x) N (fun _ => simulated (s.sim c x)) 0 (fun _ => none) (if j < m then 0 else m)).bind fun k =>
    .ret (c, x, w, j, i, k)
  after z o := finish (s.pubs z.1 z.2.1) N (simulated (s.sim z.1 z.2.1)) (real (s.prove z.1 z.2.1 z.2.2.1)) m
    z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 o

section budgets
variable {s M N} {v : Pubs X Y In Out} {T qP : ℕ}
omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem asks_pubs (h : ∀ o, (v.pub o).Asks T) (o : In) (n : ℕ) : (v.pubs o n).Asks (n * T) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [Nat.succ_mul]; exact Asks.bind ih fun _ => Asks.bind (q := 0) (h o) fun _ => trivial
omit [NeZero N] in
theorem asks_learn (h : ∀ o, (v.pub o).Asks T) (mk a k) (n : ℕ) : (learn v N mk a k n).Asks (n * ((N - 1) * T)) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Nat.succ_mul]
    refine Asks.bind ih fun k F _ r _ P hP => Asks.bind (q := 0) (Asks.mono (asks_lookup _) ?_) fun _ => trivial
    simp only [Alg.pts, PMF.support_map, Set.mem_image] at hP
    obtain ⟨z, hz, rfl⟩ := hP
    rw [Finset.length_toList]; exact Asks.card (asks_pubs h _ _) _ z hz
theorem step_le {j M A : ℕ} (h : j < M) : j * A + A ≤ M * A := by nlinarith
theorem asks_cheatS (b : s.Bounds qP T) (hN : 2 ≤ N) (c x) : (s.cheatS M N c x).Asks (M * ((N - 1) * T)) := by
  intro j _ i _
  refine Asks.mono (Asks.bind (asks_learn (b.pub c x) _ _ _ j) fun k F _ r _ D _ => Asks.patch _ (b.rer c x _)) ?_
  exact le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _) (step_le j.2)
theorem asks_linker (b : s.Bounds qP T) : (s.linker M N).Asks ((M * (N - 1) + 1) * T + 2 * qP) := by
  refine ⟨M * ((N - 1) * T) + 2 * qP, T, by rw [add_mul, mul_assoc]; omega, fun c z _ j _ i _ => ?_, fun z o => ?_⟩
  · refine Asks.mono (Asks.bind (asks_learn (b.pub c _) _ _ _ j) fun k => Asks.bind (Asks.trace (b.prove c _ _)) fun o0 =>
      Asks.bind (Asks.trace (asks_pubs (b.pub c _) _ i)) (q := qP + 0) fun τ F _ =>
      Asks.bind (Asks.patch _ (b.prove c _ _)) fun _ => trivial) ?_
    have := step_le (A := (N - 1) * T) j.2
    have : i * T ≤ (N - 1) * T := Nat.mul_le_mul_right _ (by omega)
    omega
  · cases o with
    | none => trivial
    | some o => exact Asks.bind (q := 0) (Asks.trace (b.cout _ _ _)) fun _ => trivial
theorem asks_tester (b : s.Bounds qP T) {m : ℕ} (hm : m < M) : (s.tester M N m).Asks (M * ((N - 1) * T)) := by
  refine ⟨m * ((N - 1) * T), (N - 1) * T, step_le hm, fun c x w j _ i _ => ?_, fun z o => ?_⟩
  · refine Asks.bind (q := 0) (Asks.mono (asks_learn (b.pub c x) _ _ _ _) ?_) fun _ => trivial
    split_ifs <;> simp
  · simp only [Scheme.tester, finish]
    split_ifs
    · exact fun _ _ _ _ => trivial
    · exact Asks.bind (q := 0) (Asks.mono (Asks.trace (asks_pubs (b.pub _ _) _ _))
        (Nat.mul_le_mul_right _ (by omega))) fun _ _ _ _ _ => trivial
    · exact Asks.bind (q := 0) (Asks.trace (asks_pubs (b.pub _ _) _ _)) fun _ _ _ _ _ => trivial
end budgets
end
end RerandBarriers
