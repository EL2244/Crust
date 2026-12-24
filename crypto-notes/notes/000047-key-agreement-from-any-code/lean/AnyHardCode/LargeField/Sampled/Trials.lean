import AnyHardCode.Codes.Time
import AnyHardCode.LargeField.Circuits
import AnyHardCode.LargeField.Sampled.Disguise
import AnyHardCode.LargeField.Sampled.Repetition

/-! # The circuit that attacks a sampled code

In one trial it puts the code among freshly sampled ones, and runs the solver with the eavesdropper that results. It makes
many trials and checks their answers. -/

noncomputable section
namespace AnyHardCode.Sampled
open Complexity Cryptography LargeField Shared

variable (P : (Σ s : Shape, s.Code) → BitAgreement) (M : ∀ i : Challenge, Solver i.1.Code)

/-- One trial on the copy `x'` of `x`, with the code `x` in place `k` of the tuple `ω`. -/
def trial (E : Eve) (iso : IsoFinder) (L N : ℕ) {R : ℕ} (k : Fin R) {s : Shape} (x x' : s.Code)
    (ω : Fin R → Σ s : Shape, s.Code) : Law s.Code :=
  (M ⟨s, x, x', ⟨N⟩⟩).run
    ((among (Function.update ω k ⟨s, x⟩) (fun j => P (Function.update ω k ⟨s, x⟩ j)) L k).eve E) iso N

/-- The wires of one trial carry the code, the copy, and `r` coins for the tuple. -/
abbrev Wires (s : Shape) (r : ℕ) : Type := (s.Code × s.Code) × Str r

variable {P M} {I : Type} [Coded I] {s : I → Shape} {L N R r : I → ℕ} {k : ∀ i, Fin (R i)} (hP : IsUniform P)
include hP

/-- The other sessions are simulated in polynomial time. -/
theorem sample_among {ω : ∀ i, Fin (R i) → Σ s : Shape, s.Code} (hω : PTime enc ω) (hL : PTime enc L) (hR : PTime enc R)
    (hk : PTime enc k) : PPT fun i => among (ω i) (fun j => P (ω i j)) (L i) (k i) := by
  have session : PSample (ext enc fun i => Fin (R i)) fun p => sessions (P (ω p.1 p.2)) := hP.samplable.call hω.unlam
  simp only [ppt_iff, among]
  polytime

variable (uniform : Solver.IsUniform M) (few : ∀ i, (M i).vertices ≤ 3 * (i.1.n * i.1.p) ^ 2)
include uniform few

section
variable (hs : PTime enc s) (hL : PTime enc L) (hN : BTime enc N) (hR : PTime enc R) (hk : PTime enc k)
include hs hL hN hR hk

/-- The circuit for one trial, with the tuple computed from coins by `g`. -/
theorem exists_circuit_trial (g : ∀ i, Str (r i) → Fin (R i) → Σ s : Shape, s.Code) (hr : PTime enc r)
    (hg : PTime (ext enc fun i => Str (r i)) fun p => g p.1 p.2) :
    ∃ b, PBound enc b ∧ ∀ i (E : Eve) S G, E.HasSize S → IsoCircuit (3 * ((s i).n * (s i).p) ^ 2) G → ∃ iso,
      HasRandomCirc (fun w : Wires (s i) (r i) => trial P M E iso (L i) (N i) (k i) w.1.1 w.1.2 (g i w.2))
        ((N i + 1) * (S + b i) + G) := by
  let tuple (i) (w : Wires (s i) (r i)) := Function.update (g i w.2) (k i) ⟨s i, w.1.1⟩
  have tuples : PTime (ext enc fun i => Wires (s i) (r i)) fun p => tuple p.1 p.2 := by unfold tuple; polytime
  have input : PTime (ext enc fun i => Wires (s i) (r i)) fun p => (⟨s p.1, p.2.1.1, p.2.1.2, ⟨N p.1⟩⟩ : Challenge) := by
    polytime
  obtain ⟨b, hb, circuit⟩ := Solver.IsUniform.exists_circuit (O := fun i => (s i).Code)
    (V := fun i => 3 * ((s i).n * (s i).p) ^ 2)
    (M := fun i w => (among (tuple i w) (fun j => P (tuple i w j)) (L i) (k i)).solver (M ⟨s i, w.1.1, w.1.2, ⟨N i⟩⟩))
    (Disguise.isUniform_solver (sample_among hP tuples hL.weaken hR.weaken hk.weaken) (uniform.comp _ input))
    .randomized (by ptime) (by ptime) (by ptime) fun _ _ => few _
  exact ⟨b, hb, fun i E S G size graph => (circuit i E S G (N i) size.runs graph).imp fun _ h =>
    CircuitModel.randomized.congr h fun _ => (Disguise.run_solver ..).symm⟩

/-- The circuit for `m + 1` trials with tuples from `μ`. It reads both the code and the copy. -/
theorem exists_circuit_trials {μ : ∀ i, Law (Fin (R i) → Σ s : Shape, s.Code)} (hμ : PSample enc μ) :
    ∃ b, PBound enc b ∧ ∀ i (E : Eve) S G m, E.HasSize S → IsoCircuit (3 * ((s i).n * (s i).p) ^ 2) G →
      ∃ (iso : IsoFinder) (f : (s i).Code × (s i).Code → Law (s i).Code),
        HasRandomCirc f ((m + 1) * ((N i + 2) * (S + b i) + G)) ∧ ∀ x x', ((f (x, x')).pr fun h => ¬Unmasks x x' h) =
          (1 - (μ i).ex fun ω => (trial P M E iso (L i) (N i) (k i) x x' ω).pr (Unmasks x x')) ^ (m + 1) := by
  classical
  obtain ⟨r, g, hr, hg, coins⟩ := hμ
  obtain ⟨b₁, hb₁, one⟩ := exists_circuit_trial hP uniform few hs hL hN hR hk g hr hg
  obtain ⟨b₂, hb₂, pick⟩ := PTime.hasCirc (e := enc) (f := fun i (p : (((s i).Code × (s i).Code) × (s i).Code) × (s i).Code) =>
    if Unmasks p.1.1.1 p.1.1.2 p.1.2 then p.1.2 else p.2) (by polytime) (by ptime) (by ptime)
  refine ⟨_, hb₁.add (hr.pbound.add hb₂), fun i E S G m size graph => (one i E S G size graph).imp fun iso circuit => ?_⟩
  have toss : HasRandomCirc (fun p : (s i).Code × (s i).Code => law fun ρ : Str (r i) => (p, ρ)) (r i) :=
    ⟨r i, le_rfl, fun w => w, IsProj.id.hasCirc, fun _ => rfl⟩
  obtain ⟨f, small, fails⟩ :=
    exists_repeated (fun (p : (s i).Code × (s i).Code) h => Unmasks p.1 p.2 h) (toss.bind circuit) (pick i) m
  refine ⟨f, small.mono (Nat.mul_le_mul_left _ (by nlinarith)), fun x x' => ?_⟩
  rw [coins, ex_law]
  simpa only [law_bind, Law.pr_bind] using fails (x, x')

end

/-- For a sampler `D`, one polynomial `q` serves for all primes up to `B n` and all numbers of steps up to `N₀ n`. -/
theorem exists_circuits {D : ℕ → Law (Σ s : Shape, s.Code)} {B L N₀ R : ℕ → ℕ} (hD : PSample enc D) (hB : PTime enc B)
    (hL : PTime enc L) (hN : BTime enc N₀) (hR : PTime enc R) :
    ∃ q, PolyBounded q ∧ ∀ n (s : Shape) (k : Fin (R n)) (E : Eve) N S G m, s.p ≤ B n → N ≤ N₀ n → E.HasSize S →
      IsoCircuit (3 * (s.n * s.p) ^ 2) G → ∃ (iso : IsoFinder) (f : s.Code × s.Code → Law s.Code),
        HasRandomCirc f ((m + 1) * ((N + 2) * (S + q n) + G)) ∧ ∀ x x', ((f (x, x')).pr fun h => ¬Unmasks x x' h) =
          (1 - ((D n).iid (Fin (R n))).ex fun ω => (trial P M E iso (L n) N k x x' ω).pr (Unmasks x x')) ^ (m + 1) := by
  obtain ⟨size, hsize, circuits⟩ := exists_circuit_trials hP uniform few
    (I := Σ n : ℕ, {s : Shape // s.p ≤ B n} × Fin (R n) × Counter (N₀ n)) (s := fun i => i.2.1.1) (N := fun i => i.2.2.2.1.val)
    (k := fun i => i.2.2.1) (μ := fun i => (D i.1).iid (Fin (R i.1)))
    (by polytime) hL.weaken (by polytime) hR.weaken (by polytime) ((hD.iid (.fin hR)).pull _ ptree_ext)
  have shapes : Bounded enc fun n => {s : Shape // s.p ≤ B n} :=
    ⟨_, (PBound.const 5).mul hB.pbound, fun n s => s.1.size_enc_le.trans (Nat.mul_le_mul_left 5 s.2)⟩
  obtain ⟨q, hq, le⟩ :=
    PBound.exists_forall_le (e := enc) hsize (shapes.prod ((Listed.fin hR).bounded.prod (Counter.bounded hN)))
  refine ⟨q, polyBounded_of_pbound hq, fun n s k E N S G m prime steps eve graph => ?_⟩
  obtain ⟨iso, f, circuit, fails⟩ := circuits ⟨n, ⟨s, prime⟩, k, ⟨N⟩, steps⟩ E S G m eve graph
  exact ⟨iso, f, circuit.mono (by grw [le]), fails⟩

end AnyHardCode.Sampled
