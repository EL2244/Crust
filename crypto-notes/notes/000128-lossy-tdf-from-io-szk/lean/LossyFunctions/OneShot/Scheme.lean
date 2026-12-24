import LossyFunctions.OneShot.Security
import LossyFunctions.OneShot.Quantum
import LossyFunctions.Meter.ClawFree
import Shared.Complexity.Bits.Blocks
import Shared.Cryptography.Pseudorandom.Functions

/-!
# The reference string, and why no quantum circuit forges

The reference string is an obfuscation of the three programs. A forger gives two inputs with the same name, which
`Security` rules out. The claw-free function that it needs is secure because SZK is hard (Proposition 9.1).
-/

noncomputable section
namespace LossyFunctions.OneShot
open Complexity Cryptography Filter Function Regime Shared.Quantum

/-- The keys of the output permutation, the input permutation and the pseudorandom function. -/
abbrev Keys (k : ℕ) : Type := Str k × Str k × Str k

/-- A coset, read off a random string. -/
def readCoset {k : ℕ} (n : ℕ) (v : Str k) : Coset n :=
  (left (fit (n + 1 + n * (n + 1)) v), blocks n (n + 1) (right (fit (n + 1 + n * (n + 1)) v)))

/-- **The program that is obfuscated to make the reference string.** The pseudorandom function is the tree of the
generator `G`. -/
def schemeTable (P : PermutableFamily) (G : ∀ k, Str k → Str k × Str k) (n k : ℕ) (key : Keys k) :
    Table (nameLength n) (n + (n + 1)) :=
  reference (P.perm k _ key.2.1) (P.perm k _ key.1) (fun y => readCoset n (ggm (G k) key.2.2 (List.ofFn y)))
    fun _ => False

/-- An attacker who is given the reference string. -/
abbrev Forger (O : PerfectObfuscator) (n size : ℕ) : Type := Str (O.length size) → Law (Forgery (nameLength n) n)

/-- The probability that `A` forges, if the program is written as the circuit `C`. -/
def forges {O : PerfectObfuscator} {n k size : ℕ} (C : Keys k → Gates (Fin size) (Fin size) size)
    (A : Forger O n size) : ℝ :=
  (unif (Keys k)).ex fun key => ((O.scheme size).obf (C key)).ex fun r => (A r).pr (Forgery.Valid (O.run size _ _ r))

theorem isProj_readCoset {k n : ℕ} : IsProj (readCoset (k := k) n) :=
  (isProj_left.prodMk (isProj_blocks.comp isProj_right)).comp isProj_resize

theorem law_readCoset {k n : ℕ} (long : n + 1 + n * (n + 1) ≤ k) : law (readCoset (k := k) n) = unif (Coset n) := by
  refine (law_comp (law_fit long) fun v => (left v, blocks n (n + 1) (right v))).trans (law_bijective ?_)
  exact bijective_iff_has_inverse.2
    ⟨fun c => Fin.append c.1 ((blocks n (n + 1)).symm c.2), fun v => by simp, fun c => by simp⟩

variable {O : PerfectObfuscator} {P : PermutableFamily} {G : ∀ k, Str k → Str k × Str k}
  {B : PromiseProblem (List Bool)}

section
variable [Regime] [Attackers] [HasGenerator] {u n k size : Scale}

theorem exists_components (un : u ≪ n) (nk : n ≪ k) (hP : P.Hides) (fast : Efficient G)
    (hG : Hidden n (fun i => law (G (k i))) fun _ => unif _) (polarizable : B.Polarizable) (hard : HardAt u B) :
    ∃ c, Components P n c k (fun i => P.perm (k i) _) (fun i => P.perm (k i) _)
      fun i seed y => readCoset (n i) (ggm (G (k i)) seed (List.ofFn y)) := by
  obtain ⟨c, nc, ck⟩ := nk.exists_between
  exact ⟨c,
    { nc, ck := ck.le, hides := hP
      modes := fun _ hF => modes_alike un nc hP polarizable hard hF
      input := hP.isPermutable nk (by small)
      output := hP.isPermutable nk (by small)
      cosets := isPRF_ggm (name := fun i (y : Str (nameLength (n i))) => y) (out := fun i => readCoset (n i)) nk.le
        (.of_efficient fast (by ptime) (by ptime) (fun i => k i) (by small)) hG (by small) (fun _ => injective_id)
        (.of_isProj (fun _ => isProj_readCoset) (by small) (by small))
        ((Poly.le (f := fun i => n i + 1 + n i * (n i + 1)) (by small) nk).mono fun _ => law_readCoset) }⟩

omit [HasGenerator] in
/-- Running an attacker on an obfuscated program is an experiment on its table. -/
theorem experiment_obfuscate (hO : O.Hides) (fits : k ≪ size) {a b : Index → ℕ} {Y : Index → Type} [∀ i, Bits (Y i)]
    [∀ i, Data (Y i)] {A : ∀ i, Str (O.length (size i)) → Law (Y i)} (hA : Feasible A) :
    Experiment k fun i (t : Str (a i) → Str (b i)) => (O.obfuscate (size i) t).bind (A i) := fun {K} _ _ g hg =>
  Simulable.bind (μ := fun i key => O.obfuscate (size i) (g i key)) (hO.exists_feasible fits hg) (A := fun i _ => A i)
    (hA.comp (f := fun i (p : K i × Str (O.length (size i))) => p.2) (by small [hA.dom]))

/-- No attacker forges, in any class of attackers against which the assumptions hold. -/
theorem forges_alike (un : u ≪ n) (nk : n ≪ k) (fits : k ≪ size) (hO : O.Hides) (hP : P.Hides) (fast : Efficient G)
    (hG : Hidden n (fun i => law (G (k i))) fun _ => unif _) (polarizable : B.Polarizable) (hard : HardAt u B)
    {C : ∀ i, Keys (k i) → Gates (Fin (size i)) (Fin (size i)) (size i)}
    (computes : ∀* i, ∀ key, (C i key).run = widen (size i) (schemeTable P G (n i) (k i) key))
    {A : ∀ i, Forger O (n i) (size i)} (hA : Feasible A) : Alike (fun i => forges (C i) (A i)) fun _ => 0 := by
  obtain ⟨c, components⟩ := exists_components un nk hP fast hG polarizable hard
  -- The second program turns two signatures into two inputs.
  let read (i) (r : Str (O.length (size i))) : Table (nameLength (n i)) (n i + (n i + 1)) := O.run (size i) _ _ r
  let inputs (i) (r : Str (O.length (size i))) :=
    (A i r).map fun f => (backward (read i r) f.2.1.2, backward (read i r) f.2.2.2)
  have feasible : Feasible inputs := by
    have second : Small₂ ⊤ fun i r s => backward (read i r) s := by
      simp only [read]
      small [O.small_run size (a := fun i => nameLength (n i) + (n i + (n i + 1)))
        (b := fun i => nameLength (n i) + (n i + (n i + 1)) + (n i + (n i + 1) + 1)) (by small) (by small)]
    exact hA.map (by small)
  -- These are almost never two points of one coset, however the program is written as a circuit.
  have rare := components.no_collision (A := fun i t => (O.obfuscate (size i) t).bind (inputs i))
    (experiment_obfuscate hO fits feasible)
  simp only [Law.pr_bind] at rare
  let collides (i key r) := (inputs i r).pr fun x => difference (schemeTable P G (n i) (k i) key) x ≠ 0
  have real := Near.ex (s := k) (fun i => unif (Keys (k i)))
    (φ := fun i key => ((O.scheme (size i)).obf (C i key)).ex (collides i key))
    (ψ := fun i key => (O.obfuscate (size i) (schemeTable P G (n i) (k i) key)).ex (collides i key)) fun key => by
      have : Small₂ k fun i (key : Keys (k i)) s => schemeTable P G (n i) (k i) key s :=
        components.small_reference (key := fun _ key => key) (extra := fun _ _ _ => False) (by small) (by small)
      exact (hO.obfuscate fits (computes.mono fun i h => h (key i))).ex (φ := fun i => collides i (key i))
        (Estimable.pr (E := fun i _ x => difference (schemeTable P G (n i) (k i) (key i)) x ≠ 0) feasible
          (by small [hA.dom]))
  -- But after a forgery they are.
  refine (real.alike.trans rare).of_le_mul (.const 1) ?_
  have outputs : Poly n fun i => nameLength (n i) + (n i + (n i + 1)) + (n i + (n i + 1) + 1) := by small
  filter_upwards [computes, outputs.le (nk.trans fits)] with i computes room
  rw [Nat.cast_one, one_mul, sub_zero, sub_zero,
    abs_of_nonneg (a := forges _ _) (Law.ex_nonneg _ _ fun _ => Law.ex_nonneg _ _ fun _ => Law.pr_nonneg _ _)]
  refine le_trans (Law.ex_mono _ fun key => Law.ex_mono_support _ fun r mem => ?_) (le_abs_self _)
  simp only [collides]
  rw [← O.run_of_mem_support (computes key) (by omega) room mem]
  exact (A i r).pr_mono fun _ => Forgery.Valid.difference_ne_zero

end

/-- However the program is written as a circuit, no quantum circuit of size `T` forges with probability above `ε`. -/
def Unforgeable (M : QuantumModel) (O : PerfectObfuscator) {n k : ℕ} (size : ℕ)
    (program : Keys k → Table (nameLength n) (n + (n + 1))) (T : ℕ) (ε : ℝ) : Prop :=
  ∀ C (A : Forger O n size), (∀ key, Gates.run (C key) = widen size (program key)) → M.Runs A T → forges C A ≤ ε

/-- At all large enough sizes, quantum circuits of polynomial size forge with negligible probability. -/
theorem eventually_unforgeable {M : QuantumModel} (hO : O.SecureAgainst M) (hP : P.SecureAgainst M) (fast : Efficient G)
    (hG : Subexponentially fun k => M.Indist (law (G k)) (unif _)) (polarizable : B.Polarizable)
    (hard : M.HardInWorstCase B) : ∀ᶠ d in atTop, ∀ S : Sizes, S.Exceed d →
      Polynomially fun n => Unforgeable M O (S.size n) (schemeTable P G n (S.k n)) := by
  refine (polynomially_of_settings (fun _ n k size => Unforgeable M O size (schemeTable P G n k))
    (fun _ _ _ _ _ _ _ _ h le le' C A computes runs => (h C A computes (HasQCirc.mono runs le)).trans le') ?_).mono
    fun d h S exceeds => h S exceeds (fun n => n) ⟨1, by simp⟩
  intro _ u r n k size setting
  let _ := M.attackers
  have _ := M.hasGenerator ⟨G, fast, hG⟩
  have inhabited (i) : Nonempty (Law (Forgery (nameLength (n i)) (n i))) := ⟨.pure 0⟩
  refine (uniformly (X := fun i => (Keys (k i) → Gates (Fin (size i)) (Fin (size i)) (size i)) × Forger O (n i) _)
    (P := fun i p => (∀ key, (p.1 key).run = widen (size i) (schemeTable P G (n i) (k i) key)) ∧ M.Runs p.2 (T i))
    (Q := fun i p => forges p.1 p.2 ≤ 1 / T i) fun p hp => ?_).mono fun i h C A e runs => h (C, A) ⟨e, runs⟩
  have hT : Poly ⊤ T := .scale le_rfl
  have rare := forges_alike (setting.ur.trans_le setting.rn) setting.nk setting.fits (M.obfuscator_hides hO)
    (M.permutations_hide hP) fast (M.generator_hidden hG setting.nk (.of_forall fun _ => le_rfl)) polarizable
    (M.hardAt hard setting.polynomial) (hp.mono fun _ h => h.1) (A := fun i => (p i).2)
    ⟨(O.small_run size (.const 0) (.const 0)).dom.left, by small, T, hT, hp.mono fun _ h => h.2⟩
  filter_upwards [rare.bound T hT, two_le_T] with i h two
  rw [le_div_iff₀' (Nat.cast_pos.2 (by omega))]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans (by simpa using h)

end LossyFunctions.OneShot
