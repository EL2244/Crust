import Vrf.Transparency.Cipher.Main.Page
import Vrf.Transparency.Cipher.Proof.Layouts
import Vrf.Transparency.Quantum.Witness.Audit
import Vrf.Transparency.Quantum.Witness.Privacy
import Vrf.Qrom.Witness.Counted
/-! # Pins and controls for the headline claims -/
set_option linter.unusedSimpArgs false
noncomputable section
namespace Vrf.Transparency.Post.Pins
open Classical Common Fintype Vrf.Nizk Vrf.Vole Vrf.Core Vrf.Qrom Transparency.Lists Toy Labelling
attribute [-simp] Threshold.Witness.Pg.pure_eq Threshold.Witness.call_bind Threshold.Witness.sample_bind

/-- Pin: the system, the simulator, the oracles, the store and both errors of each form. -/
theorem rows {F : Vole.Whole} {Key Pub U Y S I : Type} [Fintype I] {C : Keys F.G.K Key Pub U Y} {rel : S → Key × Key → Prop}
    (J : I → Job C rel) (e : C.Exact (F.dm + 1)) (r q d h n : ℕ) :
    (let Ψ := (Form.digests (J := J)).suite e r; let W := Core.work q d (h + 2 * (90752 + 2 * r : ℕ))
      Ψ.Γ = directory F e J ∧ Ψ.T = digestTester F e J ∧ Ψ.E₀ = .random (directoryLaw F e J) ∧ Ψ.keep = false ∧
      Ψ.sound q d h = card I * (W / 2 ^ 129 + Select.chainBound W (3 / 2 ^ 128) (2 ^ 256) (r + 4)) ∧
      Ψ.hide q d h n = card I * (hideErr F.faker.stuck (Core.work q d h) n + chained (r + 3) (2 ^ 256) (Core.work q d h) n)) ∧
    (∀ w, let Ψ := (Form.running (J := J) w).suite e r
      Ψ.Γ = Post.running F e J w ∧ Ψ.T = runningTester F e J w ∧ Ψ.E₀ = .random (runningLaw F e J w) ∧ Ψ.keep = false ∧
      Ψ.sound q d h = card I * (3 * Core.work q d (h + 2 * (90752 + 2 * r : ℕ)) / 2 ^ 128) ∧
      Ψ.hide q d h n = card I * hideErr F.faker.stuck (Core.work q d h) n) ∧
    (∀ K a x y, let Ψ := (Form.trees (J := J) K a x y).suite e r; let A i := (a i).part e; let k : ℕ := 256 * (90752 + 2 * r)
      Ψ.Γ = Part.system A ∧ Ψ.T = Part.tester A ∧ Ψ.E₀ = Part.env A (cipher F) ∧ Ψ.keep = true ∧
      Ψ.sound q d h = card I * (3 * Core.work q d (h + 2 * k) / 2 ^ 128) ∧
      Ψ.hide q d h n = card I * cipherErr F.faker.stuck (Core.work q d (h + n * k)) n) ∧
    ∀ K a x y, let Ψ := (Form.numbered (J := J) K a x y).suite e r; let A i := (a i).part e; let k : ℕ := 256 * (90752 + 2 * r)
      Ψ.Γ = unnumbered (Part.system A) ∧ Ψ.T = (Part.tester A).unnumbered ∧ Ψ.E₀ = Part.env A (cipher F) ∧ Ψ.keep = false ∧
      Ψ.sound q d h = card I * (3 * Core.work q d (h + 2 * k) / 2 ^ 128) ∧
      Ψ.hide q d h n = card I * cipherErr F.faker.stuck (Core.work q d (h + n * k)) n + n ^ 2 / 2 ^ 128 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
/-- Witness: each directory has all four forms at the page's sizes, the running one for strings that are long enough. -/
theorem forms (S X : Type) [Fintype S] [Nonempty S] (long) (P : Block.Padding X Nets.Block) (c : ℕ) (hc : 0 < c) (o o') :
    let all4 {F : ℕ → Vole.Whole} {Key Pub U Y S I : Type} {C : (b : ℕ) → Keys (F b).G.K Key Pub U Y} {rel : S → Key × Key → Prop}
      (J : (b : ℕ) → I → Job (C b) rel) := ∃ b ≥ 256, ∀ x ∈ [(true, false, false), (false, false, false), (false, true, true), (false, true, false)],
        ∃ φ : Form (F b) (J b), (φ.chained, φ.ciphered, φ.stores) = x
    all4 (F := asconSet c) (fun _ => (asconRotation _ S long).jobs (ν := 18) o 3) ∧ all4 (F := aesSet c) (fun _ => (aesRotate _ S P).jobs (ν := 18) o 3) ∧
    all4 (F := asconSet c) fun _ => anchoredJobs _ S long (ν := 18) (ν' := 16) o o' 3 := by
  have key {dm g cap} {Key Pub U Y S I : Type} [Fintype I] {C : Keys (padded dm g cap c 1).G.K Key Pub U Y} {rel : S → Key × Key → Prop}
      (J : I → Job C rel) (e : C.Exact (dm + 1)) (fin : ∀ i, Finite (J i).A.St) (lay : ∀ b, card (aesBlocks dm g cap c 1 b).B = 2 ^ 96 ∧
        ∀ i, ∃ a : Laid (aesBlocks dm g cap c 1 b) (J i), a.blocks = 256) :
      ∃ b ≥ 256, ∀ x ∈ [(true, false, false), (false, false, false), (false, true, true), (false, true, false)],
        ∃ φ : Form (covering (padded dm g cap c 1) b) J, (φ.chained, φ.ciphered, φ.stores) = x := by
    obtain ⟨b₀, w⟩ := written _ _ _ _ _ _ _ C rel J fin
    refine ⟨max b₀ 256, le_max_right .., ?_⟩
    choose a ha using (lay (max b₀ 256)).2
    choose a' ha' using fun i => (numberedTrees (covering (padded dm g cap c 1) (max b₀ 256)) _ _ _ _ _ _ _ C e rel J).1 i (a i)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨.digests, rfl⟩, ⟨.running (w _ (le_max_left ..)).some, rfl⟩, ⟨.trees _ a (lay _).1 fun i => (ha i).le, rfl⟩,
      .numbered _ a' (lay _).1 fun i => ((ha' i).trans (ha i)).le, rfl⟩
  have l b := laidOut S X long P c 1 b 18 16 3 o o' hc (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f₁, f₂, f₃⟩ := jobsFinite (padded 8 9 106 c 1).G.K S X long P 18 16 3 o o'
  exact ⟨key _ (asconExact ..).1 f₁ fun b => ⟨((l b).1 ..).1, (l b).2.1⟩, key _ (Aes.exact ..) f₂ fun b => ⟨((l b).1 ..).1, (l b).2.2.1⟩,
    key _ (asconExact ..).1 f₃ fun b => ⟨((l b).1 ..).1, (l b).2.2.2⟩⟩
/-- Pin: degrees, bits of work, seeds, counters and salts of the two sets, and the terms of the errors. -/
theorem sets (c b : ℕ) : let f (F : Vole.Whole) := (F.dm + 1, F.z.num, F.z.den, F.cap, F.z.counters, F.G.τ, F.z.covers)
    f (asconSet c b) = (9, 1, 2 ^ 9, 106, c, 11, true) ∧ f (aesSet c b) = (15, 1, 2 ^ 10, 109, c, 11, true) ∧
    (asconSet c b).z.Sent = Bits (Fin 128) ∧ (aesSet c b).z.D = Bits (Fin b) ∧
    hideErr 1 (2 ^ 128) 1 = 3 + 8 / 2 ^ 64 + 1 / 2 ^ 127 + 1 / 2 ^ 230 ∧
    cipherErr 1 0 2 = 4 + 2 / 2 ^ 100 + 8 / 2 ^ 194 + 1 / 2 ^ 230 ∧ 2 < cipherErr 0 (2 ^ 128) 0 := by
  have a : √(2 ^ 128 : ℝ) = 2 ^ 64 := by rw [show (2 : ℝ) ^ 128 = (2 ^ 64) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  refine ⟨rfl, rfl, rfl, rfl, by rw [hideErr, a]; norm_num, by rw [cipherErr]; norm_num, ?_⟩
  have : 2 < √(4.001 * 2 ^ 128 / 2 ^ 128 : ℝ) := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [cipherErr, a]; generalize √(4.001 * 2 ^ 128 / 2 ^ 128 : ℝ) = x at *; norm_num; linarith

/-! ## One query in superposition -/
/-- Deutsch's algorithm, as a test that two bits differ. -/
def differ : Prog (Fin 2) (fun _ => ZMod 2) Prop := (· = 1) <$> Quantum.Wit.deutsch.shadow ()
theorem differ_needs {Q : Type} {A : Q → Type} (up : (x : Fin 2) → Prog Q A (ZMod 2)) (down : (x : Q) → Prog (Fin 2) (fun _ => ZMod 2) (A x))
    (a o : Q → Bool) (hu : ∀ x, Reads a o (up x) 1) (hd : ∀ x, Reads all all (down x) (if o x then 1 else 0))
    (e : ∀ x, (up x).via down = call x) : Counted a o 1 1 1 0 (differ.via up) ∧ ∀ q, ¬ Counted a o 1 q 0 1 (differ.via up) := by
  obtain ⟨one, sum, half⟩ := Witness.oneQuery
  refine ⟨((Qrom.counting.2.1 _ _ _ differ all all).2 1 1 1 0 (one.map _)).2.2.2 _ _ up a o 1 hu, fun q c => ?_⟩
  have := half _ _ _ ((((Qrom.counting.2.1 _ _ _ _ a o).2 1 q 0 1 c).2.2.2 _ _ down all all 1 hd).map fun p => if p then (1 : ZMod 2) else 0)
  rw [via_via, show (fun x => (up x).via down) = call from funext e, via_self, differ, Functor.map_map] at this
  rw [show Quantum.Wit.sums _ = 1 from (congrArg _ ((congrArg (· <$> _) (funext fun x => by
    by_cases h : x = 1
    · rw [if_pos h, h]; rfl
    · rw [if_neg h]; revert x; decide)).trans (id_map _))).trans sum] at this
  exact absurd (congrArg ENNReal.toReal this) (by norm_num)
/-- Witness and pin: one query in superposition to the oracles of the proofs meets the budgets of both privacy games. It learns
the sum of two bits, so it is not in the budget with no round and one classical query. -/
theorem quantum : 
    (let A : Attacker (fun _ : Empty => Unit) Bool Bool Bool Bool Bool (fun _ : Fin 2 => ZMod 2) Bool 2 :=
      differ.via fun z => call (Call.pass (.inr z));
    Queries Sum.isRight 1 1 0 A ∧ ∀ q, ¬ Queries Sum.isRight q 0 1 A) ∧
    let A : Anchored.Attacker Bool F8 Bool F8 F8 Unit Unit Unit (fun _ : Fin 2 => ZMod 2) 2 :=
      differ.via fun z => call (Anchored.Call.pass (.inr z))
    Asks Sum.isRight 1 1 0 A ∧ ∀ q, ¬ Asks Sum.isRight q 0 1 A := by
  constructor
  · refine differ_needs _ (fun
      | .pass (.inr z) => call z | .pass (.inl (.inr _)) => pure true | .insert _ | .challenge .. | .lookup _ | .rotate | .steal _ => pure none)
      _ _ (fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩) (fun x => ?_) fun _ => rfl
    rcases x with ((x | _) | _) | _ | _ | _ | _ | _
    exacts [x.elim, trivial, ⟨rfl, le_rfl, fun _ => trivial⟩, trivial, trivial, trivial, trivial, trivial]
  · refine differ_needs _ (fun
      | .pass (.inr z) => call z | .pass (.inl (.inr _)) => pure (.inl 0) | .pass (.inl (.inl (.inl (.inl _)))) => pure 0
      | .pass (.inl (.inl (.inl (.inr _)))) => pure (1, 0) | .pass (.inl (.inl (.inr (.inl _)))) => pure 0
      | .pass (.inl (.inl (.inr (.inr _)))) => pure (0, ()) | .put .. | .audit _ | .lookup _ | .rotate _ | .steal _ => pure none)
      _ _ (fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩) (fun x => ?_) fun _ => rfl
    rcases x with ((((_ | _) | _ | _) | _) | _) | _ | _ | _ | _ | _
    all_goals first | trivial | exact ⟨rfl, le_rfl, fun _ => trivial⟩
/-- Pin: the budgets are counts on the calls that pass to oracles, and a front counts keys, labels and proofs apart. -/
theorem budgets {G X U Y Key Pub Z P S α : Type} {R : G → Type} {V : Z → Type} {N : ℕ} (o : (G ⊕ X) ⊕ Z → Bool) (q d h a m n : ℕ) :
    (∀ A : Attacker R X U Y Key Pub V P N, Queries o q d h A ↔ Counted (fun | .pass _ => true | _ => false)
      (fun | .pass c => o c | _ => false) 1 q d h A) ∧
    ∀ F : Front R X U Y Key Pub V P S N α, Fronts o q d h a m n F ↔ Counted onPass (onMark o) 1 q d h F ∧ Law.Calls onPub F a ∧
      Law.Calls onLabel F m ∧ Law.Calls onProve F n :=
  ⟨fun _ => by rw [Queries]; congr! 2, fun _ => ⟨fun x => ⟨x.1, x.2, x.3, x.4⟩, fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩⟩⟩

/-! ## Broken suites -/
/-- Control: a verifier that accepts everything fails the audit at each error below 1. -/
theorem lax_fails (T keep hide) (ε : ℕ → ℕ → ℕ → ℝ) (h : ε 0 0 0 < 1) :
    ¬ Suite.Audits Agreement.Small.L ⟨_, _, _, _, Small.lax _, T, .closed, keep, ε, hide⟩ := fun a => by
  obtain ⟨x, -, y, z⟩ := Small.false_statement (Core.beside .closed .closed) (.direct (Agreement.Small.pub (true, 0)) [], 0, 0)
  have := (a 0 0 0).1 _ _ _ _ _ .closed Agreement.Small.pub Agreement.Small.T _ (Core.Proof.whole_fixed _)
    ((Counted.classical (p := pure (Small.twoLabels (false, 1) 3 4 1 1)) (h := 0) trivial).mono zero_le_one le_rfl le_rfl le_rfl)
  dsimp only at this
  erw [x, y, z] at this
  linarith
/-- The attacker reads the new key from the proof of a rotation, and ignores the public key. -/
abbrev leaky (hide : ℕ → ℕ → ℕ → ℕ → ℝ) : Suite Small.shown.rel :=
  ⟨_, _, _, _, Witness.sending (Toy.mute _ fun _ : Empty => Unit) (·.2), Small.fixed _ _ _, .random fun _ => .pure (), false, fun _ _ _ => 0, hide⟩
set_option maxHeartbeats 2000000 in
/-- Control: a prover that sends the new key fails privacy at each error below 1/2. Keys are single, and no generation is told apart. -/
theorem leaky_fails (ε : ℕ → ℕ → ℕ → ℕ → ℝ) (h : ε 0 0 0 1 < 1 / 2) :
    ¬ (leaky ε).Private Small.shown .closed PMF.pure (fresh Small.shown Small.W) := fun a => by
  have x := a 2 0 0 0 1 (fun l => [l]) readProof (by simp) ((Counted.classical (by
      simp [readProof, Law.Calls, call, bind, Prog.bind, pure])).mono zero_le_one le_rfl le_rfl le_rfl) fun b => by
    cases b <;> simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Transparency.run, readProof, Transparency.front] <;>
      simp [Law.Calls, call, bind, Prog.bind, pure, onProve, Transparency.front, Functor.map]
  have one : Small.W.Pr (Small.shown.real (leaky ε).Γ (Prod.fst <$> run (fun l => [l]) true readProof)) -
      Small.W.Pr (Small.shown.real (leaky ε).Γ (Prod.fst <$> run (fun l => [l]) false readProof)) = 1 := by
    (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Small.pr_val', Transparency.run, Transparency.front, Labelling.real, realBack, Labelling.key, Labelling.keyless, Labelling.draw,
      lab, Toy.mute, Witness.sending, left_sample, Function.update, readProof, Small.shown]; try simp [bind, Prog.bind, call, sample, pure, Toy.val_ret, Toy.val_ask, Toy.val_draw, Toy.ans])
  have zero (b two) (t : Fin 2) : fresh Small.shown Small.W t (teller Small.shown (leaky ε).T two t
      ((fun r => r.1 ∧ (two → r.2 = some t)) <$> run (fun l => [l]) b readProof)) = 0 := by
    cases two <;> cases b <;> fin_cases t <;> (simp [-bind_pure_comp, -map_pure, map_eq_pure_bind, Small.pr_val', Transparency.run, Transparency.front, Labelling.real, realBack,
      Labelling.key, Labelling.keyless, Labelling.draw, lab, Toy.mute, Witness.sending, left_sample, Function.update, readProof, Post.fresh, realGen, idealGen, Post.teller,
      Post.back, source, Small.fixed, Small.shown]; try simp [bind, Prog.bind, call, sample, pure, Toy.val_ret, Toy.val_ask, Toy.val_draw, Toy.ans])
  have lone := Small.shown_holds.2.2.2.1
  change |Small.W.Pr (Labelling.real _ _ (Prod.fst <$> run _ false _)) - Small.W.Pr (Labelling.real _ _ (Prod.fst <$> run _ true _))| ≤ 2 * ε 0 0 0 1 +
    2 * ∑ j : Fin 2, lonely _ Small.W j + ∑ b, ∑ two, ∑ t : Fin 2, |fresh _ Small.W t (teller _ _ two t (_ <$> run _ b _))| at x
  simp only [zero, lone, abs_zero, Finset.sum_const_zero] at x
  rw [abs_sub_comm, one] at x
  norm_num at x; linarith
end Vrf.Transparency.Post.Pins
