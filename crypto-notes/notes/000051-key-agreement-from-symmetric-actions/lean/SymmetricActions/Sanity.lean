import SymmetricActions.Agreement.Exponents
import SymmetricActions.Quantum.Subroutines
import Shared.Cryptography.PublicKey.Guessing
import Shared.Cryptography.Definitions.KeyAgreement

/-! # Tests of the definitions

There are quantum models, and efficient actions with samplers. Hardness can fail, but guessing does not refute it, and
`HardObjects` shows that it can hold. Security fails when the key can be read off the messages, and holds for parties who agree
on nothing. Key agreement as defined here gives key agreement as the shared library defines it, in which Alice's key looks
uniform to classical circuits. -/

noncomputable section
namespace SymmetricActions
open Equiv Filter Complexity Cryptography Shared.Quantum
open scoped SymmetricActions.Quantum

/-! ## Models and actions -/

/-- The usual gates, with quantum advice. -/
def standardModel : QuantumModel := ⟨standardGates, isGateSet_standardGates, .quantum⟩

/-- Relabeling the vertices of a graph that is written as its adjacency matrix. -/
def relabelGraph {n : ℕ} (g : Perm (Fin n)) (x : Str (n * n)) : Str (n * n) := fun i =>
  x (finProdFinEquiv (g⁻¹ (finProdFinEquiv.symm i).1, g⁻¹ (finProdFinEquiv.symm i).2))

def graphs : Action where
  length n := n * n
  IsObject _ _ := True
  relabel _ :=
    { smul g x := ⟨relabelGraph g x.1, trivial⟩
      one_smul x := Subtype.ext (funext fun i => congrArg x.1 (finProdFinEquiv.apply_symm_apply i))
      mul_smul g h x := Subtype.ext <| funext fun i => show relabelGraph (g * h) x.1 i = relabelGraph g (relabelGraph h x.1) i by
        simp only [relabelGraph, symm_apply_apply, mul_inv_rev, Perm.mul_apply] }

theorem graphs_efficient : graphs.IsEfficient :=
  ⟨⟨2, fun n => (sq n).ge.trans (Nat.le_add_right ..)⟩,
    show Efficient fun n (p : Perm (Fin n) × {_x : Str (n * n) // True}) => relabelGraph p.1 p.2.1 from
      efficient_iff.2 (by unfold relabelGraph; ptime)⟩

theorem graphs_samplable : Samplable fun n => law (α := graphs.Object n) fun x : Str (n * n) => ⟨x, trivial⟩ :=
  samplable_iff.2 (.law (.cube (n := fun n => n * n) (by ptime)) PTime.var)

variable {A : Action} {Q : QuantumModel} {n : ℕ}

/-! ## Hardness -/

/-- A completely symmetric object is not hard. -/
theorem not_hard_of_symmetric {x : A.Object n} (h : ∀ g : Perm (Fin n), g • x = x) : ¬Hard Q x (100 * len (Perm (Fin n))) :=
  fun hard => hard ⟨fun _ => .pure 1,
    (QuantumModel.Computes.of_hasCirc (IsProj.hasCirc (s := 0) (f := fun _ => 1) (by fun_prop))).mono (by simp),
    fun g => by simp only [success, Law.pr, Law.pure, h, ite_true]; norm_num⟩

/-- On any other object, a solver that does not look at its input falls short of 2/3 on some pair. -/
theorem guessing_fails {x : A.Object n} {g : Perm (Fin n)} (moves : g • x ≠ x) (guess : Law (Perm (Fin n))) :
    ¬∀ g : Perm (Fin n), 2 / 3 ≤ success (fun _ => guess) x (g • x) := fun h => by
  have apart := guess.pr_mono fun k (eq : k • x = g • x) (eq' : k • x = (1 : Perm (Fin n)) • x) =>
    moves (by rw [← eq, eq', one_smul])
  linarith [h 1, h g, show success (fun _ => guess) x (g • x) ≤ 1 - success (fun _ => guess) x ((1 : Perm (Fin n)) • x) from
    apart.trans_eq (guess.pr_not _)]

/-- Reading any string as a permutation costs polynomially many gates, so a circuit whose output need not be a permutation gives
a solver that succeeds as often. -/
theorem exists_solver : ∃ c : ℕ, ∀ (A : Action) (Q : QuantumModel) (n : ℕ) (S : ℝ)
    (run : A.Object n × A.Object n → Law (Idx (Perm (Fin n)) → Bool)), Q.Computes run S →
    ∃ solver : Solver A n, Q.Computes solver (S + (n ^ c + c : ℕ)) ∧
      ∀ x x', ((run (x, x')).pr fun z => ∃ h : Perm (Fin n), z = toBools h ∧ h • x = x') ≤ success solver x x' := by
  obtain ⟨T, hT, sub⟩ := Quantum.exists_subroutines graphs_efficient (p := fun _ => 0) (.const 0)
  obtain ⟨c, le⟩ := polyBounded_of_pbound ((PBound.const 13).mul hT)
  refine ⟨c, fun A Q n S run ⟨s, size, circuit⟩ => ?_⟩
  obtain ⟨decode, hdecode, decodes⟩ := (sub n).decode
  refine ⟨fun q => (run q).map decode, ⟨_, ?_, circuit.map Q.isGateSet.contains hdecode⟩, fun x x' => Law.pr_mono _ ?_⟩
  · have := (sub n).acts.short
    have : 13 * T n ≤ n ^ c + c := le n
    have : len (Idx (Perm (Fin n)) → Bool) = len (Perm (Fin n)) := by simp [card_idx]
    have : 9 * T n + 2 * len (Idx (Perm (Fin n)) → Bool) + 2 * len (Perm (Fin n)) ≤ n ^ c + c := by omega
    have := Nat.cast_le (α := ℝ).2 this
    push_cast at this ⊢
    linarith
  · rintro _ ⟨h, rfl, solved⟩
    rwa [decodes]

/-- A sampler of one completely symmetric object is not weakly one-way. -/
theorem not_weaklyOneWay_of_symmetric {x : A.Object n} (h : ∀ g : Perm (Fin n), g • x = x) {p : ℝ} (pos : 0 < p) :
    ¬WeaklyOneWay Q (.pure x) (100 * len (Perm (Fin n))) p := fun oneWay => by
  have := oneWay (fun _ => .pure 1)
    ((QuantumModel.Computes.of_hasCirc (IsProj.hasCirc (s := 0) (f := fun _ => 1) (by fun_prop))).mono (by simp))
  simp [success, h] at this
  linarith

/-! ## Security -/

/-- Every circuit with one output qubit is an eavesdropper of its size. -/
theorem exists_computes {X : Type} [Bits X] [Fintype (Idx X)] [DecidableEq (Idx X)] (C : CircuitAlgorithm Q.gates (Idx X) Unit)
    {σ : Ket (Fin C.ancillas → Bool)} (allowed : Q.advice.Allows σ) :
    ∃ eve : X → Law F2, Q.Computes eve C.size ∧ ∀ x, (eve x).mass 1 = C.probWithAdvice σ (toBools x) (· () = true) := by
  have permits := Advice.allows_iff.1 allowed
  have read : ∀ z : Unit → Bool, toBools (if z () then 1 else 0 : F2) = z := fun z => funext fun _ => by
    show decide ((if z () then 1 else 0 : F2) = 1) = z ()
    cases z () <;> decide
  refine ⟨fun x => (C.lawWithAdvice Q.isGateSet.isUnitary permits.1 (toBools x)).map fun z => if z () then 1 else 0,
    ⟨_, le_rfl, hasQCirc_iff.2 ⟨_, C.hasQCircuit_lawWithAdvice Q.isGateSet.isUnitary permits, fun x => ?_⟩⟩, fun x => ?_⟩
  · rw [Law.map_map]
    exact (congrArg (C.lawWithAdvice _ permits.1 (toBools x)).map (funext read)).symm
  · rw [Law.mass_map, ← C.pr_lawWithAdvice Q.isGateSet.isUnitary permits.1]
    exact Law.pr_congr _ fun z => by simp

/-- Parties who send nothing and output their own coins. -/
def silent : Parties Unit Unit where
  coins := 1
  messages := 0
  sayA _ _ _ := ()
  sayB _ _ _ := ()
  keyA _ r _ := r 0
  keyB _ r _ := r 0

/-- They are secure against circuits of every size, and they disagree half the time. -/
theorem silent_secure (S : ℝ) {ε : ℝ} (pos : 0 < ε) : silent.Secure Q () S ε ∧ (silent.on ()).error = 1 / 2 := by
  have coin (φ : F2 → ℝ) : ((unif (Str 1)).ex fun r => φ (r 0)) = (φ 0 + φ 1) / 2 :=
    (ex_unif_comp (law_apply (K := fun _ : Fin 1 => F2) 0) φ).trans (ex_unif_F2 φ)
  have half (μ : Law F2) : ((unif (Str 1)).ex fun r => μ.mass (r 0)) = 1 / 2 :=
    (coin μ.mass).trans (congrArg (· / 2) ((Fin.sum_univ_two μ.mass).symm.trans μ.sum_mass))
  refine ⟨fun eve _ => lt_of_eq_of_lt (sub_eq_zero.2 ?_) pos, ?_⟩
  · exact ((unif _).ex_congr fun a => ((unif _).ex_congr fun b => by rw [Subsingleton.elim ((silent.on ()).view a b) default]; rfl).trans
      (half (eve default))).trans (Law.ex_const ..)
  · refine ((unif (Str 1)).ex_congr fun a => ((unif (Str 1)).pr_not fun b => a 0 = b 0)).trans ?_
    have agree (a : Str 1) : ((unif (Str 1)).pr fun b => a 0 = b 0) = 1 / 2 := half (.pure (a 0))
    simp only [agree, Law.ex_const]
    norm_num

/-- Against secure parties, no small classical circuit finds Bob's key from the messages much more than half the time. In
particular, the key is neither constant nor sent. -/
theorem Parties.Secure.classical {X M : Type} [Bits X] [Bits M] {P : Parties X M} {x : X} {S ε : ℝ} (h : P.Secure Q x S ε)
    {guess : (Fin P.messages → M) → F2} {s : ℕ} (small : HasCirc guess s) (le : 100 * (s + 1) ≤ S) :
    ((P.on x).outcome.pr fun o => guess o.1 = o.2.2) < 1 / 2 + ε :=
  sub_lt_iff_lt_add'.1 (h (fun v => .pure (guess v.2))
    ((QuantumModel.Computes.of_hasCirc (small.comp_proj (f := Prod.snd) (by fun_prop))).mono (by simpa using le)))

/-- The conclusion of `UsualKeyAgreement` implies that key agreement exists in the sense of the shared library. -/
theorem keyAgreementExists {m : ℕ → ℕ} {P : ∀ n, Parties Unit (Str (m n))} (time : Parties.RunInPolyTime P)
    (secure : Polynomially fun n S ε => ((P n).on ()).error ≤ ε ∧ (P n).Secure Q () S ε) : KeyAgreementExists Polynomially := by
  have format := time.format.ptime .self (.const 1)
  have input : PTime (ext enc fun n => Str (P n).coins × List (Str (m n))) fun p =>
    (⟨p.1, (), p.2⟩ : Σ n, Unit × Str (P n).coins × List (Str (m n))) := PTree.self.fst.node ((PTree.const .nil).node PTree.self.snd)
  have moves := time.moves.ptime input (.const 1)
  have string {α : Type} {e : α → Tree} {k : α → ℕ} {s : ∀ a, Str (k a)} (h : PTime e fun a => List.ofFn (s a)) : PTime e s :=
    have : PTime e k := h.length.congr (by simp)
    PTime.congr (f := fun a (i : Fin (k a)) => (List.ofFn (s a)).getD i 0) (by ptime) fun _ => funext (by simp)
  have coins := samplable_iff.2 (PSample.unif (.cube format.fst))
  refine ⟨fun n => (P n).messages, _, _, m, fun n => (P n).on (), ⟨coins, coins, format.snd.fst.polyTime, ?_,
    efficient_iff.2 (string moves.fst), efficient_iff.2 (string moves.snd.fst), efficient_iff.2 moves.snd.snd.fst,
    efficient_iff.2 moves.snd.snd.snd⟩, fun _ => le_rfl, fun c => ?_⟩
  · obtain ⟨b, hb, short⟩ := (PSpace.cube format.snd.snd).bounded
    obtain ⟨c, le⟩ := polyBounded_of_pbound hb
    exact ⟨c, fun n s => (codeLength_eq s).trans_le ((short n s).trans (le n))⟩
  filter_upwards [secure (c + 1), eventually_ge_atTop 300] with n ⟨error, secure⟩ large
  have one : (1 : ℝ) ≤ (n ^ c : ℕ) := by exact_mod_cast Nat.pow_pos (by omega)
  have more : 300 * ((n ^ c : ℕ) : ℝ) ≤ (n ^ (c + 1) : ℕ) := by exact_mod_cast pow_succ' n c ▸ Nat.mul_le_mul_right _ large
  have less := (one_div_le_one_div_of_le (by linarith) more).trans_eq (by rw [mul_comm, ← div_div])
  have : (0 : ℝ) ≤ 1 / (n ^ c : ℕ) := by positivity
  refine ⟨by linarith, Unpredictable.looks_uniform fun guess small => ?_⟩
  have bob := secure.classical small (by rw [Nat.cast_succ]; linarith)
  have alice := (((P n).on ()).outcome.pr_mono fun o (h : guess o.1 = o.2.1) =>
    (em (o.2.1 = o.2.2)).imp_left h.trans).trans (Law.pr_or_le ..)
  exact alice.trans ((add_le_add bob.le error).trans (by linarith))

/-! ## Two halves -/

/-- A shuffle hides its own members perfectly. -/
theorem hides_of_mem {U : Subgroup (Perm (Fin n))} {α : Perm (Fin n)} (mem : α ∈ U) (x : A.Object n) (S : ℕ) : Hides U α x S 0 :=
  .of_eq ((law_equiv (Equiv.mulRight (⟨α, mem⟩ : U)) fun u : U => u.1 • x).symm.trans (law_congr fun u => mul_smul u.1 α x))

/-- Without a shuffle, one bit of the object shows a relabeling that changes it. -/
theorem not_hides_bot {α : Perm (Fin n)} {x : A.Object n} (moves : α • x ≠ x) {ε : ℝ} (lt : ε < 1) : ¬Hides ⊥ α x 0 ε := fun h => by
  obtain ⟨i, ne⟩ := Function.ne_iff.1 (mt Subtype.ext moves)
  have close := h.accept (D := fun y => y.1 i) (IsProj.bit (f := fun y : A.Object n => y) i .id).hasCirc (x.1 i)
  have one (u : (⊥ : Subgroup (Perm (Fin n)))) : u.1 = 1 := u.2
  simp [one, Law.pr, ne] at close
  linarith

/-- The other hypotheses of `TwoHalves` hold for the rotations of Section 4.1 and a graph with one loop, at the shared point. -/
theorem twoHalves_example : ∃ (x : graphs.Object 9) (U V : Subgroup (Perm (Fin 9))) (α β : Perm (Fin 9)), U ≠ ⊥ ∧ V ≠ ⊥ ∧
    (∀ g : Perm (Fin 9), HasCirc (fun y : graphs.Object 9 => g • y) 0) ∧
    (∀ u ∈ U, ∀ v ∈ V, Commute u v ∧ Commute u β ∧ Commute α v) ∧ α • β • x ≠ β • α • x := by
  refine ⟨⟨fun i : Fin (9 * 9) => if i = finProdFinEquiv (2, 2) then 1 else 0, trivial⟩, .zpowers (swap 5 6), .zpowers (swap 7 8),
    swap 0 2 * swap 0 1, swap 2 4 * swap 2 3, by simp, by simp, fun g => IsProj.hasCirc fun i => .inl ⟨_, rfl⟩, ?_,
    fun h => absurd (congrFun (congrArg Subtype.val h) (finProdFinEquiv (3, 3))) (by decide)⟩
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
  refine ⟨.zpow_zpow ?_ .., .zpow_left ?_ _, .zpow_right ?_ _⟩ <;> exact (commute_iff_eq ..).2 (by decide)

/-! ## The steps -/

/-- The restrictions of the elements of a group are local symmetries, so `Sortable` speaks about something. -/
def LocalSymmetries.ofSubgroup (K : Subgroup (Perm (Fin n))) (k : ℕ) : LocalSymmetries (Fin n) k where
  Holds F σ := F.card ≤ k ∧ ∃ g ∈ K, ∀ p ∈ F, g p = σ p
  card_le h := h.1
  one h := ⟨h, 1, K.one_mem, fun _ _ => rfl⟩
  restrict := fun ⟨le, g, mem, eq⟩ sub same =>
    ⟨(Finset.card_le_card sub).trans le, g, mem, fun p hp => (eq p (sub hp)).trans (same p hp).symm⟩
  inv := fun ⟨le, g, mem, eq⟩ => ⟨Finset.card_image_le.trans le, g⁻¹, K.inv_mem mem, Finset.forall_mem_image.2 fun p hp => by
    simp [Equiv.symm_apply_eq, eq p hp]⟩
  mul := fun ⟨le, g, mem, eq⟩ ⟨_, g', mem', eq'⟩ => ⟨le, g' * g, K.mul_mem mem' mem, fun p hp => by
    rw [Perm.mul_apply, Perm.mul_apply, eq p hp, eq' _ (Finset.mem_image_of_mem _ hp)]⟩
  extend := fun ⟨_, g, mem, eq⟩ lt => ⟨g, eq, fun _ => ⟨(Finset.card_insert_le ..).trans lt, g, mem, fun _ _ => rfl⟩⟩

/-- Their classes are the orbits. -/
theorem LocalSymmetries.mem_classOf_ofSubgroup {K : Subgroup (Perm (Fin n))} {k : ℕ} (pos : 1 ≤ k) {p q : Fin n} :
    q ∈ (ofSubgroup K k).classOf p ↔ ∃ g ∈ K, g p = q := by
  classical
  refine Finset.mem_filter.trans ⟨fun ⟨_, _, ⟨_, g, mem, eq⟩, eq'⟩ => ⟨g, mem, (eq p (Finset.mem_singleton_self p)).trans eq'⟩,
    fun ⟨g, mem, eq⟩ => ⟨Finset.mem_univ q, g, ⟨pos, g, mem, fun _ _ => rfl⟩, eq⟩⟩

end SymmetricActions
