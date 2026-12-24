import QuantumSponge.Circuit.Respond
import QuantumSponge.Circuit.Rates

/-! # The simulator's time (Proposition 8.2 and Appendix B)

A call fetches the value of the path found, answers, and fetches the value again to erase it. Each of the three steps takes one
record out of the memory, acts on it with one hash query, and puts it back. -/

noncomputable section
namespace QuantumSponge.Circuit
open Complexity Matrix Shared.Quantum Function

section
variable [Family]

/-- The query and the memory between two calls, on qubits. -/
def outerCode (n : Parameters → ℕ) (p : Parameters) (x : (p.Point × p.State) × p.scheme.Memory (n p)) :
    PermutationQubits (p.r + p.c) ⊕ p.Qubits (n p) → Bool := Sum.elim (permutationCode x.1) (memoryCode (n p) x.2.val)

variable (n : Parameters → ℕ) [Stage n]

theorem short_outerCode : Short fun p : Parameters => PermutationQubits (p.r + p.c) ⊕ p.Qubits (n p) → Bool :=
  ⟨((((narrow_state.add (narrow_const 1)).add narrow_state).affordable).add
    (Short.out (α := fun p : Parameters => p.Qubits (n p) → Bool))).mono fun _ => by simp⟩

/-- Adding an empty work register is only a change of code. -/
theorem cheap_clean : Interchangeable (outerCode n) fun p x => registerCode n p (p.scheme.clean x) := by
  constructor
  · exact ((Cheap.refl (e := outerCode n)).wire (fun p v => ((((v (.inl (.inl none)), Word.ofQubits fun i => v (.inl (.inl (some i)))),
        Word.ofQubits fun i => v (.inl (.inr i))), (0 : p.State)), fun i => v (.inr i)))
      fun _ => .prodMk (.prodMk (.prodMk (.prodMk (.apply _) (.pi fun _ => IsProj.ofBool (.apply _)))
        (.pi fun _ => IsProj.ofBool (.apply _))) (.const _)) (.pi fun _ => .apply _)).congr
      fun p x => Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl (Word.ofQubits_toQubits x.1.1.2)) (Word.ofQubits_toQubits x.1.2)) rfl) rfl
  · exact (Cheap.refl (e := fun p x => registerCode n p (p.scheme.clean x))).wire (fun p v => Sum.elim (permutationCode v.1.1) v.2)
      fun _ => .pi fun
        | .inl (.inl none) => IsProj.id.fst.fst.fst.fst
        | .inl (.inl (some i)) => IsProj.toBool ((IsProj.apply i).comp IsProj.id.fst.fst.fst.snd)
        | .inl (.inr i) => IsProj.toBool ((IsProj.apply i).comp IsProj.id.fst.fst.snd)
        | .inr i => (IsProj.apply i).comp IsProj.id.snd

set_option synthInstance.maxSize 512 in
/-- Fetch, answer, fetch. -/
theorem fast_call : Fast (3 * Family.size) (outerCode fun p => p.t) (outerCode fun p => p.t + 1)
    fun p H T => T ᵥ* p.scheme.call id H p.t := by
  rw [show 3 * Family.size = Family.size + Family.size + Family.size by omega]
  have := short_outerCode fun p => p.t
  have := short_outerCode fun p => p.t + 1
  refine (((fast_fetch fun p => p.t).andThen fast_respond).andThen (fast_fetch fun p => p.t + 1)).recoded (fun p => p.scheme.clean)
    (fun p => p.scheme.clean) (cheap_clean fun p => p.t) (cheap_clean fun p => p.t + 1) fun p H T x => ?_
  have clean := congrArg (fun A => (T ᵥ* A) x) (p.scheme.steps_mul_clean H id p.t)
  simp only [← vecMul_vecMul, vecMul_basisMap] at clean
  exact clean.trans (congrArg (fun F => (F ᵥ* p.scheme.call id H p.t) x) (funext fun _ => vecMul_basisMap _ _ _))

theorem card_qubits_le (p : Parameters) (t : ℕ) {K : ℕ} (le : 4 * Fintype.card Field ≤ K) :
    Fintype.card (p.Qubits t) ≤ K * t * (p.r + p.c + Nat.log 2 t) := calc
  _ ≤ Fintype.card Field * (2 * t * (2 * (p.r + p.c + Nat.log 2 t))) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (min_le_left _ _) (by have := p.pos; omega))
  _ = 4 * Fintype.card Field * t * (p.r + p.c + Nat.log 2 t) := by ring
  _ ≤ _ := by gcongr

/-- Proposition 8.2, for any bounds on the qubits and the gates that are large enough. -/
theorem hasCircuits : ∃ k K : ℕ, ∀ (s : Sponges) {σ gates : ℕ → ℕ} {L : ℕ}, (∀ g ℓ, Unpads (s.padOf g) ℓ (σ ℓ)) → K ≤ L →
    (∀ t, (t + 3) * (s.r + s.c) * (Nat.log 2 ((t + 3) * (s.r + s.c)) + 2) ^ k + K * σ (t + 2) ≤ gates t) →
    (s.scheme.party id).HasCircuits (Family.gate s.d) (3 * Family.size) (fun t => L * t * (s.r + s.c + Nat.log 2 t)) gates := by
  obtain ⟨size, affordable, runs⟩ := Fast.iff_runs.1 fast_call
  obtain ⟨k, K, few⟩ := affordable.exists_le
  refine ⟨k, K + 4 * Fintype.card Field, fun s σ gates L unpads space time => ?_⟩
  let p (t : ℕ) : Parameters := ⟨s, t, σ (t + 2), fun g => unpads g _⟩
  have wires (t) : (p 0).Qubits t ↪ Fin (L * t * (s.r + s.c + Nat.log 2 t)) :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (card_qubits_le (p 0) t (by omega)))
  have short (t) : size (p t) ≤ gates t :=
    (few _).trans (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _) (time t))
  refine ⟨fun t => ⟨fun μ => onQubits (wires t) (memoryCode (p := p 0) t μ.val),
    (extend_injective (wires t).injective _).comp (memoryCode_injective (p 0) t)⟩, fun t => ?_⟩
  have padded := ((runs (p t)).mono (short t)).pad ((Embedding.refl _).sumMap (wires t)) ((Embedding.refl _).sumMap (wires (t + 1)))
  exact (padded.along id (fun _ => (onQubits_sumMap _ _ _).symm) fun H T x =>
    congrArg (fun F => (F ᵥ* (p t).scheme.call id H t) x) (funext fun _ => congrArg T (onQubits_sumMap _ _ _))).hasCircuit

end

/-! ## The bounds in the paper's form -/

theorem le_quasilinear {m n : ℕ} (big : 8 ≤ n) (size : m ≤ 4 * n) (k : ℕ) : m * (Nat.log 2 m + 2) ^ k ≤ quasilinear (2 * k + 4) n := by
  have three : 3 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) big
  have near : Nat.log 2 m ≤ Nat.log 2 (n * 2 * 2) := Nat.log_mono_right (by omega)
  rw [Nat.log_mul_base one_lt_two (by omega), Nat.log_mul_base one_lt_two (by omega)] at near
  calc m * (Nat.log 2 m + 2) ^ k
    _ ≤ 4 * n * (Nat.log 2 n ^ 2) ^ k := by gcongr; nlinarith
    _ ≤ quasilinear (2 * k + 4) n := by rw [← pow_mul, quasilinear]; gcongr <;> omega

theorem quasilinear_mono {K L n : ℕ} (big : 8 ≤ n) (le : K ≤ L) : quasilinear K n ≤ quasilinear L n :=
  Nat.mul_le_mul (Nat.mul_le_mul_right n le) (Nat.pow_le_pow_right (Nat.log_pos one_lt_two (by omega)) le)

theorem quasilinear_add {n : ℕ} (big : 8 ≤ n) (K a L : ℕ) : quasilinear K n + a * quasilinear L n ≤ quasilinear (K + a * L + L) n := by
  have power {k} (le : k ≤ K + a * L + L) := Nat.pow_le_pow_right (Nat.log_pos one_lt_two (by omega : 2 ≤ n)) le
  unfold quasilinear
  linarith [Nat.mul_le_mul_left (K * n) (power (k := K) (by omega)), Nat.mul_le_mul_left (a * L * n) (power (k := L) (by omega)),
    Nat.zero_le (L * n * Nat.log 2 n ^ (K + a * L + L))]

theorem memory_le_quasilinear {b : ℕ} (wide : 8 ≤ b) (t k : ℕ) :
    8 ≤ (t + 1) * b ∧ (t + 3) * b * (Nat.log 2 ((t + 3) * b) + 2) ^ k ≤ quasilinear (2 * k + 4) ((t + 1) * b) :=
  have big := wide.trans (Nat.le_mul_of_pos_left b t.succ_pos)
  ⟨big, le_quasilinear big (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)) k⟩

/-- If the padding is undone by Õ(ℓ r) gates, then a call has Õ(t (r + c)) gates in all. -/
theorem hasCircuits_quasilinear [Family] (k' : ℕ) : ∃ K : ℕ, ∀ s : Sponges, 8 ≤ s.r →
    (∀ g ℓ, Unpads (s.padOf g) ℓ (ℓ * s.r * (Nat.log 2 (ℓ * s.r) + 2) ^ k')) →
    (s.scheme.party id).HasCircuits (Family.gate s.d) (3 * Family.size) (fun t => K * t * (s.r + s.c + Nat.log 2 t))
      fun t => quasilinear K ((t + 1) * (s.r + s.c)) := by
  obtain ⟨k, K, circuits⟩ := hasCircuits
  refine ⟨2 * k + 4 + K * (2 * k' + 4) + (2 * k' + 4) + K, fun s wide unpads => circuits s unpads (by omega) fun t => ?_⟩
  obtain ⟨big, memory⟩ := memory_le_quasilinear (b := s.r + s.c) (by omega) t k
  have path := le_quasilinear (m := (t + 2) * s.r) big (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul (by omega) (by omega)) k'
  exact (Nat.add_le_add memory (Nat.mul_le_mul_left K path)).trans
    ((quasilinear_add big _ _ _).trans (quasilinear_mono big (Nat.le_add_right _ _)))

/-- One sponge, as a family. -/
abbrev Sponges.single {r c : ℕ} (pos : 0 < r) (iv : Word (r + c)) {pad : List Bit → List (Word r)} (compliant : SpongeCompliant pad)
    (d : ℕ∞) : @Sponges .single :=
  letI := Family.single
  { r, c, pos, iv, pad, compliant, rate _ := r, rate_mem _ := ⟨pos, le_rfl⟩, d _ := d }

end Circuit

open Circuit Shared.Quantum

theorem simulator_circuits : SimulatorCircuits := by
  obtain ⟨k, K, circuits⟩ := @hasCircuits .single
  refine ⟨2 * k + 4 + K, fun r c iv pad d σ wide compliant unpads => ⟨_, spongeSimulator_simulates wide iv compliant d,
    circuits (.single (by omega) iv compliant d) (fun _ => unpads) (by omega) fun t => ?_⟩⟩
  obtain ⟨big, memory⟩ := memory_le_quasilinear (b := r + c) (by omega) t k
  exact Nat.add_le_add (memory.trans (quasilinear_mono big (by omega))) (Nat.mul_le_mul_right _ (by omega))

theorem efficient_simulator : EfficientSimulator := by
  obtain ⟨k, unpads⟩ := unpads_usualPadding
  obtain ⟨K, circuits⟩ := @hasCircuits_quasilinear .single k
  refine ⟨K, fun r c iv pad d wide usual => ?_⟩
  have pos : 0 < r := by omega
  have compliant := usual.spongeCompliant pos
  exact ⟨_, spongeSimulator_simulates wide iv compliant d, circuits (.single pos iv compliant d) wide fun _ ℓ => unpads r ℓ pad pos usual⟩

/-- The same for sponges that are kept apart by their rates or their suffixes. -/
theorem efficient_family_simulator (ι : Type) [Fintype ι] [DecidableEq ι] : ∃ K : ℕ,
    ∀ (r c : ℕ) (iv : Word (r + c)) (rate : ι → ℕ) (suffix : ι → List Bit) (d : ι → ℕ∞), 8 ≤ r →
    (∀ i, rate i ∈ Finset.Icc 1 r ∧ (suffix i).length ≤ 8) → (∀ i j, rate i = rate j → suffix i <:+ suffix j → i = j) →
    ∃ S, Simulates bothWays (.family fun i => permutationSponge iv (fun M => pad101 (rate i) (M ++ suffix i)) (d i)) S c 3 ∧
      S.HasCircuits (familyGate d) (3 * Fintype.card ι) (fun t => K * t * (r + c + Nat.log 2 t))
        fun t => quasilinear K ((t + 1) * (r + c)) := by
  letI := Family.indexedBy ι
  obtain ⟨k, unpads⟩ := unpads_smallerRate
  obtain ⟨K, circuits⟩ := hasCircuits_quasilinear k
  refine ⟨K, fun r c iv rate suffix d wide small distinct => ?_⟩
  have rates (i) : 0 < rate i ∧ rate i ≤ r := Finset.mem_Icc.1 (small i).1
  have apart (i j M M') (same : rate i = rate j) (e : M ++ suffix i = M' ++ suffix j) : i = j ∧ M = M' := by
    obtain rfl : i = j := (List.suffix_or_suffix_of_suffix ⟨M, e⟩ (List.suffix_append M' _)).elim (distinct i j same)
      fun h => (distinct j i same.symm h).symm
    exact ⟨rfl, List.append_cancel_right e⟩
  exact ⟨_, family_simulates wide le_rfl iv rate rates (fun i M => M ++ suffix i) d apart,
    circuits ⟨r, c, by omega, iv, _, spongeCompliant_family rate rates (fun i M => M ++ suffix i) apart, rate, rates, d⟩ wide
      fun i ℓ => unpads r _ ℓ _ (rates i) ⟨[], suffix i, (small i).2, pad101 _, by simp, rfl⟩⟩

end QuantumSponge
