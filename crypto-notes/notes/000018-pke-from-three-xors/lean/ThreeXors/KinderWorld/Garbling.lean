import ThreeXors.KinderWorld.Reduction

/-! # Garbling a circuit inside the noise

This is the theorem at one length, for any bilinear product. The reduction's output is a sample (T, T(s) + E) if the hidden bit is 0,
and is uniform if it is 1. So an attacker who told these apart would solve the hint problem. -/

noncomputable section
namespace ThreeXors.KinderWorld
open Complexity Cryptography BeyondAlekhnovich

variable {V F L R κ : Type} [AddCommGroup V] [Module F2 V] [Finite V] [AddCommGroup L] [Module F2 L] [Finite L]
  [AddCommGroup R] [Module F2 R] [Finite R] [Fintype κ] {h k k' t : ℕ}

theorem aim_zero (D : Law V) : aim κ D 0 = noisySample κ D := by simp [aim]

theorem aim_one (D : Law V) : aim κ D 1 = unif _ := by
  ext φ
  have one_time_pad (T : κ → V) (y : V) : ((unif V).ex fun K => φ (T, y + K)) = (unif V).ex fun K => φ (T, K) :=
    ex_unif_comp (law_add_left y) fun K => φ (T, K)
  simp only [aim, one_smul, Law.ex_bind, Law.ex_map]
  rw [Law.ex_comm]
  simp only [one_time_pad, noisySample, Law.ex_bind, ex_law, Law.ex_const, ex_unif_pair]

/-- The circuit of the reduction. It computes the selected labels from g and c, and decrypts the selected ciphertexts with them. -/
def HintProblem.decrypt (H : HintProblem h k) (x : (Str H.codeLength × (Fin (h + 1) → F2 → Str k)) × Str (h + 1))
    (o : Fin (h + 1) × F2 × Fin k) : F2 :=
  let ((g, ciphertexts), c) := x
  select c (fun v => H.eval g c v + ciphertexts v (c v)) 0 o.1 o.2.1 o.2.2

theorem HintProblem.hasCirc_decrypt {H : HintProblem h k} {s : ℕ} (small : H.HasSize s) :
    HasCirc H.decrypt (s + 4 * (h + 1) * k) := by
  let Input := (Str H.codeLength × (Fin (h + 1) → F2 → Str k)) × Str (h + 1)
  have labels : HasCirc (fun x : Input => H.eval x.1.1 x.2) s := small.2.comp_proj (f := fun x : Input => (x.1.1, x.2)) (by fun_prop)
  have one_output (o : Fin (h + 1) × F2 × Fin k) : HasCirc (fun y : Input × (Fin (h + 1) → Str k) =>
      if o.2.1 = y.1.2 o.1 then y.2 o.1 o.2.2 + y.1.1.2 o.1 o.2.1 o.2.2 else 0) (0 + 1 + 1) := by
    unfold Input
    exact HasCirc.op (fun b x => if o.2.1 = b then x else 0) (IsProj.hasCirc (by fun_prop))
      (IsProj.op (· + ·) (by fun_prop) (by fun_prop))
  refine ((labels.share (HasCirc.pi_const one_output)).congr fun ((g, ciphertexts), c) => funext fun o => ?_).mono (le_of_eq ?_)
  · by_cases selected : o.2.1 = c o.1 <;> simp [decrypt, select, selected]
  · simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    ring

variable [Bits V] [LinearBits V] {mul₀ : F → V} {mul : L × R → V} {inputPad : Law (Pad k V F)} {gatePad : Law (Pad k' V (L × R))}
  {H : HintProblem h k} {s J B S : ℕ} {ε : ℝ}

/-- **Garbling.** Take a hard hint problem of size s with labels of k bits, input pads with keys of k bits, and gate pads with keys
of any length k'. If t covers the gates of the circuit and J the entries of T, then the noise that the garbling leaves behind hides
a secret of J bits. The number B bounds the lengths of all strings, and the reductions have 2B² gates. -/
theorem garbling (bilinear : IsBilinear mul) (small : H.HasSize s) (gates : s + 4 * (h + 1) * k ≤ t)
    (entries : h + 1 + t * (k' + 1) ≤ J) (lengths : t + (J + 1 + (h + 1) * (k + 1)) * len V < B)
    (hard : Unpredictable H.game (S + 2 * B ^ 2 + 2) (1 / 2 + ε))
    (input_pads : Pseudorandom (inputPad.map (Pad.view mul₀)) (S + 2 * B ^ 2 + 2) ε)
    (gate_pads : Pseudorandom (gatePad.map (Pad.view mul)) (S + 2 * B ^ 2 + 2) ε) :
    HidesSecret (leftBehind (Fin (h + 1)) t (inputPad.map fun p => mul₀ p.factors) mul) J S (2 * (h + t + 3) * ε) := by
  classical
  obtain ⟨circuit, runs⟩ := exists_andCircuit ((H.hasCirc_decrypt small).mono gates)
  let Γ : Garbler V L R _ (Fin (h + 1)) k t := ⟨mul, circuit, 0⟩
  let known (x : Str H.codeLength × (Fin (h + 1) → F2 → Str k)) := withOne (bits x)
  obtain ⟨short_input, short_pads, short_output⟩ : len (Str H.codeLength × (Fin (h + 1) → F2 → Str k)) < B ∧
      len (Fin (h + 1) → (Fin k → V) × V) < B ∧ len ((Entry (Fin (h + 1)) k' t → V) × V) < B := by
    simp only [len_prod, len_fun, len_F2, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, ZMod.card]
    have := small.1
    have := Nat.mul_le_mul_right (len V) entries
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le ((J + 1) * len V), Nat.zero_le ((h + 1) * (k + 1) * len V), Nat.zero_le ((h + 1) * k)]
  have cheap : ∀ f ∈ (Γ.reduction mul₀ known inputPad gatePad).support, HasCirc f (B ^ 2) := by
    simp only [Garbler.reduction, Law.bind_eq, Law.pure_eq, Law.mem_support_bind, Law.support_pure, Finset.mem_singleton]
    rintro _ ⟨_, -, _, -, _, -, _, -, _, -, rfl⟩
    refine hasCirc_of_affine (Garbler.output_affine ?_ _ _ _ _ _) short_input short_output.le
    exact .pi fun i => IsAffine.elim i (.const 1) IsProj.id.bits.isAffine
  have works (x : Str H.codeLength × Str (h + 1)) :=
    Garbler.reduction_works (Γ := Γ) (known := known) (g := x.1) (c := x.2) (ℓ := H.eval x.1 x.2) (S := S + 1) bilinear
      (fun ciphertexts => runs (x.1, ciphertexts) x.2) (input_pads.mono (by omega) le_rfl) (gate_pads.mono (by omega) le_rfl)
      short_pads short_output
  have alike := indist_of_unpredictable (secret := H.draw) (τ := fun x => x.2 0)
    (puzzle := fun x => law fun other => (x.1, select x.2 (H.eval x.1 x.2) other)) (S := S + 1)
    (target := aim _ (leftBehind (Fin (h + 1)) t (inputPad.map fun p => mul₀ p.factors) mul))
    (hard.mono (by omega) le_rfl) cheap works
  rw [aim_zero, aim_one] at alike
  refine hidesSecret_of_fewer (alike.mono le_rfl (le_of_eq ?_)) (by simpa using entries)
  simp only [Fintype.card_fin, Nat.cast_succ]
  ring

end ThreeXors.KinderWorld
