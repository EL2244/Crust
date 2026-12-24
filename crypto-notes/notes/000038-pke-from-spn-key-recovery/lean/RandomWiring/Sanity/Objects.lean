import RandomWiring.NetworkTheorem.Parameters
import RandomWiring.Obstruction
import RandomWiring.RandomMatrix.KeyedFormula
import RandomWiring.Sanity.Conditions
import Shared.Cryptography.Efficient

/-! # The objects that the statements and the steps speak of exist -/

noncomputable section
namespace RandomWiring.Sanity
open Complexity Cryptography Filter

/-- The scheme that sends its message in the clear. -/
def plainScheme : BitEncryption where
  publicKeyLength _ := 0
  secretKeyLength _ := 0
  ciphertextLength _ := 1
  scheme _ := ⟨.pure (0, 0), fun _ m => .pure fun _ => m, fun _ c => some (c 0)⟩
  efficient := ⟨by efficient, by efficient, by efficient⟩

/-- It runs in polynomial time and is correct, but it is not secure. -/
theorem plainScheme_correct_not_secure (t : ℕ) {Z : ℕ} (one_lt : 1 < Z) :
    plainScheme.Correct t Z ∧ ¬plainScheme.Secure t Z := by
  refine ⟨(Law.pr_eq_zero _ ?_).trans_le (by positivity),
    not_secure_of_plain plainScheme one_lt (0 : Fin 1) fun _ m c mem => ?_⟩
  · rintro k ⟨m, errs⟩
    refine errs (Law.pr_eq_zero_iff.2 fun c mem wrong => wrong ?_)
    obtain rfl : c = fun _ => m := Finset.mem_singleton.1 (Law.support_pure (α := Str 1) _ ▸ mem)
    rfl
  · obtain rfl : c = fun _ => m := Finset.mem_singleton.1 (Law.support_pure (α := Str 1) _ ▸ mem)
    rfl

variable {F : Type} [Words F] {a h : ℕ}

/-- For an admissible pair, some network has a gadget, and this gadget carries a fault. -/
theorem exists_gadget {S : Equiv.Perm F} {M : Matrix (Fin a) (Fin a) F} (adm : Admissible S M) :
    ∃ (route : Route a) (h H : ℕ) (W : Wiring a h) (G : Gadget W route H),
      Nonempty (Faults ⟨S, M, W⟩ H 0 H 1 1 G.bottom) := by
  obtain ⟨route, C, faults⟩ := gadget_carries_faults adm
  have half : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨h, most, windows, ⟨one, -, -⟩, large⟩ := ((most_wirings_are_good adm.three_le route half).and
    ((tendsto_diffusion adm.three_le).eventually ((exists_windows half (by norm_num)).and
      ((eventually_scales half).and (eventually_ge_atTop (120 * C + 1 : ℝ)))))).exists
  have pos : (0 : ℝ) ≤ 120 * C := by positivity
  obtain ⟨P, fit, -, -, ⟨tall, -⟩, -⟩ := windows (fun _ => True) (fun x mem => ⟨⌊x⌋₊, trivial, by
    refine (Nat.abs_floor_sub_le ?_).trans one
    have := Real.rpow_nonneg (x := diffusion a h) (by linarith) (2 / 3)
    simp only [fiveLevels, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> linarith⟩) _ (.inl rfl)
  obtain ⟨W, -, good⟩ := Law.exists_not_of_pr_lt_one _ ((most P fit).trans_lt (by norm_num))
  obtain ⟨G, -, -⟩ := not_not.1 good
  exact ⟨route, h, _, W, G, faults h _ W G _ 0 1 1 le_rfl one_le_two le_rfl
    (by exact_mod_cast (by linarith : (C * 1 : ℝ) ≤ P.H₁)) (zero_add _).le⟩

/-- The network with no rounds has a fault attack that needs no fault and never fails. -/
theorem faultAttack_without_rounds (N : Network F a h) :
    Nonempty (FaultAttack N 0 (fun _ k => k) ∅ (blockLength F a h + 1) 0) := ⟨{
  Coins := Unit
  coins := .pure ()
  fault _ _ := 0
  circuit _ _ c E := E 0 + c 0
  guessable := ⟨{0}, by simp, fun _ => ⟨0, by simp, rfl⟩⟩
  rereadable _ := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  size _ _ c := (((IsProj.apply (δ := fun _ => State F a h) (0 : State F a h)).hasCirc (s := 0)).add
    ((IsProj.const (c 0)).hasCirc (s := 0))).mono (by rw [len_state]; omega)
  succeeds c k := (Law.pr_eq_zero _ fun _ fails => fails (by
    simp [Network.encrypt, roundKeys, LinearBits.add_add_cancel_right])).le }⟩

/-- A random function is a pseudorandom formula of depth `2 μ`, so it has a key of exponential length. -/
theorem nonempty_keyedFormula_table (μ : ℕ) : Nonempty (RandomMatrix.KeyedFormula μ (2 ^ (2 * μ) * (2 * μ + 17))) :=
  RandomMatrix.nonempty_keyedFormula ⟨unif _,
    fun f _ => by simpa using HasDepth.of_bits (e := 0) f (f := fun x : Str μ => x) fun i => .bit i,
    (Indist.refl _).mono le_rfl (by positivity)⟩ le_rfl

end RandomWiring.Sanity
