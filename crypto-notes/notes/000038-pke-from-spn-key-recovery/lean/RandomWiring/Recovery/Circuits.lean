import RandomWiring.ImaginaryFault
import RandomWiring.Plaintexts

/-!
# The circuits of the fault attacks

A recovery procedure needs to compute the intended cipher from the words that it is looking for. For the upper gadget
this is easy, since those words give the key. For the lower gadget it means running the whole attack on the upper
gadget.
-/

-- The inputs of the circuits are deeply nested tables.
set_option synthInstance.maxSize 4096

noncomputable section
namespace RandomWiring
open Complexity Cryptography

variable {F : Type} [Words F] {a h L r μ₁ e₁ μ₂ e₂ d Z₀ Z₁ Z₂ : ℕ} {δ : ℝ} {N : Network F a h}
  {f : ℕ → State F a h → State F a h}

/-- The ciphertexts of chosen plaintexts are read off the codebook without any gates. -/
theorem isProj_ciphertexts {Q : Type} [Finite Q] {μ : ℕ} (x : Family F a h Q μ) :
    IsProj fun (codebook : State F a h → State F a h) q b p => codebook (x q b p) :=
  .pi fun _ => .pi fun _ => .pi fun _ => .apply _

/-! ## The upper gadget -/

section
variable (N r f) (R : RecoveryProcedure F (State F a h) (Fin h × Query F a) Unit μ₂ e₂ d Z₂ δ)
  (firstKey : (Fin h × Query F a → F) → State F a h)

/-- From the plaintexts and the faulty ciphertexts, find the values of the upper target, and from them the key. -/
def upperAttack (ω : R.Coins) (c : RoundKeys F a h) (seen : Family F a h (Query F a) μ₂ × Family F a h (Query F a) μ₂) :
    State F a h :=
  firstKey (R.recover ω (fun p => N.cipher r f c (firstKey p.2.1 + c 0) p.2.2) ((), seen)) + c 0

variable {N r f firstKey}

theorem hasCirc_key (cipher : N.Evaluable r f Z₀) (size : HasCirc firstKey (blockLength F a h ^ 2))
    (c : RoundKeys F a h) : HasCirc (fun V => firstKey V + c 0) (2 * Z₀) := by
  refine (size.add ((IsProj.const (c 0)).hasCirc (s := 0))).mono ?_
  have := Nat.le_self_pow two_ne_zero (blockLength F a h)
  have := cipher.n_le
  rw [len_state]
  omega

theorem hasCirc_upperCipher (cipher : N.Evaluable r f Z₀) (size : HasCirc firstKey (blockLength F a h ^ 2))
    (enough : 3 * Z₀ ≤ Z₂) (c : RoundKeys F a h) :
    HasCirc (fun p : Unit × (Fin h × Query F a → F) × State F a h => N.cipher r f c (firstKey p.2.1 + c 0) p.2.2) Z₂ :=
  (HasCirc.comp₂ (φ := N.cipher r f c) (cipher.size c) ((hasCirc_key cipher size c).comp_proj IsProj.id.snd.fst)
    (IsProj.id.snd.snd.hasCirc (s := 0))).mono (by omega)

theorem hasCirc_upperAttack (cipher : N.Evaluable r f Z₀) (size : HasCirc firstKey (blockLength F a h ^ 2))
    (enough : 3 * Z₀ ≤ Z₂) (ω : R.Coins) (c : RoundKeys F a h) :
    HasCirc (upperAttack r N f R firstKey ω c) (2 * Z₀ + 2 ^ μ₂ ^ 2) :=
  (hasCirc_key cipher size c).comp
    ((R.size_recover ω _ (hasCirc_upperCipher cipher size enough c)).comp_proj ((IsProj.const ()).prodMk .id))

theorem upperAttack_succeeds (cipher : N.Evaluable r f Z₀) (size : HasCirc firstKey (blockLength F a h ^ 2))
    (enough : 3 * Z₀ ≤ Z₂) {c : RoundKeys F a h} {k : State F a h} {faulty : (Str μ₂ → F2) → State F a h → State F a h}
    {x : Family F a h (Query F a) μ₂} {V : Fin h × Query F a → F} (tests : Tests e₂ d (N.cipher r f c k) faulty x V)
    (key : firstKey V = roundKeys f c k 0) :
    (R.coins.pr fun ω => upperAttack r N f R firstKey ω c (x, fun q b p => faulty (R.switch ω) (x q b p)) ≠ k) ≤ δ := by
  have decoded : firstKey V + c 0 = k := by
    rw [key, roundKeys, Pi.add_apply, LinearBits.add_add_cancel_right, cipher.first, id]
  have finds := R.recovers _ (hasCirc_upperCipher cipher size enough c) () V faulty x
    (by simpa only [decoded] using tests)
  refine finds.trans' (Law.pr_mono _ fun ω fails found => fails ?_)
  exact (congrArg (firstKey · + c 0) found).trans decoded

end

/-! ## The lower gadget -/

section
variable (N r f)
  (R₁ : RecoveryProcedure F (State F a h) (Fin h × Probe F a L)
    ((Probe F a L → F) → Family F a h (Query F a) μ₂) μ₁ e₁ d Z₁ δ)
  (R₂ : RecoveryProcedure F (State F a h) (Fin h × Query F a) Unit μ₂ e₂ d Z₂ δ) (plan : Plan F a h L μ₁ μ₂)

/-- The decoder `D'`. From the ciphertexts of the whole table `plan.second` and the values of the lower target, it
selects the second family and its ciphertexts, and runs the upper attack. -/
def lowerDecoder (ω₂ : R₂.Coins) (c : RoundKeys F a h)
    (input : ((Probe F a L → F) → Family F a h (Query F a) μ₂) × (Fin h × Probe F a L → F)) : State F a h :=
  upperAttack r N f R₂ plan.firstKey ω₂ c (selectFamily plan.second input.2, selectFamily input.1 input.2)

/-- The whole attack. For the lower gadget, the intended cipher is the one that has the upper fault. -/
def twoGadgetAttack (ω₂ : R₂.Coins) (ω₁ : R₁.Coins) (c : RoundKeys F a h) (codebook : State F a h → State F a h) :
    State F a h :=
  let σ := fun values q b p => codebook (plan.second values q b p)
  let decoder := lowerDecoder r N f R₂ plan ω₂ c
  decoder (σ, R₁.recover ω₁ (fun p => N.cipher r f (c + plan.Δ₂ (R₂.switch ω₂)) (decoder (p.1, p.2.1)) p.2.2)
    (σ, plan.first, fun q b p => codebook (plan.first q b p)))

variable {N r f plan}

/-- A common bound `B` on the quantities that make up the size of the decoder. -/
structure DecoderBound (F : Type) [Words F] (a h L μ Z₀ B : ℕ) : Prop where
  cipher : AtMostPow B 1 Z₀
  procedure : AtMostPow B 1 (2 ^ μ ^ 2)
  cases : AtMostPow B 1 (Fintype.card (Probe F a L → F))
  values : AtMostPow B 1 (len (Probe F a L → F))
  family : AtMostPow B 4 (len (Family F a h (Query F a) μ))

theorem hasCirc_select {B : ℕ} (bound : DecoderBound F a h L μ₂ Z₀ B)
    (queries : Fintype.card (Fin h × Query F a) ≤ Z₀) :
    HasCirc (fun p : ((Probe F a L → F) → Family F a h (Query F a) μ₂) × (Fin h × Probe F a L → F) =>
      selectFamily p.1 p.2) (B ^ 8) := by
  have one (q : Fin h × Query F a) := HasCirc.lookup (s := 0) (t := 0)
    (T := fun (p : ((Probe F a L → F) → Family F a h (Query F a) μ₂) × (Fin h × Probe F a L → F)) => p.1)
    (a := fun p probe => p.2 (q.1, probe)) IsProj.id.fst.hasCirc
    (IsProj.hasCirc (.pi fun probe => (IsProj.apply (q.1, probe)).comp IsProj.id.snd))
  have two := AtMostPow.of_le_base bound.cipher.1 bound.cipher.1
  exact (HasCirc.pi_const fun q => (IsProj.apply q).comp_circ (one q)).mono
    (((bound.cipher.of_le queries).mul ((bound.cases.mul (bound.values.add (two.mul bound.family))).of_le
      (Nat.zero_add _).le)).le (by omega))

theorem hasCirc_lowerDecoder {B : ℕ} (cipher : N.Evaluable r f Z₀)
    (size : HasCirc plan.firstKey (blockLength F a h ^ 2)) (enough : 3 * Z₀ ≤ Z₂)
    (bound : DecoderBound F a h L μ₂ Z₀ B) (queries : Fintype.card (Fin h × Query F a) ≤ Z₀) (ω₂ : R₂.Coins)
    (c : RoundKeys F a h) : HasCirc (lowerDecoder r N f R₂ plan ω₂ c) (B ^ 10) := by
  have ciphertexts := hasCirc_select bound queries
  have plaintexts := ciphertexts.comp_proj ((IsProj.const plan.second).prodMk
    (IsProj.id (α := ((Probe F a L → F) → Family F a h (Query F a) μ₂) × (Fin h × Probe F a L → F))).snd)
  have two := AtMostPow.of_le_base bound.cipher.1 bound.cipher.1
  have select : AtMostPow B 8 (B ^ 8) := ⟨two.1, le_rfl⟩
  exact ((hasCirc_upperAttack R₂ cipher size enough ω₂ c).comp (plaintexts.prodMk ciphertexts)).mono
    ((((two.mul bound.cipher).add bound.procedure).add (select.add select)).le (by omega))

variable {R₂} {ω₂ : R₂.Coins} {c : RoundKeys F a h} {Z : ℕ}

theorem hasCirc_lowerCipher (cipher : N.Evaluable r f Z₀) (size : HasCirc (lowerDecoder r N f R₂ plan ω₂ c) Z)
    (enough : Z₀ + Z ≤ Z₁) (c' : RoundKeys F a h) :
    HasCirc (fun p : _ × _ × State F a h => N.cipher r f c' (lowerDecoder r N f R₂ plan ω₂ c (p.1, p.2.1)) p.2.2) Z₁ :=
  (HasCirc.comp₂ (φ := N.cipher r f c') (cipher.size c') (size.comp_proj (IsProj.id.fst.prodMk IsProj.id.snd.fst))
    (IsProj.id.snd.snd.hasCirc (s := 0))).mono (by omega)

theorem hasCirc_twoGadgetAttack (cipher : N.Evaluable r f Z₀) (size : HasCirc (lowerDecoder r N f R₂ plan ω₂ c) Z)
    (enough : Z₀ + Z ≤ Z₁) (ω₁ : R₁.Coins) : HasCirc (twoGadgetAttack r N f R₁ R₂ plan ω₂ ω₁ c) (Z + 2 ^ μ₁ ^ 2) := by
  have σ : IsProj fun (codebook : State F a h → State F a h) values q b p => codebook (plan.second values q b p) :=
    .pi fun values => isProj_ciphertexts (plan.second values)
  have recover := (R₁.size_recover ω₁ _ (hasCirc_lowerCipher cipher size enough (c + plan.Δ₂ (R₂.switch ω₂)))).comp_proj
    (σ.prodMk ((IsProj.const plan.first).prodMk (isProj_ciphertexts plan.first)))
  exact (size.comp ((σ.hasCirc (s := 0)).prodMk recover)).mono (by omega)

end
end RandomWiring
