import ShannonKEM.Hashing.KeyGeneration
import ShannonKEM.Quantum.Chain.Streams
import ShannonKEM.Quantum.Facts.Statements
import ShannonKEM.Quantum.Games.Views
import ShannonKEM.Quantum.Reprogramming.Unpredictable
/-!
# The secret key may be drawn independently of the hash function

Key generation reads the hash function at the master seed and at the key seed. Draw these values
first, and write them into an independent function. The secret key says nothing about the two seeds,
so the attacker cannot tell where the function was changed.
-/
set_option exponentiation.threshold 2000
noncomputable section
namespace ShannonKEM.KEM.Seeds
open Classical Function Params Reprogramming Chain
variable {P : Params}

/-- The inputs at which the key seed `a` is expanded. -/
def Expands (a : Bits (Fin 640)) (q : Bits P.HashInput) : Prop :=
  useOf q = 4 ∧ seedOf q = slice (bitAt a) 0 ∧ pointOf q = (slice (bitAt a) 320 ⧺ slice (bitAt a) 576)

variable (P) in
/-- The master seed, its hash value, and a function that expands the key seed. -/
def secrets : Law (MasterSeed × Block × P.Hash) :=
  (unif _).bind fun s₀ => (unif _).bind fun master => (unif _).map fun G => (s₀, master, G)

variable (a : MasterSeed × Block × P.Hash)

def keyOf : P.SecretKey := expand a.2.2 a.2.1

/-- Write the values that key generation reads into `H`. -/
def withKey (H : P.Hash) : P.Hash :=
  update (fun q => if Expands (slice (bitAt a.2.1) 0) q then a.2.2 q else H q) (masterInput a.1) a.2.1

theorem withKey_apply (H : P.Hash) {q} (h : ¬ (q = masterInput a.1 ∨ Expands (slice (bitAt a.2.1) 0) q)) :
    withKey a H q = H q := by
  rw [withKey, update_of_ne fun e => h (.inl e), ite_eq_right fun e => h (.inr e)]

theorem agree_withKey (H : P.Hash) (use : ℕ) (h : use ≠ 3 ∧ use ≠ 4 := by decide) :
    Agree use (withKey a H) H := fun _ hq => withKey_apply a H fun e =>
  e.elim (fun e => h.1 (by rw [← hq, e, useOf_masterInput])) fun e => h.2 (hq.symm.trans e.1)

theorem ex_keyGeneration (φ : P.Hash → P.SecretKey → ℝ) :
    (unif P.Hash).ex (fun H => (unif MasterSeed).ex fun s₀ => φ H (expand H (H (masterInput s₀)))) =
      (unif P.Hash).ex fun H => (secrets P).ex fun a => φ (withKey a H) (keyOf a) := by
  have key (a) (H : P.Hash) : expand (withKey a H) (withKey a H (masterInput a.1)) = keyOf a := by
    have : stream640 (withKey a H) 4 (slice (bitAt a.2.1) 0) =
        stream640 a.2.2 4 (slice (bitAt a.2.1) 0) := funext fun p => by
      rw [stream640, stream, withKey, update_of_ne fun e => by simpa using congrArg useOf e,
        ite_eq_left ⟨useOf_hashInput, rfl, rfl⟩]
      rfl
    rw [show withKey a H (masterInput a.1) = a.2.1 from update_self ..]
    simp only [keyOf, expand, this]
  rw [Law.ex_comm, Law.ex_comm _ (secrets P)]
  refine Law.ex_congr _ fun s₀ => (ex_redraw (isPart_update (P.masterInput s₀)) _).trans
    (Law.ex_congr _ fun master => ?_)
  rw [← ex_unif_comp (law_piecewise (Expands (P := P) (slice (bitAt master) 0))), ex_unif_pair,
    Law.ex_comm]
  exact Law.ex_congr _ fun G => Law.ex_congr _ fun H => congrArg (φ _) (key (s₀, master, G) H)

/-- The secret key is independent of the two seeds. -/
theorem ex_secrets (small : P.ℓA * P.t ≤ 2 ^ 32) (ψ : MasterSeed → Bits (Fin 640) → ℝ)
    (φ : P.SecretKey → ℝ) :
    (secrets P).ex (fun a => ψ a.1 (slice (bitAt a.2.1) 0) * φ (keyOf a)) =
      ((unif _).ex fun s₀ => (unif _).ex (ψ s₀)) *
        (unif Seed).ex fun seed => (unif Seed).ex fun ζ => P.keyVectors.ex fun e => φ ⟨seed, e, ζ⟩ := by
  let first (i : Fin 640) : Fin 1088 := ⟨0 + i, by omega⟩
  let second (i : Fin 320) : Fin 1088 := ⟨640 + i, by omega⟩
  have inj : Injective first := fun _ _ e => Fin.ext (by simpa [first] using e)
  have h1 (m : Block) (a) : slice (bitAt (extend first a m)) 0 = a :=
    funext fun i => (bitAt_val _ (first i)).trans (inj.extend_apply ..)
  have h2 (m : Block) (a) : slice (bitAt (extend first a m)) 640 = fun i => m (second i) :=
    funext fun i => (bitAt_val _ (second i)).trans (extend_apply' _ _ _ fun ⟨j, e⟩ => by
      have := Fin.mk.inj e; omega)
  rw [← Law.ex_mul_const, secrets, Law.ex_bind]
  refine Law.ex_congr _ fun s₀ => ?_
  simp only [Law.ex_bind, Law.ex_map, keyOf, Law.ex_const_mul, ex_expand small]
  rw [ex_redraw (isPart_extend inj)]
  simp only [h1, h2, Law.ex_const_mul, Law.ex_mul_const]
  rw [(unif Block).ex_comm]
  exact congrArg (_ * ·) (Law.ex_congr _ fun seed => ex_unif_comp
    (law_restrict (e := second) fun _ _ e => Fin.ext (by simpa [second] using e))
    fun ζ => P.keyVectors.ex fun e => φ ⟨seed, e, ζ⟩)

/-- Given the secret key, a fixed input is almost never one that key generation reads. -/
theorem pr_read_le (size : Sizes P) (sk : P.SecretKey) (q : Bits P.HashInput) :
    (secrets P).pr (fun a => keyOf a = sk ∧ (q = masterInput a.1 ∨ Expands (slice (bitAt a.2.1) 0) q)) ≤
      1 / 2 ^ 383 * (secrets P).pr (keyOf · = sk) := by
  have all := ex_secrets size.recipient (fun _ _ => 1) fun k => oneIf (k = sk)
  have hit := ex_secrets size.recipient
    (fun s₀ a => oneIf (q = masterInput s₀) + oneIf (Expands a q)) fun k => oneIf (k = sk)
  simp only [one_mul, Law.ex_const] at all
  rw [← all] at hit
  refine le_trans (Law.pr_le_ex _ (fun _ => mul_nonneg (add_nonneg (oneIf_nonneg _) (oneIf_nonneg _))
    (oneIf_nonneg _)) fun a h => ?_) (hit.trans_le (mul_le_mul_of_nonneg_right ?_ (Law.pr_nonneg ..)))
  · rw [oneIf_pos h.1, mul_one]
    exact h.2.elim (fun h => le_add_of_le_of_nonneg (oneIf_pos h).ge (oneIf_nonneg _))
      fun h => le_add_of_nonneg_of_le (oneIf_nonneg _) (oneIf_pos h).ge
  · simp only [Law.ex_add, Law.ex_const]
    rw [ex_oneIf, ex_oneIf]
    exact (add_le_add (pr_bits_le fun _ _ a b => masterInput_injective (a.symm.trans b))
      (pr_bits_le fun _ _ a b => eq_of_fields640 (le_trans (by decide) size.le_m)
        (a.2.1.symm.trans b.2.1) (a.2.2.symm.trans b.2.2))).trans (by norm_num)

variable {L : QuantumLevel} {S : ℕ} {r : Resources} {f : L.Observer S}

theorem writing_unnoticed (hL : L.IsSpecified) (X : L.params.Implementation) (hf : IsProgramWithin r f)
    (focus real) (H : L.params.Hash) (xs : Fin S → L.params.Point) :
    Similar (624 * (1 / 2 ^ 383) * r.work)
      ((secrets L.params).ex fun a => play X f focus real (X.realStage (withKey a H) (keyOf a) xs))
      ((secrets L.params).ex fun a => play X f focus real (X.realStage H (keyOf a) xs)) := by
  obtain ⟨E, hE, eq⟩ := hf
  have same (a sk) : (X.realStage H sk xs).SameChallenges (X.realStage (withKey a H) sk xs) := by
    simp only [Stage.SameChallenges, Implementation.realStage, simulatedStage,
      publicKey_congr (agree_withKey a H 1), preKey_congr (agree_withKey a H 5) (agree_withKey a H 6),
      encrypt_congr (agree_withKey a H 1) (agree_withKey a H 2) (agree_withKey a H 5) (agree_withKey a H 6)]
  simp only [play, eq, (secrets L.params).ex_comm]
  refine (Similar.ex _ fun final => (Similar.ex _ fun random => ?_).mono (Law.ex_const ..).le).mono
    (Law.ex_const ..).le
  have := similar_of_unpredictable_given hE rfl (show 0 < hashGates by decide) (hashGates_le_cost hL)
    (secrets L.params) keyOf (fun sk => (X.realStage H sk xs).flaggedOracles X final focus)
    (fun a => (X.realStage (withKey a H) (keyOf a) xs).flaggedOracles X final focus)
    (fun sk => (X.realStage H sk xs).inputWith X final real random) (p := 1 / 2 ^ 383) (by positivity) ?_
  · rwa [Law.ex_congr _ fun a => congrArg _ ((same a _).input_eq X final real random).symm] at this
  rintro sk (_ | _) q
  · refine le_trans (Law.pr_mono _ ?_) (pr_read_le (sizes hL) sk q)
    rintro a ⟨rfl, ne⟩
    exact ⟨rfl, by_contra fun h => ne ((same a _).hash_eq X final focus (withKey_apply a H h)).symm⟩
  · refine (Law.pr_eq_zero _ ?_).trans_le (mul_nonneg (by positivity) (Law.pr_nonneg ..))
    rintro a ⟨rfl, ne⟩
    refine ne ((same a _).decaps_eq X final focus fun _ => ?_).symm
    simp only [Implementation.realStage, X.recover_congr (agree_withKey a H 1) (agree_withKey a H 2)
      (agree_withKey a H 5) (agree_withKey a H 6)]

end Seeds

open Classical Params Seeds Reprogramming in
/-- **The seeds are hidden.** -/
theorem seeds_are_hidden {L : QuantumLevel} {S : ℕ} {r : Resources} {f : L.Observer S}
    (hL : L.IsSpecified) (facts : L.Facts) (X : L.params.Implementation) (hf : IsProgramWithin r f)
    (focus : Focus S) (real : Bool) :
    Near (√(r.work / 2 ^ 370) + 1 / 2 ^ 190)
      (X.realGame (play X f focus real)) (X.freshKeyGame (play X f focus real)) := by
  let φ (H sk) := (unif (Fin S → L.params.Point)).ex fun xs => play X f focus real (X.realStage H sk xs)
  have range (H sk) : IsProbability (φ H sk) := .ex fun _ => hf.isProbability ..
  have key := ex_secrets (Chain.sizes hL).recipient fun _ _ => 1
  simp only [one_mul, Law.ex_const] at key
  -- Go on with the last candidate if none passes the overlap test.
  have rejection : Near (1 / 2 ^ 190) (X.realGame (play X f focus real)) ((unif L.params.Hash).ex fun H =>
      (unif MasterSeed).ex fun s₀ => φ H (expand H (H (masterInput s₀)))) := by
    refine .of_abs_le_sq (Law.ex_nonneg _ _ fun H => Law.ex_nonneg _ _ fun s₀ => ?_)
      (IsProbability.ex fun _ => .ex fun _ => range ..).1 (by positivity) (by norm_num)
      ((Law.abs_ex_sub_le _ fun H => Law.abs_ex_sub_le _ fun s₀ => ?_).trans
        ((ex_keyGeneration fun _ (sk : L.params.SecretKey) =>
          oneIf (¬ Slots.PassesOverlapTest L.params.overlap sk.vectors)).trans_le ?_))
    · cases keyGen H s₀
      exacts [le_rfl, (range ..).1]
    · rw [keyGen_eq]
      split_ifs with passes
      · exact (abs_eq_zero.2 (sub_self _)).trans_le (oneIf_nonneg _)
      · rw [oneIf_pos passes, Option.elim_none, zero_sub, abs_neg, abs_of_nonneg (range ..).1]
        exact (range ..).2
    · rw [Law.ex_const, key fun sk => oneIf (¬ Slots.PassesOverlapTest L.params.overlap sk.vectors)]
      simp only [Law.ex_const]
      exact facts.rejection.trans (by norm_num)
  have fresh : X.freshKeyGame (play X f focus real) =
      (unif L.params.Hash).ex fun H => (secrets L.params).ex fun a => φ H (keyOf a) := by
    rw [Law.ex_comm, key fun sk => (unif L.params.Hash).ex fun H => φ H sk]
    simp only [Implementation.freshKeyGame, φ, (unif (Fin S → L.params.Point)).ex_comm]
  rw [ex_keyGeneration] at rejection
  rw [fresh, add_comm]
  have similar := Similar.ex (unif L.params.Hash) fun H => Similar.ex (unif (Fin S → L.params.Point))
    (writing_unnoticed hL X hf focus real H)
  simp only [Law.ex_const, (unif (Fin S → L.params.Point)).ex_comm (secrets L.params)] at similar
  refine rejection.trans ((similar.near' (.ex fun _ => .ex fun _ => range ..)
    (.ex fun _ => .ex fun _ => range ..)).mono ?_)
  rcases le_total r.work 0 with h | h
  · exact (Real.sqrt_eq_zero_of_nonpos (by linarith)).trans_le (Real.sqrt_nonneg _)
  · exact Real.sqrt_le_sqrt (by linarith)

end ShannonKEM.KEM
