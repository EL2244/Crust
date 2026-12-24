import ConstantNoise.Simulation.FixedOracle
import ConstantNoise.Simulation.Planting
import ConstantNoise.Statements

/-!
# The intermediate game is close to the simulation on an honest input

If the seeds are distinct, the matrices A and the public strings may be drawn first and written into the oracle. The
only remaining difference is that the intermediate game uses Compress where the simulation uses Sim.
-/

noncomputable section
namespace ConstantNoise
open Function Parameters
variable {μ : Law Hash} {B U c : ℕ} {A : Attacker U}

/-- The probability of Ask in the simulation on an honest input. -/
def askChance (A : Attacker U) (c : ℕ) : ℝ :=
  (honestKey.iid (Fin U)).ex fun M => (honestBodies c M).ex fun Z => (unif _).ex fun m =>
    (simulate A M Z m).pr fun o => ∃ t, o.Asks t (m t)

/-! ## Writing the public values into the oracle -/

section
variable {I : Type} [Finite I] (H : Hash) {seedA : Fin U → Str 256} (rows : Fin U × Fin n → Str k × Str 320) {σ : I → Str 256}
  (ω : I → PublicString)

theorem matrixA_withPublic (inj : Injective seedA) (ν : Fin U) :
    matrixA (H.withPublic seedA rows σ ω) (seedA ν) = fun i => (rows (ν, i)).1 := funext fun i =>
  congrArg Prod.fst (Hash.get_program (u := fun p : Fin U × Fin n => .row (seedA p.1) p.2) _
    (fun _ _ e => Prod.ext (inj (Use.row.inj e).1) (Use.row.inj e).2) rows (ν, i))

theorem publicString_withPublic (inj : Injective σ) (t : I) : publicString (H.withPublic seedA rows σ ω) (σ t) = ω t := by
  have band (H : Hash) (i) := H.get_program (u := fun p : I × Fin 1040 => .band (σ p.1) p.2)
    (fun _ _ e => Prod.ext (inj (Use.band.inj e).1) (Use.band.inj e).2) (fun p => (ω p.1).1 p.2) (t, i)
  have offset (H : Hash) (i) := H.get_program (u := fun p : I × Fin 25816 => .offset (σ p.1) p.2)
    (fun _ _ e => Prod.ext (inj (Use.offset.inj e).1) (Use.offset.inj e).2) (fun p => (ω p.1).2 p.2) (t, i)
  simp only [Hash.get] at band offset
  simp (disch := simp) only [publicString_eq, Hash.get, Hash.withPublic, Hash.output_program, band, offset]

theorem keyHash_withPublic (pk : PublicKey) : keyHash (H.withPublic seedA rows σ ω) pk = keyHash H pk := by
  simp (disch := simp) only [keyHash_eq, Hash.get, Hash.withPublic, Hash.output_program]

theorem innerCode_withPublic (r₀ : Str 384) : innerCode (H.withPublic seedA rows σ ω) r₀ = innerCode H r₀ := by
  simp (disch := simp) only [innerCode_eq, Hash.get, Hash.withPublic, Hash.output_program]

theorem IsRandom.withPublic (random : IsRandom μ B) (seedA : Fin U → Str 256) (σ : I → Str 256) :
    Keeps μ fun (v : (Fin U × Fin n → Str k × Str 320) × (I → PublicString)) H => H.withPublic seedA v.1 σ v.2 := by
  have strings := ((random.program (β := Str 1344) (random.fits (by simp)) fun p : I × Fin 1040 => .band (σ p.1) p.2).comp
    fun _ => random.program (β := Str 1344) (random.fits (by simp)) fun p : I × Fin 25816 => .offset (σ p.1) p.2).reindex <|
    law_of_inverse (fun ω : I → PublicString => (fun p => (ω p.1).1 p.2, fun p => (ω p.1).2 p.2))
      fun v t => (fun i => v.1 (t, i), fun i => v.2 (t, i))
  exact (random.program (β := Str k × Str 320) (random.fits (by simp [k_eq]))
    fun p : Fin U × Fin n => .row (seedA p.1) p.2).comp fun _ => strings

end

/-! ## One form for both sides -/

/-- What both sides draw alike: the matrices A and S, the bytes of the messages, the seeds, the padding and the headers. -/
abbrev Common (U c : ℕ) : Type :=
  (Fin U → Fin n → Str k) × (Fin U × Fin c → Secrets) × (Fin U × Fin c → MessageBytes) × (Fin U → Str 256) ×
    (Fin U × Fin n → Str 320) × (Fin U × Fin c → Header)

/-- The probability of Ask if each matrix M S + C is turned into a public string and a compressed string by `send`. -/
def askWith (A : Attacker U) (c : ℕ) (μ : Law Hash) (x : Fin U → SecretSets)
    (send : Body → Law (PublicString × Option Compressed)) : ℝ :=
  (unif (Common U c)).ex fun (matrix, S, bytes, seedA, padding, header) => μ.ex fun H =>
    (Law.pi fun t => send (parities (withSyndromes (matrix t.1) (x t.1)) (S t) +
      codeword (innerCode H (header t).r₀) (messageOf (bytes t)))).ex fun sent =>
        (simulateWith A H (fun ν => withSyndromes (matrix ν) (x ν)) seedA padding header sent).pr fun o =>
          ∃ t, o.Asks t (messageOf (bytes t))

theorem World.pr_ask (W : World U c) : (W.run A).pr W.Ask =
    (outcomes A W.H W.pk W.setup fun t => (W.header t).salt).pr fun o => ∃ t, o.Asks t (W.message t) := by
  rw [outcomes, Law.pr_map]; rfl

/-- Two keys have the same seed of A, or two challenges have the same σ. -/
def Common.Repeats : Common U c → Prop
  | (_, _, _, seedA, _, header) => ¬ Injective seedA ∨ ¬ Injective fun t => (header t).σ

theorem Common.pr_repeats : (unif (Common U c)).pr Repeats ≤ U ^ 2 / 2 ^ 256 + (U * c : ℕ) ^ 2 / 2 ^ 256 := by
  have uniform : (law fun a : Header => a.σ) = unif _ := by
    rw [← law_reread (α := Str 384) (β := Str 256) (by simp)]
    exact Law.ext' fun φ => by simp only [ex_law, ex_unif_pair, Header.σ, Header.r₀, Law.ex_const]
  have seeds := pr_repeated (I := Fin U) (l := 256) (Fintype.card_fin U).le le_rfl
  have strings := pr_repeated (I := Fin U × Fin c) (l := 256) (N := U * c) (by simp) le_rfl
  rw [← pr_unif_comp (law_entries _ uniform)] at strings
  refine (Law.pr_or_le _ (fun o : Common U c => ¬ Injective o.2.2.2.1) fun o => ¬ Injective fun t => (o.2.2.2.2.2 t).σ).trans ?_
  simpa only [pr_eq_ex, ex_unif_pair, Law.ex_const] using add_le_add seeds strings

/-- The world in whose oracle the matrices A and the public strings `ω` have been written. -/
def Common.world (x : Fin U → SecretSets) (H : Hash) (ω : Fin U × Fin c → PublicString) (coins : Fin U × Fin c → Coins) :
    Common U c → World U c
  | (matrix, S, bytes, seedA, padding, header) =>
    ⟨H.withPublic seedA (fun p => (matrix p.1 p.2, padding p)) (fun t => (header t).σ) ω, x, seedA,
      fun t => (header t, bytes t, S t, coins t)⟩

/-- The intermediate game can be sampled in this way. -/
theorem IsRandom.ex_worlds (random : IsRandom μ B) (x : Fin U → SecretSets) (φ : World U c → ℝ) : (worlds c μ x).ex φ =
    (unif (Common U c)).ex fun o => μ.ex fun H => (unif _).ex fun ω => (unif _).ex fun coins => φ (o.world x H ω coins) := by
  simp only [worlds, Law.ex_bind, Law.ex_map, Law.ex_comm μ]
  rw [Law.ex_congr _ fun seedA => Law.ex_congr _ fun drawn : Fin U × Fin c → Drawn =>
    random.withPublic seedA (fun t => (drawn t).1.σ) fun H => φ ⟨H, x, seedA, drawn⟩]
  simp only [ex_unif_unif]
  -- Both sides are now means over one tuple, with the same entries in another order.
  have regroup := law_of_inverse
    (α := Common U c × (Fin U × Fin c → PublicString) × (Fin U × Fin c → Coins))
    (β := (Fin U → Str 256) × (Fin U × Fin c → Drawn) × (Fin U × Fin n → Str k × Str 320) × (Fin U × Fin c → PublicString))
    (fun ((matrix, S, bytes, seedA, padding, header), ω, coins) =>
      (seedA, fun t => (header t, bytes t, S t, coins t), fun p => (matrix p.1 p.2, padding p), ω))
    fun (seedA, drawn, rows, ω) => ((fun ν i => (rows (ν, i)).1, fun t => (drawn t).2.2.1, fun t => (drawn t).2.1, seedA,
      fun p => (rows p).2, fun t => (drawn t).1), ω, fun t => (drawn t).2.2.2)
  exact (ex_unif_comp regroup _).symm

/-- Unless a seed is repeated, the intermediate game is the simulation with Compress in the place of Sim. -/
theorem ask_le_askWith (random : IsRandom μ B) (x : Fin U → SecretSets) :
    eventChance (c := c) A μ x World.Ask ≤ askWith A c μ x compressed + (unif (Common U c)).pr Common.Repeats := by
  classical
  rw [eventChance, random.ex_worlds, askWith, Law.pr_eq, ← Law.ex_add]
  refine Law.ex_mono _ fun o => ?_
  split_ifs with repeated
  · exact le_add_of_nonneg_of_le (Law.const_le_ex _ fun _ => Law.const_le_ex _ fun _ => Law.pr_nonneg _ _)
      (Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.ex_le_const _ fun _ => Law.pr_le_one _ _)
  obtain ⟨matrix, S, bytes, seedA, padding, header⟩ := o
  simp only [Common.Repeats, not_or, not_not] at repeated
  have strings (H rows ω t) := publicString_withPublic H (seedA := seedA) rows ω repeated.2 t
  have top (matrix : Fin n → Str k) (x : SecretSets) (i : Fin n) : front (withSyndromes matrix x) i = matrix i := by
    simp only [front, withSyndromes, Fin.append_left]
  simp only [add_zero, compressed, Law.pi_bind, Law.pi_map, ← unif_pi, Law.ex_bind, Law.ex_map, World.pr_ask, simulateWith]
  unfold World.setup World.challenge World.ρ World.h World.pk World.M
  simp only [Common.world, World.header, World.message, idealKey, idealMatrix, matrixA_withPublic _ _ _ repeated.1, strings,
    keyHash_withPublic, innerCode_withPublic, top, compressedBody, le_refl]

/-- Sim(Z + E), for a noise matrix E. -/
abbrev simNoisy (Z : Body) : Law (PublicString × Option Compressed) :=
  noiseMatrix.bind fun E => (sim (Z + E)).map fun p => (p.1, some p.2)

/-- **The theorem on the compression** applies to each challenge. -/
theorem askWith_compressed_le (compression : CompressionAddsNoise) (x : Fin U → SecretSets) :
    askWith A c μ x compressed ≤ askWith A c μ x simNoisy + (U * c : ℕ) / 2 ^ 131 := by
  have small : (2 : ℝ) ^ (-131.4 : ℝ) ≤ 1 / 2 ^ 131 :=
    (Real.rpow_le_rpow_of_exponent_le (z := -131) one_le_two (by norm_num)).trans (by norm_num)
  have close (Z : Fin U × Fin c → Body) := Close.pi fun t => statDist_le_iff.1 ((compression (Z t)).le.trans small)
  rw [← sub_le_iff_le_add']
  refine (le_abs_self _).trans (Law.abs_ex_sub_le_const _ fun o => Law.abs_ex_sub_le_const _ fun H =>
    ((close _).abs_ex_sub_le (fun _ => Law.pr_nonneg _ _) fun _ => Law.pr_le_one _ _).trans ?_)
  simp [div_eq_mul_inv]

/-- With Sim, this is the simulation on an honest input. -/
theorem askChance_eq (random : IsRandom μ B) (fits : ∀ pk, (A pk).AsksOnly (Query.Fits B)) :
    askChance A c = (uniformSets.iid (Fin U)).ex fun x => askWith A c μ x simNoisy := by
  simp only [askChance, askWith, simNoisy, honestKey, honestBodies, noisyParities, Law.iid, Law.pi_bind, Law.pi_map, ← unif_pi,
    Law.ex_bind, Law.ex_map, Law.pr, random.ex_simulate fits, ex_unif_pair,
    ← ex_unif_comp (law_entries (Fin U × Fin c) law_messageOf)]
  rw [Law.ex_comm]
  simp only [Law.ex_comm (Law.pi fun _ : Fin U × Fin c => noiseMatrix), add_right_comm _ (codeword _ _)]

/-- **From the intermediate game to the simulation.** -/
theorem ask_le_askChance [NeZero c] (compression : CompressionAddsNoise) (random : IsRandom μ B)
    (fits : ∀ pk, (A pk).AsksOnly (Query.Fits B)) (hN : U * c ≤ 2 ^ 64) :
    intermediateChance A c μ World.Ask ≤ askChance A c + (U * c : ℕ) / 2 ^ 130 := by
  have repeats : (unif (Common U c)).pr Common.Repeats ≤ (U * c : ℕ) / 2 ^ 131 := by
    have keys : (U : ℝ) ^ 2 ≤ (U * c : ℕ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (Nat.le_mul_of_pos_right U (NeZero.pos c))) 2
    have few : ((U * c : ℕ) : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hN
    have nonneg := Nat.cast_nonneg (α := ℝ) (U * c)
    linarith [Common.pr_repeats (U := U) (c := c), mul_le_mul_of_nonneg_right few nonneg]
  rw [askChance_eq random fits, ← Law.ex_const (uniformSets.iid (Fin U)) (_ / 2 ^ 130), ← Law.ex_add]
  exact Law.ex_mono _ fun x => by
    linarith [ask_le_askWith (A := A) (c := c) random x, askWith_compressed_le (A := A) (c := c) (μ := μ) compression x]

end ConstantNoise
