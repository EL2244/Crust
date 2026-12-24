import OneWayHelp.World.Execution

/-!
# The random implementation is an implementation

Lemma 9.2. Consistency and the two uniformity conditions hold for every layer, since the public key, the address, the
row and the masks of a uniform secret key are independent and uniform. Correctness holds for most layers, since another
entry of Bob is unlikely to give the same reply as his own.
-/

noncomputable section
namespace OneWayHelp
open Complexity
variable {κ : Param}

/-- The probability that Alice fails to recover Bob's key. -/
def Helper.error (Z : Helper κ) : ℝ :=
  (unif (KeyA κ × KeyB κ)).pr fun k => Z.dec (k.1, Z.pkB k.2, Z.message k.1 k.2) ≠ some k.2

/-- The error is at most half of what the definition allows. -/
def Layer.Accurate (Z : Layer κ) : Prop := Z.toHelper.error ≤ 1 / 2 ^ (κ.val / 2 + 1)

/-- Decoding fails only if a second address gives the same reply. -/
theorem SessionData.exists_rival {D : SessionData κ} {a : SecretA κ} {b : AddressB κ}
    (h : D.decode a (D.reply a.1 b) ≠ some b) : ∃ b', b' ≠ b ∧ D.reply a.1 b' = D.reply a.1 b := by
  rw [decode_eq] at h
  cases e : (allOf (AddressB κ)).find? fun b' => D.reply a.1 b' = D.reply a.1 b with
  | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 e b (mem_allOf b))
  | some b' => exact ⟨b', fun same => h (e.trans (congrArg some same)), by simpa using List.find?_some e⟩

namespace Layer

theorem ex_error_le (κ : Param) : ((unif (Layer κ)).ex fun Z => Z.toHelper.error) ≤ 1 / 2 ^ κ.val := by
  have fixed (σ : Session κ) (b : AddressB κ) (a : SecretA κ) : ((unif (Layer κ)).pr fun Z =>
      Z.toHelper.dec (Z.alice σ a, Z.toHelper.pkB (Z.bob σ b), Z.toHelper.message (Z.alice σ a) (Z.bob σ b)) ≠
        some (Z.bob σ b)) ≤ 1 / 2 ^ κ.val := by
    simp only [dec_keys, message_keys]
    refine pr_le_of_involutions (fun d Z => Z.shiftPads (fun _ b' => b' ≠ b) d) (fun d Z => shiftPads_shiftPads ..)
      fun Z => (Law.pr_mono _ fun d h => ?_).trans
        ((Z.session σ).pr_shiftPads_reply (· ≠ b) a.1 ((Z.session σ).reply a.1 b))
    obtain ⟨b', ne, same⟩ := SessionData.exists_rival (D := (Z.shiftPads (fun _ b' => b' ≠ b) d).session σ) (a := a)
      (b := b) fun e => h (by rw [e]; rfl)
    exact ⟨b', ne, same.trans (SessionData.reply_shiftPads_of_not _ (not_not.2 rfl) ..)⟩
  refine (Law.ex_congr _ fun Z : Layer κ => Z.ex_keys _).trans_le ?_
  refine (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun σ => ?_)
  refine (Law.ex_comm ..).trans_le (Law.ex_le_const _ fun b => ?_)
  exact (Law.ex_comm ..).trans_le (Law.ex_le_const _ (fixed σ b))

/-- **Lemma 9.2,** by Markov's inequality. -/
theorem pr_not_accurate (κ : Param) : (unif (Layer κ)).pr (fun Z => ¬Z.Accurate) ≤ 2 / 2 ^ (κ.val / 2) := by
  have halves : (2 : ℝ) ^ κ.val = 2 ^ (κ.val / 2) * 2 ^ (κ.val / 2) := by
    rw [← pow_add, ← two_mul, Nat.mul_div_cancel' κ.two_dvd]
  calc _ = (unif (Layer κ)).pr fun Z => 1 / 2 ^ (κ.val / 2 + 1) < Z.toHelper.error := Law.pr_congr _ fun _ => not_le
    _ ≤ ((unif (Layer κ)).ex fun Z => Z.toHelper.error) / (1 / 2 ^ (κ.val / 2 + 1)) :=
        Law.pr_gt_le _ (fun _ => Law.pr_nonneg ..) (by positivity)
    _ ≤ 1 / 2 ^ κ.val / (1 / 2 ^ (κ.val / 2 + 1)) := by grw [ex_error_le]
    _ = _ := by rw [halves, pow_succ]; field_simp

theorem uniformIndex (Z : Layer κ) :
    law (fun k : KeyA κ × KeyB κ => (Z.toHelper.session k.1 k.2, Z.toHelper.cell k.1 k.2)) =
      (law fun k : KeyA κ × KeyB κ => Z.toHelper.session k.1 k.2).prod (unif (Index κ)) := by
  refine Law.ext' fun φ => ?_
  rw [Law.ex_prod, ex_law, ex_law, Z.ex_keys, Z.ex_keys]
  refine Law.ex_congr _ fun σ => ?_
  simp only [session_keys, cell_keys, ex_unif_pair, Law.ex_const]
  exact Law.ex_comm ..

theorem uniformPasswords (Z : Layer κ) :
    law (fun k : KeyA κ × KeyB κ =>
        (Z.toHelper.session k.1 k.2, k.2, Z.toHelper.block k.1 k.2, Z.toHelper.password k.1 k.2)) =
      (unif (KeyA κ × KeyB κ)).bind fun k => law fun fresh : Index κ → Password κ =>
        (Z.toHelper.session k.1 k.2, k.2, Z.toHelper.block k.1 k.2,
          fun j => ((Z.session (Z.toHelper.session k.1 k.2)).frame.table j).getD (fresh j)) := by
  refine Law.ext' fun φ => ?_
  rw [Law.ex_bind, ex_law, Z.ex_keys, Z.ex_keys]
  refine Law.ex_congr _ fun σ => Law.ex_congr _ fun b => ?_
  simp only [session_keys, block_keys, password_keys, ex_law, ex_unif_pair, Law.ex_const]
  exact Law.ex_congr _ fun a => ex_unif_comp (law_add_left (Z.session σ).frame.passwords) fun fresh =>
    φ (σ, Z.bob σ b, (Z.session σ).blocks a, fun j => ((Z.session σ).frame.table j).getD (fresh j))

/-- Changing `dec` at a single key of Alice hardly increases the error. -/
theorem Accurate.error_with {Z : Layer κ} (h : Z.Accurate) (a₀ : KeyA κ)
    {dec : KeyA κ × PublicKey κ × Reply κ → Option (KeyB κ)} (same : ∀ q, q.1 ≠ a₀ → dec q = Z.toHelper.dec q) :
    { Z.toHelper with dec := dec }.error ≤ 1 / 2 ^ (κ.val / 2) := by
  have rare : ((unif (KeyA κ × KeyB κ)).pr fun k => k.1 = a₀) ≤ 1 / 2 ^ (κ.val / 2 + 1) := by
    have : 1024 * κ.val ≤ κ.val ^ 10 := κ.mul_le_pow 8
    have := κ.large
    rw [pr_unif_fst (· = a₀), pr_str_eq]
    exact one_div_pow_le_one_div_pow_of_le one_le_two (by omega)
  calc _ ≤ ((unif (KeyA κ × KeyB κ)).pr fun k => k.1 = a₀) + Z.toHelper.error :=
        Law.pr_le_add _ fun k wrong => or_iff_not_imp_left.2 fun ne right => wrong ((same _ ne).trans right)
    _ ≤ 1 / 2 ^ (κ.val / 2 + 1) + 1 / 2 ^ (κ.val / 2 + 1) := add_le_add rare h
    _ = _ := by rw [pow_succ]; field_simp; norm_num

/-- An accurate layer is an implementation, and stays one when something is hidden in `dec` at one key of Alice. -/
theorem Accurate.hasTables_with {Z : Layer κ} (h : Z.Accurate) (a₀ : KeyA κ)
    {dec : KeyA κ × PublicKey κ × Reply κ → Option (KeyB κ)} (same : ∀ q, q.1 ≠ a₀ → dec q = Z.toHelper.dec q) :
    ∃ θ, { Z.toHelper with dec := dec }.HasTables θ := by
  refine ⟨fun σ => (Z.session σ).frame.table, fun _ _ _ => rfl, fun _ _ _ => rfl, fun a b j p safe => ?_,
    fun a b j p wanted => ?_, Z.uniformIndex, Z.uniformPasswords, h.error_with a₀ same⟩
  · exact (SessionData.answerA_password ..).trans (congrArg (Option.getD · _) safe)
  · have (F : Frame κ) (b : AddressB κ) (y : EntryB κ) (h : required (F.answerB b y) j = some p) :
        F.table j = some p := by
      rw [required, Function.extend_def, Option.dite_none_right_eq_some] at h
      obtain ⟨found, e⟩ := h
      obtain ⟨r, rfl, rfl⟩ : ∃ r, F.safeIndex (y.1 r).1 = j ∧ F.passwords (F.safeIndex (y.1 r).1) = p :=
        ⟨_, found.choose_spec, Option.some.inj e⟩
      simp [Frame.table, Frame.Safe, Frame.safeIndex]
    exact this _ _ _ wanted

theorem Accurate.hasTables {Z : Layer κ} (h : Z.Accurate) : ∃ θ, Z.toHelper.HasTables θ :=
  h.hasTables_with 0 fun _ _ => rfl

end Layer
end OneWayHelp
