import NearLinearGoldreich.Definitions
import Shared.Cryptography.Basic

/-! # From polynomial time to size t

Quasi-polynomial security survives if the security parameter is replaced by a fixed root of it. -/

namespace NearLinearGoldreich
open Filter Complexity Cryptography

variable {p s c : ℕ → ℕ} {E : ∀ t, Encryption (Str (p t)) (Str (s t)) F2 (Str (c t))}

variable (E) in
/-- The scheme is correct and secure against chosen ciphertexts, at every quasi-polynomial level. -/
def Secure : Prop := QuasiPolynomially fun t S δ => (E t).CorrectForMostKeys δ ∧ (E t).CCA S δ

/-- A polynomial-time scheme has polynomial size. -/
theorem polynomial_size (fast : Encryption.IsEfficient E) : ∃ i, 0 < i ∧ ∀ t T, 2 ≤ t → t ^ i ≤ T → (E t).HasSize T := by
  obtain ⟨keys, some, -⟩ := (samplable_iff.1 fast.gen).exists_ptime
  have hp : PTime Coded.enc p := (PSample.pure some.fst).length
  have hs : PTime Coded.enc s := (PSample.pure some.snd).length
  have hc : PTime Coded.enc c := (fast.enc.call₂ .self some.fst (.const 0)).length
  have draw : PPT fun t (_ : Unit) => (E t).gen := by efficient [fast.gen.call]
  obtain ⟨T₁, poly₁, gen⟩ := draw.hasRandomCirc
  obtain ⟨T₂, poly₂, enc⟩ := fast.enc.hasRandomCirc
  obtain ⟨T₃, poly₃, dec⟩ := fast.dec.polySize
  obtain ⟨i, total⟩ :=
    (((poly₁.add poly₂).add poly₃).add (polyBounded_of_pbound ((hp.addNat hs).addNat hc).pbound)).exists_le_pow
  refine ⟨i + 1, i.succ_pos, fun t T two le => ?_⟩
  have := (total t two).trans ((Nat.pow_le_pow_right (by omega) i.le_succ).trans le)
  exact ⟨(gen t).mono (by omega), (enc t).mono (by omega), (dec t).mono (by omega),
    by simpa using show p t ≤ T ∧ s t ≤ T ∧ c t ≤ T by omega⟩

theorem two_pow_le_nthRoot {i t : ℕ} (pos : 0 < i) (ne : t ≠ 0) : 2 ^ (Nat.log 2 t / i) ≤ i.nthRoot t := by
  rw [Nat.le_nthRoot_iff pos.ne', ← pow_mul]
  exact Nat.pow_le_of_le_log ne (Nat.div_mul_le_self ..)

theorem log_le_log_nthRoot_sq {i : ℕ} (pos : 0 < i) : ∀ᶠ t in atTop, Nat.log 2 t ≤ Nat.log 2 (i.nthRoot t) ^ 2 := by
  filter_upwards [eventually_ge_atTop (2 ^ (2 * i * i)), eventually_ne_atTop 0] with t large ne
  have big : 2 * i ≤ Nat.log 2 t / i := (Nat.le_div_iff_mul_le pos).2 (Nat.le_log_of_pow_le one_lt_two large)
  calc Nat.log 2 t ≤ i * (Nat.log 2 t / i + 1) := (Nat.lt_mul_div_succ _ pos).le
    _ ≤ (Nat.log 2 t / i) ^ 2 := by nlinarith
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_log_of_pow_le one_lt_two (two_pow_le_nthRoot pos ne)) 2

/-- A polynomial-time scheme, run at a root of the security parameter t, has size t and is just as secure. -/
theorem exists_hasSize (fast : Encryption.IsEfficient E) : ∃ root : ℕ → ℕ, Encryption.IsEfficient (fun t => E (root t)) ∧
    (∀ᶠ t in atTop, (E (root t)).HasSize t) ∧ (Secure E → Secure fun t => E (root t)) := by
  obtain ⟨i, pos, size⟩ := polynomial_size fast
  have grows : Tendsto i.nthRoot atTop atTop :=
    tendsto_atTop.2 fun N => (eventually_ge_atTop (N ^ i)).mono fun _ => (Nat.le_nthRoot_iff pos.ne').2
  refine ⟨i.nthRoot, ?_, ?_, fun secure A => ?_⟩
  · constructor <;> efficient [fast.gen.call, fast.enc.call₂, fast.dec.call₂]
  · exact (grows.eventually_ge_atTop 2).mono fun t two => size _ t two (Nat.pow_nthRoot_le (.inl pos.ne'))
  · filter_upwards [grows.eventually (secure (2 * A)), log_le_log_nthRoot_sq pos] with t ⟨correct, cca⟩ logs
    have le : 2 ^ Nat.log 2 t ^ A ≤ 2 ^ Nat.log 2 (i.nthRoot t) ^ (2 * A) :=
      Nat.pow_le_pow_right two_pos ((Nat.pow_le_pow_left logs A).trans (pow_mul ..).ge)
    have inverse := one_div_le_one_div_of_le (by positivity) ((Nat.cast_le (α := ℝ)).2 le)
    exact ⟨correct.mono inverse, cca.mono le inverse⟩

end NearLinearGoldreich
