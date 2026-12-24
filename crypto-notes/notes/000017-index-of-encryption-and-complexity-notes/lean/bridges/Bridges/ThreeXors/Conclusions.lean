import ThreeXors.Definitions.QuasiPolynomial
import Bridges.ThreeXors.Descriptions
import Bridges.ThreeXors.Encryption
import Bridges.ThreeXors.Machines
import Shared.Complexity.PolyTime.Bridge
import Shared.Cryptography.Definitions.Obfuscation

/-! # The conclusions of Three XORs, in the shared notions -/

noncomputable section
namespace Bridges
open Complexity Cryptography Filter
open ThreeXors (Scheme append)

/-! ## Algorithms -/

section Algorithms
variable {a b : ℕ → ℕ} {f : ∀ t, Str (a t) → Str (b t)}

theorem efficient_of_polyTime (h : ThreeXors.PolyTime a b f) : PolyTime a ∧ PolyTime b ∧ Efficient f :=
  ⟨polyTime_iff_ptime.2 (ptime_lengths h .self).1, polyTime_iff_ptime.2 (ptime_lengths h .self).2,
    polyTime_iff_ptime.2 (ptime_call (e := ext enc fun t => Str (a t)) h PTime.self.weaken .var)⟩

theorem polyTime_of_efficient (la lb : ThreeXors.Len) (ha : ∀ t, a t = la.eval t) (hb : ∀ t, b t = lb.eval t)
    (h : Efficient f) : ThreeXors.PolyTime a b f := polyTime_of_ptime la lb ha hb (polyTime_iff_ptime.1 h)

theorem ptime_append {α : Type} {e : α → Complexity.Tree} {m n : α → ℕ} {x : ∀ a, Str (m a)} {y : ∀ a, Str (n a)}
    (hx : PTime e x) (hy : PTime e y) : PTime e (β := fun a => Str (m a + n a)) fun a => append (x a) (y a) :=
  (hx.finAppend hy).congr fun a => append_eq (x a) (y a)

end Algorithms

/-! ## Encryption -/

theorem isEfficient_toEncryption {E : ℕ → Scheme} (key : ThreeXors.PolyTime _ _ fun t => (E t).key)
    (encrypt : ThreeXors.PolyTime _ _ fun t => (E t).enc) (decrypt : ThreeXors.PolyTime _ _ fun t => (E t).dec)
    {k : ℕ → ℕ} (hk : PTime enc k) : Encryption.IsEfficient fun n => toEncryption (E (k n)) where
  gen := ⟨fun n => (E (k n)).coins, fun n ρ => ((E (k n)).key ρ, ρ), polyTime_iff_ptime.2 (ptime_lengths key hk).1,
    polyTime_iff_ptime.2 ((ptime_call (e := ext enc fun n => Str (E (k n)).coins) key hk.weaken .var).pair .var),
    fun _ => rfl⟩
  enc := by
    have coins : PTime enc fun n => (E (k n)).encCoins :=
      ((ptime_lengths encrypt hk).1.subNat (ptime_lengths key hk).2.succ).congr fun _ => (Nat.add_sub_cancel_left ..).symm
    let e := ext (ext enc fun n => Str (E (k n)).keyLen × F2) fun p => Str (E (k p.1)).encCoins
    have input : PTime e fun p => p.1.2 := PTime.var.weaken
    have message : PTime e fun p (_ : Fin 1) => p.1.2.2 := .lam (.const _) input.snd.weaken
    exact ⟨fun p => (E (k p.1)).encCoins, fun p r => (E (k p.1)).enc (append (append p.2.1 fun _ => p.2.2) r),
      polyTime_iff_ptime.2 coins.weaken, polyTime_iff_ptime.2
        (ptime_call (e := e) encrypt hk.weaken.weaken (ptime_append (ptime_append input.fst message) .var)), fun _ => rfl⟩
  dec := by
    let e := ext enc fun n => Str (E (k n)).coins × Str (E (k n)).ctLen
    have input : PTime e fun p => p.2 := .var
    have output := ptime_call (e := e) decrypt hk.weaken (ptime_append input.fst input.snd)
    exact polyTime_iff_ptime.2 (PTime.subst (f := fun _ y => answer y) (.of_finite answer) output)

theorem secure_of_cca {E : Scheme} {S T : ℕ} (h : E.CCA T) (hS : 0 < S) (hT : 3 * S ≤ T) :
    (toEncryption E).CorrectForMostKeys (1 / S) ∧ (toEncryption E).CCA S (1 / S) :=
  have le : (1 / T : ℝ) ≤ 1 / S := one_div_le_one_div_of_le (Nat.cast_pos.2 hS) (Nat.cast_le.2 (by omega))
  ⟨le_trans (correctForMostKeys_of_cca h) le, fun σ M A hM hA => (cca_of_cca h hT σ M A hM hA).trans le⟩

theorem encryption_polynomial (h : ThreeXors.EncryptionExists fun j t => t ^ j) : CCAEncryptionExists Polynomially := by
  obtain ⟨E, key, encrypt, decrypt, secure⟩ := h
  refine ⟨_, _, _, _, isEfficient_toEncryption key encrypt decrypt .self, fun c => ?_⟩
  filter_upwards [eventually_atTop.2 (secure (c + 1)), eventually_ge_atTop 3] with n h large
  exact secure_of_cca h (Nat.pow_pos (by omega)) (by rw [pow_succ']; exact Nat.mul_le_mul_right _ large)

theorem encryption_exponential (h : ThreeXors.EncryptionExists fun _ t => 2 ^ t) :
    CCAEncryptionExists (AtSize (2 ^ ·)) := by
  obtain ⟨E, key, encrypt, decrypt, secure⟩ := h
  obtain ⟨N, secure⟩ := secure 0
  refine ⟨_, _, _, _, isEfficient_toEncryption (k := (· + 2)) key encrypt decrypt (by ptime), ?_⟩
  filter_upwards [eventually_ge_atTop N] with n large
  exact secure_of_cca (secure (n + 2) (by omega)) (Nat.two_pow_pos n) (by simp only [pow_add]; omega)

/-- Security at the size `2 ^ (log n) ^ (a / b)`. -/
theorem encryption_quasiPolynomial {a b : ℕ} (h : ThreeXors.Encryption a b) (ha : 0 < a) {K : ℕ → ℕ}
    (hK : ∀ᶠ n in atTop, K n ^ b ≤ n.log2 ^ a) : CCAEncryptionExists (AtSize fun n => 2 ^ K n) := by
  obtain ⟨E, N, key, encrypt, decrypt, secure⟩ := h
  refine ⟨_, _, _, _, isEfficient_toEncryption key encrypt decrypt (PTime.self.powConst (3 ^ b)), ?_⟩
  filter_upwards [hK, eventually_ge_atTop N, eventually_ge_atTop 2] with n hK large two
  have pos : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).2 two
  have log : n.log2 * 3 ^ b ≤ (n ^ 3 ^ b).log2 := (Nat.le_log2 (by positivity)).2 <| by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) _
  have base : max (K n) 1 ^ b ≤ n.log2 ^ a := by
    rcases le_total (K n) 1 with h | h
    · simpa [h] using Nat.one_le_pow a _ pos
    · simpa [h] using hK
  refine secure_of_cca (secure _ (large.trans (Nat.le_self_pow (by positivity) n)) (K n + 2) ?_) (Nat.two_pow_pos _)
    (by simp only [pow_add]; omega)
  calc (K n + 2) ^ b ≤ (max (K n) 1 * 3) ^ b := Nat.pow_le_pow_left (by omega) b
    _ ≤ n.log2 ^ a * (3 ^ b) ^ a := by rw [mul_pow]; exact Nat.mul_le_mul base (Nat.le_self_pow ha.ne' _)
    _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left log a

/-- For `a / b > 1`, that size is above every polynomial. -/
theorem encryption_of_quasiPolynomial {a b : ℕ} (h : ThreeXors.Encryption a b) (hab : b < a) :
    CCAEncryptionExists Polynomially := by
  obtain ⟨E, N, key, encrypt, decrypt, secure⟩ := h
  refine ⟨_, _, _, _, isEfficient_toEncryption key encrypt decrypt .self, fun c => ?_⟩
  filter_upwards [eventually_gt_atTop N, eventually_ge_atTop (2 ^ (2 * c + 2) ^ b)] with n large huge
  have log : (2 * c + 2) ^ b ≤ n.log2 := (Nat.le_log2 (by omega)).2 huge
  have pos : 0 < n.log2 := lt_of_lt_of_le (by positivity) log
  have size : n ^ c ≤ 2 ^ ((n.log2 + 1) * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_log2_self.le c
  refine secure_of_cca (secure n large.le ((n.log2 + 1) * c + 2) ?_) (Nat.pow_pos (by omega)) (by rw [pow_add 2 _ 2]; omega)
  calc ((n.log2 + 1) * c + 2) ^ b ≤ (n.log2 * (2 * c + 2)) ^ b := Nat.pow_le_pow_left (by nlinarith) b
    _ ≤ n.log2 ^ (b + 1) := by rw [mul_pow, pow_succ]; exact Nat.mul_le_mul_left _ log
    _ ≤ _ := Nat.pow_le_pow_right pos hab

/-! ## Obfuscation -/

/-- The same obfuscator, for circuits that are given as lists of gates. -/
def toObfuscator {l t : ℕ} (O : CircuitObfuscation.Obfuscator l t) : Obfuscator l t t (Str O.len) where
  obf C := law (α := Str O.len) fun ρ : Str O.coins => O.obf (append (describe C) ρ)
  eval p x := O.eval (append p x)

section
variable {l t S : ℕ} {O : CircuitObfuscation.Obfuscator l t}

theorem correct_toObfuscator (h : ThreeXors.AlmostAlwaysCorrect O S) (hl : 0 < l) : (toObfuscator O).Correct (1 / S) := by
  have rare := ((describes_bits O.coins).prob_le_iff _ _).1 h
  push_cast at rare
  refine fun C => le_trans (Law.pr_mono (unif (Str O.coins)) fun ρ errs => ?_) rare
  obtain ⟨x, hx⟩ := Function.ne_iff.1 errs
  exact ⟨describe C, x, fun eq => hx (eq.trans (run_describe C x hl))⟩

theorem hides_toObfuscator (h : O.Hides S) (hl : 0 < l) : (toObfuscator O).Hides S (1 / S) := fun C C' same =>
  (indistinguishable_iff (describes_bits O.coins) (describes_bits O.coins) _ _).1 <| h (describe C) (describe C') <|
    funext fun x => (run_describe C x hl).trans ((congrFun same x).trans (run_describe C' x hl).symm)

end

theorem isEfficient_toObfuscator {l : ℕ → ℕ} {O : ∀ t, CircuitObfuscation.Obfuscator (l t) t} (hl : PTime enc l)
    (obf : ThreeXors.PolyTime _ _ fun t => (O t).obf) (eval : ThreeXors.PolyTime _ _ fun t => (O t).eval) :
    Obfuscator.IsEfficient fun t => toObfuscator (O t) where
  obf := by
    have size : PTime enc fun t => 4 * (l t + t + t) ^ 2 := by ptime
    have coins : PTime enc fun t => (O t).coins :=
      ((ptime_lengths obf .self).1.subNat size).congr fun _ => (Nat.add_sub_cancel_left ..).symm
    let e := ext (ext enc fun t => Gates (Fin (l t)) (Fin t) t) fun p => Str (O p.1).coins
    have level : PTime e fun p => p.1.1 := PTime.self.weaken.weaken
    have circuit : PTime e fun p => p.1.2 := PTime.var.weaken
    exact ⟨fun p => (O p.1).coins, fun p ρ => (O p.1).obf (append (describe p.2) ρ), polyTime_iff_ptime.2 coins.weaken,
      polyTime_iff_ptime.2
        (ptime_call obf level (ptime_append (ptime_describe hl.weaken.weaken level circuit) .var)), fun _ => rfl⟩
  eval := by
    have input : PTime (ext enc fun t => Str (O t).len × Str (l t)) fun p => p.2 := .var
    exact polyTime_iff_ptime.2 (ptime_call eval PTime.self.weaken (ptime_append input.fst input.snd))

theorem obfuscation_exponential (h : ThreeXors.ObfuscatorExists) : ObfuscationExists (AtSize (2 ^ ·)) := by
  obtain ⟨O, N, obf, eval, secure⟩ := h
  refine ⟨_, _, isEfficient_toObfuscator .self obf eval, ?_⟩
  filter_upwards [eventually_gt_atTop N] with n large
  exact ⟨correct_toObfuscator (secure n large.le).1 (by omega), hides_toObfuscator (secure n large.le).2 (by omega)⟩

/-! ## The two cases of the main theorem -/

variable {T : (ℕ → ℕ → Prop) → Prop}

theorem polynomial_case (h : ThreeXors.GivesPublicKeys T) (hT : ∀ j, T (ThreeXors.polynomialSize j)) :
    CCAEncryptionExists Polynomially := encryption_polynomial (h.1 hT)

theorem subexponential_case (h : ThreeXors.GivesPublicKeys T) {s : ℕ} (hs : 0 < s)
    (hT : T (ThreeXors.subexponentialSize s)) :
    ObfuscationExists (AtSize (2 ^ ·)) ∧ CCAEncryptionExists (AtSize (2 ^ ·)) :=
  (h.2 s hs hT).2.imp obfuscation_exponential encryption_exponential

end Bridges
