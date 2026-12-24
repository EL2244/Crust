import NoAdvice.General.OneScale
import NoAdvice.General.Regimes
import NoAdvice.General.TwoScales
import NoAdvice.PublicKeys.SecurityParameter

/-! # The general theorem

Pads, a weak pseudorandom function and a hard hint problem give key encapsulation and obfuscation. The schemes do not
depend on the three objects. If the objects resist algorithms, so do the schemes, with a polynomial loss in time. -/

open scoped Classical

noncomputable section
namespace NoAdvice
open Pke Unif

/-- **The general theorem** (Theorem 8.2). For all large constants there is one encapsulation and one obfuscator for
every scale, and they are secure in every context in which the three objects are. -/
theorem general_theorem : ∃ E, 0 < E ∧ FromThreeObjects E fun Hyp => GivesEncapsulation Hyp ∧ GivesObfuscator Hyp := by
  -- At each scale there are noisy tables and a generator.
  obtain ⟨E, pos, F, scales⟩ := one_scale
  obtain ⟨l, hl, few, supply⟩ := F.exists_supply
  -- Each scheme says how much a compressing obfuscator has to save.
  let e := ext F.code fun _ => List F2 × List F2
  have small : PTree e fun q => F.small q.1 := F.ptree_small.pull _ ptree_ext
  have same : PTree (fun q : Σ _, List F2 × List F2 => F.small q.1) fun q => F.small q.1 := .self
  have step := F.uStep.pull _ same
  obtain ⟨c₁, hc₁, encapsulate⟩ := givesEncapsulation (G := fun q : Σ _ : F.Pair, _ => F.generator.G q.1.2) small
    (hl.pull _ same) step.seed step.ptime (few.pull _ ptree_ext)
  obtain ⟨c₂, hc₂, obfuscate⟩ := givesObfuscator (G := fun q : Σ _ : F.Pair, _ => F.generator.G q.1.2) small
    (hl.pull _ same) step.seed step.ptime (few.pull _ ptree_ext)
  -- It saves that much at two scales that are far enough apart, and the constants can be chosen so that they are.
  obtain ⟨_, X, supplies⟩ := supply _ (hc₁.add hc₂)
  refine ⟨E, pos, fun x => (scales X.κ x).imp fun j₀ h j large g two le D deep => ?_⟩
  obtain ⟨S⟩ := h j large g two le D deep
  obtain ⟨C, ⟨T⟩⟩ := S.exists_twoScales
  exact ⟨C, _, Nat.succ_pos _, encapsulate X.time ((supplies T).less fun _ => Nat.le_add_right ..),
    obfuscate X.time ((supplies T).less fun _ => Nat.le_add_left ..)⟩

/-- The assumption `Hard` gives the three objects. If it holds against the time T, then the objects at the scale z are
secure for inputs up to T (z / F). -/
def GivesThreeObjects (E x j g : ℕ) (Hard : (ℕ → ℕ) → Prop) : Prop :=
  ∃ D ≤ x * (j + 1), ∀ Y, 0 < Y → ∃ F z₀, 0 < F ∧ ∀ T, Regime T → HardAgainst Hard T →
    ∀ {α : Type} [HasInput α] {e : α → Unif.Tree} {z : α → ℕ}, (PTime e fun a => 2 ^ z a) → (∀ a, z₀ ≤ z a) →
      (WithinBudget T fun a => z a / F) → ThreeObjects E x j g D Y e z

/-- Tags of t² bits cannot be guessed in time 2^O(t). -/
theorem negligible_tags [HasInput ℕ] (short : ∀ t : ℕ, (input t).size + 1 ≤ 2 ^ (t + 2)) :
    Negligible input fun t : ℕ => 1 / 2 ^ t ^ 2 := by
  refine Negligible.of_input (fun _ => by positivity) fun c => ⟨2 ^ (c + 4), fun t big => ?_⟩
  have large : c + 4 ≤ t + 2 := (Nat.pow_le_pow_iff_right one_lt_two).1 (big.trans (Nat.le_of_succ_le (short t)))
  have square : (t + 2) * c ≤ t ^ 2 := by linarith [Nat.mul_le_mul_left t large]
  rw [mul_one_div, div_le_one (by positivity)]
  exact_mod_cast (Nat.pow_le_pow_left (short t) c).trans ((pow_mul ..).ge.trans (Nat.pow_le_pow_right two_pos square))

/-- If the assumption allows the time `B t` at keys of length polynomial in t, then the schemes at the security
parameter t resist every time `S j t` that is polynomial in `B t`. The tags of the encryption scheme need B t ≤ 2^t. -/
theorem schemes_of_three_objects : ∃ E, 0 < E ∧ ∀ x, ∃ j₀, ∀ j ≥ j₀, ∀ g, 2 ≤ g → g ^ g ≤ 2 ^ j →
    ∀ Hard, GivesThreeObjects E x j g Hard →
    ∀ {T B : ℕ → ℕ} {s : ℕ} {inputs S : ℕ → ℕ → ℕ}, Regime T → HardAgainst Hard T →
      (∀ t, t ≤ B t ∧ B t ≤ T (scaleFor s t)) → (PTime (fun t => enc (B t)) fun t => t) →
      (∀ j, PTime (fun t => enc (B t)) (S j)) → (∀ j t, 0 < t → 0 < S j t) →
      (∀ i, PTime (fun t => enc (B t)) (inputs i)) → (∀ i, PBound (fun t => enc (B t)) fun t => 2 ^ inputs i t) →
      ((∀ t, B t ≤ 2 ^ t) → EncryptionExists S) ∧
      ∀ (Given : ℕ × ℕ → Type) [∀ a, Coded (Given a)] [∀ a, Finite (Given a)],
        (∀ i, Listed (ext (fun t => enc (B t)) fun t => Fin (inputs i t + 1)) fun p => Given (p.2, p.1)) →
        ObfuscatorExists Given inputs S := by
  obtain ⟨E, Epos, general⟩ := general_theorem
  refine ⟨E, Epos, fun x => (general x).imp fun j₀ h => ?_⟩
  intro j large g two le Hard ⟨D, deep, gives⟩ T B s inputs S regime hard bounds ht hS pos hl steps
  obtain ⟨C, Y, Ypos, encapsulation, obfuscator⟩ := h j large g two le D deep
  obtain ⟨F, z₀, Fpos, objects⟩ := gives Y Ypos
  -- The input of the reduction is B t in unary.
  let _ : HasInput ℕ := ⟨fun t => enc (B t)⟩
  have size (t : ℕ) : (input t).size = 2 * B t + 1 := size_enc_nat _
  have long (t : ℕ) : t ≤ (input t).size := by have := (bounds t).1; rw [size]; omega
  have short (small : ∀ t, B t ≤ 2 ^ t) (t : ℕ) : (input t).size + 1 ≤ 2 ^ (t + 2) := by
    have := small t
    have := Nat.two_pow_pos t
    rw [size, pow_add]
    omega
  -- At a scale that is a large multiple of log t, this input is within the budget of the three objects.
  have hyp {γ : Type} [HasInput γ] {e : γ → Unif.Tree} (t m : γ → ℕ) (same : ∀ a, input a = input (t a))
      (_ : PTree e fun a => budget id (m a)) (big : ∀ a, scaleFor (F * s + z₀ + 1) (t a) ≤ m a) :
      ThreeObjectsFrom E x j g D C Y e m := by
    have multiple (a) : scaleFor s (t a) * F ≤ m a := le_trans (by
      rw [scaleFor, scaleFor, mul_comm, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)) (big a)
    have large (a) : z₀ ≤ m a := le_trans (by omega) ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (big a))
    have within {z : γ → ℕ} (le : ∀ a, m a ≤ z a) : WithinBudget T fun a => z a / F := fun a =>
      ⟨_, (bounds _).2.trans (regime.mono ((Nat.le_div_iff_mul_le Fpos).2 ((multiple a).trans (le a)))), same a⟩
    exact ⟨((within fun _ => le_rfl).negligible regime e).longer_key fun _ => Nat.div_le_self .., fun z hz range =>
      objects T regime hard hz (fun a => (large a).trans (range a).1) (within fun a => (range a).1)⟩
  exact ⟨fun le => encapsulation.encryptionExists long ht (Nat.succ_pos _) hS pos hyp (negligible_tags (short le)),
    fun _ _ _ => obfuscator.obfuscatorExists long ht (Nat.succ_pos _) hS pos hyp hl steps⟩

/-- **An assumption that gives the three objects gives encryption and obfuscation** (Proposition 9.8), against
polynomial time and against subexponential time. -/
theorem public_keys_of_three_objects : ∃ E, 0 < E ∧ ∀ x, ∃ j₀, ∀ j ≥ j₀, ∀ g, 2 ≤ g → g ^ g ≤ 2 ^ j →
    ∀ Hard, GivesThreeObjects E x j g Hard → GivesPublicKeys Hard := by
  obtain ⟨E, Epos, schemes⟩ := schemes_of_three_objects
  refine ⟨E, Epos, fun x => (schemes x).imp fun j₀ h j large g two le Hard gives => ⟨fun hard => ?_, ?_⟩⟩
  · have log : PTime (enc : ℕ → Unif.Tree) fun t => Nat.log 2 t := ptree_budget_log.fst
    have power : PTime (enc : ℕ → Unif.Tree) fun t => 2 ^ Nat.log 2 t := ptree_budget_log.snd
    have both := h j large g two le Hard gives (B := fun t => t) (s := 1) regime_polynomial hard
      (fun t => ⟨le_rfl, le_scaleFor one_pos t⟩) .self (fun j => PTime.powConst .self j)
      (fun _ _ pos => Nat.pow_pos pos) (fun i => (PTime.const i).mulNat log) fun i => (power.two_pow_mul i).pbound
    exact ⟨both.1 fun _ => Nat.lt_two_pow_self.le, both.2 _ fun _ => .const Unit⟩
  · intro r pos hard
    -- The reduction has the time 2^O(t) for encryption, and 2^O(t²) for obfuscation.
    have within (c t : ℕ) : t ^ c ≤ 2 ^ (scaleFor (2 * r * c) t / (2 * r)) := by
      rw [scaleFor, mul_assoc, Nat.mul_div_cancel_left _ (by omega), mul_comm, pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two t).le c
    have schemes (c : ℕ) (one : c ≠ 0) (ht : PTime (fun t : ℕ => enc (2 ^ t ^ c)) fun t => t) :=
      have bound : PBound (fun t : ℕ => enc (2 ^ t ^ c)) fun t => 2 ^ t :=
        (PTime.pbound PTree.self).two_pow_of_le fun t => Nat.le_self_pow one t
      h j large g two le Hard gives (B := fun t => 2 ^ t ^ c) (s := 2 * r * c) (inputs := fun _ t => t)
        (S := fun j t => 2 ^ (j * t)) (regime_subexponential pos) hard
        (fun t => ⟨(Nat.le_self_pow one t).trans Nat.lt_two_pow_self.le, Nat.pow_le_pow_right two_pos (within c t)⟩) ht
        (fun j => (PTime.powNat (.const 2) ht bound).two_pow_mul j) (fun _ _ _ => Nat.two_pow_pos _) (fun _ => ht)
        fun _ => bound
    have log (c : ℕ) : PTime (fun t : ℕ => enc (2 ^ t ^ c)) fun t => t ^ c :=
      (PTime.log2 PTree.self).congr fun _ => Nat.log2_two_pow.symm
    have ht : PTime (fun t : ℕ => enc (2 ^ t ^ 2)) fun t => t := (log 2).sqrt.congr fun t => (Nat.sqrt_eq' t).symm
    refine ⟨(schemes 1 one_ne_zero ((log 1).congr fun t => (pow_one t).symm)).1 fun t => by rw [pow_one],
      (schemes 2 two_ne_zero ht).2 _ fun _ => .piConst F2
        (listed_wiring (a := fun p : Σ t, Fin (t + 1) => (p.2, p.1)) ?_ (fun p => Nat.le_of_lt_succ p.2.2) ?_)⟩
    · exact (PTime.var (ι := fun t => Fin (t + 1))).finVal.pair ht.weaken
    · exact (PTime.pbound PTree.self).pull _ ptree_ext

end NoAdvice
