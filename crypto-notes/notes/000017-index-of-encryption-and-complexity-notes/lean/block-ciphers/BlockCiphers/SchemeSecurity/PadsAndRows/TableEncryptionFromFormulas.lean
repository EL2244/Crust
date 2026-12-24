import BlockCiphers.SchemeSecurity.PadsAndRows.DecryptionByBranchingPrograms
import BlockCiphers.SchemeSecurity.PadsAndRows.DecryptionInFewLayers
import BlockCiphers.SumsOfProducts.NumberOnTheForehead.ForeheadFormOfFormulas
import ThreeXors.IndependentFactors.ShallowCircuit.MonotonicityOfCarrying

/-! A pseudorandom function in NC¹ encrypts tables under pairs of labels, with a decrypting circuit that has few
layers and another that has no scalar gates (`carries_of_inNC1`). The proof writes the function both as a branching
program and as a sum of short products whose factors each read little information about the argument. -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 1024

namespace Pke.Keys

open Filter

/-- Take a family in NC¹ with keys of `n ^ e` bits, on arguments of `4 * n + 3` bits. It has a program of
polynomial size, and it is a sum of products of `τ = n ^ (1 / b)` factors, where every factor reads `n ^ α`
bits of information and `α < 1`. -/
private theorem exists_normal_form {F : Notions.Family} (hF : Notions.InNC1 F) {e b : ℕ} (he : 2 ≤ e)
    (hb : 0 < b) : ∃ (B U : ℕ → ℕ) (α γ : ℝ), α < 1 ∧ UpExp U α ∧ UpExp B γ ∧ ∀ᶠ n in atTop, 4 * n + 3 ≤ n ^ e ∧
      HasProg (fun p : V (n ^ e) × V (4 * n + 3) => curryFamily F (n ^ e) p.1 (resize _ _ p.2)) (B n) ∧
      ∃ u ≤ U n, ∃ (view : Fin (b.nthRoot n) → V (4 * n + 3) → V u)
        (χ : V (b.nthRoot n ^ 2) → Fin (b.nthRoot n) → V u → V (n ^ e) → F2),
        ∀ k x, curryFamily F (n ^ e) k (resize _ _ x) = ∑ ν, ∏ j, χ ν j (view j x) k := by
  obtain ⟨m, d, φ, ⟨c, size⟩, eq⟩ := hF
  set A := e * (c + 1)
  set A' := (b + 1) * A
  have hA : 1 ≤ A := Nat.mul_pos (by omega) c.succ_pos
  obtain ⟨e', t₀, he', nf⟩ := NormalForm.nfStatement (A' * (2 * A' + 2)) (3 * A' + 1)
  have hb' : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have low : LowExp b.nthRoot (1 / b) := LowExp.id.nthRoot hb
  have large := low.tendsto (by positivity)
  have scale : ∀ᶠ n : ℕ in atTop, n ≤ b.nthRoot n ^ (b + 1) :=
    UpExp.id.eventually_le (low.pow _) (by rw [mul_one_div, one_lt_div hb']; simp)
  have letters : UpExp (fun n => 4 * n + 3) 1 := by growth
  have room : ∀ᶠ n : ℕ in atTop, 4 * n + 3 ≤ n ^ 2 := by growth
  refine ⟨fun n => n ^ (3 * A), fun n => e'.nthRoot ((4 * n + 3) ^ e' / b.nthRoot n), _, _, ?_,
    ((letters.pow e').div low).nthRoot he', UpExp.id.pow _, ?_⟩
  · rw [div_lt_one (Nat.cast_pos.2 he'), mul_one]
    exact sub_lt_self _ (by positivity)
  filter_upwards [Align.hasProg_and_inW_of_formula hA, scale, room, eventually_ge_atTop 2,
    large.eventually (Align.hasProg_and_inW_of_formula (A := A') (Nat.mul_pos b.succ_pos hA)),
    large.eventually_ge_atTop t₀, large.eventually_gt_atTop 0] with n prog scale room hn classW ht₀ ht
  set t := b.nthRoot n
  have room := room.trans (Nat.pow_le_pow_right (by omega) he)
  have hlam : 2 ≤ n ^ e := by omega
  have formula : (m (n ^ e) + 2) ^ d (n ^ e) ≤ n ^ A :=
    ((size _).trans (add_le_pow_succ hlam le_rfl (Nat.lt_pow_self hlam).le le_rfl)).trans_eq (pow_mul ..).symm
  have hnt : n ^ A ≤ t ^ A' := pow_le_pow_mul scale A
  have key : n ^ e ≤ t ^ (3 * A' + 1) :=
    ((Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right e c.succ_pos)).trans hnt).trans
      (Nat.pow_le_pow_right ht (by omega))
  have htn : t ≤ n := (Nat.le_self_pow hb.ne' t).trans (Nat.pow_nthRoot_le (.inl hb.ne'))
  obtain ⟨u, hu, D, hD⟩ := nf t ht₀ (Fin (4 * n + 3)) (by simp; omega) (by simpa using room.trans key)
  obtain ⟨χ, -, form⟩ := hD (Fin (n ^ e)) (by simpa using key) _
    ((classW _ _ _ (φ (n ^ e)) (formula.trans hnt)).2.comp_affine
      (f := fun p : V (4 * n + 3) × V (n ^ e) => Fin.append p.2 (resize _ _ p.1)) (IsProj.isAffine (by fun_prop)))
  simp only [curryFamily, eq]
  refine ⟨room, (prog _ _ _ (φ (n ^ e)) formula).1.comp_affine (IsProj.isAffine (by fun_prop)), u, ?_,
    fun j => D.window j, fun ν j v k => χ ν j (v, k), fun k x => form x k⟩
  exact (Nat.le_nthRoot_iff he'.ne').2 ((Nat.le_div_iff_mul_le ht).2 (by simpa using hu))

/-- The two programs for a fixed value of the parameters. Every set has at most `2 ^ n` elements, and the number
of gates per item is bounded by `T`. -/
private theorem carries_of_normal_form : ∃ C, ∀ {R V Car : Type} [Bits R] [Fintype V] [Fintype Car]
    {n lam B B' y d h τ u T s s' : ℕ} {ε : ℝ} {φ : R × (V → F2) → V → Pke.V lam}
    {G : Pke.V lam → Pke.V (4 * n + 3) → F2} (win : Car → Finset (Fin n)) (pair : Car → V × V)
    {view : Fin τ → Pke.V (4 * n + 3) → Pke.V u} {χ : Pke.V h → Fin τ → Pke.V u → Pke.V lam → F2},
    HasProgs φ B' → HasProg (fun p : Pke.V lam × Pke.V (4 * n + 3) => G p.1 p.2) B → Pseudorandom s ε G →
    (∀ k x, G k x = ∑ ν, ∏ j, χ ν j (view j x) k) → len R ≤ 2 ^ n → Fintype.card V ≤ 2 ^ n →
    Fintype.card Car ≤ 2 ^ n → 3 ≤ n → lam + (4 * n + 3) + B + B' + 2 ≤ y → y ^ 3 ≤ 2 ^ d →
    2 ^ (h + u) * ((d + 1) * (y ^ 3 + 2) ^ 3 * (τ + 1)) ≤ T → T ≤ 2 ^ n → 3 * s' + 2 ^ (C * n) ≤ s →
    (∃ w : Wiring Car, (∀ γ, w.rank γ < d + τ) ∧
      Fintype.card w.Gate ≤ T * (Fintype.card Car + Fintype.card V ^ 2) ∧
      Carries φ win pair w (2 ^ (C * n)) s' (2 ^ (C * n) * ε)) ∧
    ∃ w : Wiring Car, (∀ γ, w.item γ ≠ none) ∧ Fintype.card w.Gate ≤ T * Fintype.card Car ∧
      Carries φ win pair w (2 ^ (C * n)) s' (2 ^ (C * n) * ε) := by
  obtain ⟨k, programs⟩ := carryProgramsStatement
  obtain ⟨k', levels⟩ := carryLevelsStatement
  refine ⟨2 * (k + k') + 3, ?_⟩
  intro R V Car _ _ _ n lam B B' y d h τ u T s s' ε φ G win pair view χ hφ prog prg form hR hV hCar hn hy hd hT hTM hs
  have cast : (2 : ℝ) ^ ((2 * (k + k') + 3) * n) = (2 ^ ((2 * (k + k') + 3) * n) : ℕ) := by norm_cast
  have code : Fintype.card V ^ 2 * 2 ^ n ≤ 2 ^ (3 * n) := by
    rw [pow_mul' 2 3 n, pow_succ _ 2]
    gcongr
  have hM : 8 ≤ 2 ^ n := Nat.pow_le_pow_right (n := 2) (i := 3) two_pos hn
  have hCar' : Fintype.card Car ≤ 2 ^ (3 * n) := hCar.trans (Nat.pow_le_pow_right two_pos (by omega))
  have address : 3 * n + Fintype.card (Fin n) + 3 ≤ 4 * n + 3 := by simp; omega
  rw [cast]
  rw [pow_mul'] at hs ⊢
  have window : 2 ^ Fintype.card (Fin n) ≤ 2 ^ n := by simp
  generalize 2 ^ n = M at *
  -- the factors in the bound on the number of gates
  have part {a b c e : ℕ} (ha : a ≤ 2 ^ (h + u)) (hb : b ≤ d + 1) (hc : c ≤ (y ^ 3 + 2) ^ 3) (he : e ≤ τ + 1) :
      a * (b * c * e) ≤ T := le_trans (by gcongr) hT
  have one := Nat.one_le_two_pow (n := h + u)
  have one' : 1 ≤ (y ^ 3 + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have cells : 2 ^ (h + u) * τ ≤ M := by simpa using (part le_rfl (b := 1) (by omega) one' τ.le_succ).trans hTM
  have names : 2 ^ (h + u) ≤ M := by simpa using (part le_rfl (b := 1) (e := 1) (by omega) one' (by omega)).trans hTM
  have hτ : τ ≤ M := by simpa using (part one (b := 1) (by omega) one' τ.le_succ).trans hTM
  have hdM : d ≤ M := by simpa using (part one (e := 1) d.le_succ one' (by omega)).trans hTM
  have square : (y ^ 3 + 2) ^ 2 ≤ T := by
    simpa using part one (b := 1) (e := 1) (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_succ 2)) (by omega)
  have hyM : y ≤ M := ((Nat.le_self_pow (by decide) y).trans <| (Nat.le_add_right _ 2).trans <|
    Nat.le_self_pow (by decide) _).trans (square.trans hTM)
  have size {j : ℕ} (hj : j ≤ k + k') : 4 * (M ^ 2) ^ j ≤ M ^ (2 * (k + k') + 3) := by
    rw [← pow_mul, add_comm _ 3, pow_add]
    exact Nat.mul_le_mul (by monomial_bound hM) (Nat.pow_le_pow_right (by omega) (by omega))
  have loss {a : ℕ} (ha : a ≤ M ^ 3) : a * ε ≤ (M ^ (2 * (k + k') + 3) : ℕ) * ε :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ha.trans (Nat.pow_le_pow_right (by omega) (by omega)))) prg.nonneg
  have pos (j : ℕ) : 1 ≤ (M ^ 2) ^ j := Nat.one_le_pow _ _ (by positivity)
  constructor
  · obtain ⟨w, rank, gates, carries⟩ := levels (Z := M ^ 2) (s' := s') win pair hφ prog prg form hCar'
      ((Nat.mul_le_mul_left _ cells).trans code) address hy hd (by monomial_bound hM)
      (by have := size (k'.le_add_left k); have := pos k'; omega)
    refine ⟨w, rank, gates.trans ?_, carries.mono (by have := size (k'.le_add_left k); omega) le_rfl ?_⟩
    · refine le_trans ?_ (Nat.mul_le_mul_right _ (part le_rfl le_rfl le_rfl τ.le_succ))
      calc _ ≤ (Fintype.card Car * ((d + 1) * (y ^ 3 + 2) ^ 3) + Fintype.card V ^ 2 * (d + 1) * (y ^ 3 + 2) ^ 3) *
            (2 ^ (h + u) * τ) := by
            gcongr
            exacts [Nat.le_mul_of_pos_right _ (by positivity), d.le_succ, by omega]
        _ = _ := by ring
    · exact_mod_cast loss (a := Fintype.card V + 4 * Fintype.card V ^ 2) (by monomial_bound hM)
  · obtain ⟨w, item, gates, carries⟩ := programs (Z := M ^ 2) (s' := s') win pair hφ prog prg hCar' address hy
      (by monomial_bound hM) (by have := size (k.le_add_right k'); have := pos k; omega)
    exact ⟨w, item, gates.trans ((Nat.mul_le_mul_left _ square).trans_eq (mul_comm ..)),
      carries.mono (by have := size (k.le_add_right k'); omega) le_rfl (loss (by monomial_bound hM))⟩

/-- The number of levels has growth at most `n ^ β`, and the logarithm of the number of gates per item has growth
at most `n ^ α` with `α < 1`. -/
theorem carries_of_inNC1 {F : Notions.Family} (hF : Notions.InNC1 F) {e : ℕ} (he : 2 ≤ e) (A : ℕ) {β : ℝ}
    (hβ : 0 < β) : ∃ (lv t : ℕ → ℕ) (α : ℝ) (C : ℕ), α < 1 ∧ UpExp lv β ∧ UpExp t α ∧ ∀ᶠ n in atTop,
      ∀ {R V Car : Type} [Bits R] [Fintype V] [Fintype Car] (φ : R × (V → F2) → V → Pke.V (n ^ e))
        (win : Car → Finset (Fin n)) (pair : Car → V × V) (s s' : ℕ) (ε : ℝ), len R ≤ 2 ^ n →
        Fintype.card V ≤ 2 ^ n → Fintype.card Car ≤ 2 ^ n → HasProgs φ (n ^ A) →
        Pseudorandom s ε (curryFamily F (n ^ e)) → 3 * s' + 2 ^ (C * n) ≤ s →
        (∃ w : Wiring Car, (∀ γ, w.rank γ < lv n) ∧
          Fintype.card w.Gate ≤ 2 ^ t n * (Fintype.card Car + Fintype.card V ^ 2) ∧
          Carries φ win pair w (2 ^ (C * n)) s' (2 ^ (C * n) * ε)) ∧
        ∃ w : Wiring Car, (∀ γ, w.item γ ≠ none) ∧ Fintype.card w.Gate ≤ 2 ^ t n * Fintype.card Car ∧
          Carries φ win pair w (2 ^ (C * n)) s' (2 ^ (C * n) * ε) := by
  obtain ⟨C, carries⟩ := carries_of_normal_form
  obtain ⟨b, hb⟩ := exists_nat_gt (max 3 β⁻¹)
  have hb3 : (3 : ℝ) < b := (le_max_left ..).trans_lt hb
  have hb0 : 0 < b := Nat.cast_pos.1 (zero_lt_three.trans hb3)
  obtain ⟨B, U, α, γ, hα, hU, hB, form⟩ := exists_normal_form hF he hb0
  -- y bounds the keys, arguments and programs; there are d + τ levels; q is the polynomial part of the gate count
  let y (n : ℕ) := n ^ e + (4 * n + 3) + B n + n ^ A + 2
  let d (n : ℕ) := Nat.clog 2 (y n ^ 3)
  let q (n : ℕ) := (d n + 1) * (y n ^ 3 + 2) ^ 3 * (b.nthRoot n + 1)
  let t (n : ℕ) := b.nthRoot n ^ 2 + U n + Nat.clog 2 (q n)
  obtain ⟨_, hy⟩ : ∃ γ', UpExp y γ' := ⟨_, by repeat' growth_step⟩
  have hτ : UpExp b.nthRoot (1 / b) := UpExp.id.nthRoot hb0
  have hd : UpExp d 0 := (hy.pow 3).clog
  have hq : UpExp (fun n => Nat.clog 2 (q n)) 0 := UpExp.clog (by repeat' growth_step)
  have hτ2 : UpExp (fun n => b.nthRoot n ^ 2) (2 / 3) := (hτ.pow 2).mono (by
    rw [mul_one_div]; gcongr; norm_num)
  have ht : UpExp t (max α (2 / 3)) :=
    ((hτ2.mono (le_max_right ..)).add (hU.mono (le_max_left ..))).add (hq.mono (le_max_of_le_right (by norm_num)))
  have hα' : max α (2 / 3) < 1 := max_lt hα (by norm_num)
  refine ⟨fun n => d n + b.nthRoot n, t, _, C, hα', (hd.mono hβ.le).add (hτ.mono ?_), ht, ?_⟩
  · rw [one_div]
    exact inv_le_of_inv_le₀ hβ ((le_max_right ..).trans hb.le)
  filter_upwards [form, ht.eventually_le LowExp.id hα', eventually_ge_atTop 3] with n ⟨room, prog, u, hu, _, _, form⟩
    htn hn R V Car _ _ _ φ win pair s s' ε hR hV hCar hφ secure
  exact carries (y := y n) win pair hφ prog (secure.restrict (resize_injective room)) form hR hV hCar hn le_rfl
    (Nat.le_pow_clog one_lt_two _)
    ((Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.add_le_add_left hu _))
      (Nat.le_pow_clog one_lt_two (q n))).trans_eq (pow_add ..).symm)
    (Nat.pow_le_pow_right two_pos htn)

end Pke.Keys
