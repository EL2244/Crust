import Join.DecoderCoins
import LayoutProtocol.DrawFactor
/-! Rows of the protocol: Σ = GF(2^16), L = GF(2^128), classes of r of size at least 2^(128 - tb), draw factor 1 + 2^-fb. -/
open Finset Polynomial Classical
namespace LoggedLedger.ApprovalProof
open ClaimLayer ClaimLayer.LayerProofs

/-- S strata of P points, l opened, k symbols a row, η rows of R, s repetitions, at most n gates and m claims. -/
structure Row where
  (S P l k η s n m tb fb lam : ℕ)
def ch (n k : ℕ) : ℕ := n.descFactorial k / k.factorial
theorem ch_eq (n k) : ch n k = n.choose k := (Nat.choose_eq_descFactorial_div_factorial n k).symm
namespace Row
variable (r : Row)
def d := r.k + r.l - 1
def A := r.d + r.k + 1
def e := r.k / 2
noncomputable def fac : ℝ := 1 + 1 / 2 ^ r.fb
noncomputable def epsR : ℝ := ((2 * r.n + r.m : ℕ) / 2 ^ (128 - r.tb) : ℝ) ^ r.s
def One : Prop := (ch (r.S * r.P) (r.d + 2) * (r.d + 2) * (2 ^ (128 - r.tb)) ^ r.s +
  ch (r.S * r.P) (r.d + 1) * (2 * r.n + r.m) ^ r.s * (2 ^ 16) ^ r.η) * 2 ^ r.lam ≤
  ch r.A (r.d + 1) * (2 ^ 16) ^ r.η * (2 ^ (128 - r.tb)) ^ r.s
def Exact : Prop := 0 < r.S ∧ (2 ^ r.fb + 1) * (∑ j ∈ range (r.l + 1), ch ((r.A - 1) % r.S) j * ((r.A - 1) / r.S + 1) ^ j *
  (ch (r.S - (r.A - 1) % r.S) (r.l - j) * ((r.A - 1) / r.S) ^ (r.l - j))) * 2 ^ r.lam ≤ 2 ^ r.fb * (ch r.S r.l * r.P ^ r.l)
def Plain : Prop := (2 ^ r.fb + 1) * (r.A - 1) ^ r.l * 2 ^ r.lam ≤ 2 ^ r.fb * (r.S * r.P) ^ r.l
def Holds : Prop := r.One ∧ r.lam < 128 ∧ r.Exact
instance : Decidable r.One := by unfold One; infer_instance
instance : Decidable r.Exact := by unfold Exact; infer_instance
instance : Decidable r.Plain := by unfold Plain; infer_instance
theorem e_ok : r.d + 1 + 2 * r.e ≤ r.A := by unfold e A; omega
theorem epsR_nn : 0 ≤ r.epsR := by unfold epsR; positivity
/-- The error of the gate test at this row. -/
theorem prod_le {S L : Type} [Fintype S] (Rs : S → Finset L) (hs : Fintype.card S = r.s)
    (hR : ∀ σ, 2 ^ (128 - r.tb) ≤ #(Rs σ)) {n m : ℕ} (hn : n ≤ r.n) (hm : m ≤ r.m) :
    ∏ σ, ((2 * n + m - 1 : ℕ) : ℝ) / #(Rs σ) ≤ r.epsR := by
  rw [epsR, ← hs, ← card_univ, ← prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun σ _ => div_le_div₀ (by positivity) (by exact_mod_cast by omega)
    (by positivity) (by exact_mod_cast hR σ)
variable {r}
theorem One.le (h : r.One) :
    epsA (r.S * r.P) r.d r.A (2 ^ 16) r.η + Lam (r.S * r.P) r.d r.A * r.epsR ≤ 1 / 2 ^ r.lam := by
  have c : (0 : ℝ) < r.A.choose (r.d + 1) := by exact_mod_cast Nat.choose_pos (by unfold A; omega)
  simp only [One, ch_eq] at h
  have h' := (Nat.cast_le (α := ℝ)).2 h
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) _) ?_
  rw [Lam, epsR, div_pow, div_mul_div_comm, div_mul_div_comm, div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at h' ⊢
  linear_combination (r.A.choose (r.d + 1) : ℝ) * h'
theorem two (h : r.lam < 128) : (2 : ℝ) / (2 ^ 128 : ℕ) ≤ 1 / 2 ^ r.lam := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_succ']
  exact_mod_cast Nat.pow_le_pow_right two_pos h
end Row

section fib
variable {L Y : Type} [AddCommGroup L] [AddCommGroup Y] [Fintype L] [Fintype Y] (π : L →+ Y) (sec : Y → L)
  (h : ∀ y, π (sec y) = y) (c : Y)
/-- The class of r with π r = c (π: low bits of the trace), and the map of a uniform word into it. -/
noncomputable def fib : Finset L := {r | π r = c}
noncomputable def split : L ≃ fib π c × Y where
  toFun r := (⟨r + sec (c - π r), by simp [fib, h]⟩, π r)
  invFun z := z.1.1 - sec (c - z.2)
  left_inv r := by simp
  right_inv z := by have := (mem_filter.1 z.1.2).2; ext <;> simp [h, this]
end fib

section draw
variable {St Pt Wd : Type} [Fintype St] [Fintype Pt] [Fintype Wd] {l : ℕ}
theorem factor20 {n : ℕ} (hn : n ≤ 64) (hl : l ≤ 63) : (1 + n / (2 ^ 32 : ℕ) : ℝ) ^ l ≤ 1 + 1 / 2 ^ 20 := by
  have : (n : ℝ) ≤ 64 := by exact_mod_cast hn
  calc _ ≤ (1 + 64 / (2 ^ 32 : ℕ) : ℝ) ^ l := by gcongr
    _ ≤ (1 + 64 / (2 ^ 32 : ℕ) : ℝ) ^ 63 := pow_le_pow_right₀ (by norm_num) hl
    _ ≤ _ := by norm_num
end draw

/-- A row, with a draw factor of 1 + 2^-20. It needs the exact count. -/
def rowF : Row := ⟨64, 16, 35, 32, 25, 4, 4096, 64, 3, 20, 120⟩
end LoggedLedger.ApprovalProof
