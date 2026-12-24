import Vrf.Vole.AesHide.Proof.Ahead
import Vrf.Vole.AesHide.Proof.Two
import Vrf.Vole.AesHide.Proof.Last2
import Vrf.Vole.AesHide.Proof.Figures
import Vrf.Vole.AesHide.Proof.Stuck
import Vrf.Vole.AesHide.Proof.Keyed
/-! # The AES trees hide (designs/d-symmetric/proofs.md, section 11) -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk
open scoped ENNReal

theorem finite_pt (P : Params) [Finite P.St] [Finite P.Y] [Finite P.Lane] : Finite (Pt P) := by
  let f : P.St ⊕ (Dg × Blk) ⊕ P.Lane ⊕ (Dg × (Fin 8 → Dg) × P.Y × P.S.Fix × (P.G.E → Bits P.S.Mask)) ⊕
      (Dg × (Fin 4 → P.G.K) × (Fin 4 → P.G.K)) ⊕ (Dg × (Fin P.dm → P.G.K) × P.G.K) ⊕ (Dg × Fin (2 ^ 32)) → Pt P := fun
    | .inl s => .salt s | .inr (.inl x) => .coins x.1 x.2 | .inr (.inr (.inl x)) => .lane x
    | .inr (.inr (.inr (.inl x))) => .first x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
    | .inr (.inr (.inr (.inr (.inl x)))) => .second x.1 x.2.1 x.2.2
    | .inr (.inr (.inr (.inr (.inr (.inl x))))) => .third x.1 x.2.1 x.2.2
    | .inr (.inr (.inr (.inr (.inr (.inr x))))) => .delta x.1 x.2
  have : Finite P.S.Fix := (fun S : Shape => (inferInstance : Finite S.Fix)) P.S
  have : Finite (Dg × (Fin 8 → Dg) × P.Y × P.S.Fix × (P.G.E → Bits P.S.Mask)) := inferInstance
  have : Finite ((Dg × (Fin 4 → P.G.K) × (Fin 4 → P.G.K)) ⊕ (Dg × (Fin P.dm → P.G.K) × P.G.K) ⊕ (Dg × Fin (2 ^ 32))) := inferInstance
  refine Finite.of_surjective f fun z => ?_
  cases z with
  | salt s => exact ⟨.inl s, rfl⟩
  | coins a b => exact ⟨.inr (.inl (a, b)), rfl⟩
  | lane x => exact ⟨.inr (.inr (.inl x)), rfl⟩
  | first a b c d e => exact ⟨.inr (.inr (.inr (.inl (a, b, c, d, e)))), rfl⟩
  | second a b c => exact ⟨.inr (.inr (.inr (.inr (.inl (a, b, c))))), rfl⟩
  | third a b c => exact ⟨.inr (.inr (.inr (.inr (.inr (.inl (a, b, c)))))), rfl⟩
  | delta a b => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (a, b)))))), rfl⟩
theorem frac (a b : ℕ) : (a : ℝ≥0∞) / 2 ^ b = .ofReal (a / 2 ^ b) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
theorem start_le (P : Params) (ν q n : ℕ) (x : ℝ≥0∞) (y : ℝ) (hy : 0 ≤ y) (N : ℕ) (hN : N = q + n * (3 * nvHide P))
    (h : x + 2 * ν * n * keys P / 2 ^ 128 ≤ .ofReal y) :
    .ofReal (crowd P ν n) + (x + n * (N + 2 * n) / 2 ^ 256) + n * stepErr P ν N ≤
      .ofReal (crowd P ν n + n * (faker P).stuck + n * 148 ^ 2 / 2 ^ 129 + y + 12 * n * N / 2 ^ 256) := by
  have hn : n ≤ N := hN ▸ le_add_left (Nat.le_mul_of_pos_right _ (by unfold nvHide; omega))
  have c : 0 ≤ crowd P ν n := by unfold crowd; positivity
  have s : 0 ≤ (faker P).stuck := ENNReal.toReal_nonneg
  have a1 := frac (n * 148 ^ 2) 129; have a3 := frac (12 * n * N) 256
  push_cast at a1 a3
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) hy,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add c (by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, show (148 : ℝ) ^ 2 = 21904 by norm_num, ← a1, ← a3]
  have hn' : (n : ℝ≥0∞) ≤ N := Nat.cast_le.2 hn
  calc _ = ENNReal.ofReal (crowd P ν n) + n * ENNReal.ofReal (faker P).stuck + n * 21904 / 2 ^ 129 + (x + 2 * ν * n * keys P / 2 ^ 128) +
        (10 * n * N + 2 * n * n) / 2 ^ 256 := by simp only [stepErr, div_eq_mul_inv]; ring
    _ ≤ _ := by
      gcongr
      exact (add_le_add_right (mul_le_mul_right hn' _) _).trans_eq (by ring)
theorem from_start {P : Params} [Fintype (Pt P)] {G : Type} {RG : G → Type} {E : Env G RG} {ν q n : ℕ} {last : ℝ≥0∞} {two : Bool} (ok : P.Ok)
    (ex : P.G.Exact) (fl : Flat P two) (ℓ : State P E.σ → Log (V P) → ℝ≥0∞) (l1 : ∀ u D, ℓ u D ≤ 1) (l0 : ∀ u D, u.b.stale → ℓ u D = 0)
    (fin : ∀ u D, Good u D → ¬ Crowded ν u.ms → D.length ≤ q + n * (3 * nvHide P) → u.ms.length ≤ n →
      ℓ u D ≤ (u.ms.map Made.clash).sum + last) (B : Adv P RG Prop) (fits : B.Fits q n) (e : E.σ) :
    (mean (μB P two) fun ω => mean (run (tab ω) (B.serve (step E (2 * ν)) (start e)) []) fun r => ℓ r.1.2 r.2) ≤
      .ofReal (crowd P ν n) + last + n * stepErr P ν (q + n * (3 * nvHide P)) := by
  have g : Good (start (P := P) e) [] := by
    constructor <;> simp [start, State.Stuck, State.ms]
  have := ahead_le steps ok ex fl ℓ l1 l0 fin B (u := start e) (D := []) fits (.inr ⟨g, (zero_add n).le, by simp⟩)
  rw [upon_nil, upon_nil, mean_const, potential, if_neg (show ¬ (start (P := P) e).b.stale from id), if_pos g] at this
  refine this.trans ?_
  gcongr
  exact (add_zero _).trans_le (crowdAhead_nil n)
theorem cast_N (P : Params) (q n : ℕ) : ((q : ℝ) + 3 * n * nvHide P) = (q + n * (3 * nvHide P) : ℕ) := by push_cast; ring
theorem near {P : Params} [Fintype (Pt P)] {ν : ℕ} {two : Bool} (fl : Flat P two) (ok : P.Ok) (ex : P.G.Exact)
    (gr : P.R.Graded (P.dm + 1)) (hν : 0 < ν) {G : Type} {RG : G → Type} (E : Env G RG) (B : Adv P RG Prop) {q n : ℕ} (fits : B.Fits q n) :
    Within E (μB P two) (system P (2 * ν)) (wary B) (hideErr P ν q n) := by
  refine gap steps ok ex gr B fun e => ?_
  refine (from_start ok ex fl (loss (2 * ν)) (fun u D => ?_) (fun u D h => if_pos (.inl h))
    (fun u D g cr a b => last_le ok hν g cr a b) B fits e).trans ?_
  · unfold loss; split; exact zero_le; split; exact le_rfl; exact mean_ind_le_one _ _
  simp only [hideErr, cast_N]
  refine start_le P ν q n _ _ (by positivity) _ rfl (le_of_eq ?_)
  generalize q + n * (3 * nvHide P) = N
  have := frac (ν * (N + 3 * n * keys P)) 128
  push_cast at this
  rw [← this]; simp only [div_eq_mul_inv]; ring
theorem near₂ {P : Params} [Fintype (Pt P)] {ν : ℕ} {two : Bool} (fl : Flat P two) (ok : P.Ok) (ex : P.G.Exact)
    (gr : P.R.Graded (P.dm + 1)) (hν : 0 < ν) {G : Type} {RG : G → Type} (E : Env G RG) (B : Adv P RG Prop) {q n : ℕ} (fits : B.Fits q n) :
    Within E (μB P two) (system₂ P (2 * ν)) (wary B) (hideErr₂ P ν q n) := by
  refine gap₂ steps ok ex gr B fun e => ?_
  refine (from_start ok ex fl (loss₂ (2 * ν)) (fun u D => ?_) (fun u D h => if_pos h)
    (fun u D g cr a b => last_le₂ ok hν g cr a b) B fits e).trans ?_
  · unfold loss₂; split; exact zero_le; refine tsub_le_self.trans ?_; split; exact le_rfl; exact mean_ind_le_one _ _
  simp only [hideErr₂, cast_N, add_assoc _ (3 * (ν : ℝ) * n * keys P / 2 ^ 128)]
  refine start_le P ν q n _ _ (by positivity) _ rfl (le_of_eq ?_)
  generalize q + n * (3 * nvHide P) = N
  have a := frac (3 * ν * n * keys P) 128; have b := frac (ν * N) 128
  push_cast at a b
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_pow (by positivity), ← a, ← b]
  simp only [div_eq_mul_inv]; ring
theorem errs_nonneg (P : Params) (ν q n : ℕ) : 0 ≤ hideErr P ν q n ∧ 0 ≤ hideErr₂ P ν q n := by
  have : 0 ≤ (faker P).stuck := ENNReal.toReal_nonneg
  unfold hideErr hideErr₂ crowd; exact ⟨by positivity, by positivity⟩
/-- **Theorem C**, with the uniform strings in the error. -/
theorem hides : Hides := fun P ν _ _ _ ok ex gr hν G RG E B q n fits => by
  have := finite_pt P; have := Fintype.ofFinite (Pt P)
  exact (near (two := false) nofun ok ex gr hν E B fits).slack (errs_nonneg ..).1
/-- **Theorem C.** -/
theorem hides₂ : Hides₂ := fun P ν _ _ _ ok ex gr hν G RG E B q n fits => by
  have := finite_pt P; have := Fintype.ofFinite (Pt P)
  exact (near₂ (two := false) nofun ok ex gr hν E B fits).slack (errs_nonneg ..).2
/-- **Theorem C at degree 2**, with no third hash. -/
theorem hidesTwo : HidesTwo := fun P ν dm nh _ _ _ ok ex gr hν G RG E B q n fits => by
  have := finite_pt P; have := Fintype.ofFinite (Pt P)
  have gr : P.R.Graded (P.dm + 1) := dm ▸ gr
  have fl : Flat P true := fun _ => ⟨dm, nh⟩
  exact ⟨(within_two _ _ E nh B deaf_faker fun τ => near fl ok ex gr hν E _ (conv_fits τ B fits)).slack (errs_nonneg ..).1,
    (within_two _ _ E nh B deaf_padded fun τ => near₂ fl ok ex gr hν E _ (conv_fits τ B fits)).slack (errs_nonneg ..).2⟩
end Vrf.Vole.Cipher
