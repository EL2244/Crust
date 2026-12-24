import Reproof.ProtocolProducts
/-! The claim of step 8 holds; its weights and their supports. -/
open Finset Classical Polynomial
noncomputable section
namespace Reproofs.Protocol.Setup
open Pad
variable {K F J : Type} [Field K] [Field F] [Algebra K F] [CharP F 2] (S : Setup K F J) (P : Constraints F)
local notation "ι" => algebraMap K F
local notation "β₂" => ZMod.castHom (dvd_refl 2) F

section sums
omit [CharP F 2]
theorem tot_congr {f g : ℕ → ℕ → F} (h : ∀ q p, f q p = g q p) : S.tot f = S.tot g := by
  rw [show f = g from funext fun u => funext (h u)]
theorem tot_zero : S.tot (fun _ _ => (0 : F)) = 0 := by simp only [tot, sum_const_zero]
theorem tot_add (f g : ℕ → ℕ → F) : S.tot (fun u j => f u j + g u j) = S.tot f + S.tot g := by
  simp only [tot, sum_add_distrib]
theorem tot_mul (a : F) (f : ℕ → ℕ → F) : S.tot (fun u j => a * f u j) = a * S.tot f := by
  simp only [tot, mul_sum]
theorem tot_sum {α : Type} (s : Finset α) (f : α → ℕ → ℕ → F) :
    S.tot (fun u j => ∑ i ∈ s, f i u j) = ∑ i ∈ s, S.tot (f i) :=
  (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
theorem tot_single {u j : ℕ} (hu : u < S.nr) (hj : j < S.pmax) (f : ℕ → ℕ → F)
    (h : ∀ u' j', ¬ (u' = u ∧ j' = j) → f u' j' = 0) : S.tot f = f u j := by
  unfold tot
  rw [sum_eq_single u (fun u' _ e => sum_eq_zero fun j' _ => h _ _ fun a => e a.1)
    fun a => absurd (mem_range.mpr (hu.trans_le S.rows.2)) a]
  exact sum_eq_single j (fun j' _ e => h _ _ fun a => e a.2)
    fun a => absurd (mem_range.mpr (hj.trans_le S.cube.2)) a
theorem dotp_single (a b : ℕ → F) {p : ℕ} (hp : p < S.pmax) (h : ∀ p', p' ≠ p → a p' * b p' = 0) :
    S.dotp a b = a p * b p :=
  sum_eq_single p (fun p' _ => h p') fun a => absurd (mem_range.mpr (hp.trans_le S.cube.2)) a
theorem dotp_add (a b d : ℕ → F) : S.dotp (fun p => a p + b p) d = S.dotp a d + S.dotp b d := by
  simp only [dotp, add_mul, sum_add_distrib]
theorem dotp_lin (a b d : ℕ → F) (l : F) : S.dotp (fun p => a p + l * b p) d = S.dotp a d + l * S.dotp b d := by
  simp only [dotp, add_mul, sum_add_distrib, mul_sum, mul_assoc]
theorem dotp_comm (a b : ℕ → F) : S.dotp a b = S.dotp b a := by simp only [dotp, mul_comm]
theorem pos_lt (κ : S.Pd) : S.pos κ < S.pmax := (S.pos_rng κ).2.trans_le S.cube.1

/-- the value of a formal expression -/
def val (W : ℕ → ℕ → K) (G : ℕ → F) : Expr F →ₗ[F] F where
  toFun e := e.1 + S.dotp G e.2.1 + S.ip W e.2.2
  map_add' a b := by
    simp only [dotp, ip, tot, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib]; ring
  map_smul' a e := by
    simp only [dotp, ip, tot, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_add, mul_sum, mul_left_comm a]

variable (W : ℕ → ℕ → K) (G : ℕ → F) (c : ℕ → S.Ch)
theorem val_mk (a b d) : S.val W G (a, b, d) = a + S.dotp G b + S.ip W d := rfl
theorem ip_zero : S.ip W 0 = 0 := by simp [ip, tot]
theorem dotp_zero : S.dotp G 0 = 0 := by simp [dotp]
theorem val_cst (a : F) : S.val W G (cst a) = a := by rw [cst, val_mk, ip_zero, dotp_zero, add_zero, add_zero]
theorem val_wts (Ω) : S.val W G (wts Ω) = S.ip W Ω := by rw [wts, val_mk, dotp_zero, add_zero, zero_add]
theorem val_wrd {q p : ℕ} (hq : q < S.nr) (hp : p < S.pmax) : S.val W G (wrd q p) = ι (W q p) := by
  rw [wrd, val_wts, ip, S.tot_single hq hp _ fun _ _ h => by rw [if_neg h, mul_zero], if_pos ⟨rfl, rfl⟩, mul_one]
theorem ip_ext (n : ℕ) (y : ℕ → F) (f : ℕ → ℕ → ℕ → F) :
    S.ip W (fun q p => ext n y (fun v => f v q p) 0) = ext n y (fun v => S.ip W (f v)) 0 := by
  simp only [ext_top, ip, mul_sum, tot_sum, ← tot_mul, mul_left_comm]
theorem map_nat {M N : Type} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (f : M →ₗ[F] N) {n : ℕ} (g : Fin n → M) : (fun i => f (nat g i)) = nat fun i => f (g i) := by
  funext i; unfold nat; split_ifs <;> simp
end sums

variable (W : ℕ → ℕ → K) (G : ℕ → F) (c : ℕ → S.Ch)
theorem val_msg (κ) : S.val W G (S.msg c (S.sent P W G c) κ) = S.plain P W G c κ := by
  rw [msg, val_mk, ip_zero, S.dotp_single _ _ (S.pos_lt κ) fun p h => by rw [Pi.single_eq_of_ne h, mul_zero],
    Pi.single_eq_same, sent]
  linear_combination (S.scl c κ * G (S.pos κ)) * two0 (F := F)
theorem val_lane (κ) {l : ℕ} (hl : l ∈ Icc 1 S.nl) : S.val W G (S.lane P c κ l) = S.va P W c κ l := by
  have l0 : l ≠ 0 := by have := (mem_Icc.mp hl).1; omega
  have : S.skip l ≤ S.ν + 8 := by unfold skip; split_ifs <;> omega
  rw [lane, val_wts, ip_ext, ← ext_skip, Nat.add_sub_cancel' this, va]
  simp only [funext fun v => show S.tab P W c κ l v = _ from if_neg l0, ent]

theorem word_bits (w : K) : ∑ i : Fin 64, ι S.x ^ (i : ℕ) * β₂ (nat (S.bits w) i) = ι w := by
  conv_rhs => rw [S.word w, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [nat_fin]
  generalize S.bits w i = a
  have : a = 0 ∨ a = 1 := by revert a; decide
  rcases this with rfl | rfl <;> simp

theorem ς'_eq (i : ℕ) : S.ς' W c i = S.bsum W (S.wt c) i := by
  simp only [ς', bsum, wt, add_mul, tot_add, mul_assoc, tot_mul]

theorem frob (w : ℕ → ℕ → F) (n : ℕ) :
    ∑ i : Fin 64, ι S.x ^ (i : ℕ) * S.bsum W w i ^ 2 ^ n = S.ip W fun q p => w q p ^ 2 ^ n := by
  have a : ∀ i, S.bsum W w i ^ 2 ^ n = S.tot fun q p => w q p ^ 2 ^ n * β₂ (nat (S.bits (W q p)) i) := fun i => by
    rw [bsum, tot, tot, sum_pow_char_pow]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_pow_char_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, ZMod.pow_card_pow]
  simp only [a, ← tot_mul]
  rw [← tot_sum, ip]
  refine S.tot_congr fun q p => ?_
  rw [← S.word_bits (W q p), sum_mul]
  exact sum_congr rfl fun i _ => by ring

variable {S P W} {x : Fin 8 → K}
theorem val_Γ₂ (h : S.Valid P x W) : S.val W G (S.Γ₂ c (S.sent P W G c))
    = ∑ l ∈ range (S.nl + 1), S.μ₀ c ^ l * (S.va P W c 0 l * S.va P W c 1 l + S.va P W c 2 l) := by
  rw [← step2 h, ← (S.skip_eval _ (S.Pi₁_deg P W c) (fun _ => Pi₁_node h c) _).2]
  simp only [Γ₂, Γ₁, map_add, map_smul, map_sum, val_msg, smul_eq_mul]
  rfl

theorem val_Γ₄ (h : S.Valid P x W) : S.val W G (S.Γ₄ P x c (S.sent P W G c))
    = St 14 1 (fun _ => S.M P c) (fun _ => S.zbar W c) (S.r' c) 0 := by
  have L : ∀ l ∈ Icc 1 S.nl, S.val W G (S.μ₀ c ^ l • S.lane P c 2 l + S.α c ^ S.ea l • S.lane P c 0 l
      + S.α c ^ S.eb l • S.lane P c 1 l + S.α c ^ S.eL l • S.laneL P c l)
      = S.μ₀ c ^ l * S.va P W c 2 l + S.α c ^ S.ea l * S.va P W c 0 l
        + S.α c ^ S.eb l * S.va P W c 1 l := fun l hl => by
    have : S.val W G (S.laneL P c l) = 0 := by
      rw [laneL, val_wts, ip_ext, ext_top]
      exact sum_eq_zero fun v hv => by rw [h.lin l hl v (mem_range.mp hv), mul_zero]
    simp only [map_add, map_smul, S.val_lane P W G c _ hl, this, smul_eq_mul, mul_zero, add_zero]
  have p : ∀ j, S.val W G (wrd (S.pub j).1 (S.pub j).2 + cst (ι (x j))) = 0 := fun j => by
    rw [map_add, S.val_wrd W G (S.pub_rng j).1 (S.pub_rng j).2.2, val_cst, h.pub, CharTwo.add_self_eq_zero]
  rw [Γ₄, map_add, map_add, map_sum _ _ (Icc _ _), sum_congr rfl L, map_smul, map_sum,
    sum_eq_zero (s := univ (α := Fin 8)) fun j _ => by rw [map_smul, p, smul_zero], smul_zero, add_zero, ← step4]
  simp only [map_add, map_smul, map_sum, val_msg, val_cst, val_Γ₂ G c h, smul_eq_mul]
  rw [← Fin.sum_univ_eq_sum_range
    (fun l => S.μ₀ c ^ l * (S.va P W c 0 l * S.va P W c 1 l + S.va P W c 2 l))]
  simp only [plain, sent, scl, mul_sum, ← sum_add_distrib, Bool.false_eq_true, if_false, if_true]
  rw [sum_congr rfl (g := fun l : Fin (S.nl + 1) => S.μ₀ c ^ (l : ℕ) * S.va P W c 2 l
      + S.α c ^ S.ea l * S.va P W c 0 l + S.α c ^ S.eb l * S.va P W c 1 l) fun l _ => by
    linear_combination (S.μ₀ c ^ (l : ℕ) * (S.va P W c 0 l + S.lam₁ c * G (S.pos (s4 l false)))
      * (S.va P W c 1 l + S.lam₁ c * G (S.pos (s4 l true)))) * two0 (F := F),
    Fin.sum_univ_eq_sum_range (fun l => S.μ₀ c ^ l * S.va P W c 2 l
      + S.α c ^ S.ea l * S.va P W c 0 l + S.α c ^ S.eb l * S.va P W c 1 l), sum_lanes,
    add_assoc, CharTwo.add_self_eq_zero, S.pow_zero.1, S.pow_zero.2]
  ring

theorem val_Γ₇ (h : S.Valid P x W) :
    S.val W G (S.Γ₇ P x c (S.sent P W G c) fun i => S.ς' W c i) = 0 := by
  have a : S.val W G (S.Γ₅ P x c (S.sent P W G c)) = S.v₁ P c * ∑ i : Fin 64, S.ε c i * S.bsum W (S.w₀ c) i := by
    rw [Γ₅, map_rounds, val_Γ₄ G c h, map_nat, map_nat, ← step5]
    exact rounds_eq _ _ _ _ _ _ _ (fun e he => by rw [nat_lt _ he, val_msg]; rfl)
      (fun e he => by rw [nat_lt _ he, val_msg]; rfl) 14 le_rfl
  have b : S.ip W (fun q p => ∑ j ∈ range 64, (S.σ c j * S.wt c q p) ^ 2 ^ j)
      = ∑ j ∈ range 64, S.σ c j ^ 2 ^ j * ∑ i : Fin 64, ι S.x ^ (i : ℕ) * S.ς' W c i ^ 2 ^ j := by
    simp only [ς'_eq, frob, ip, mul_sum, tot_sum, ← tot_mul, mul_pow, mul_left_comm]
  have d : ∑ i : Fin 64, S.ε c i * S.ς' W c i = ∑ i : Fin 64, S.ε c i * S.bsum W (S.w₀ c) i
      + S.lam₂ c * ∑ i : Fin 64, S.ε c i * S.bsum W (S.ϖ c) i := by
    simp only [ς', mul_add, sum_add_distrib, mul_sum, mul_left_comm]
  simp only [Γ₇, map_add, map_smul, a, val_cst, val_wts, b, d, val_msg, smul_eq_mul,
    S.val_wrd W G S.rows.1 (show 96 < S.pmax by have := S.cube.1; omega), plain]
  generalize ∑ j ∈ range 64, S.σ c j ^ 2 ^ j * _ = t
  linear_combination (t + S.v₁ P c * (∑ i : Fin 64, S.ε c i * S.bsum W (S.w₀ c) i + S.lam₂ c *
    (∑ i : Fin 64, S.ε c i * S.bsum W (S.ϖ c) i + ι (W S.qs 96)))) * two0 (F := F)

variable (S P x) (m : S.Pd → F) (s : Fin 64 → F)
theorem Γ₇_snd : (S.Γ₇ P x c m s).2 = (S.Γ₇ P 0 c 0 0).2 := by
  let π := LinearMap.snd F F ((ℕ → F) × (ℕ → ℕ → F))
  have a : ∀ m κ, π (S.msg c m κ) = (Pi.single (S.pos κ) (S.scl c κ), 0) := fun _ _ => rfl
  have b : ∀ a, π (cst a) = 0 := fun _ => rfl
  show π (S.Γ₇ P x c m s) = π (S.Γ₇ P 0 c 0 0)
  simp only [Γ₇, Γ₅, Γ₄, Γ₂, Γ₁, map_add, map_smul, map_sum, map_rounds, map_nat, a, b]

theorem Γ₈_snd : (S.Γ₈ P x c m s).2 = (S.Ξ P c, 0) := by
  let π := LinearMap.snd F F ((ℕ → F) × (ℕ → ℕ → F))
  have a : ∀ m κ, π (S.msg c m κ) = (Pi.single (S.pos κ) (S.scl c κ), 0) := fun _ _ => rfl
  have e : π (S.Γ₈ P x c m s) = π (S.Γ₈ P 0 c 0 0) := by
    simp only [Γ₈, map_rounds, map_nat, a]
    simp only [π, LinearMap.snd_apply, S.Γ₇_snd P c x m s]
  refine Prod.ext (congrArg Prod.fst e :) ?_
  exact rounds_mem (LinearMap.ker ((LinearMap.snd F _ _).comp π)) _
    (fun i => by unfold nat; split_ifs <;> rfl) (fun i => by unfold nat; split_ifs <;> rfl) rfl _

variable {S P x}
/-- the claim of step 8 -/
theorem claim8 (h : S.Valid P x W) : S.dotp (S.fW W c) (S.Ω' P c)
    = S.θ P x c (S.sent P W G c) (fun i => S.ς' W c i) + S.dotp G (S.Ξ P c) := by
  have a := val_Γ₇ G c h
  have b : S.val W G (S.Γ₈ P x c (S.sent P W G c) fun i => S.ς' W c i) = S.dotp (S.fW W c) (S.Ω' P c) := by
    have e : S.val W G ((S.Γ₇ P x c (S.sent P W G c) fun i => S.ς' W c i).1,
        (S.Γ₇ P x c (S.sent P W G c) fun i => S.ς' W c i).2.1, 0)
        = St S.k (2 ^ (8 - S.k + S.ν)) (fun p q => ι (W q p)) (fun p q => S.Ω P c q p) (S.r'' c) 0 := by
      rw [St_zero, val_mk, ip_zero, add_zero]
      refine (CharTwo.add_eq_zero.mp a).trans ?_
      rw [Γ₇_snd]; rfl
    rw [Γ₈, map_rounds, e, map_nat, map_nat, rounds_eq _ _ _ _ _ _ _ (fun e he => by rw [nat_lt _ he, val_msg]; rfl)
      (fun e he => by rw [nat_lt _ he, val_msg]; rfl) _ le_rfl, St_end]
    rfl
  rw [← b, θ, ← add_zero (_ + _), ← S.ip_zero W, ← val_mk, ← Γ₈_snd S P c x]

/-! Supports. -/
variable (S P)
omit [CharP F 2] in
theorem nat_mem {U : Submodule F (Expr F)} {n : ℕ} {g : Fin n → Expr F} (h : ∀ i, g i ∈ U) (i : ℕ) :
    nat g i ∈ U := by
  unfold nat; split_ifs; exacts [h _, zero_mem _]

theorem Γ₅_mem (U : Submodule F (Expr F)) (a : ∀ κ, S.msg c m κ ∈ U) (b : ∀ a, cst a ∈ U)
    (d : ∀ κ l, S.lane P c κ l ∈ U) (e : ∀ l, S.laneL P c l ∈ U) (f : ∀ j, wrd (S.pub j).1 (S.pub j).2 ∈ U) :
    S.Γ₅ P x c m ∈ U := by
  refine rounds_mem U _ (nat_mem fun _ => a _) (nat_mem fun _ => a _) ?_ _
  unfold Γ₄ Γ₂ Γ₁
  repeat' first
    | with_reducible first | exact a _ | exact b _ | exact d _ _ | exact e _ | exact f _ | refine add_mem ?_ ?_
    | refine sum_mem fun _ _ => ?_
    | refine U.smul_mem _ ?_

theorem Ω_zone (q : ℕ) {p : ℕ} (hp : p < 256) : S.Ω P c q p
    = S.v₁ P c * S.lam₂ c * (if q = S.qs ∧ p = 96 then 1 else 0)
      + ∑ j ∈ range 64, (S.σ c j * (S.lam₂ c * S.ϖ c q p)) ^ 2 ^ j := by
  let f : Expr F →ₗ[F] F := ⟨⟨fun e => e.2.2 q p, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have w : ∀ Ω, f (wts Ω) = Ω q p := fun _ => rfl
  have a : f (S.Γ₅ P 0 c 0) = 0 := S.Γ₅_mem P c 0 (LinearMap.ker f) (fun _ => rfl) (fun _ => rfl)
    (fun κ l => (w _).trans (by simp only [P.form_off _ _ _ _ _ hp, ext_nil]))
    (fun l => (w _).trans (by simp only [P.lin_off _ _ _ _ hp, ext_nil]))
    fun j => (w _).trans (if_neg (by have := S.pub_rng j; omega))
  have b : ∀ a, f (cst a) = 0 := fun _ => rfl
  have d : ∀ κ, f (S.msg c 0 κ) = 0 := fun _ => rfl
  show f (S.Γ₇ P 0 c 0 0) = _
  simp only [Γ₇, map_add, map_smul, a, b, d, wrd, w, wt, w₀, if_neg (not_le.mpr hp), zero_add, add_zero,
    smul_eq_mul, mul_assoc]

theorem Ω_off (q : ℕ) {p : ℕ} (hp : p < 256) (h : p < 64 ∨ 96 ≤ p) :
    S.Ω P c q p = S.v₁ P c * S.lam₂ c * if q = S.qs ∧ p = 96 then 1 else 0 := by
  have : S.ϖ c q p = 0 := if_neg (by omega)
  simp only [S.Ω_zone P c q hp, this, mul_zero, zero_pow (pow_pos two_pos _).ne', sum_const_zero, add_zero]

theorem Ω_nil (q : ℕ) {p : ℕ} (hp : p < 256) (h : p < 64 ∨ 96 < p) : S.Ω P c q p = 0 := by
  rw [S.Ω_off P c q hp (by omega), if_neg (by omega), mul_zero]
theorem Ω'_nil {p : ℕ} (hp : p < 256) (h : p < 64 ∨ 96 < p) : S.Ω' P c p = 0 := by
  simp only [Ω', S.Ω_nil P c _ hp h, ext_nil]
theorem Ω'_star : S.Ω' P c 96 = S.v₁ P c * S.lam₂ c * eqn S.k (S.r'' c) S.qs := by
  rw [Ω', ext_top, sum_eq_single_of_mem S.qs (mem_range.mpr (S.rows.1.trans_le S.rows.2)),
    S.Ω_off P c _ (by omega) (by omega), if_pos ⟨rfl, rfl⟩, mul_one, mul_comm]
  exact fun q _ h => by rw [S.Ω_off P c _ (by omega) (by omega), if_neg fun e => h e.1, mul_zero, mul_zero]

theorem Ξ_nil {p : ℕ} (h : ∀ κ, S.pos κ ≠ p) : S.Ξ P c p = 0 := by
  let f : Expr F →ₗ[F] F := ⟨⟨fun e => e.2.1 p, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have d : ∀ κ, S.msg c 0 κ ∈ LinearMap.ker f := fun κ => Pi.single_eq_of_ne (h κ).symm _
  have a := S.Γ₅_mem P c (x := 0) 0 (LinearMap.ker f) d (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl
  refine rounds_mem (LinearMap.ker f) _ (nat_mem fun _ => d _) (nat_mem fun _ => d _) ?_ _
  show S.Γ₇ P 0 c 0 0 ∈ LinearMap.ker f
  exact add_mem (add_mem (add_mem a (Submodule.smul_mem _ _ (add_mem rfl
    (Submodule.smul_mem _ _ (add_mem (d _) rfl))))) rfl) rfl
end Reproofs.Protocol.Setup
