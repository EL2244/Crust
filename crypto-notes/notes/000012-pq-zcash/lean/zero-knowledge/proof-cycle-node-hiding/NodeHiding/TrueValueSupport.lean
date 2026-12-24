import NodeHiding.IopDefinition
import NodeHiding.Identity
/-! What each true value reads; supports. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F

theorem pos_inj : Function.Injective pos := by
  intro a b h
  have h : ord a = ord b := by unfold pos at h; split_ifs at h <;> omega
  rcases a with i | ⟨i, _ | _⟩ | (_ | _) | ⟨i, _ | _⟩ | ⟨i, _ | _⟩ | ⟨⟨⟩⟩ | ⟨i, _ | _⟩ <;>
  rcases b with j | ⟨j, _ | _⟩ | (_ | _) | ⟨j, _ | _⟩ | ⟨j, _ | _⟩ | ⟨⟨⟩⟩ | ⟨j, _ | _⟩ <;>
  simp only [ord, Bool.toNat_false, Bool.toNat_true] at h <;>
  first | (exfalso; omega) | rfl | rw [show i = j from Fin.ext (by omega)]
theorem pos_rng : ∀ k, 97 ≤ pos k ∧ pos k ≤ 236 := by decide +kernel
theorem pad_card : Fintype.card Pad = 140 := by simp

theorem nat_add {α : Type} [AddZeroClass α] {n : ℕ} (f g : Fin n → α) (i : ℕ) :
    nat (f + g) i = nat f i + nat g i := by unfold nat; split_ifs <;> simp
theorem nat_fin {α : Type} [Zero α] {n : ℕ} (f : Fin n → α) (i : Fin n) : nat f i = f i := by
  simp [nat]
theorem nat_fun {α : Type} [Zero α] {n : ℕ} (f : ℕ → α) (i : ℕ) :
    nat (fun p : Fin n => f p) i = if i < n then f i else 0 := by unfold nat; split_ifs <;> rfl
theorem nat_ge {α : Type} [Zero α] {n : ℕ} (f : Fin n → α) {i : ℕ} (h : n ≤ i) : nat f i = 0 :=
  dif_neg (by omega)
theorem nat_zero {α : Type} [Zero α] {n : ℕ} (i : ℕ) : nat (0 : Fin n → α) i = 0 := by
  unfold nat; split_ifs <;> rfl

theorem tot_congr {f g : ℕ → ℕ → F} (h : ∀ u j, f u j = g u j) : tot f = tot g := by
  rw [show f = g from funext fun u => funext (h u)]
theorem tot_zero : tot (fun _ _ => (0 : F)) = 0 := by simp only [tot, sum_const_zero]

theorem put_add (ζ σ : Fin 52 → Fin 256 → K) (W : ℕ → ℕ → K) : put (ζ + σ) W = put ζ W + put σ 0 := by
  funext u j
  simp only [put, Pi.add_apply, nat_add, Pi.zero_apply]
  split_ifs <;> simp
theorem row_put (ζ : Fin 52 → Fin 256 → K) (W : ℕ → ℕ → K) (ν p : ℕ) :
    row (put ζ W) ν p = if p < 256 then nat (nat ζ ν) p else row W ν p := by
  unfold row put
  by_cases h : p < 256
  · rw [if_pos h, if_pos (by omega), show (4 * ν + p % 4) / 4 = ν by omega,
      show 4 * (p / 4) + (4 * ν + p % 4) % 4 = p by omega]
  · rw [if_neg h, if_neg (by omega)]

variable {W W₂ : ℕ → ℕ → K} {P}
theorem ww_congr (hZ : P.Z) (h : ∀ u j, 64 ≤ u → W u j = W₂ u j) : ww P W = ww P W₂ := by
  funext s r
  unfold ww ip
  refine tot_congr fun u j => ?_
  by_cases hu : u < 64
  · simp only [hZ s r u j hu, zero_mul]
  · rw [h u j (by omega)]
theorem zb_congr (h : ∀ u j, 64 ≤ u → W u j = W₂ u j) : zb S W = zb S W₂ := by
  funext u i j
  unfold zb
  split_ifs with hu
  · rfl
  · rw [h u j (by omega)]

theorem sat_put (hZ : P.Z) {x} (h : Sat S P x W) (ζ) : Sat S P x (put ζ W) := by
  have e : ∀ u j, 64 ≤ u → put ζ W u j = W u j := fun u j hu => if_neg (by omega)
  refine ⟨fun u j hj => ?_, ?_, ?_, ?_, ?_, fun i => (e _ _ le_rfl).trans (h.pub i)⟩
  · unfold put
    split_ifs with hu
    · rw [show nat ζ (j / 4) = 0 from dif_neg (by omega), nat_zero]
    · exact h.shape u j hj
  · rw [zb_congr S e]; exact h.call
  · rw [ww_congr hZ e]; exact h.mul
  · rw [ww_congr hZ e]; exact h.lin
  · rw [ww_congr hZ e]; exact h.dot

theorem ext_nil (e : ℕ) (y : ℕ → F) (p : ℕ) : ext e y (fun _ => 0) p = 0 := by
  simp only [ext, mul_zero, sum_const_zero]
theorem ext_plus (e : ℕ) (y A B : ℕ → F) (p : ℕ) :
    ext e y (fun v => A v + B v) p = ext e y A p + ext e y B p := by
  simp only [ext, mul_add, sum_add_distrib]

variable (c : ℕ → Coin F)
theorem Γ_zone (hZ : P.Z) {u : ℕ} (hu : u < 64) (j : ℕ) : Γ S P c u j = 0 := by
  have a : ∀ κ l, lw S (fun _ _ => 0) κ l = fun _ => 0 := fun κ l => funext fun v => by
    simp only [lw, mul_zero, ite_self]
  simp only [Γ, hZ _ _ u j hu, gam, a, ext_nil, mul_zero, add_zero, sum_const_zero, zero_add]
  exact if_neg (by omega)
theorem tt_zone {u : ℕ} (hu : u < 64) (j : ℕ) : tt c u j = lam2 c * mm c u j := by
  simp only [tt, bb, if_pos hu, zero_mul, zero_add]
theorem WW_zone (hZ : P.Z) {u : ℕ} (hu : u < 64) (h : u < 16 ∨ 24 ≤ u) (j : ℕ) :
    WW S P c u j = if u = 24 ∧ j = 168 then lam2 c else 0 := by
  have m : mm c u j = 0 := if_neg (by omega)
  simp only [WW, tt_zone c hu, m, Γ_zone S c hZ hu, mul_zero, zero_mul, add_zero,
    zero_pow (pow_pos two_pos _).ne', sum_const_zero, zero_add]
theorem WW_row (hZ : P.Z) {p : ℕ} (hp : p < 256) (h : p < 64 ∨ 96 < p) (ν : ℕ) : row (WW S P c) ν p = 0 := by
  unfold row
  rw [WW_zone S c hZ (by omega) (by omega), if_neg (by omega)]
theorem W'_zone (hZ : P.Z) {p : ℕ} (hp : p < 256) (h : p < 64 ∨ 96 < p) : W' S P c p = 0 := by
  simp only [W', WW_row S c hZ hp h, ext_nil]
theorem W'_96 (hZ : P.Z) : W' S P c 96 = lam2 c * eqn 6 (ϑ c) 42 := by
  unfold W' ext
  rw [sum_eq_single 42]
  · simp only [row]; rw [WW_zone S c hZ (by norm_num) (by norm_num), if_pos (by norm_num), mul_comm]
  · intro ν _ h
    simp only [row]; rw [WW_zone S c hZ (by norm_num) (by norm_num), if_neg (by omega), mul_zero]
  · intro h; exact absurd (mem_range.mpr (by norm_num)) h
theorem GG_off {p : ℕ} (h : p < 97 ∨ 236 < p) : GG S c p = 0 :=
  sum_eq_zero fun k _ => if_neg (by have := pos_rng k; omega)

/-- equal off the zone and at positions 64 to 96 -/
def Agr (W W₂ : ℕ → ℕ → K) : Prop :=
  ∀ u j, 64 ≤ u ∨ (16 ≤ u ∧ u < 24) ∨ (u = 24 ∧ j % 4 = 0) → W u j = W₂ u j

theorem oo_congr (h : ∀ u j, 16 ≤ u → u < 24 → W u j = W₂ u j) : oo S W c = oo S W₂ c := by
  funext i
  refine tot_congr fun u j => ?_
  by_cases hu : 16 ≤ u ∧ u < 24
  · rw [h u j hu.1 hu.2]
  · simp only [mm, if_neg hu, zero_mul]

theorem tv_congr (hZ : P.Z) (h : Agr W W₂) (G : ℕ → F) : tv S P W G c = tv S P W₂ G c := by
  have e : ∀ u j, 64 ≤ u → W u j = W₂ u j := fun u j hu => h u j (.inl hu)
  have a : lane S P W = lane S P W₂ := by
    funext κ l v; simp only [lane, ww_congr hZ e, zb_congr S e]
  have b : lz S P W c = lz S P W₂ c := by funext κ l v; simp only [lz, a]
  have d : Zb S W c = Zb S W₂ c := by funext i j; simp only [Zb, zb_congr S e]
  have o := oo_congr S c fun u j p q => h u j (.inr (.inl ⟨p, q⟩))
  funext k
  rcases k with i | ⟨e, b⟩ | (_ | _) | ⟨l, b⟩ | ⟨e, b⟩ | ⟨⟨⟩⟩ | ⟨e, b⟩
  · simp only [tv, h1, a]
  · simp only [tv, h2, *]
  · simp only [tv, va, b]
  · rfl
  · simp only [tv, va, *]
  · simp only [tv, d]
  · simp only [tv, o, row]; rw [h _ _ (.inr (.inr (by norm_num)))]
  · simp only [tv, hS]
    refine congrArg (fun h : F[X] => h.coeff _) ?_
    refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
    by_cases hp : p < 256 ∧ (p < 64 ∨ 96 < p)
    · simp only [WW_row S c hZ hp.1 hp.2, lin, ext_nil, map_zero, mul_zero, add_zero, zero_mul]
    · have : (fun ν => ι (row W ν p)) = fun ν => ι (row W₂ ν p) := funext fun ν => by
        unfold row; rw [h _ _ (by omega)]
      simp only [this]

theorem tv_G (G G₂ : ℕ → F) (k : Pad)
    (h : rnd k = 22 → ∀ l b, G (pos (n4 l b)) = G₂ (pos (n4 l b))) : tv S P W G c k = tv S P W G₂ c k := by
  rcases k with i | ⟨e, b⟩ | (_ | _) | ⟨l, b⟩ | ⟨e, b⟩ | ⟨⟨⟩⟩ | ⟨e, b⟩
  case inr.inr.inl.false => simp only [tv, h rfl]
  case inr.inr.inl.true => simp only [tv, h rfl]
  all_goals simp only [tv]

theorem scl_ne (h : lam1 c ≠ 0) (k : Pad) : scl c k ≠ 0 := by
  rcases k with i | ⟨e, b⟩ | b | ⟨l, b⟩ | ⟨e, b⟩ | ⟨⟨⟩⟩ | ⟨e, b⟩ <;> simp [scl, h]

theorem ff_add (W D : ℕ → ℕ → K) (p : ℕ) : ff (W + D) c p = ff W c p + ff D c p := by
  simp only [ff, row, Pi.add_apply, map_add, ext_plus]
theorem ff_nil {D : ℕ → ℕ → K} {p : ℕ} (h : ∀ ν, row D ν p = 0) : ff D c p = 0 := by
  simp only [ff, h, map_zero, ext_nil]

theorem bit_zero (i : ℕ) : bit S 0 i = 0 := by simp [bit, nat_zero]
theorem bit_add [CharP F 2] (a b : K) (i : ℕ) : bit S (a + b) i = bit S a i + bit S b i := by
  simp only [bit, map_add, nat_add]
  generalize nat (S.bits a) i = s, nat (S.bits b) i = t
  have two : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1
  have z : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  have q : (1 : ZMod 2) + 1 ≠ 1 := by decide
  rcases z s with rfl | rfl <;> rcases z t with rfl | rfl <;> simp [two, q]
theorem oo_add [CharP F 2] (W D : ℕ → ℕ → K) (i : ℕ) : oo S (W + D) c i = oo S W c i + oo S D c i := by
  simp only [oo, Pi.add_apply, bit_add, mul_add, tot_add]
theorem ss_add [CharP F 2] (W D : ℕ → ℕ → K) (hD : ∀ u j, 64 ≤ u → D u j = 0) (i : ℕ) :
    ss S (W + D) c i = ss S W c i + lam2 c * oo S D c i := by
  simp only [ss, oo, Pi.add_apply, bit_add, mul_add, tot_add, ← tot_mul]
  refine congrArg _ (tot_congr fun u j => ?_)
  by_cases hu : u < 64
  · rw [tt_zone c hu, mul_assoc]
  · simp only [hD u j (by omega), bit_zero, mul_zero]
theorem oo_nil {D : ℕ → ℕ → K} (h : ∀ u j, 16 ≤ u → u < 24 → D u j = 0) (i : ℕ) : oo S D c i = 0 := by
  rw [oo_congr S c (W₂ := 0) h]
  simp only [oo, Pi.zero_apply, bit_zero, mul_zero, tot_zero]
end NodeHiding
