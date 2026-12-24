import NodeHiding.SmallJoins
import NodeHiding.ToyCircuitDefinitions
/-! The toy circuits. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
open Reproofs Law MaskedHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
local notation "ι" => algebraMap K F
attribute [local irreducible] tot dot hatK hatF ext oo ss ff W' GG sent runc app
variable {P} {W W₂ : ℕ → ℕ → K} {x : Fin 8 → K}

theorem ip_unit {u j : ℕ} (hu : u < 4096) (hj : j < 256) (W : ℕ → ℕ → K) : ip (unit u j) W = ι (W u j) := by
  rw [ip, tot_single hu hj _ fun _ _ e => by rw [unit, if_neg e, zero_mul], unit, if_pos ⟨rfl, rfl⟩, one_mul]
theorem ip_zero (W : ℕ → ℕ → K) : ip (0 : ℕ → ℕ → F) W = 0 := by simp only [ip, Pi.zero_apply, zero_mul, tot_zero]
theorem ip_sub (V V' : ℕ → ℕ → F) (W : ℕ → ℕ → K) : ip (V - V') W = ip V W - ip V' W := by
  simp only [ip, tot, Pi.sub_apply, sub_mul, sum_sub_distrib]
theorem app_unit {i j : ℕ} (hi : i < 64) (hj : j < 256) (z : ℕ → ℕ → F) : app unit z i j = z i j := by
  rw [app, sum_eq_single_of_mem i (mem_range.mpr hi), sum_eq_single_of_mem j (mem_range.mpr hj), unit,
    if_pos ⟨rfl, rfl⟩, one_mul]
  · intro b _ e; rw [unit, if_neg fun q => e q.2, zero_mul]
  · intro b _ e; exact sum_eq_zero fun _ _ => by rw [unit, if_neg fun q => e q.1, zero_mul]

theorem toy_Z : (toy : Circ F).Z := fun s r u j h => by
  have : ∀ u' j', 64 ≤ u' → unit u' j' u j = (0 : F) := fun _ _ _ => if_neg (by omega)
  simp only [toy]; split_ifs <;> simp [this]
theorem toy_w (W : ℕ → ℕ → K) (s r : ℕ) : ww (toy : Circ F) W s r = if s = 0 ∨ s = 16 then ι (W 65 0)
    else if s = 1 ∨ s = 24 then ι (W 65 1) else if s = 2 ∨ s = 8 then ι (W 65 2)
    else if s = 3 then ι (W 65 2) - ι (W 64 168) else 0 := by
  simp only [ww, toy]
  split_ifs <;> simp only [ip_sub, ip_zero, ip_unit (show 65 < 4096 by norm_num), ip_unit (show 64 < 4096 by norm_num),
    Nat.ofNat_pos, Nat.one_lt_ofNat, Nat.reduceLT]
theorem tb_shape (a b : K) (u j : ℕ) (h : 208 ≤ j ∨ 3968 ≤ u) : tb x a b u j = 0 := by
  unfold tb; split_ifs <;> first | with_reducible rfl | omega | exact nat_ge _ (by omega)
theorem tb_pub (a b : K) (i : Fin 8) : tb x a b 64 (168 + i) = x i := by simp [tb, nat_fin]
theorem toy_sat (a b : K) : Sat S toy x (tb x a b) ↔ a * b = x 0 := by
  have p : tb x a b 64 168 = x 0 := tb_pub a b 0
  refine ⟨fun h => ?_, fun h => ⟨tb_shape a b, fun u _ i hi j hj => ?_, fun r _ => ?_, fun r _ => ?_, fun r _ => ?_,
    tb_pub a b⟩⟩
  · have := h.lin 0 (by norm_num)
    rw [toy_w, p] at this
    simpa [tb, sub_eq_zero, ← map_mul] using this
  · simp only [toy, app_unit hi hj, zb, bit]; split_ifs <;> simp
  · simp [toy_w, tb]
  · rw [toy_w, p]; simp [tb, h]
  · simp [toy_w, tb, sum_range_succ]

theorem runc_nat (c : ℕ → Coin F) (m : Pad → F) (s : ℕ → F) :
    runc S P x c m (nat fun i : Fin 64 => s i) = runc S P x c m s := by
  have e : ∀ i ∈ range 64, nat (fun i : Fin 64 => s i) i = s i := fun i hi => by rw [nat_fun, if_pos (mem_range.mp hi)]
  have a : ∑ i ∈ range 64, nn S P c i * nat (fun i : Fin 64 => s i) i = ∑ i ∈ range 64, nn S P c i * s i :=
    sum_congr rfl fun i hi => by rw [e i hi]
  have b : ∀ n, ∑ i ∈ range 64, ι S.x ^ i * nat (fun i : Fin 64 => s i) i ^ 2 ^ n
      = ∑ i ∈ range 64, ι S.x ^ i * s i ^ 2 ^ n := fun n => sum_congr rfl fun i hi => by rw [e i hi]
  simp only [runc, a, b]

theorem law_ne {Ω A B : Type} [Finite Ω] [Nonempty Ω] {φ φ' : Ω → A} (g : A → B) {a a' : B} (h : ∀ μ, g (φ μ) = a)
    (h' : ∀ μ, g (φ' μ) = a') (n : a ≠ a') : (unif Ω).map φ ≠ (unif Ω).map φ' := fun e => by
  have := congrArg (fun l => Law.E l fun v => if g v = a then (1 : ℝ) else 0) e
  simp [h, h', n.symm] at this

theorem ff_tb (c : ℕ → Coin F) (ζ) (a b : K) : ff (put ζ (tb x a b)) c 260 = eqn 6 (ϑ c) 0 * ι a := by
  rw [ff, ext_top, sum_eq_single_of_mem 0 (mem_range.mpr (by norm_num))]
  · simp [put, row, tb]
  · intro ν _ e
    have : row (put ζ (tb x a b)) ν 260 = 0 := by
      rw [row_put, if_neg (by norm_num), row, tb, if_neg (by norm_num), if_pos (by norm_num), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
    rw [this, map_zero, mul_zero]

variable [CharP F 2]
theorem ext_const (e : ℕ) (y : ℕ → F) (a : F) (p : ℕ) : ext e y (fun _ => a) p = a := by
  induction e generalizing p with
  | zero => exact ext_zero ..
  | succ e ih => rw [ext_succ, ih, ih]; linear_combination (y e * a) * two0 (F := F)

theorem va_tb (c : ℕ → Coin F) (ζ) (a b : K) : va S toy (put ζ (tb x a b)) c 0 1 = ι a := by
  have : lz S toy (put ζ (tb x a b)) c 0 1 = fun _ => ι a := funext fun v => by
    rw [lz, lane_eval S _ _ 0 0]; simp [lw, toy_w, put, tb]
  rw [va, this, ext_const]

/-- the circuit without its linear lane -/
def Circ.cut (P : Circ F) : Circ F := {P with M := fun s => if s = 3 then 0 else P.M s}

theorem ident_lin (h : Sat S P.cut x W) (G : ℕ → F) (c : ℕ → Coin F) :
    runc S P x c (sent S P W G c) (ss S W c) = dot (W' S P c) (ff W c) + dot (GG S c) G
      + α c ^ 5 * ext 14 (sh 6 (y c)) (ww P W 3) 0 * (∏ e ∈ range 8, ℓ c e) * ∏ e ∈ range 6, ϑ c e := by
  have w : ∀ s, s ≠ 3 → ww P W s = ww P.cut W s := fun s e => funext fun r => by simp only [ww, Circ.cut, if_neg e]
  have w3 : ww P.cut W 3 = fun _ => 0 := funext fun r => by simp only [ww, Circ.cut, if_true, Pi.zero_apply, ip_zero]
  have l : ∀ κ l, κ ≠ 3 → lw S (ww P W) κ l = lw S (ww P.cut W) κ l := fun κ l e => funext fun v => by
    simp only [lw, w κ e, w 8 (by norm_num), w (16 + v / 8 % 8) (by omega), w (24 + v / 8 % 8) (by omega)]
  have a : ∀ κ, κ ≠ 3 → lane S P W κ = lane S P.cut W κ := fun κ e => by
    funext m v; simp only [lane, l κ m e, show mat P κ = mat P.cut κ from rfl]
  have b : ∀ κ, κ ≠ 3 → lz S P W c κ = lz S P.cut W c κ := fun κ e => by funext m v; simp only [lz, a κ e]
  have n : NN S P c = NN S P.cut c := by funext i j; simp only [NN, Circ.cut]
  have n' : nn S P c = nn S P.cut c := by funext i; simp only [nn, n]
  have e : ∀ k, rnd k < 34 → sent S P W G c k = sent S P.cut W G c k := fun k r => by
    rcases k with i | ⟨e, d⟩ | (_ | _) | ⟨m, _ | _⟩ | ⟨e, d⟩ | ⟨⟨⟩⟩ | ⟨e, d⟩
    case inr.inr.inr.inr.inr.inr => exact absurd r (by simp [rnd])
    all_goals simp only [sent, tv, h1, h2, va, n, n', Bool.toNat_false, Bool.toNat_true, a 0 (by norm_num),
      a 1 (by norm_num), a 2 (by norm_num), b 0 (by norm_num), b 1 (by norm_num), b 2 (by norm_num)]
  have L := fun P => run_fin 6 16384 (fun p ν => row (WW S P c) ν p) (fun p ν => ι (row W ν p)) (ϑ c)
    (fun e => sent S P W G c (l4 e false)) (fun e => sent S P W G c (l4 e true))
    (fun e => G (pos (l4 e false))) (fun e => G (pos (l4 e true)))
    (fun e => by simp only [sent, tv, scl, Bool.false_eq_true, if_false]) (fun e => by simp only [sent, tv, scl, if_true])
  have A : ∀ P, St 6 16384 (fun p ν => row (WW S P c) ν p) (fun p ν => ι (row W ν p)) (ϑ c) 6
      = dot (W' S P c) (ff W c) := fun P => by rw [St_end]; simp only [dot, W', ff]
  have i := ident S P.cut h G c
  have g : gam S c (ww P W) = gam S c (ww P.cut W) + α c ^ 5 * ext 14 (sh 6 (y c)) (ww P W 3) 0 := by
    simp only [gam, l 0 _ (by norm_num), l 1 _ (by norm_num), l 2 _ (by norm_num), w3, ext_nil, mul_zero, add_zero]
  simp only [runc] at i ⊢
  rw [L, A, rows_ip, ip_WW, ip_Γ] at i ⊢
  simp only [e (n1 _) (by simp [rnd]), fun q d => e (n2 q d) (by simp only [rnd]; omega), e (n3 _) (by simp [rnd]),
    e (n4 _ _) (by simp [rnd]), fun q d => e (l1 q d) (by simp only [rnd]; omega), e l2 (by simp [rnd]), n', g]
  linear_combination i - (α c ^ 5 * ext 14 (sh 6 (y c)) (ww P W 3) 0 * (∏ e ∈ range 8, ℓ c e) * ∏ e ∈ range 6, ϑ c e)
    * two0 (F := F)
end NodeHiding
