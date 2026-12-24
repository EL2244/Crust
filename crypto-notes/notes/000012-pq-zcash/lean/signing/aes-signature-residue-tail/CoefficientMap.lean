import ByteFormatPoints
open Finset Polynomial
namespace AesProofSig
open AesBytes
variable {S : Type} [Field S] [Fintype S] [Algebra S LL]
noncomputable def lp (x : ℕ × ℕ) : LL := algebraMap K LL (wd x.1) + algebraMap K LL (wd x.2) * AdjoinRoot.root fL
def xl (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 ^^^ y.1, x.2 ^^^ y.2)
def mlx (x y : ℕ × ℕ) : ℕ × ℕ := (mw 64 x.1 y.1 ^^^ mw 64 (mw 64 x.2 y.2) (2 ^ 61), mw 64 x.1 y.2 ^^^ mw 64 x.2 y.1 ^^^ mw 64 x.2 y.2)
lemma wd_mw (a b) : wd (mw 64 a b) = wd a * wd b := io_mw θ hθ 64 a b
lemma wd_sw (n a) : wd (sw n a) = wd a ^ 2 ^ n := io_sw θ hθ n a
lemma wd0 : wd 0 = 0 := io_zero θ 64
lemma wd1 : wd 1 = 1 := io_one θ 63
lemma wd61 : wd (2 ^ 61) = θ ^ 61 := io_pow _ 61 2
lemma Zq : AdjoinRoot.root fL ^ 2 + AdjoinRoot.root fL + algebraMap K LL θ ^ 61 = 0 := by
  have a : aeval (AdjoinRoot.root fL) fL = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have e : ∀ t : LL, aeval t fL = t ^ 2 + t + algebraMap K LL θ ^ 61 := fun t => by
    rw [show (aeval t : K[X] → LL) fL = aeval t (X ^ 2 + X + C (θ ^ 61) : K[X]) from rfl]
    simp only [map_add, map_pow, aeval_X, aeval_C]
  exact e _ ▸ a
attribute [local irreducible] wd
lemma lp_xl (x y) : lp (xl x y) = lp x + lp y := by simp only [lp, xl, wd_xor, map_add]; ring
lemma lp_ml (x y) : lp (mlx x y) = lp x * lp y := by
  simp only [lp, mlx, wd_xor, wd_mw, wd61, map_add, map_mul, map_pow]
  linear_combination (algebraMap K LL (wd x.2) * algebraMap K LL (wd y.2)) * (Zq - CharTwo.add_self_eq_zero (AdjoinRoot.root fL ^ 2))
def wN (x : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => x
  | b + 1 => xl (mlx (wN x b) (wN x b)) (wN x b)
def nN (x : ℕ × ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _ => (1, 0)
  | k + 1, b, i => if i % 2 = 1 then mlx (wN x b) (nN x k (b + 1) (i / 2)) else nN x k (b + 1) (i / 2)
lemma lp_w (x) : ∀ b, aeval (lp x) (WS S b) = lp (wN x b)
  | 0 => aeval_X _
  | b + 1 => by rw [WS, wN, lp_xl, lp_ml, map_add, map_pow, lp_w x b, pow_two]
lemma lp_n (x) : ∀ k b i, aeval (lp x) (NS S k b i) = lp (nN x k b i)
  | 0, _, _ => by simp only [NS, nN, lp, wd0, wd1, map_one, map_zero, zero_mul, add_zero]
  | k + 1, b, i => by
    rw [NS, nN, map_mul, lp_n x k]; split_ifs
    · rw [lp_ml, lp_w]
    · rw [map_one, one_mul]
def oN (a : ℕ) : ℕ × ℕ := (if a = 0 then 0 else beN a, 1)
lemma xi_lp (a) (h : a < 3) : xi a = lp (oN a) := by
  rw [xi, lp, add_comm]; simp only [oN, wd1, map_one, one_mul]; congr 2
  interval_cases a <;> simp [om, be, wd0, Nat.testBit]
def vN (e i c : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | a + 1 => xl (vN e i c a) (mlx (beN a, 0) (mlx (nN (oN a) ((e + 1) * i) 0 ((e + 1) * i)) (nN (oN a) c 0 c)))
lemma v_lp (e i c) : ∀ m ≤ 3, TailVanishing.ev (fun b : Fin m => xi b) (fun b => algebraMap K LL (be b)) (NN S ((e + 1) * i) * NN S c) = lp (vN e i c m)
  | 0, _ => by simp [TailVanishing.ev, vN, lp, wd0]
  | m + 1, h => by
    have := v_lp e i c m (by omega)
    rw [vN, lp_xl, ← this, TailVanishing.ev, TailVanishing.ev, Fin.sum_univ_castSucc, lp_ml, lp_ml, ← lp_n (S := S), ← lp_n (S := S), ← xi_lp m (by omega)]
    simp only [Fin.val_castSucc, Fin.val_last, map_mul, NN, lp, wd0, map_zero, zero_mul, add_zero, be]
def tN (x : ℕ × ℕ) : ℕ := (x.2 ^^^ sw 16 x.2) ^^^ sw 32 (x.2 ^^^ sw 16 x.2)
noncomputable def gl (hS : Fintype.card S = 2 ^ 16) (n : ℕ) : LL →ₗ[S] LL where
  toFun y := y + y ^ 2 ^ (16 * n)
  map_add' a b := by rw [add_pow_char_pow]; ring
  map_smul' c a := by
    rw [_root_.smul_pow, pow_mul 2, ← hS, FiniteField.pow_card_pow, RingHom.id_apply, smul_add]
lemma gl_lp (hS : Fintype.card S = 2 ^ 16) (x) : gl hS 2 (gl hS 1 (gl hS 4 (lp x))) = algebraMap K LL (wd (tN x)) := by
  have k : ∀ a : K, a ^ 2 ^ 64 = a := fun a => by rw [← card_K, FiniteField.pow_card]
  have : gl hS 4 (lp x) = algebraMap K LL (wd x.2) := by
    show lp x + lp x ^ 2 ^ 64 = _
    rw [lp, add_pow_char_pow, mul_pow, Z64, ← map_pow, ← map_pow, k, k]
    linear_combination CharTwo.add_self_eq_zero (algebraMap K LL (wd x.1) + algebraMap K LL (wd x.2) * AdjoinRoot.root fL)
  rw [this, tN, wd_xor, wd_sw, wd_xor, wd_sw, map_add, map_pow, map_add, map_pow]; rfl
def Cert (m j e c0 : ℕ) (U : List (ℕ × ℕ)) : Prop := ∀ i < j, ∀ c < c0, ∀ i' < j, ∀ c' < c0,
  tN (mlx (U.getD (c0 * i + c) 0) (vN e i' c' m)) = if i' = i ∧ c' = c then 1 else 0
lemma cert0 : Cert 1 4 1 2 [(16572576418495058010, 16572576418495058010), (16572576418495058010, 0), (13690507067455655890, 13690507067455655890), (13690507067455655890, 0), (851227194902933482, 851227194902933482), (851227194902933482, 0), (53719132878181909, 53719132878181909), (53719132878181909, 0)] := by unfold Cert; decide +kernel
lemma cert1 : Cert 1 8 0 1 [(16572576418495058010, 16572576418495058010), (16572576418495058010, 0), (13690507067455655890, 13690507067455655890), (13690507067455655890, 0), (851227194902933482, 851227194902933482), (851227194902933482, 0), (53719132878181909, 53719132878181909), (53719132878181909, 0)] := by unfold Cert; decide +kernel
lemma cert2 : Cert 2 4 3 2 [(0, 6424875132930784081), (6424875132930784081, 0), (0, 879494374975303063), (879494374975303063, 0), (0, 476010496805810828), (476010496805810828, 0), (0, 11834798101592693942), (11834798101592693942, 0)] := by unfold Cert; decide +kernel
lemma cert3 : Cert 3 4 5 2 [(13563026562834660139, 5184439273981081125), (5184439273981081125, 0), (5841169176884553282, 12706514409283672632), (12706514409283672632, 0), (18424922408326518512, 17657569752550509497), (17657569752550509497, 0), (5264092714441143667, 944667746389743854), (944667746389743854, 0)] := by unfold Cert; decide +kernel
attribute [local irreducible] lp vN tN mlx NN xi be gl
/-- Coefficients on N_c, the first 8 symbols (c < 8/j, all i) dropped. -/
theorem star_fmt (hS : Fintype.card S = 2 ^ 16) (m j e c0 d : ℕ) (set : (m, j, e, c0) ∈ [(1, 4, 1, 2), (1, 8, 0, 1), (2, 4, 3, 2), (3, 4, 5, 2)]) (hd : 1 ≤ d) :
    Function.Bijective fun W : Fin j → Fin (d + 1) → S => (TailVanishing.ev (fun b : Fin m => xi b) (fun b => algebraMap K LL (be b))
      (∑ i : Fin j, NN S ((e + 1) * i) * ∑ c, W i c • NN S c), fun i (c : {c : Fin (d + 1) // c0 ≤ c}) => W i c) := by
  obtain ⟨hm, h0, h8, U, hU⟩ : m ≤ 3 ∧ c0 ≤ d + 1 ∧ c0 * j = 8 ∧ ∃ U, Cert m j e c0 U := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at set
    rcases set with s | s | s | s <;> obtain ⟨rfl, rfl, rfl, rfl⟩ := s
    · exact ⟨by omega, by omega, rfl, _, cert0⟩
    · exact ⟨by omega, by omega, rfl, _, cert1⟩
    · exact ⟨by omega, by omega, rfl, _, cert2⟩
    · exact ⟨by omega, by omega, rfl, _, cert3⟩
  have F : ∀ W : Fin j → Fin (d + 1) → S, TailVanishing.ev (fun b : Fin m => xi b) (fun b => algebraMap K LL (be b))
      (∑ i : Fin j, NN S ((e + 1) * i) * ∑ c, W i c • NN S c) = ∑ i : Fin j, ∑ c : Fin (d + 1), W i c • lp (vN e i c m) := fun W => by
    simp only [← v_lp (S := S) _ _ _ m hm, TailVanishing.ev, mul_sum, map_sum, mul_smul_comm, map_smul, smul_sum]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
  simp only [F]
  classical
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun W W' h => ?_, ?_⟩
  · have h1 := sub_eq_zero.2 (congrArg Prod.fst h)
    have h2 : ∀ i (c : Fin (d + 1)), c0 ≤ c → W i c - W' i c = 0 := fun i c l => sub_eq_zero.2 (congrArg (·.2 i ⟨c, l⟩) h)
    simp only [← sum_sub_distrib, ← sub_smul] at h1
    funext i c
    by_cases l : c0 ≤ c
    · exact sub_eq_zero.1 (h2 i c l)
    have := congrArg (fun y => gl hS 2 (gl hS 1 (gl hS 4 (lp (U.getD (c0 * i + c) 0) * y)))) h1
    simp only [mul_sum, mul_smul_comm, map_sum, map_smul, ← lp_ml, gl_lp, mul_zero, map_zero] at this
    have z : ∀ (i' : Fin j) (c' : Fin (d + 1)), ¬ (i' = i ∧ c' = c) →
        (W i' c' - W' i' c') • algebraMap K LL (wd (tN (mlx (U.getD (c0 * i + c) 0) (vN e i' c' m)))) = 0 := fun i' c' n => by
      by_cases l' : c0 ≤ c'
      · rw [h2 _ _ l', zero_smul]
      · rw [hU _ i.2 _ (by omega) _ i'.2 _ (by omega), if_neg (by simpa only [Fin.ext_iff] using n), wd0, map_zero, smul_zero]
    rw [sum_eq_single i (fun i' _ n => sum_eq_zero fun c' _ => z _ _ fun q => n q.1) (by simp),
      sum_eq_single c (fun c' _ n => z _ _ fun q => n q.2) (by simp), hU _ i.2 _ (by omega) _ i.2 _ (by omega), if_pos ⟨rfl, rfl⟩, wd1, map_one] at this
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right one_ne_zero)
  · have : Fintype.card {c : Fin (d + 1) // c0 ≤ c} = d + 1 - c0 := by
      have := Fintype.card_subtype_compl (fun c : Fin (d + 1) => c.1 < c0)
      rw [Fintype.card_fin_lt_of_le h0, Fintype.card_fin] at this
      rw [← this]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => not_lt.symm)
    simp only [Fintype.card_prod, Fintype.card_fun, card_L, hS, Fintype.card_fin, this, ← pow_mul, ← pow_add]
    congr 1
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h0
    rw [hn, Nat.add_sub_cancel_left]; linear_combination 16 * h8
end AesProofSig
#print axioms AesProofSig.star_fmt
