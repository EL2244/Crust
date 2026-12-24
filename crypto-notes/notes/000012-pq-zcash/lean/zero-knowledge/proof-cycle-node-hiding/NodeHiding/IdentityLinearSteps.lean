import NodeHiding.IdentityPads
/-! The identity: the linear steps. -/
open Finset Classical Polynomial
noncomputable section
namespace NodeHiding
variable {K F : Type} [Field K] [Field F] [Algebra K F] (S : Setup K F) (P : Circ F)
  (W : ℕ → ℕ → K) (c : ℕ → Coin F)
local notation "ι" => algebraMap K F

theorem rot3 (a b d : Finset ℕ) (f : ℕ → ℕ → ℕ → F) :
    ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ d, f i j k = ∑ k ∈ d, ∑ i ∈ a, ∑ j ∈ b, f i j k :=
  (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
theorem rot4 (a b d e : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → F) :
    ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ d, ∑ l ∈ e, f i j k l = ∑ l ∈ e, ∑ i ∈ a, ∑ j ∈ b, ∑ k ∈ d, f i j k l :=
  (sum_congr rfl fun _ _ => rot3 ..).trans sum_comm

theorem swap5 (U I J : Finset ℕ) (e q L : ℕ → F) (M : ℕ → ℕ → ℕ → ℕ → F) (z : ℕ → ℕ → ℕ → F) :
    ∑ u ∈ U, e u * ∑ j ∈ J, q j * ∑ i ∈ I, L i * ∑ i' ∈ I, ∑ j' ∈ J, M i j i' j' * z u i' j'
      = ∑ j' ∈ J, ∑ i' ∈ I, (∑ i ∈ I, ∑ j ∈ J, L i * q j * M i j i' j') * ∑ u ∈ U, e u * z u i' j' := by
  simp only [mul_sum]
  simp only [sum_mul]
  refine ((sum_congr rfl fun _ _ => rot4 ..).trans sum_comm).trans (sum_congr rfl fun j' _ => ?_)
  refine (rot4 ..).trans (sum_congr rfl fun i' _ => sum_congr rfl fun u _ => ?_)
  exact sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

theorem va0 (κ : ℕ) : va S P W c κ 0 = ∑ j' ∈ range 256, ∑ i' ∈ range 64,
    (∑ i ∈ range 64, ∑ j ∈ range 256, (Lg S i).eval (z c) * eqn 8 (y c) j * mat P κ i j i' j') * Zb S W c i' j' := by
  have zz : ∀ i j, Zb S W c i j = ∑ u ∈ range 4096, eqn 12 (sh 8 (y c)) u * zb S W u i j := fun i j =>
    sum_congr rfl fun u _ => by unfold bb zb; split_ifs <;> simp
  simp only [zz]
  rw [← swap5, va, show 20 = 8 + 12 from rfl, ext_add, ext_top, show 2 ^ 12 = 4096 by norm_num]
  refine sum_congr rfl fun u _ => congrArg _ ?_
  rw [ext, show 2 ^ 8 = 256 by norm_num]
  refine sum_congr rfl fun j hj => congrArg _ ?_
  have hj := mem_range.mp hj
  rw [lz, lane0_eval, show (j + 256 * u) / 256 = u by omega, show (j + 256 * u) % 256 = j by omega]
  rfl

theorem lane0_claim : va S P W c 2 0 + α c * va S P W c 0 0 + α c * α c * va S P W c 1 0
    = St 8 64 (NN S P c) (Zb S W c) (ℓ c) 0 := by
  rw [St_zero, va0, va0, va0, show 2 ^ 8 = 256 by norm_num, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j' _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i' _ => ?_
  rw [← mul_assoc, ← mul_assoc (α c * α c), ← add_mul, ← add_mul, NN]
  refine congrArg (· * _) ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [mat, if_true, one_ne_zero, if_false, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide]
  ring

theorem ext_lin (n : ℕ) (y A B : ℕ → F) (a : F) (p : ℕ) :
    ext n y (fun v => a * A v + B v) p = a * ext n y A p + ext n y B p := by
  rw [ext, ext, ext, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem gam_lin (a : F) (w w' : ℕ → ℕ → F) :
    gam S c (fun s r => a * w s r + w' s r) = a * gam S c w + gam S c w' := by
  have l : ∀ κ l, lw S (fun s r => a * w s r + w' s r) κ l = fun v => a * lw S w κ l v + lw S w' κ l v :=
    fun κ l => funext fun v => by unfold lw; split_ifs <;> ring
  simp only [gam, l, ext_lin, sum_range_succ, sum_range_zero]
  ring

theorem gam_zero : gam S c (fun _ _ => 0) = 0 := by
  have := gam_lin S c (-1) (fun _ _ => 0) (fun _ _ => 0)
  simpa using this

theorem gam_sum (s : Finset ℕ) (a : ℕ → F) (w : ℕ → ℕ → ℕ → F) :
    gam S c (fun t r => ∑ i ∈ s, w i t r * a i) = ∑ i ∈ s, gam S c (w i) * a i := by
  induction s using Finset.induction_on with
  | empty => simpa using gam_zero S c
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [← ih, mul_comm, ← gam_lin]
    simp only [mul_comm]

theorem tot_add (f g : ℕ → ℕ → F) : tot (fun u j => f u j + g u j) = tot f + tot g := by
  simp only [tot, sum_add_distrib]
theorem tot_mul (a : F) (f : ℕ → ℕ → F) : tot (fun u j => a * f u j) = a * tot f := by
  simp only [tot, mul_sum]
theorem tot_sum (s : Finset ℕ) (f : ℕ → ℕ → ℕ → F) :
    tot (fun u j => ∑ i ∈ s, f i u j) = ∑ i ∈ s, tot (f i) := rot3 ..
theorem tot_one {u j : ℕ} (hu : u < 4096) (hj : j < 256) (f : ℕ → ℕ → F) :
    tot (fun u' j' => if u' = u ∧ j' = j then f u' j' else 0) = f u j := by
  rw [tot, sum_eq_single_of_mem u (mem_range.mpr hu), sum_eq_single_of_mem j (mem_range.mpr hj), if_pos ⟨rfl, rfl⟩]
  · exact fun _ _ h => if_neg fun e => h e.2
  · exact fun _ _ h => sum_eq_zero fun _ _ => if_neg fun e => h e.1

/-- ⟨Γ, W⟩ splits into the part that reads the w_s and the α⁸ term -/
theorem ip_Γ : ip (Γ S P c) W = gam S c (ww P W)
    + α c ^ 8 * ∑ i ∈ range 8, eqn 3 (y c) i * ι (W 64 (168 + i)) := by
  have a : gam S c (ww P W) = tot fun u j => gam S c (fun s r => P.M s r u j) * ι (W u j) := by
    have := gam_sum S c (range 4096) (fun _ => 1) fun u s r => ∑ j ∈ range 256, P.M s r u j * ι (W u j)
    simp only [mul_one, gam_sum] at this
    exact this
  have b : ∀ i ∈ range 8, eqn 3 (y c) i * ι (W 64 (168 + i)) = tot fun u j =>
      if u = 64 ∧ j = 168 + i then eqn 3 (y c) i * ι (W u j) else 0 := fun i hi =>
    (tot_one (by norm_num) (by have := mem_range.mp hi; omega) fun u j => eqn 3 (y c) i * ι (W u j)).symm
  rw [a, sum_congr rfl b, ← tot_sum, ← tot_mul, ← tot_add, ip]
  refine congrArg tot (funext fun u => funext fun j => ?_)
  rw [Γ, add_mul]
  refine congrArg _ ?_
  split_ifs with h
  · rw [sum_eq_single_of_mem (j - 168) (mem_range.mpr (by omega)), if_pos ⟨h.1, by omega⟩, mul_assoc]
    exact fun i _ n => if_neg fun e => n (by omega)
  · rw [zero_mul, sum_eq_zero, mul_zero]
    exact fun i hi => if_neg fun e => h (by have := mem_range.mp hi; omega)

theorem ss_eq (i : ℕ) : ss S W c i = ext 8 (ℓ c) (Zb S W c i) 0 + lam2 c * oo S W c i := by
  have a : ext 8 (ℓ c) (Zb S W c i) 0 = tot fun u j => bb c u * eqn 8 (ℓ c) j * bit S (W u j) i := by
    rw [ext_top, show 2 ^ 8 = 256 by norm_num, tot, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [Zb, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    unfold bb zb; split_ifs <;> ring
  rw [a, oo, ← tot_mul, ← tot_add, ss]
  exact congrArg tot (funext fun u => funext fun j => by rw [tt]; ring)

theorem word_bits (w : K) : ∑ i ∈ range 64, ι S.x ^ i * bit S w i = ι w := by
  conv_rhs => rw [S.word w, map_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ι S.x ^ i * bit S w i) 64]
  refine sum_congr rfl fun i _ => ?_
  simp only [bit, nat, i.2, dif_pos, Fin.eta]
  split_ifs <;> simp

theorem rows_ip (V : ℕ → ℕ → F) (y : ℕ → F) :
    St 6 16384 (fun p ν => row V ν p) (fun p ν => ι (row W ν p)) y 0 = ip V W := by
  rw [St_zero, ip, tot, show 2 ^ 6 = 64 by norm_num, show 16384 = 4 * 4096 by norm_num,
    show 256 = 4 * 64 by norm_num]
  simp only [sum_split]
  refine sum_comm.trans (sum_congr rfl fun u _ => sum_congr rfl fun ν _ => sum_congr rfl fun a ha => ?_)
  have ha := mem_range.mp ha
  rw [row, row, show (a + 4 * u) / 4 = u by omega, show 4 * ν + (a + 4 * u) % 4 = a + 4 * ν by omega]

theorem pos_lt (k : Pad) : 97 ≤ pos k ∧ pos k ≤ 236 := by
  have : ord k < 140 := by
    rcases k with i | ⟨e, b⟩ | b | ⟨e, b⟩ | ⟨e, b⟩ | ⟨⟩ | ⟨e, b⟩ <;> simp only [ord] <;>
      first | omega | (cases b <;> simp <;> omega)
  have l : ord k < 63 ∨ 63 ≤ ord k := by omega
  unfold pos; split_ifs <;> omega

theorem dot_GG (G : ℕ → F) : dot (GG S c) G = ∑ k : Pad, cf S c k * G (pos k) := by
  simp only [dot, GG, sum_mul]
  refine sum_comm.trans (sum_congr rfl fun k _ => ?_)
  rw [sum_eq_single_of_mem (pos k) (mem_range.mpr (by have := pos_lt k; omega)), if_pos rfl]
  exact fun p _ n => by rw [if_neg n.symm, zero_mul]

variable [CharP F 2]
theorem frob (n : ℕ) : ∑ i ∈ range 64, ι S.x ^ i * ss S W c i ^ 2 ^ n = ip (fun u j => tt c u j ^ 2 ^ n) W := by
  have a : ∀ i, ss S W c i ^ 2 ^ n = tot fun u j => tt c u j ^ 2 ^ n * bit S (W u j) i := fun i => by
    rw [ss, tot, tot, sum_pow_char_pow]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_pow_char_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow, bit]; split_ifs <;> simp
  simp only [a, ← tot_mul]
  rw [← tot_sum, ip]
  refine congrArg tot (funext fun u => funext fun j => ?_)
  rw [← word_bits S (W u j), mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem ip_WW : ip (WW S P c) W = ∑ n ∈ range 64, ς c n ^ 2 ^ n * ∑ i ∈ range 64, ι S.x ^ i * ss S W c i ^ 2 ^ n
    + ip (Γ S P c) W * ∏ e ∈ range 8, ℓ c e + lam2 c * ι (row W 42 96) := by
  have a : lam2 c * ι (row W 42 96) = tot fun u j => if u = 24 ∧ j = 168 then lam2 c * ι (W u j) else 0 :=
    (tot_one (by norm_num) (by norm_num) fun u j => lam2 c * ι (W u j)).symm
  simp only [frob, ip, ← tot_mul]
  rw [a, ← tot_sum, mul_comm, ← tot_mul, ← tot_add, ← tot_add]
  refine congrArg tot (funext fun u => funext fun j => ?_)
  rw [WW, add_mul, add_mul, sum_mul, ite_mul, zero_mul]
  simp only [mul_pow, mul_assoc, mul_comm (Γ S P c u j)]
end NodeHiding
