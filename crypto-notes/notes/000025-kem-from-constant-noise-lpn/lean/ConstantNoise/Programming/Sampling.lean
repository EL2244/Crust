import ConstantNoise.Programming.Rules
import ConstantNoise.Programming.Wiring

/-! # Random bits, coins and numbers

The machine draws only fair bits, and it must halt within a fixed time. So a coin of any bias, or a uniform number
below any bound, can only be approximated. The errors here are at most 2^-280, which is the `slack` that a routine
has for each unit of time. The solvers can therefore treat these laws as exact. -/

noncomputable section
namespace ConstantNoise
open Complexity Finset
variable {α β ι : Type} [Bits α] [Bits β]

theorem Samples.string (l : ℕ) : Samples (fun _ : α => unif (Str l)) (l + 1) :=
  (Routine.draw l).performs (by dsimp only; omega) (by dsimp only; omega)

theorem Samples.uniform (β : Type) [Bits β] [AddCommGroup β] [LinearBits β] [Finite β] :
    Samples (fun _ : α => unif β) (len β + 1) := by
  let e : Str (len β) ≃ β := (Equiv.arrowCongr (someOrder β).symm (.refl F2)).trans (bitsEquiv β).symm.toEquiv
  refine Samples.congr (f := fun _ => (unif (Str (len β))).map e) ?_ fun _ => (law_bijective e.bijective).symm
  exact Routine.map_bits (Samples.string (α := α) (len β)) (fun _ => e) (fun j => ⟨someOrder β j, ()⟩)
    fun _ _ _ _ j => bit_bitsEquiv_symm j _

/-- A noise bit is the product of four random bits. -/
theorem Samples.noise (ι : Type) [Fintype ι] : Samples (fun _ : α => bernoulliBits ι (1 / 16)) (Fintype.card ι * 9) := by
  refine Samples.pi (f := fun _ _ => bernoulliBit (1 / 16)) fun _ => ?_
  refine (((Samples.string 4).map ((hasCirc_eq_const (1 : Str 4)).comp_proj IsProj.id.snd).computes).mono
    (by simp [len_fun, len_F2])).congr fun _ => ((Law.map_eq_bernoulliBit _ _).trans (congrArg _ ?_)).symm
  rw [Law.pr_congr _ (F := (· = 1)) (by simp), pr_unif_eq]
  norm_num

/-- Combine a coin with a fresh random bit. -/
theorem Samples.withBit {μ : Law Bool} {t : ℕ} (h : Samples (fun _ : α => μ) t) (op : Bool × F2 → Bool) :
    Samples (fun _ : α => μ.bind fun b => (unif F2).map fun x => op (b, x)) (t + 7) := by
  have gate : HasCirc op 1 := hasCirc_bits.1 <| (HasCirc.pi_const (ι := Unit) fun _ =>
    IsProj.op (fun b x => if op (decide (b = 1), x) then 1 else 0) ((IsProj.id (α := Bool × F2)).fst.bit ())
      IsProj.id.snd).congr fun ⟨b, x⟩ => by cases b <;> rfl
  exact (h.bind ((Samples.uniform F2).map (gate.comp_proj (IsProj.id.fst.snd.prodMk IsProj.id.snd)).computes)).mono
    (by rw [len_F2]; omega)

/-- One random bit for each binary digit of `p`. It is combined by AND if the digit is 0, and by OR if it is 1. -/
theorem exists_coin_near (depth : ℕ) {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    ∃ q, Samples (fun _ : α => coin q) (7 * depth) ∧ 0 ≤ q ∧ q ≤ p ∧ p ≤ q + (1 / 2) ^ depth := by
  induction depth generalizing p with
  | zero => exact ⟨0, (Samples.wiring (.const false)).congr fun _ => coin_zero, le_rfl, lo, by simpa using hi⟩
  | succ depth ih =>
    rw [pow_succ]
    rcases le_total p (1 / 2) with small | large
    · obtain ⟨q, h, _, _, _⟩ := ih (p := 2 * p) (by linarith) (by linarith)
      refine ⟨q / 2, ?_, by linarith, by linarith, by linarith⟩
      refine (h.withBit fun y => y.1 && y.2 = 1).congr fun _ => Law.ext' fun φ => ?_
      rw [Law.ex_bind, ex_coin (by linarith) (by linarith), ex_coin (by linarith) (by linarith)]
      simp [Law.ex_map, ex_unif_F2, -unif_map]; ring
    · obtain ⟨q, h, _, _, _⟩ := ih (p := 2 * p - 1) (by linarith) (by linarith)
      refine ⟨(q + 1) / 2, ?_, by linarith, by linarith, by linarith⟩
      refine (h.withBit fun y => y.1 || y.2 = 1).congr fun _ => Law.ext' fun φ => ?_
      rw [Law.ex_bind, ex_coin (by linarith) (by linarith), ex_coin (by linarith) (by linarith)]
      simp [Law.ex_map, ex_unif_F2, -unif_map]; ring

theorem slack_eq : slack = (1 / 2) ^ 280 := by rw [slack, ← one_div_pow, ← pow_mul]

/-- A coin of any bias. The first 280 binary digits of `p` are in the text of the program. -/
theorem Samples.coin (p : ℝ) : Samples (fun _ : α => coin p) 2000 := by
  classical
  rw [coin_eq_clamp]
  have lo : 0 ≤ max 0 (min 1 p) := le_max_left _ _
  have hi : max 0 (min 1 p) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  generalize max 0 (min 1 p) = p at lo hi
  rcases hi.eq_or_lt with rfl | lt
  · exact (Samples.wiring (.const true)).congr fun _ => coin_one
  obtain ⟨q, h, nonneg, below, near⟩ := exists_coin_near (α := α) 280 lo hi
  rw [← slack_eq] at near
  refine (h.approx (fun _ => close_of_pr_le fun E => ?_) fun _ b => ?_).mono (by norm_num)
  · rw [Law.pr_eq, Law.pr_eq, ex_coin nonneg (by linarith), ex_coin lo hi]
    split_ifs <;> linarith
  · rw [Law.mem_support_iff_pos, Law.mem_support_iff_pos, mass_coin nonneg (by linarith), mass_coin lo hi]
    split <;> intro <;> linarith

theorem ex_unif_fin {m : ℕ} [NeZero m] (φ : ℕ → ℝ) : ((unif (Fin m)).ex fun x => φ x) = (∑ x ∈ range m, φ x) / m := by
  rw [ex_unif, Fin.sum_univ_eq_sum_range, Fintype.card_fin]

/-- A large uniform number is almost uniform modulo `m`. -/
theorem close_mod (m N : ℕ) [NeZero m] [NeZero N] : Close (m / N) (unif (Fin m)) (law fun x : Fin N => Fin.ofNat m x) := by
  classical
  refine close_of_pr_le fun E => ?_
  let φ (x : ℕ) : ℝ := if E (Fin.ofNat m x) then 1 else 0
  have pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_neZero m)
  have posN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_neZero N)
  have one : ∑ x ∈ range m, φ x = m * (unif (Fin m)).pr E := by
    rw [mul_comm, ← div_eq_iff pos.ne', ← ex_unif_fin, Law.pr_eq]
    simp [φ]
  have periods (q : ℕ) : ∑ x ∈ range (m * q), φ x = (m * q : ℕ) * (unif (Fin m)).pr E := by
    induction q with
    | zero => simp
    | succ q ih =>
      have shift (x) : φ (m * q + x) = φ x := by simp only [φ, Fin.ofNat, Nat.mul_add_mod]
      simp only [Nat.mul_succ, sum_range_add, ih, shift, one]
      push_cast; ring
  have most := sum_le_sum_of_subset_of_nonneg (f := φ) (range_subset_range.2 (Nat.mul_div_le N m))
    fun x _ _ => by dsimp only [φ]; split <;> norm_num
  have rest : (N : ℝ) ≤ (m * (N / m) : ℕ) + m := by exact_mod_cast (Nat.lt_mul_div_succ N (Nat.pos_of_neZero m)).le
  rw [periods] at most
  rw [pr_law, Law.pr_eq (unif (Fin N)), ex_unif_fin φ, ← add_div, le_div_iff₀ posN]
  nlinarith [(unif (Fin m)).pr_nonneg E, (unif (Fin m)).pr_le_one E]

theorem len_fin_le {m b : ℕ} (h : m ≤ 2 ^ b) : len (Fin m) ≤ b :=
  Cryptography.len_fin.trans_le (Nat.clog_le_of_le_pow h)

theorem bit_fin {m : ℕ} (x : Fin m) (j : Fin (Nat.clog 2 m)) : bit (α := Fin m) j x = binDigit x j := by
  show ((x.val / 2 ^ j.val : ℕ) : F2) = _
  rw [binDigit, Nat.testBit_eq_decide_div_mod_eq, ← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one (x.val / 2 ^ j.val) with e | e <;> simp [e]

/-- A small number is the residue of 320 random bits, which are reduced 32 at a time. -/
theorem Samples.fin (m : ℕ) [NeZero m] (small : m ≤ 2 ^ 32) : Samples (fun _ : α => unif (Fin m)) 2000 := by
  have short := len_fin_le small
  have limbs (j : ℕ) : Samples (fun _ : α => law fun x : Fin ((2 ^ 32) ^ j) => Fin.ofNat m x) (195 * j) := by
    induction j with
    | zero =>
      exact (Samples.wiring (.const (Fin.ofNat m 0))).congr fun _ =>
        (law_congr fun x => by rw [Nat.lt_one_iff.1 x.2]).trans (law_const _)
    | succ j ih =>
      have length : len (Fin m × Str 32) ≤ 64 := by rw [len_prod, len_fun, len_F2, Fintype.card_fin]; omega
      have reduce := Computes.small (fun p : Fin m × Str 32 => Fin.ofNat m (num p.2 + 2 ^ 32 * p.1)) length
      refine ((ih.bind ((Samples.string 32).map (reduce.comp_proj (IsProj.id.fst.snd.prodMk IsProj.id.snd)))).mono
        (by omega)).congr fun _ => ?_
      generalize 32 = b
      refine (law_equiv (finProdFinEquiv (m := (2 ^ b) ^ j) (n := 2 ^ b)) _).symm.trans ?_
      rw [law_prod, law_bind]
      refine Law.bind_congr _ fun x => (law_equiv (binEquiv b).symm _).symm.trans (law_congr fun limb => Fin.ext ?_)
      show (num limb + 2 ^ b * x) % m = (num limb + 2 ^ b * (x % m)) % m
      simp [Nat.add_mod, Nat.mul_mod]
  refine ((limbs 10).approx (fun _ => (close_mod m _).symm.mono ?_) fun _ x _ => mem_support_unif x).mono (by norm_num)
  refine (div_le_div_of_nonneg_right (Nat.cast_le.2 small) (Nat.cast_nonneg _)).trans ?_
  rw [slack_eq]; norm_num

theorem bin_succ (b x : ℕ) (y : F2) : bin (b + 1) (2 * x + y.val) = Fin.cons y (bin b x) := by
  have := ZMod.val_lt y
  funext i
  induction i using Fin.cases with
  | zero =>
    simp only [bin, binDigit, Fin.val_zero, Nat.testBit_zero, Nat.mul_add_mod, Fin.cons_zero]
    revert y; decide
  | succ i => simp only [bin, binDigit, Fin.val_succ, Nat.testBit_succ, Fin.cons_succ, show (2 * x + y.val) / 2 = x by omega]

theorem sum_bin_pairs {b : ℕ} (φ : Str (b + 1) → ℝ) (q : ℕ) :
    ∑ x ∈ range (2 * q), φ (bin (b + 1) x) = 2 * ∑ x ∈ range q, (unif F2).ex fun y => φ (Fin.cons y (bin b x)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, ex_unif_F2, ← bin_succ, ← bin_succ]
    show _ = 2 * (_ + (φ (bin (b + 1) (2 * q)) + φ (bin (b + 1) (2 * q + 1))) / 2)
    ring

/-- A uniform number below `m` is twice a uniform number below ⌊m / 2⌋ plus a random bit, except that for an odd `m` it
is the last number with probability 1 / m. -/
theorem law_bin_succ (b m : ℕ) [NeZero m] [NeZero (m / 2)] :
    (law fun x : Fin m => bin (b + 1) x) = (coin ((m % 2 : ℕ) / m)).bind fun last =>
      if last = true then .pure (bin (b + 1) (2 * (m / 2)))
      else (law fun x : Fin (m / 2) => bin b x).bind fun x => (unif F2).map fun y => (Fin.cons y x : Str (b + 1)) := by
  refine Law.ext' fun φ => ?_
  have pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_neZero m)
  have half : ((m / 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have split : (m : ℝ) = 2 * (m / 2 : ℕ) + (m % 2 : ℕ) := by exact_mod_cast (Nat.div_add_mod m 2).symm
  have total : ∑ x ∈ range m, φ (bin (b + 1) x) =
      ∑ x ∈ range (2 * (m / 2)), φ (bin (b + 1) x) + (m % 2 : ℕ) * φ (bin (b + 1) (2 * (m / 2))) := by
    rw [congrArg range (Nat.div_add_mod m 2).symm, sum_range_add]
    rcases Nat.mod_two_eq_zero_or_one m with e | e <;> simp [e]
  rw [ex_law, ex_unif_fin fun x => φ (bin (b + 1) x), Law.ex_bind,
    ex_coin (by positivity) ((div_le_one pos).2 (Nat.cast_le.2 (Nat.mod_le _ _))), total, sum_bin_pairs]
  simp only [ite_true, Bool.false_eq_true, ite_false, Law.ex_pure, Law.ex_bind, Law.ex_map, ex_law]
  rw [ex_unif_fin fun x => (unif F2).ex fun y => φ (Fin.cons y (bin b x)), one_sub_div pos.ne', sub_eq_of_eq_add split]
  field_simp
  ring

/-- The binary digits of a uniform number, at one coin for each digit and with no arithmetic. -/
theorem Samples.binary (b m : ℕ) [NeZero m] (le : m ≤ 2 ^ b) (short : b ≤ 256) :
    Samples (fun _ : α => law fun x : Fin m => bin b x) (3000 * b) := by
  induction b generalizing m with
  | zero => exact (Samples.wiring (.const 0)).congr fun _ => Subsingleton.elim _ _
  | succ b ih =>
    by_cases one : m / 2 = 0
    · exact (Samples.wiring (.const (bin (b + 1) 0))).congr fun _ =>
        (law_congr fun x => congrArg _ (by omega)).trans (law_const _)
    have : NeZero (m / 2) := ⟨one⟩
    have cons : IsProj fun q : (α × Str b) × F2 => (Fin.cons q.2 q.1.2 : Str (b + 1)) := .cons (by fun_prop) (by fun_prop)
    have double := (ih (m / 2) (by omega) (by omega)).bind ((Samples.uniform F2).map_proj cons)
    have last := Samples.wiring (α := α × Bool) (t := 0) (.const (bin (b + 1) (2 * (m / 2))))
    have choice := Samples.ite (p := fun q : α × Bool => q.2 = true) last (double.comp_proj IsProj.id.fst)
      (IsProj.id.snd.bit ()) fun ⟨_, y⟩ => by cases y <;> simp [bit_bool]
    exact (((Samples.coin ((m % 2 : ℕ) / m)).bind choice).mono (by simp [len_fun, len_F2]; omega)).congr
      fun _ => law_bin_succ b m

/-- A uniform number of up to 256 bits. -/
theorem Samples.largeFin (m : ℕ) [NeZero m] (le : m ≤ 2 ^ 256) : Samples (fun _ : α => unif (Fin m)) (10 ^ 6) := by
  have fits := Nat.le_pow_clog one_lt_two m
  have short : Nat.clog 2 m ≤ 256 := Nat.clog_le_of_le_pow le
  have back (x : Fin m) : Fin.ofNat m (num (bin (Nat.clog 2 m) x)) = x := by simp [num_bin (x.2.trans_le fits)]
  have h : Samples (fun _ : α => (law fun x : Fin m => bin (Nat.clog 2 m) x).map fun y => Fin.ofNat m (num y)) _ :=
    Routine.map_bits (Samples.binary (α := α) _ m fits short) (fun _ y => Fin.ofNat m (num y)) (fun j => ⟨j, ()⟩)
      fun _ _ y hy j => by
      obtain ⟨x, -, rfl⟩ := (Law.mem_support_map (μ := unif (Fin m))).1 hy
      exact (congrArg _ (back x)).trans (bit_fin x j)
  exact (h.mono (by omega)).congr fun _ => by simp only [law_map, back, law_id]

end ConstantNoise
