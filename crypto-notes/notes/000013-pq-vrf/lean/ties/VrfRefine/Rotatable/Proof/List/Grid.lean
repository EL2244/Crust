import VrfRefine.Rotatable.Proof.List.Cube
/-! # The grid {0, 1, ∞}^n -/
noncomputable section
namespace VrfRefine.Rotatable
open Vrf.Transparency Vrf.Transparency.Bytes Vrf.Math.Sumcheck Finset Function

/-- A table at the point x of the grid in its first n variables, and the place in the grid of a corner. -/
def gr : ℕ → ℕ → (ℕ → K) → ℕ → K | 0, _, f => f | n + 1, x, f => gr n (x / 3) (cut (x % 3) f)
def gi : ℕ → ℕ → ℕ | 0, _ => 0 | n + 1, c => c % 2 + 3 * gi n (c / 2)
theorem gi_lt (n c : ℕ) : gi n c < 3 ^ n := by
  induction n generalizing c with
  | zero => simp [gi]
  | succ n ih => have := ih (c / 2); rw [gi]; omega
theorem gi_six : ∀ n ≤ 6, ∀ c < 2 ^ n, gi 6 c = gi n c := by decide +kernel
theorem cut_lin (d : ℕ) (f g : ℕ → K) (t : K) : cut d (fun i => f i + t * g i) = fun i => cut d f i + t * cut d g i := by
  funext i; unfold cut; split_ifs <;> ring
theorem gr_lin (n x : ℕ) (f g : ℕ → K) (t : K) : gr n x (fun i => f i + t * g i) = fun i => gr n x f i + t * gr n x g i := by
  induction n generalizing x f g with
  | zero => rfl
  | succ n ih => simp only [gr, cut_lin, ih]
theorem gr_add (n x : ℕ) (f g : ℕ → K) : gr n x (fun i => f i + g i) = fun i => gr n x f i + gr n x g i := by
  simpa using gr_lin n x f g 1
theorem gr_mul (n x : ℕ) (t : K) (f : ℕ → K) (i : ℕ) : gr n x (fun i => t * f i) i = t * gr n x f i := by
  induction n generalizing x f with
  | zero => rfl
  | succ n ih => rw [gr, gr, ← ih]; congr 1; funext i; unfold cut; split_ifs <;> ring
theorem gr_step (n y : ℕ) {d : ℕ} (hd : d < 3) (f : ℕ → K) : gr (n + 1) (3 * y + d) f = gr n y (cut d f) := by
  rw [gr, show (3 * y + d) / 3 = y by omega, show (3 * y + d) % 3 = d by omega]
theorem gr_top {n x : ℕ} (hx : x < 3 ^ n) {d : ℕ} (hd : d < 3) (f : ℕ → K) : gr (n + 1) (x + 3 ^ n * d) f = cut d (gr n x f) := by
  induction n generalizing x f with
  | zero => obtain rfl : x = 0 := by simpa using hx
            simp [gr, Nat.mod_eq_of_lt hd]
  | succ n ih =>
    rw [show x + 3 ^ (n + 1) * d = 3 * (x / 3 + 3 ^ n * d) + x % 3 by rw [pow_succ]; linarith [Nat.div_add_mod x 3],
      gr_step _ _ (by omega), ih (by omega)]; rfl
theorem gr_congr {n x i j : ℕ} {f g : ℕ → K} (h : ∀ c < 2 ^ n, f (c + 2 ^ n * i) = g (c + 2 ^ n * j)) : gr n x f i = gr n x g j := by
  induction n generalizing x f g with
  | zero => simpa [gr] using h
  | succ n ih =>
    refine ih fun c hc => ?_
    have e (i) : 2 * (c + 2 ^ n * i) = 2 * c + 2 ^ (n + 1) * i := by ring
    have := h (2 * c + 1) (by omega)
    simp only [cut, e, h (2 * c) (by omega), Nat.add_right_comm _ _ 1, this]
theorem gr_gi {n c : ℕ} (hc : c < 2 ^ n) (f : ℕ → K) (i : ℕ) : gr n (gi n c) f i = f (c + 2 ^ n * i) := by
  induction n generalizing c f with
  | zero => obtain rfl : c = 0 := by simpa using hc
            simp [gr]
  | succ n ih =>
    rw [gi, Nat.add_comm (c % 2), gr_step _ _ (by omega), ih (by omega), cut, pow_succ]
    split_ifs <;> first | omega | (congr 1; linarith [Nat.div_add_mod c 2])
theorem cut_one (d : ℕ) : cut d (fun _ => 1) = fun _ => if d < 2 then 1 else 0 := by
  funext i; unfold cut; split_ifs <;> first | rfl | omega | exact CharTwo.add_self_eq_zero _
theorem gr_one {n x : ℕ} (hx : x < 3 ^ n) (f : ℕ → K) (i : ℕ) :
    gr n x f i * gr n x (fun _ => 1) i = ∑ c ∈ range (2 ^ n), if gi n c = x then f (c + 2 ^ n * i) else 0 := by
  induction n generalizing x f with
  | zero => obtain rfl : x = 0 := by simpa using hx
            simp [gr, gi]
  | succ n ih =>
    have g (c b) (hb : b < 2) : gi (n + 1) (b + 2 * c) = b + 3 * gi n c := by rw [gi]; congr 3 <;> omega
    rw [gr, gr, cut_one, pow_succ' 2, sum_range_mul]
    simp only [sum_range_succ, sum_range_zero, zero_add, g _ 1 (by omega), show ∀ c, gi (n + 1) (2 * c) = 3 * gi n c from
      fun c => by simpa using g c 0 (by omega)]
    split_ifs with d
    · rw [ih (by omega)]
      refine sum_congr rfl fun c _ => ?_
      unfold cut
      split_ifs <;> first | omega | (simp; done) | (simp only [add_zero, zero_add]; congr 1; ring)
    · have := gr_mul n (x / 3) 0 (fun _ => 0) i
      simp only [zero_mul] at this
      rw [this, mul_zero]
      exact (sum_eq_zero fun c _ => by rw [if_neg (by omega), if_neg (by omega), add_zero]).symm
/-- The sum of products on the grid in n variables from k on, and against eq in the m variables after them. -/
def gv (G : ℕ) (A B : ℕ → ℕ → K) (p : ℕ → K) (k n m x : ℕ) : K :=
  ws (from' (eqs p) (k + n)) m fun i => ∑ g ∈ range G, gr n x (pf k p (A g)) i * gr n x (pf k p (B g)) i
variable (G : ℕ) (A B : ℕ → ℕ → K) (p : ℕ → K) (k n m : ℕ)
theorem gv_round {d : ℕ} (hd : d < 3) :
    ws (from' (eqs p) (k + 1)) n (fun c => gv G A B p k (n + 1) m (3 * gi n c + d)) = rd (eqs p) G A B p k (n + m) d := by
  rw [rd, ws_split, show from' (from' (eqs p) (k + 1)) n = from' (eqs p) (k + (n + 1)) by funext j; simp [from']; ring_nf]
  simp only [gv, gr_step _ _ hd]
  rw [ws, ← sum_congr rfl fun c _ => ws_mul _ _ _ _, ← ws_sum]
  exact ws_congr (fun _ _ => rfl) fun i _ => sum_congr rfl fun c hc => by simp only [gr_gi (mem_range.1 hc)]
theorem pf_update (t : K) (f : ℕ → K) : pf (k + 1) (update p k t) f = fun i => cut 0 (pf k p f) i + t * cut 2 (pf k p f) i := by
  funext i; rw [pf_succ, pf_congr (q := p) fun j hj => update_of_ne hj.ne _ _, update_self]; rfl
theorem gv_fold (t : K) (y : ℕ) : gv G A B (update p k t) (k + 1) n m y = gv G A B p k (n + 1) m (3 * y) +
    t * (gv G A B p k (n + 1) m (3 * y) + gv G A B p k (n + 1) m (3 * y + 1) + gv G A B p k (n + 1) m (3 * y + 2) +
      t * gv G A B p k (n + 1) m (3 * y + 2)) := by
  have c1 (f : ℕ → K) : cut 1 f = fun i => cut 0 f i + cut 2 f i := by
    funext i; simp only [cut]; norm_num; rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  simp only [gv, ← ws_add, ← ws_mul, pf_update, gr_lin, gr_step _ _ (show 1 < 3 by omega), gr_step _ _ (show 2 < 3 by omega),
    show ∀ f, gr (n + 1) (3 * y) f = gr n y (cut 0 f) from gr_step n y (show 0 < 3 by omega), c1, gr_add]
  refine ws_congr (fun j _ => ?_) fun i _ => ?_
  · simp only [from', eqs, update_of_ne (show k + (n + 1) + j ≠ k by omega), show k + 1 + n + j = k + (n + 1) + j by omega]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  generalize gr n y (cut 0 (pf k p (A g))) i = a0, gr n y (cut 2 (pf k p (A g))) i = a2, gr n y (cut 0 (pf k p (B g))) i = b0,
    gr n y (cut 2 (pf k p (B g))) i = b2
  linear_combination (-t * (a0 * b0 + a2 * b2)) * two_zero
end VrfRefine.Rotatable
