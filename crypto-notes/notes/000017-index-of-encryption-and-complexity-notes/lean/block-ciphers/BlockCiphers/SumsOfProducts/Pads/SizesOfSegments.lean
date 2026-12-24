import ThreeXors.Pads.Tree.SizesOfSegments

/-! The sizes of the tree's segments of coordinates (`floor`) are chosen from a few constants (`Plan`) and the
number `n` of coordinates. For all large `n` the segments fit into these coordinates (`Plan.eventually_fits`), with
chunks of `n ^ (1 - o(1))` bits (`Plan.lowExp_u`). -/

open scoped Classical

section
noncomputable section

namespace Pke.Keys

open Finset

namespace Shape

variable (τ : Shape)

variable {τ}

theorem card_step_le {n : ℕ} (h : ∀ φ, τ.cols φ ≤ n) : Fintype.card τ.Step ≤ Fintype.card τ.Floor * n ^ τ.t := by
  rw [Fintype.card_sigma]
  refine sum_le_card_nsmul _ _ _ fun φ _ => ?_
  rw [Fintype.card_finset_len, Fintype.card_fin]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (h φ) _)

end Shape

end Pke.Keys
end
end

noncomputable section

namespace Pke.Keys

open Finset Filter

/-- With `R` the number of floors and `n ≤ 2 ^ L`, a node can be named with `2 R L t` bits. -/
theorem Shape.card_node_le_two_pow {τ : Shape} {n L R : ℕ} (hR : R = 2 * τ.half * (τ.steps + τ.h))
    (cols : ∀ φ, τ.cols φ ≤ n) (hn : n ≤ 2 ^ L) (ht : R ≤ L * τ.t) : Fintype.card τ.Node ≤ 2 ^ (2 * R * L * τ.t) := by
  have step : Fintype.card τ.Step + 1 ≤ 2 ^ (2 * (L * τ.t)) :=
    calc _ ≤ R * (2 ^ L) ^ τ.t + (2 ^ L) ^ τ.t := by
          gcongr
          · exact (card_step_le fun φ => (cols φ).trans hn).trans_eq (by simp [hR])
          · exact Nat.pos_of_ne_zero (by positivity)
      _ = (R + 1) * 2 ^ (L * τ.t) := by ring
      _ ≤ 2 ^ (L * τ.t) * 2 ^ (L * τ.t) := by
          gcongr
          exact Nat.lt_pow_self one_lt_two |>.trans_le (Nat.pow_le_pow_right two_pos ht)
      _ = _ := by ring
  calc _ ≤ _ := card_node_le
    _ ≤ (2 ^ (2 * (L * τ.t))) ^ R := by
        gcongr
        · exact Nat.one_le_two_pow
        · rw [hR]
          gcongr
          exact Nat.le_add_right _ _
    _ = _ := by ring

private theorem wide_of_le {A g k w t x S : ℕ} (hg : 0 < g) (ht : 0 < t) (h : x ≤ t * S) :
    A * (w * t + 8 * (k * (w * t)) + g * x + g + t + 1) ≤ t * (A * g * (w * (8 * k + 1) + 3 + S)) :=
  calc _ ≤ A * (g * (w * t + 8 * (k * (w * t))) + g * (t * S) + g * t + g * t + g * t) := by
        gcongr
        exacts [Nat.le_mul_of_pos_left _ hg, Nat.le_mul_of_pos_right _ ht, Nat.le_mul_of_pos_left _ hg,
          Nat.mul_pos hg ht]
    _ = _ := by ring

/-- The non-asymptotic form of the choice of the tree. -/
theorem fits_of_le {ka k m a n L R g t : ℕ} (hR : R = 2 * (ka + 1) * (ka * (2 * a + ka) + 1 + 2 * a))
    (hL : 0 < L) (hn : n ≤ 2 ^ L) (hg : L ≤ g ^ 2) (players : g ^ (2 * a) ≤ n) (ht : R + 2 * a + g + m + 3 ≤ t)
    (room : t * units ka k m (2 * a) g (2 * R * L) R ≤ n) (g_pos : 0 < g) (t_pos : 0 < t) :
    (sizedShape ka k m a (2 * R * L) g_pos t_pos).Fits (n := n) (sizedFloor ka k m a (2 * R * L) g_pos t_pos)
      ka k m a g (2 * R * L * t) := by
  have t_le : t ≤ 2 * R * L * t := Nat.le_mul_of_pos_left _ (by rw [hR]; positivity)
  have pow_le {x : ℕ} (h : x ≤ t) : x ≤ 2 ^ (2 * R * L * t) := (h.trans t_le).trans Nat.lt_two_pow_self.le
  let S := units ka k m (2 * a) g (2 * R * L)
  let y (r : ℕ) := 4 * g ^ ((g + 1) * (2 * a) + 2) * g * (2 * R * L * (8 * k + 1) + 3 + S r)
  have succ (r : ℕ) : t * S (r + 1) =
      t * S r + (t * (8 * (11 * (k * (2 * R * L)) + 2) * (4 * m ^ 2) ^ (2 * ka) * y r ^ (2 * ka)) + t * y r) := by
    rw [← mul_add, ← mul_add]
    rfl
  have mono : Monotone fun r => t * S r := fun _ _ h => Nat.mul_le_mul_left t (total_mono _ _ _ _ h)
  let τ := sizedShape ka k m a (2 * R * L) g_pos t_pos
  replace hR : R = 2 * τ.half * (τ.steps + τ.h) := hR
  have hf := τ.card_floorOf ka.succ_pos mono ((mono hR.ge).trans room)
  have cols (φ : τ.Floor) : t * y (τ.rank φ) ≤ n := by
    have : τ.rank φ < R := by rw [Shape.rank_eq, hR]; exact Fin.is_lt _
    have : t * S (τ.rank φ + 1) ≤ n := (mono this).trans room
    rw [succ] at this
    omega
  refine ⟨ka.lt_succ_self, ?_, g_pos, ?_, players, ?_, by omega, pow_le (by omega), ?_, ?_, cols,
    fun φ => wide_of_le g_pos t_pos (hf φ).1, fun φ => big_of_le t_pos ?_⟩
  · change ka * (2 * a) + ka ^ 2 < ka * (2 * a + ka) + 1 + 2 * a
    rw [mul_add, sq]
    omega
  · exact (Nat.pow_le_pow_left ((Nat.clog_le_of_le_pow hn).trans hg) a).trans_eq (pow_mul g 2 a).symm
  · exact (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := 2 * a)).le).trans
      ((pow_add 2 _ _).ge.trans (Nat.pow_le_pow_right two_pos (by omega)))
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← hR]
    exact pow_le (by omega)
  · exact Shape.card_node_le_two_pow hR cols hn (le_trans (by omega) (Nat.le_mul_of_pos_left t hL))
  · exact (Nat.le_add_right _ _).trans (Nat.le_of_add_le_add_left ((succ _).ge.trans (hf φ).2))

theorem upExp_total {A b c : ℕ → ℕ} (hA : UpExp A 0) (hb : UpExp b 0) (hc : UpExp c 0) (e r : ℕ) :
    UpExp (fun n => total (A n) (b n) (c n) e r) 0 := by
  induction r with
  | zero => exact .const 0
  | succ r ih =>
    have hy : UpExp (fun n => A n * (b n + total (A n) (b n) (c n) e r)) 0 := by simpa using hA.mul (hb.add ih)
    exact ih.add (.add (by simpa using hc.mul (hy.pow e)) hy)

/-- Roughly the fourth root of the binary logarithm of `l`. -/
def wq (l : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (Nat.log 2 l)) + 1
def wg (l : ℕ) : ℕ := l / wq l ^ 5 + Nat.sqrt l + 1

theorem wq_pos (l : ℕ) : 0 < wq l := Nat.succ_pos _

theorem log_lt_wq (l : ℕ) : Nat.log 2 l < wq l ^ 4 := by
  have a : Nat.log 2 l < (Nat.sqrt (Nat.log 2 l) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have b : Nat.sqrt (Nat.log 2 l) + 1 ≤ wq l ^ 2 := Nat.lt_succ_sqrt' _
  exact a.trans_le ((Nat.pow_le_pow_left b 2).trans_eq (by rw [← pow_mul]))

theorem tendsto_wq : Tendsto wq atTop atTop := tendsto_atTop.2 fun c =>
  (tendsto_log_two.eventually_ge_atTop ((c * c) * (c * c))).mono fun _ h =>
    Nat.le_succ_of_le (Nat.le_sqrt.2 (Nat.le_sqrt.2 h))

theorem wg_le (l : ℕ) : wg l ≤ 2 * l + 1 := by
  have := Nat.div_le_self l (wq l ^ 5)
  have := Nat.sqrt_le_self l
  unfold wg
  omega

theorem wg_le_pow (l : ℕ) : wg l ≤ 2 ^ (Nat.log 2 l + 2) := by
  have a : l < 2 ^ (Nat.log 2 l + 1) := Nat.lt_pow_succ_log_self one_lt_two l
  have := wg_le l
  rw [show Nat.log 2 l + 2 = Nat.log 2 l + 1 + 1 from rfl, pow_succ]
  omega

theorem wg_first (l : ℕ) : (Nat.log 2 l + 2) * (l / wq l ^ 5) * wq l ≤ 2 * l := by
  have a := log_lt_wq l
  have b : Nat.log 2 l + 2 ≤ 2 * wq l ^ 4 := by omega
  calc _ ≤ 2 * wq l ^ 4 * (l / wq l ^ 5) * wq l := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ b)
    _ = 2 * (l / wq l ^ 5 * wq l ^ 5) := by generalize l / wq l ^ 5 = z; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)

theorem wg_cost (l : ℕ) : (Nat.log 2 l + 2) * wg l ≤ 10 * (l + 1) := by
  have a : (Nat.log 2 l + 2) * (l / wq l ^ 5) ≤ 2 * l := (Nat.le_mul_of_pos_right _ (wq_pos l)).trans (wg_first l)
  have hs : Nat.sqrt l * Nat.sqrt l ≤ l := Nat.sqrt_le l
  have b : Nat.log 2 l ≤ 2 * (Nat.sqrt l + 1) := by
    rcases Nat.eq_zero_or_pos l with rfl | pos
    · exact (Nat.log_le_self 2 0).trans (Nat.zero_le _)
    · refine (Nat.log_lt_of_lt_pow pos.ne' ?_).le
      refine (Nat.lt_succ_sqrt' l).trans_le ?_
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
  have c : (Nat.log 2 l + 2) * (Nat.sqrt l + 1) ≤ 8 * (l + 1) := by
    generalize Nat.sqrt l = s at *
    have t : s ≤ s * s := Nat.le_mul_self s
    calc _ ≤ (2 * (s + 1) + 2) * (s + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (s * s) + 6 * s + 4 := by ring
      _ ≤ _ := by omega
  unfold wg
  rw [add_assoc, mul_add]
  omega

theorem wg_little (c : ℕ) : ∀ᶠ l in atTop, c * ((Nat.log 2 l + 2) * wg l) ≤ l := by
  have up : UpExp (fun l => 2 * c * ((Nat.log 2 l + 2) * (Nat.sqrt l + 1))) (0 + 1 / 2) :=
    ((upExp_log_two.add_const le_rfl 2).mul (UpExp.id.sqrt.add_const (by norm_num) 1)).const_mul _
  filter_upwards [up.eventually_le LowExp.id (by norm_num), tendsto_wq.eventually_ge_atTop (4 * c)] with l h q
  have a := (Nat.mul_le_mul_left ((Nat.log 2 l + 2) * (l / wq l ^ 5)) q).trans (wg_first l)
  unfold wg
  rw [add_assoc, mul_add, mul_add]
  generalize (Nat.log 2 l + 2) * (l / wq l ^ 5) = x at *
  generalize (Nat.log 2 l + 2) * (Nat.sqrt l + 1) = y at *
  rw [show x * (4 * c) = 4 * (c * x) by ring] at a
  rw [mul_assoc] at h
  omega

/-- A function of the form `2 ^ o(log n)` is `n ^ o(1)`. -/
theorem upExp_two_pow_little {p : ℕ → ℕ} (hp : ∀ c, ∀ᶠ l in atTop, c * p l ≤ l) :
    UpExp (fun n => 2 ^ p (Nat.log 2 n)) 0 := fun δ hδ => by
  obtain ⟨c, hc⟩ := exists_nat_one_div_lt hδ
  have le : ∀ᶠ n in atTop, (2 ^ p (Nat.log 2 n)) ^ (c + 1) ≤ n := by
    filter_upwards [tendsto_log_two.eventually (hp (c + 1)), eventually_ne_atTop 0] with n h₁ h₂
    rw [← pow_mul']
    exact Nat.pow_le_of_le_log h₂ h₁
  have := UpExp.of_pow c.succ_pos (UpExp.id.of_le le) _ (sub_pos.2 hc)
  simpa using this

theorem wg_pow_le (l a : ℕ) : wg l ^ ((wg l + 1) * (2 * a) + 2) ≤ 2 ^ ((4 * a + 2) * ((Nat.log 2 l + 2) * wg l)) := by
  have one : 1 ≤ wg l := Nat.succ_pos _
  refine (Nat.pow_le_pow_left (wg_le_pow l) _).trans ?_
  rw [← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  have : (wg l + 1) * (2 * a) + 2 ≤ (4 * a + 2) * wg l :=
    calc _ ≤ (wg l + wg l) * (2 * a) + 2 * wg l := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
      _ = _ := by ring
  exact (Nat.mul_le_mul_left _ this).trans_eq (by ring)

/-- The constants that govern the tree: a term has `ka` literals and `10 k (log n) ^ b` chunks of coordinates,
a code has `m` regions and parts, and the number of players is `(log n) ^ a`. -/
structure Plan : Type where
  (ka k m a b : ℕ)

namespace Plan

variable (p : Plan) (n : ℕ)

/-- How many floors the tree has. -/
def floors : ℕ := 2 * (p.ka + 1) * (p.ka * (2 * p.a + p.ka) + 1 + 2 * p.a)

/-- How many players a single level has. -/
def g (_ : Plan) (n : ℕ) : ℕ := wg (Nat.log 2 n)

/-- The chunk length, measured in units of `t`. -/
def w : ℕ := 2 * p.floors * (Nat.log 2 n + 1)

/-- One tenth of the size of a term, measured in chunks. -/
def K : ℕ := p.k * (Nat.log 2 n + 1) ^ p.b

/-- How many columns a step chooses. -/
def t : ℕ := max 1 (n / (units p.ka (p.K n) p.m (2 * p.a) (p.g n) (p.w n) p.floors + 1))

/-- The chunk length. -/
def u : ℕ := p.w n * p.t n

theorem g_pos : 0 < p.g n := Nat.succ_pos _

theorem t_pos : 0 < p.t n := Nat.lt_of_succ_le (le_max_left 1 _)

/-- The tree used when there are `n` coordinates. -/
def shape : Shape := sizedShape p.ka (p.K n) p.m p.a (p.w n) (p.g_pos n) (p.t_pos n)

/-- The map sending each coordinate to its floor. -/
def floor : Fin n → (p.shape n).Floor := sizedFloor p.ka (p.K n) p.m p.a (p.w n) (p.g_pos n) (p.t_pos n)

private theorem upExp_g : UpExp p.g 0 :=
  ((upExp_log_two.const_mul 2).add_const le_rfl 1).of_le (.of_forall fun n => wg_le _)

private theorem lowExp_quotient :
    LowExp (fun n => n / (units p.ka (p.K n) p.m (2 * p.a) (p.g n) (p.w n) p.floors + 1)) 1 := by
  have hg := p.upExp_g
  have hw : UpExp p.w 0 := by
    unfold w
    growth
  have hK : UpExp p.K 0 := by
    unfold K
    growth
  have hgg : UpExp (fun n => p.g n ^ ((p.g n + 1) * (2 * p.a) + 2)) 0 := by
    refine (upExp_two_pow_little (p := fun l => (4 * p.a + 2) * ((Nat.log 2 l + 2) * wg l)) fun c => ?_).of_le
      (.of_forall fun n => wg_pow_le _ _)
    exact (wg_little (c * (4 * p.a + 2))).mono fun l h => (mul_assoc ..).ge.trans h
  have hS : UpExp (fun n => units p.ka (p.K n) p.m (2 * p.a) (p.g n) (p.w n) p.floors) 0 :=
    upExp_total (by growth) (by growth) (by growth) _ _
  simpa using LowExp.id.div (hS.add_const le_rfl 1) one_pos (.of_forall fun _ => Nat.succ_pos _)

theorem lowExp_u : LowExp p.u 1 :=
  p.lowExp_quotient.of_le <| .of_forall fun n =>
    (le_max_right ..).trans (Nat.le_mul_of_pos_left _ (by unfold w floors; positivity))

theorem eventually_fits_wide :
    ∀ᶠ n in atTop, (p.shape n).Fits (p.floor n) p.ka (p.K n) p.m p.a (p.g n) (p.u n) := by
  have hg := p.upExp_g
  have ht := p.lowExp_quotient
  have players : ∀ᶠ n in atTop, p.g n ^ (2 * p.a) ≤ n := by growth
  have small : ∀ᶠ n in atTop, p.floors + 2 * p.a + p.g n + p.m + 3 ≤
      n / (units p.ka (p.K n) p.m (2 * p.a) (p.g n) (p.w n) p.floors + 1) := by growth
  filter_upwards [players, small] with n players small
  have room : p.t n * units p.ka (p.K n) p.m (2 * p.a) (p.g n) (p.w n) p.floors ≤ n := by
    rw [t, max_eq_right (by omega)]
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.div_mul_le_self _ _)
  exact fits_of_le rfl (Nat.succ_pos _) (Nat.lt_pow_succ_log_self one_lt_two n).le ((Nat.lt_succ_sqrt' _).trans_le (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_add_left ..)) 2)) players
    (small.trans (le_max_right ..)) room _ _

theorem k_le : p.k ≤ p.K n := Nat.le_mul_of_pos_right _ (by positivity)

theorem eventually_fits : ∀ᶠ n in atTop, (p.shape n).Fits (p.floor n) p.ka p.k p.m p.a (p.g n) (p.u n) :=
  p.eventually_fits_wide.mono fun n h => h.mono (p.k_le n)

end Plan

end Pke.Keys
