import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.OneCell
import ShannonKEM.DecryptionFailures.NoiseWeight.Taylor.EveryKey
import ShannonKEM.DecryptionFailures.KeyClasses.ProbabilityOfClass
import ShannonKEM.DecryptionFailures.NoiseWeight.SingleWeights
/-! This file turns successful certificate checks into upper bounds on the probabilities of the
noise weights, valid for every key in a range of total overlap. Each check covers one interval of
weights (`next`). The main result, `whole`, combines these intervals with a coarse bound for the
remaining weights to obtain a `NoiseWeightBound`. -/
noncomputable section
namespace ShannonKEM.Slots.Taylor
open Classical NoiseLaw.Packed Counting Scheme
variable {k : P} {j a z i N O u J : ℕ} {r : R} {d : B} {ν κ μ μ' : ℚ}
/-- The number of sizes in a row. -/
def Ls.length : Ls → ℕ
  | .nil => 0
  | .cons _ _ _ L => L.length + 1
/-- All cells of a row are sound, for the previous and the current weight, and their sizes count
down to 0. -/
def All (k : P) (j a z i : ℕ) (μ μ' : ℚ) (O N : ℕ) : Ls → Prop
  | .nil => True
  | .cons u x y L => (u = L.length ∧ Lay k j a z i μ O u y ∧ Lay k j a z (i + 1) μ' N u x) ∧ All k j a z i μ μ' O N L
theorem All.of {ν' L} (h : All k j a z i μ μ' O N L) (e : μ = ν) (e' : μ' = ν') : All k j a z i ν ν' O N L := e ▸ e' ▸ h
/-- A sound row gives a sound next row. -/
theorem row_ok (c : Ctx k j a z r d i N O ν κ) : ∀ (L : Ls) (X : ℕ → T) go, All k j a z i (i * (i + 1) * ν) (r.al * ν) O N L → L.length ≤ k.l + 1 →
    (∀ h, h ≤ 4 → L.length + h ≤ 5 * r.m + 5 → Lay k j a z (i + 1) (r.al * ν) N (L.length + h) (X h)) → k.row r d L (X 0) (X 1) (X 2) (X 3) (X 4) go = true →
    ∃ M, go M = true ∧ All k j a z (i + 1) (r.al * ν) (2 ^ r.σ * ν) N r.N M ∧ M.length = min L.length (5 * r.m + 1)
  | .nil, _, _, _, _, _, h => ⟨.nil, h, trivial, (Nat.zero_min _).symm⟩
  | .cons _ x y L, X, go, ⟨⟨rfl, p, q⟩, A⟩, b, w, h => by
    rw [Ls.length] at *
    have w' : ∀ h, h ≤ 5 → L.length + h ≤ 5 * r.m + 5 → Lay k j a z (i + 1) (r.al * ν) N (L.length + h) (h.casesOn x X)
      | 0, _, _ => q
      | h + 1, _, _ => by rw [← Nat.add_assoc, Nat.add_right_comm]; exact w h (by omega) (by omega)
    replace h : @Bool.rec (fun _ => Bool) (k.row r d L x (X 0) (X 1) (X 2) (X 3) go) (k.cell r d L.length y x (X 0) (X 1) (X 2) (X 3) (X 4) fun w => k.row r d L x (X 0) (X 1) (X 2) (X 3) fun M => go (.cons L.length w x M))
      (L.length.ble (5 * r.m)) = true := h
    by_cases e : L.length ≤ 5 * r.m
    · rw [Nat.ble_eq.mpr e] at h
      obtain ⟨v, h, g⟩ := cell_ok c p (fun h _ => w' h (by omega) (by omega)) (by omega) h
      obtain ⟨M, h, f, n⟩ := row_ok c L _ _ A (by omega) (fun h _ => w' h (by omega)) h
      exact ⟨_, h, ⟨⟨by omega, q, g⟩, f⟩, by rw [Ls.length]; omega⟩
    · rw [Bool.eq_false_iff.2 (mt Nat.ble_eq.mp e)] at h
      obtain ⟨M, h, f, n⟩ := row_ok c L _ _ A (by omega) (fun h _ => w' h (by omega)) h
      exact ⟨M, h, f, by omega⟩
/-- The cell of zeros is sound for sizes above the number of vectors, and before the first weight. -/
theorem nil_ok (h : k.l < u ∨ i = 0 ∧ μ = 0) : Lay k j a z i μ N u P.nil :=
  have p (n) : S k j 0 n (dig k.b 0 j) := by rw [NoiseLaw.dig_nil]; exact S.up (Nat.zero_le n)
  have b (s w) : Bx k j a z i s u (μ * 2 ^ u * w) := h.elim .void fun h => .start (by omega) (le_of_eq (by rw [h.2, Rat.zero_mul, Rat.zero_mul]))
  ⟨p 1, p 4, fun s => s.casesOn (p 4) (p 4), fun w s => by obtain ⟨rfl, rfl⟩ := h.resolve_left (by omega); rw [γ]; keep; lin, fun _ => b _ _, fun _ => b _ _, fun _ => b _ _⟩
/-- The invariant of a run: the row is sound at the recorded scale, and has all sizes that the
remaining steps need. -/
def Inv (k : P) (j a z : ℕ) (x : St) : Prop := ∃ κ : ℚ, (0 ≤ κ ∧ κ * x.F = 2 ^ x.S * k.n.descFactorial x.i ∧ 0 < x.F ∧ (0 : ℚ) < k.n.descFactorial x.i) ∧ All k j a z x.i (x.i * κ) (2 ^ x.s * κ) x.O x.N x.L ∧
  x.L.length ≤ k.l + 1 ∧ (k.l < x.L.length ∨ 5 * (k.t - x.i) < x.L.length)
section
variable (o : Ok k j) (hn : 2 * k.a * k.l ≤ k.n ∧ k.t ≤ k.n) (hd : d.a ≤ a ∧ a ≤ z ∧ z ≤ d.z)
include o hn hd
/-- A step keeps the invariant. -/
theorem step_ok {go} : ∀ x : St, Inv k j a z x → x.i < k.t → k.step J d x go = true → ∃ y, go y = true ∧ Inv k j a z y ∧ y.i = x.i + 1
  | ⟨i, s, S, D, F, N, O, L⟩, ⟨κ, ⟨p1, p2, p3, p4⟩, A, b, e⟩, lt, h => by
    simp only [P.step, P.row'.2, force_eq, and_iff, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.shiftRight_eq'] at h
    dsimp only at p2 p3 p4 A b e lt
    have i0 : (0 : ℚ) < i + 1 := by positivity
    obtain ⟨ν, rfl⟩ : ∃ ν, κ = ν * (i + 1) := ⟨_, (Rat.div_mul_cancel (Rat.ne_of_gt i0)).symm⟩
    have ν0 : 0 ≤ ν := Rat.le_of_mul_le_mul_right (by rwa [Rat.zero_mul]) i0
    have c1 := Nat.cast_sub (R := ℚ) (show i ≤ k.n by omega)
    have c2 : ((k.t - i - 1 : ℕ) : ℚ) = k.t - i - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; rfl
    generalize P.bits _ = s' at h
    have y := fun c A w => row_ok (j := j) (a := a) (z := z) (i := i) (N := N) (O := O) (ν := ν) (κ := 2 ^ s) c L (fun _ => P.nil) _ A b w h.2
    refine (y ⟨o, ⟨ν0, Rat.natCast_nonneg, lt, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨hn.1, hn.2, h.1.1.1⟩, hd, h.1.1.2, h.1.2, rfl⟩ (A.of ?_ ?_)
      fun _ _ w => nil_ok (.inl (by dsimp only at w; omega))).elim fun M ⟨h, f, n⟩ => ⟨_, h, ⟨2 ^ s * ν, ⟨Rat.mul_nonneg (pow_nonneg (by decide) _) ν0, ?_, Nat.mul_pos p3 (Nat.mul_pos i.succ_pos (by omega)), Rat.natCast_pos.2 (Nat.descFactorial_pos.2 (lt.trans_le hn.2))⟩,
      f.of ?_ ?_, by dsimp only at n ⊢; omega⟩, rfl⟩
    all_goals (try simp only [Nat.descFactorial_succ, Rat.natCast_add, Rat.natCast_mul, Nat.cast_pow, Rat.natCast_ofNat, c1, c2, pow_add]) <;> keep p2 <;> grind
/-- So does a run of `n` steps. -/
theorem run_ok {go} : ∀ n x, Inv k j a z x → x.i + n ≤ k.t → k.run J d go n x = true → ∃ y, go y = true ∧ Inv k j a z y ∧ y.i = x.i + n
  | 0, x, p, _, h => ⟨x, h, p, rfl⟩
  | n + 1, x, p, q, h => by
    obtain ⟨y, h, p, e⟩ := step_ok o hn hd x p (by omega) (show k.step J d x (k.run J d go n) = true from h)
    obtain ⟨y, h, p, e⟩ := run_ok n y p (by omega) h
    exact ⟨y, h, p, by omega⟩
end
/-- The first row, of signed binomial coefficients, is sound. -/
theorem init_ok {go} (o : Ok k j) (c : 0 ≤ κ ∧ κ * 2 ^ (k.w - 1) = 1) : ∀ n u x y L f f', u + n < k.w → ShannonKEM.NoiseLaw.Has k.b ⟨x, 2 ^ u⟩ f → ShannonKEM.NoiseLaw.Has k.b ⟨y, 2 ^ u⟩ f' → (∀ v, (f v : ℚ) - f' v = (-1) ^ (u + v) * Nat.choose u v) →
    All k j a z 0 0 κ 0 (2 ^ k.w) L → L.length = u → k.init go n u x y L = true → ∃ M, go M = true ∧ All k j a z 0 0 κ 0 (2 ^ k.w) M ∧ M.length = u + n
  | 0, _, _, _, L, _, _, _, _, _, _, A, e, h => ⟨L, h, A, e⟩
  | n + 1, u, x, y, L, f, f', b, p, p', w, A, e, h => by
    have t := o.two; have := o.2
    have m : 2 ^ (k.w - 1 - u) * 2 ^ u = 2 ^ (k.w - 1) := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have s {x f} (p : ShannonKEM.NoiseLaw.Has k.b ⟨x, 2 ^ u⟩ f) : dig k.b (k.cut ((2 ^ (k.w - 1 - u) * x) >>> (k.b * k.v))) j = 2 ^ (k.w - 1 - u) * f (k.v + j) := by
      have := ((p.mul (2 ^ (k.w - 1 - u))).shr k.v) (show _ * _ < _ from m ▸ Nat.pow_lt_pow_right (by decide) (by omega)) j
      rw [P.cut, dig_cut o (by omega), ite_eq_left o.1]
      exact (congrArg (· % _) this.1).trans (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this.2 (show 2 ^ (k.w - 1 - u) * 2 ^ u < _ by omega)))
    obtain ⟨q, h, x1, x2⟩ := quo_ok o (show k.quo 0 (Nat.add (k.cut ((2 ^ (k.w - 1 - u) * x) >>> (k.b * k.v))) (k.cu 1)) (k.cut ((2 ^ (k.w - 1 - u) * y) >>> (k.b * k.v)))
      (fun z => k.init go n (u + 1) (x <<< (k.b * 1) + y) (y <<< (k.b * 1) + x) (.cons u (k.both z 1 (2 ^ k.w * k.U)) P.nil L)) = true by simp only [P.init, force_eq] at h ⊢; exact h) (by omega) (o.big (by decide)) (o.big (by decide))
    have up {x y f f'} (p : ShannonKEM.NoiseLaw.Has k.b ⟨x, 2 ^ u⟩ f) (p' : ShannonKEM.NoiseLaw.Has k.b ⟨y, 2 ^ u⟩ f') : ShannonKEM.NoiseLaw.Has k.b ⟨x <<< (k.b * 1) + y, 2 ^ (u + 1)⟩ fun i => (if i < 1 then 0 else f (i - 1)) + f' i := by
      rw [Nat.two_pow_succ]; exact (p.shl 1).add p'
    have μ0 := Rat.mul_nonneg c.1 (pow_nonneg zero_le_two u)
    have g : Near k j 1 κ u (k.cut q) 1 := fun s' => by
      have m := congrArg (fun n : ℕ => κ * n * ((f (k.v + j) : ℚ) - f' (k.v + j))) m
      replace x1 := mul_le_mul_of_nonneg_left x1 μ0; replace x2 := mul_le_mul_of_nonneg_left x2 μ0
      rw [γ, g, ← w, Nat.choose_zero_right, sv]
      simp only [s p, s p', Rat.natCast_add, Rat.natCast_mul, Nat.cast_pow, Rat.natCast_ofNat, c.2, pow_zero] at m x1 x2 ⊢
      generalize (2 : ℚ) ^ u = y1, (2 : ℚ) ^ (k.w - 1) = y2, (2 : ℚ) ^ (k.w - 1 - u) = y3 at *
      cases s' <;> simp only [sgn] <;> keep m x1 x2 μ0 <;> lin
    have B (s) : Bx k j a z 1 s u (κ * 2 ^ u * (2 ^ k.w : ℕ)) := by
      have x4 : dig k.b (k.cut q) j + 1 ≤ 2 ^ k.w + 2 ^ (k.w - 1) ∧ 2 ^ (k.w - 1) + 1 ≤ 2 ^ k.w + dig k.b (k.cut q) j := by
        have := cut_lt (x := q) o (show k.w ≤ _ by omega) j; rw [P.cut]; omega
      simp only [← Rat.natCast_le_natCast, Rat.natCast_add] at x4
      have := g.le (s := s) (w := (2 ^ k.w : ℕ)) c.1 (by cases s <;> simp only [sgn, sv] <;> keep x4 <;> lin)
      refine .step (r := 0) (fun _ k => 2 ^ k * 0) (Nat.zero_le _) (fun _ _ _ => .start (by decide) (le_of_eq (Rat.mul_zero _).symm)) (.start (by decide) Rat.le_refl)
        (cased (W := fun _ => 0) (W' := fun _ => 0) 0 0 0 0 ?_ (fun _ _ => by keep; lin) ?_ (fun _ => ?_) (fun _ => ?_) (fun _ => ?_) fun _ => ?_) (by rwa [Rat.mul_zero, Rat.add_zero, Rat.add_zero]) <;> decide +kernel
    have : S k j (Nat.mul (2 ^ k.w) k.U) 3 (2 ^ k.w) := S.all fun _ => by omega
    refine (init_ok o c n (u + 1) _ _ (.cons _ _ _ L) _ _ (by omega) (up p p') (up p' p) (fun v => ?_)
      ⟨⟨e.symm, nil_ok (.inr ⟨rfl, rfl⟩), both_ok o S.cut (fun _ => g) B B⟩, A⟩ (congrArg (· + 1) e) h).imp fun M h => ⟨h.1, h.2.1, by omega⟩
    · have := w v
      rw [Nat.add_right_comm, pow_succ]
      cases v with
      | zero => simp only [Nat.choose_zero_right, Nat.lt_one_iff, ite_true, Nat.zero_add] at *; keep this; grind
      | succ v =>
        have e := w v
        simp only [Nat.choose, show ¬ v + 1 < 1 by omega, ite_false, Nat.add_sub_cancel, Rat.natCast_add, ← Nat.add_assoc, pow_succ] at this ⊢
        keep this e; grind
/-- The last cell of a sound row is sound for size 0. -/
theorem last_ok : ∀ L x, All k j a z i μ μ' O N L → (L.length = 0 → Lay k j a z (i + 1) μ' N 0 x) → Lay k j a z (i + 1) μ' N 0 (P.last L x)
  | .nil, _, _, h => h rfl
  | .cons _ y _ L, _, A, _ => last_ok L y A.2 fun e => (A.1.1.trans e) ▸ A.1.2.2
variable {n l ta t I : ℕ} {K : OverlapBounds} {old ψ : List ℕ} {Y : List (ℕ × ℕ)}
/-- For each weight in the intervals `Y`, given by start and length, the entry of `ψ` is at least
the entry of `old`, the bound for the last class of keys, or it bounds `2 ^ 64` times the
probability of that noise weight for every key in the range of total overlap from `a` to `z`. -/
def Got (n l ta t : ℕ) (K : OverlapBounds) (a z : ℕ) (old ψ : List ℕ) (Y : List (ℕ × ℕ)) : Prop := ∀ p ∈ Y, ∀ j, j < p.2 → old.getD (p.1 + j) 0 ≤ ψ.getD (p.1 + j) 0 ∨
  ∀ (κ : Type) [Fintype κ], Nat.card κ = n → ∀ u : Table (Fin l) κ, (∀ i, (cn fun x => u i x = 1) = ta) → InRange K a z u → (Pr fun f : OfWeight κ t => Basic.noiseWeight u f.1 = p.1 + j) * 2 ^ 64 ≤ ψ.getD (p.1 + j) 0
/-- A successful certificate proves the bounds of each of its ranges, for one more interval of
weights. -/
theorem next {ds h1 h2 h3 h4} (h : k.cert J I old ds = true) (m : ⟨a, z, h1, h2, h3, h4, ψ⟩ ∈ ds) (ok : n = k.n ∧ l = k.l ∧ ta = k.a ∧ t = k.t ∧ K.B2 = k.o ∧ K.B3 = k.c ∧ K.B1 ≤ n + l * ta + k.Q ∧ a ≤ z ∧ z ≤ k.Q)
    (g : Got n l ta t K a z old ψ Y) : Got n l ta t K a z old ψ ((k.v, k.m) :: Y) := List.forall_mem_cons.2 ⟨fun j q => by
  obtain ⟨rfl, rfl, rfl, rfl, e1, e2, e3, e4⟩ := ok
  simp only [P.cert, and_iff, decide_eq_true_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨b1, b2, b3, b4, b5⟩, h⟩ := h
  have o : Ok k j := ⟨q, by omega, b2⟩
  have p : (0 : ℚ) < 2 ^ (k.w - 1) := pow_pos (by decide) _
  have c := And.intro (Rat.le_of_lt (Rat.inv_pos.2 p)) (Rat.inv_mul_cancel _ (Rat.ne_of_gt p))
  have d1 (i) : dig k.b 1 i = Nat.choose 0 i := by
    have := Nat.one_lt_two_pow (show k.b ≠ 0 by omega)
    cases i
    · exact Nat.mod_eq_of_lt this
    · rw [NoiseLaw.dig_succ, Nat.div_eq_of_lt this, NoiseLaw.dig_nil]; rfl
  obtain ⟨M, h, A, e⟩ := init_ok (a := a) (z := z) o c _ 0 1 0 .nil (Nat.choose 0) (fun _ => 0) (by omega) (fun _ i => ⟨d1 i, by cases i <;> simp [Nat.choose]⟩) (fun _ i => ⟨NoiseLaw.dig_nil i, Nat.zero_le _⟩) (fun v => by cases v <;> simp [Nat.choose] <;> grind) trivial rfl h
  obtain ⟨x, h, A, e⟩ := run_ok o ⟨b3, b4⟩ (d := ⟨0, k.Q, 0, 0, 0, 0, []⟩) ⟨Nat.zero_le a, e4⟩ _ ⟨0, 0, 0, 1, 2 ^ (k.w - 1), 2 ^ k.w, 0, M⟩ ⟨_, ⟨c.1, by rw [Nat.cast_pow]; exact c.2.trans (Rat.mul_one 1).symm, Nat.two_pow_pos _, show (0 : ℚ) < 1 by decide⟩,
    A.of (Rat.zero_mul _).symm (Rat.one_mul _).symm, by dsimp only; omega⟩ (by dsimp only; omega) h
  obtain ⟨x, h, ⟨κ, ⟨p1, p2, p3, p4⟩, A, b⟩, e⟩ := run_ok o ⟨b3, b4⟩ (d := ⟨a, z, h1, h2, h3, h4, ψ⟩) ⟨Nat.le_refl a, e4.1, Nat.le_refl z⟩ _ _ A (by dsimp only at e; omega) (List.all_eq_true.1 h _ m)
  replace e : x.i = k.t := by dsimp only at *; omega
  rw [P.fin, force_eq] at h
  replace h := ReedSolomon.every_ok h j q
  rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at h
  refine h.imp_right fun h κ' _ s u w B => ?_
  have y := (last_ok _ P.nil A (by omega)).bp true
  rw [e] at y p2 p4; rw [Bx, ← e1, ← e2] at y
  have y := noise _ _ _ _ _ _ _ _ K _ b4 e3 y κ' s u w B
  replace h : dig k.b ((P.last x.L P.nil).sd true) j * 2 ^ (x.S + x.s + 64) ≤ ψ.getD (k.v + j) 0 * x.F + 2 ^ (k.w - 1) * 2 ^ (x.S + x.s + 64) := h
  rw [Nat.pow_add, Nat.pow_add, ← Rat.natCast_le_natCast] at h
  simp only [-Nat.reducePow, Rat.natCast_add, Rat.natCast_mul, Nat.cast_pow, Rat.natCast_ofNat] at h
  have f := Rat.natCast_pos.2 p3
  refine Rat.le_of_mul_le_mul_right ?_ (Rat.mul_pos f p4)
  have y := mul_le_mul_of_nonneg_left y (Rat.mul_nonneg (Rat.le_of_lt f) (pow_nonneg zero_le_two 64))
  have h := mul_le_mul_of_nonneg_left h (Rat.le_of_lt p4)
  have p2 := le_of_eq (congrArg (· * (2 ^ x.s * 2 ^ 64 * sv k j ((P.last x.L P.nil).sd true))) p2)
  simp only [sv, pow_zero, Nat.cast_pow, Rat.natCast_ofNat] at y p2 ⊢
  generalize Pr _ = y0, (2 : ℚ) ^ x.S = y1, (2 : ℚ) ^ x.s = y2, (2 : ℚ) ^ (k.w - 1) = y3 at *
  keep y h p2; lin, g⟩
/-- Each interval of `pts` comes from an entry of the list. -/
theorem of_pts {p} : ∀ (z : List ℕ) v, p ∈ pts v z → ∃ i, i < z.length ∧ p = (v + i, v + i, z.getD i 0)
  | _ :: z, v, h => (List.mem_cons.1 h).elim (fun e => ⟨0, Nat.succ_pos _, e⟩) fun h => have ⟨i, a, e⟩ := of_pts z _ h; ⟨i + 1, Nat.succ_lt_succ a, by rwa [Nat.add_right_comm] at e⟩
/-- The bound on the noise weight for a range of total overlap. Each weight is covered by a
certificate or by the coarse bound. -/
theorem whole {ρ} (h : CoarseNoiseBound n l ta t ρ 64 (pts 0 old)) (g : Got n l ta t K a z old ψ Y) (ok : (K.B1 ≤ n + l * ta + ρ.Q ∧ K.B2 ≤ ρ.o ∧ K.B3 ≤ ρ.c ∧ ψ.length ≤ old.length) ∧
    ∀ v, v < ψ.length → old.getD v 0 ≤ ψ.getD v 0 ∨ ∃ p ∈ Y, p.1 ≤ v ∧ v < p.1 + p.2) : NoiseWeightBound n l ta t K a z 64 (pts 0 ψ) := fun κ _ e u w B => ⟨fun _ => cn_le _, fun p m => by
  obtain ⟨v, q, rfl⟩ := of_pts _ _ m
  obtain ⟨⟨c1, c2, c3, c4⟩, ok⟩ := ok
  have test := (passesOverlapTest_iff_passes.1 B.1).2
  have x (y : old.getD v 0 ≤ ψ.getD v 0) := Rat.le_trans ((h κ e u w ⟨by
    have := Rat.le_trans test.1 (Rat.natCast_le_natCast.2 c1)
    rwa [Slots.twos (t := ta) (fun i => ⟨u i, w i⟩) B.1.1, e, Rat.natCast_add _ ρ.Q, Rat.add_le_add_left] at this, light B.1.1 _, fun i => Nat.le_trans (test.2.1 i) c2, fun i j q => Nat.le_trans (test.2.2 i j q) c3⟩).2 _
    (mem_pts old 0 v (by omega))) (Rat.natCast_le_natCast.2 y)
  refine (ok v q).elim x fun ⟨p, m', c, _⟩ => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c
  exact (g p m' j (by omega)).elim x fun y => Rat.le_trans (le_of_eq (congrArg (· * _) (avg_congr fun _ => ind_congr (by dsimp only; omega)))) (y κ e u w B)⟩
end ShannonKEM.Slots.Taylor
