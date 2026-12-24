import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.PackedSteps
import ShannonKEM.DecryptionFailures.NoiseWeight.Coarse.Computation
/-! This file proves the soundness of `Packed.out'` and `Packed.zone'`, two steps of the computation
that bounds the distribution of the noise weight, in which many numbers are packed as the digits of
one integer. Under the stated hypotheses on the inputs, if a step returns true, then the values that
it passes on satisfy, in each packed column, the inequalities `Out` (theorem `out_ok'`) or `Zone`
(theorem `zone_ok'`), respectively. -/
noncomputable section
namespace ShannonKEM.NoiseLaw
open Packed Counting
variable {k : Packed} {J P F W : V} {p f w ix jj : ℕ → ℕ} {a e o Q T j c ka : ℕ} {go : V → Bool} (hb : 0 < k.b)
include hb
/-- No entry of `lift` exceeds the offset. -/
theorem lifted : ∃ om, Has k.b k.lift om ∧ ∀ i, om i ≤ 2 ^ (k.c - 2) := ⟨_, (Has.cut hb 1 k.U).mul _, fun i =>
  Nat.le_trans (Nat.mul_le_mul_left _ (Has.cut hb 1 k.U (Nat.one_lt_two_pow (Nat.ne_of_gt hb)) i).2) (Nat.le_of_eq (Nat.mul_one _))⟩
variable (hi : ∀ u x, Has k.b u x → Has k.b (k.idx u) fun i => ix i * x i) (hx : ∀ c, c < k.m → ∀ v, v ≤ k.l → ix (k.m * v + c) ≤ v)
  (hJ : Has k.b J jj) (hj : ∀ c, c < k.m → ∀ v, v ≤ k.l → v * 2 ^ (k.c - 2) ≤ jj (k.m * v + c)) (hF : Has k.b F f) (hT : T ≤ k.l * a + e)
include hi hx hJ hj hF hT
/-- The step outside the zone is sound: the table that it passes on satisfies `Out` in every column. -/
theorem out_ok' (hP : Has k.b P p) (h : k.out' J a e T P F go = true) :
    ∃ X, go (k.cut (k.s + 1) X) = true ∧ ∀ c, c < k.m → Out k.l a e T (column k p c) (column k f c) (column k (dig k.b (k.cut (k.s + 1) X).x) c) := by
  simp only [Packed.out', force_eq, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨om, hO, ho⟩ := lifted hb
  have hs : Has k.b (k.tilt F) (dig k.b (k.tilt F).x) := .cut hb _ _
  replace h1 := (hF.add hs).le hb ((hF.room hb).add hO) h1
  replace h2 := ((((hF.next hb).mul _).add (hF.mul e)).add (hJ.mul a)).le hb ((((hi _ _ (hs.shl k.m)).mul a).add (hP.mul T)).add ((Has.cut hb _ _).mul _)) h2
  refine ⟨_, h3, fun c hc => ⟨column k (nx k f) c, fun v => column k (fun i => if i < k.m then 0 else dig k.b (k.tilt F).x (i - k.m)) c v - (2 ^ (k.c - 2) : ℕ), fun v q => ⟨?_, ?_⟩, fun v q => ?_⟩⟩ <;> simp only [column]
  · rw [at_succ]; exact Rat.natCast_le_natCast.2 (Nat.le_add_right ..)
  · have := Rat.natCast_le_natCast.2 (Nat.le_trans (h1 (k.m * v + c)) (Nat.add_le_add_left (ho _) _))
    rw [pd_zero hc q, Nat.add_zero, Rat.natCast_add, Rat.natCast_add] at this
    rw [at_succ, ite_eq_right (by omega), Nat.add_sub_cancel_left]; generalize 2 ^ (k.c - 2) = n at *; keep this; lin
  · have := Rat.natCast_le_natCast.2 (Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left a (hj c hc v q)) _) (h2 (k.m * v + c))) (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hx c hc v q))) _) _))
    generalize 2 ^ (k.c - 2) = n at *; generalize (if k.m * v + c < k.m then 0 else _ : ℕ) = g at *
    simp only [Rat.natCast_add, Rat.natCast_mul, Nat.cast_sub hT] at this
    generalize ((k.l : ℚ) * a + e - T) * _ = z at *; keep this; lin
/-- The step inside the zone is sound: the two tables that it passes on satisfy `Zone` in every
column. -/
theorem zone_ok' {L : V} {s : ℕ → ℕ} {d α : ℕ} {go : V → V → Bool} (hW : Has k.b W w) (hL : Has k.b L s) (hk : ka = (j + 1) * (k.l * a + e + 1 - T)) (hd : 2 * d + j ≤ 2 * o ∧ 4 * o ≤ k.l * o + 2 * d)
    (h : k.zone' J o d Q α T j ka F W L go = true) : ∃ X Z, go (k.cut k.c X) (k.cut k.c Z) = true ∧
    ∀ c, c < k.m → Zone k.l a e o d Q T j (column k f c) (column k w c) (column k (dig k.b (k.cut k.c X).x) c) (s c) (dig k.b (k.cut k.c Z).x c) := by
  simp only [Packed.zone', force_eq, Bool.and_eq_true] at h
  have hE : Has k.b (k.credit W.x ((α * j + 16) / 32)) _ := .cut hb _ _
  generalize k.credit _ _ = E at h hE; generalize dig k.b _ = η at hE
  generalize (171 * _) >>> 9 &&& _ = fl at h
  have hy : Has k.b (k.curve (((W.shr k.bm).shr k.bm).add W) (((((W.shr k.bm).mul 2).add k.pad).add (k.pad.shr k.bm)).add (L.mul (2 * o - (2 * d + j)))) fl) _ := .cut hb _ _
  generalize k.curve _ _ _ = Y at h hy; generalize dig k.b _ = y at hy
  generalize (_ &&& k.low k.c) + F.x = X at h; generalize k.under _ = Z at h; generalize k.base _ = R at h; generalize (_ - k.ts _ _ : ℕ) = G at h; generalize (E.x &&& k.blk) * _ = S at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h11⟩ := h
  have hG := Has.cut hb k.c G
  obtain ⟨om, hO, ho⟩ := lifted hb
  have hR := Has.cut hb k.c R
  have hS := Has.cut hb k.c S
  generalize dig k.b (k.cut k.c G).x = g at hG; generalize dig k.b (k.cut k.c R).x = r at hR; generalize dig k.b (k.cut k.c S).x = σ at hS
  have hp := hL.mul (2 * o - (2 * d + j))
  have hA := ((hW.shr k.m).shr k.m).add hW
  have hB := ((((hW.shr k.m).mul 2).add (.pad hb)).add ((Has.pad hb).shr k.m)).add hp
  replace h1 := hA.le hb (hB.add hy) h1
  replace h2 := hA.le hb (hB.add ((hy.shr k.m).shr k.m)) h2
  replace h3 := (hy.shr k.m).le hb (hy.mul 2) h3
  replace h4 := hy.le hb (((hy.shr k.m).mul 2).add (.pad hb)) h4
  replace h5 := (hW.add (hG.shr k.m)).le hb (((hW.room hb).add hO).add (hE.shr k.m)) h5
  replace h6 := (hG.add (hW.mul 2)).le hb (((((hW.next hb).mul 2).add hp).add hy).add hO) h6
  replace h7 := hR.le hb hW h7
  replace h8 := (hR.shr k.m).le hb hR h8
  replace h9 := hR.le hb ((hR.shr k.m).add (.pad hb)) h9
  replace h10 := ((((((hW.next hb).mul _).add (hy.mul Q)).add ((hS.add hJ).mul o)).mul T).add (hF.mul ka)).le hb (((Has.cut hb _ _).mul ka).add ((((hi _ _ hG).mul o).add (hR.mul j)).mul T)) h10
  replace h12 := (hL.shr k.m).le hb hL h12
  replace h13 := hE.le hb ((hE.shr k.m).add (.pad hb)) h13
  replace h14 := (hE.shr k.m).le hb hE h14
  replace h15 := hE.le hb ((hp.mul 2).add (hy.mul 3)) h15
  replace h16 := (hS.add hE).le hb ((hS.shr k.m).add (.pad hb)) h16
  replace h17 := ((Has.cut hb _ _).mul ka).le hb ((hE.add (hL.mul _)).mul T) h17
  generalize 2 ^ (k.c - 2) = Ω at ho hj
  refine ⟨X, Z, h11, fun c hc => ?_⟩
  have up {x : ℕ → ℕ} (h : ∀ i, x i ≤ x (k.m + i) + pd k i) (v) (q : v ≤ k.l) : x c ≤ x (k.m * v + c) := by simpa only [Nat.mul_zero, Nat.zero_add] using rising hc h (v := 0) v (by omega)
  have p0 (v) := Nat.mul_le_mul_left (2 * o - (2 * d + j)) (falling (c := c) h12 v)
  have s0 (v) : v ≤ k.l → v * η c ≤ σ (k.m * v + c) := by
    induction v with
    | zero => intro _; rw [Nat.zero_mul]; exact Nat.zero_le _
    | succ v ih => intro q; have a1 := h16 (k.m * v + c); have := up h13 v (by omega); have := ih (by omega); rw [pd_zero hc q] at a1; rw [at_succ, Nat.succ_mul]; omega
  refine ⟨column k (nx k w) c, fun v => column k g c v - Ω - η c, column k y c, r c, ((2 * o - (2 * d + j)) * s c : ℕ), η c, ⟨Rat.natCast_nonneg, Rat.natCast_nonneg, ?_, ?_⟩,
    fun v q => ?_, fun v q => ?_, fun v q => ⟨Rat.natCast_nonneg, Rat.natCast_le_natCast.2 (Nat.le_trans (up h9 v q) (h7 _)), ?_, ?_, ?_⟩⟩ <;> try simp only [column]
  · simp only [Rat.natCast_add, Rat.natCast_mul, Nat.cast_sub hd.1, Rat.natCast_ofNat]; keep; lin
  · have := Rat.natCast_le_natCast.2 (h17 c)
    simp only [hk, Rat.natCast_add, Rat.natCast_mul, Nat.cast_sub (Nat.le_succ_of_le hT), Nat.cast_sub hd.2, Nat.succ_eq_add_one, Rat.natCast_ofNat] at this
    generalize ((j : ℚ) + 1) * _ = n at *
    keep this; lin
  · have a1 := h1 (k.m * v + c); have a2 := h2 (k.m * v + c); have := p0 v
    rw [pd_zero hc (by omega), show pd k (k.m + _) = 0 from at_succ v ▸ pd_zero hc (show v + 1 < _ from q)] at a1 a2
    rw [at_succ (v + 1), at_succ]; generalize (2 * o - (2 * d + j)) * s c = n at *
    exact ⟨by norm_cast; omega, by norm_cast; omega⟩
  · have a3 := h3 (k.m * v + c); have a4 := h4 (k.m * v + c); have a5 := h5 (k.m * v + c); have := ho (k.m * v + c); have a6 := falling (c := c) h14 (v + 1)
    rw [pd_zero hc q] at a4 a5
    rw [at_succ] at a6 ⊢
    have a5 := Rat.natCast_le_natCast.2 (show w (k.m * v + c) + g (k.m + (k.m * v + c)) ≤ nx k w (k.m + (k.m * v + c)) + Ω + η c by omega)
    rw [Rat.natCast_add, Rat.natCast_add, Rat.natCast_add] at a5
    exact ⟨Rat.natCast_le_natCast.2 (Nat.le_add_right ..), by keep a5; lin, by exact_mod_cast a3, by exact_mod_cast a4⟩
  · have a1 := h6 (k.m * v + c); have := p0 v; have := ho (k.m * v + c)
    generalize (2 * o - (2 * d + j)) * s c = n at *
    have a2 : (g (k.m * v + c) + 2 * w (k.m * v + c) : ℚ) ≤ 2 * nx k w (k.m * v + c) + n + y (k.m * v + c) + Ω := by norm_cast; omega
    keep a2; lin
  · have a1 := h15 (k.m * v + c); have := p0 v; have := up h13 v q
    generalize (2 * o - (2 * d + j)) * s c = n at *
    norm_cast; omega
  · have := Rat.natCast_le_natCast.2 (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left T (Nat.add_le_add_left (Nat.mul_le_mul_left o (Nat.add_le_add (s0 v q) (hj c hc v q))) _)) _) (Nat.le_trans (h10 (k.m * v + c))
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hx c hc v q))) (Nat.mul_le_mul_left _ (falling h8 v)))) _)))
    simp only [hk, Rat.natCast_add, Rat.natCast_mul, Nat.cast_sub (Nat.le_succ_of_le hT), Nat.succ_eq_add_one, Rat.natCast_ofNat] at this
    generalize ((j : ℚ) + 1) * _ = n at *
    keep this; lin
end ShannonKEM.NoiseLaw
