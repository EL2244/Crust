import LpnToLwe.Shares.Raising
import LpnToLwe.Shares.TwoSeeds

/-!
# Down to 128 shares

The given instance has so many shares that it fits only product gates of a large arity `t₀`. Parties whose input wires
are the monomials of degree less than `t` give an instance that fits product gates of arity `t / 2`. These gates compute
the monomials of degree less than `t` from those of degree less than `t / 2`, so the next parties can start from there.

The programs of the generator are garbled with the given instance at every level, and so their cost does not compound.
Since the arity falls geometrically, all levels together cost no more than a fixed power of the first.
-/

noncomputable section
namespace LpnToLwe
open Complexity Finset

variable {Q : ℕ} [NeZero Q] {ι : Type} [Fintype ι] {S : ℕ} {ε : ℝ}

namespace Kit
variable {K : Kit Q ι S ε} {t₀ p N : ℕ}

/-- The sizes in the halving: the given instance fits the monomial reader of arity `t₀`, a seed has at most `t₀ x` bits,
and `N` bounds the size of the reader on a party's memory. -/
structure HalvingSizes (K : Kit Q ι S ε) (t₀ x N : ℕ) : Prop where
  shares : K.h ≤ 2 ^ (t₀ - 1)
  order : 1 ≤ K.j
  space : K.space ≤ t₀ * x
  size : monomialCount (73 * (t₀ * x)) t₀ ≤ N
  time : K.time ≤ N
  outputs : N * K.d ≤ K.outputs

variable {x r : ℕ}

theorem HalvingSizes.pos (sizes : K.HalvingSizes t₀ x N) : 0 < t₀ ∧ 0 < x :=
  have pos : 0 < t₀ * x := by linarith [sizes.space, K.long]
  ⟨Nat.pos_of_mul_pos_right pos, Nat.pos_of_mul_pos_left pos⟩

/-- One level. If the parties for the arity `16 r` can build their frames, they give an instance for the arity `8 r`. -/
theorem Raises.has_half (sizes : K.HalvingSizes t₀ x N) (divides : 16 * r ∣ t₀)
    (raises : K.Raises (73 * (t₀ * x)) (16 * r) t₀ p) :
    K.Has (2 ^ (8 * r - 1)) 1 (2 ^ (8 * r - 1) * (p + 1024 * N ^ 5)) := by
  obtain ⟨ht, hx⟩ := sizes.pos
  have arity := Nat.le_of_dvd ht divides
  have pos : 0 < r := by have := Nat.pos_of_dvd_of_pos divides ht; omega
  obtain ⟨m, hm⟩ : r ∣ 2 * (t₀ * x) := (((Dvd.intro_left 16 rfl).trans divides).mul_right x).mul_left 2
  have space := sizes.space
  have long := K.long
  obtain ⟨E, resilient⟩ := exists_resilient (space := K.space) (r := r) (m := m)
    (by have := Nat.le_mul_of_pos_right t₀ hx; omega)
  have bits : Fintype.card (Bool × Fin (17 * r) × Fin m) = 68 * (t₀ * x) := by simp; linarith
  have registers : Fintype.card ((Bool × Fin (17 * r) × Fin m) ⊕ Fin (5 * K.space)) ≤ 73 * (t₀ * x) := by
    rw [Fintype.card_sum, bits, Fintype.card_fin]; omega
  have short : 73 * (t₀ * x) ≤ N :=
    le_trans (by simp [monomialCount, sum_range_succ]) ((monomialCount_mono le_rfl ht).trans sizes.size)
  -- The input wires that a party sees are the monomials of low degree in its memory. It raises them to a frame.
  obtain ⟨ρ, inputs, fits, size⟩ :=
    exists_monomialReader (ZMod Q) ((Bool × Fin (17 * r) × Fin m) ⊕ Fin (5 * K.space)) ht
  have frames (i) : K.BuildsFrame (twoSeeds resilient pos) ρ i p :=
    have given : HasMonomials ((twoSeeds resilient pos).seenForms (ZMod Q) i)
        (memory (5 * K.space) ((twoSeeds resilient pos).hidden i)) (16 * r) :=
      hasMonomials_memory _ fun u degree sees => mem_forms ⟨⟨u, degree⟩, sees, rfl⟩
    (raises _ _ _ _ registers given).imp fun V _ all k => by
      obtain ⟨s, degree, eq⟩ := inputs k
      simpa only [eq, true_and] using all s degree
  have parties := card_twoSeeds_le resilient pos
  exact (has_of_parties (fun g hg => (fits g hg).mono sizes.shares sizes.order) frames
    ((card_monomials_le _).trans ((monomialCount_mono (by omega) arity).trans sizes.size)) (show 2 ≤ N by omega)
    (by omega) (size.trans ((monomialCount_mono registers le_rfl).trans sizes.size)) (by omega) sizes.time
    sizes.outputs).mono parties (Nat.mul_le_mul_right _ parties)

/-- What one level costs, if a memory has `73 y` bits for each unit of the arity `32 r`. -/
theorem level_price {n y F : ℕ} (pos : 0 < r) (hy : 0 < y) (hF : 0 < F) (hn : n ≤ 32 * r * (73 * y)) :
    monomialCount n (32 * r) * (2 ^ (16 * r - 1) * (p + F) + 2) + p + F ≤ (1024 * y) ^ (32 * r) * (p + F) := by
  have count := monomialCount_le (by omega) hn
  have gate : 2 ^ (16 * r - 1) + 3 ≤ 4 ^ (32 * r) :=
    calc _ ≤ 2 ^ (16 * r - 1 + 2) := by have := Nat.two_pow_pos (16 * r - 1); rw [pow_add]; omega
      _ ≤ _ := (Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.pow_le_pow_left (by omega) _)
  have one : 0 < (3 * (73 * y)) ^ (32 * r) := by positivity
  calc _ ≤ (3 * (73 * y)) ^ (32 * r) * (2 ^ (16 * r - 1) * (p + F) + 2 * (p + F)) +
          (3 * (73 * y)) ^ (32 * r) * (p + F) := by
        rw [add_assoc]
        exact add_le_add (Nat.mul_le_mul count (by omega)) (Nat.le_mul_of_pos_left _ one)
    _ = (3 * (73 * y)) ^ (32 * r) * (2 ^ (16 * r - 1) + 3) * (p + F) := by ring
    _ ≤ (3 * (73 * y)) ^ (32 * r) * 4 ^ (32 * r) * (p + F) := by gcongr
    _ ≤ _ := by rw [← mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

/-- After `i` levels the parties start from the arity `t₀ / 2 ^ i`. The second factor on the left is kept in reserve for
the levels to come. -/
theorem HalvingSizes.levels (sizes : K.HalvingSizes t₀ x N) (hN : 0 < N) (i r : ℕ) (eq : 16 * r * 2 ^ i = t₀) :
    ∃ p, K.Raises (73 * (t₀ * x)) (16 * r) t₀ p ∧
      (p + 1024 * N ^ 5) * (2048 * (x * 2 ^ i)) ^ (32 * r) ≤ 1024 * N ^ 5 * (2048 * x) ^ (2 * t₀) := by
  obtain ⟨ht, hx⟩ := sizes.pos
  induction i generalizing r with
  | zero =>
    exact ⟨0, fun _ _ _ σ V _ low => .done fun V' le s hs => le (low s (by omega)),
      by simp [show 32 * r = 2 * t₀ by omega]⟩
  | succ i ih =>
    have pos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at eq; omega)
    have eq' : 16 * (2 * r) * 2 ^ i = t₀ := by rw [← eq]; ring
    obtain ⟨p, raises, bound⟩ := ih (2 * r) eq'
    have has := Raises.has_half sizes (Dvd.intro _ eq') raises
    rw [show 8 * (2 * r) = 16 * r by ring] at has
    rw [show 16 * (2 * r) = 32 * r by ring] at raises
    refine ⟨_, Raises.trans (has.raises (by omega) _ _) raises, le_trans ?_ bound⟩
    refine (Nat.mul_le_mul_right _ (level_price (y := x * 2 ^ i) pos (by positivity) (by positivity)
      (le_of_eq (by rw [← eq]; ring)))).trans_eq ?_
    rw [mul_comm _ (p + _), mul_assoc, ← mul_pow, mul_left_comm 32, pow_mul _ 2]
    congr 2
    ring

/-- All levels. -/
theorem HalvingSizes.has_128 (sizes : K.HalvingSizes t₀ x N) (hN : 0 < N) {k : ℕ} (eq : 16 * 2 ^ k = t₀) :
    K.Has 128 1 (1024 * N ^ 5 * (2048 * x) ^ (2 * t₀)) := by
  obtain ⟨p, raises, bound⟩ := sizes.levels hN k 1 eq
  refine (Raises.has_half sizes (Dvd.intro _ eq) raises).mono le_rfl (le_trans ?_ bound)
  have pos := Nat.mul_pos sizes.pos.2 (Nat.two_pow_pos k)
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.le_self_pow (by omega) _))

end Kit

/-- **Proposition 15.5.** An instance with `2 ^ t` shares gives one with 128 shares. If the seeds have `t x` bits, its
cost grows by a factor `K = poly(time) · x ^ O(t)`. -/
theorem HasInstance.halving {h L d b N space time t x K : ℕ} {η padNoise : ℝ} {γ : ℕ∞}
    (base : HasInstance Q ι S ε h 1 L η γ) (pad : HasPad Q ι S ε d b padNoise)
    (generator : HasGenerator S ε N b space time) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hpad : 0 ≤ padNoise) (hL : 1 ≤ L)
    (hγ : 1 ≤ γ) (hd : 1 ≤ d) (hb : b ≤ space) (long : 16 ≤ space) (shares : h ≤ 2 ^ t) (ht : 8 ≤ t)
    (hx : space ≤ t * x) (hK : (time + 1) ^ 7 * (2048 * x) ^ (18 * t) ≤ K) (outputs : K * d ≤ N) :
    HasInstance Q ι S ε 128 1 (K * (d * 2 ^ b * L)) (K * (d * η + padNoise)) (K * (d * γ)) := by
  let kit : Kit Q ι S ε := ⟨pad, generator, base, hε, hη, hpad, hd, hL, hγ, hb, long⟩
  obtain ⟨k, t₀, eq, above, below⟩ : ∃ k t₀, 16 * 2 ^ k = t₀ ∧ t < t₀ ∧ t₀ ≤ 2 * t := by
    have := Nat.pow_log_le_self 2 (x := t / 8) (by omega)
    have := Nat.lt_pow_succ_log_self one_lt_two (t / 8)
    exact ⟨Nat.log 2 (t / 8), _, rfl, by omega, by omega⟩
  have pos : 0 < x := Nat.pos_of_mul_pos_left (a := t) (by omega)
  have total : 1024 * ((time + 1) * (2048 * x) ^ t₀) ^ 5 * (2048 * x) ^ (2 * t₀) ≤ K :=
    calc _ ≤ 2048 * x * ((time + 1) * (2048 * x) ^ t₀) ^ 5 * (2048 * x) ^ (2 * t₀) := by gcongr; omega
      _ = (time + 1) ^ 5 * (2048 * x) ^ (7 * t₀ + 1) := by generalize 2048 * x = a; ring
      _ ≤ K := (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
        (Nat.pow_le_pow_right (by omega) (by omega))).trans hK
  have sizes : kit.HalvingSizes t₀ x ((time + 1) * (2048 * x) ^ t₀) :=
    { shares := shares.trans (Nat.pow_le_pow_right two_pos (by omega))
      order := le_rfl
      space := hx.trans (Nat.mul_le_mul_right x above.le)
      size := (monomialCount_le (x := 73 * x) (by omega) (mul_left_comm _ _ _).le).trans <|
        (Nat.pow_le_pow_left (by omega) t₀).trans (Nat.le_mul_of_pos_left _ time.succ_pos)
      time := time.le_succ.trans (Nat.le_mul_of_pos_right _ (by positivity))
      outputs := (Nat.mul_le_mul_right d <| ((Nat.le_self_pow (by omega) _).trans <|
        (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans total).trans
        outputs }
  have has := (sizes.has_128 (by positivity) eq).mono le_rfl total
  rw [← nsmul_eq_mul K, ← nsmul_eq_mul K]
  exact has

end LpnToLwe
