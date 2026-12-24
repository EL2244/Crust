import BraidConjugacy.Circle.NextBasin
import BraidConjugacy.Algorithms.Normalise
import BraidConjugacy.Braids.Cable
import BraidConjugacy.Loops.Boundary
import BraidConjugacy.Loops.Size
import BraidConjugacy.Loops.Surface

/-!
# The disc with pegs as a surface

Here the theory of the folder `Circle` is applied to the disc with `n` pegs. A full twist takes each loop once around
the boundary, so the essential loops lie on a line that covers a circle, and one turn is a fundamental domain.
-/

noncomputable section

namespace BraidConjugacy

open FreeGroup

variable {n H L L' : ℕ} {a b r s u x y : F} {g h : Braid}

/-- The disc with `n` pegs. -/
def disc (n : ℕ) : Surface F where
  loops := {x | IsLoop n x}
  simple := IsLoop.simple
  inv_mem := IsLoop.inv
  returns_subset hr hs _ hu :=
    ⟨mem_Fr_of_mem_crossings (IsLoop.mem hr) (IsLoop.mem hs) hu.1, ne_one_of_mem_crossings hu.1, hu.2⟩
  bound := 8 * n + 5
  card_le _ mem := card_le_of_apart fun x hx => IsLoop.mem (mem x hx)
  length := FreeGroup.norm
  finite N := (finite_norm_le n N).subset fun _ h => ⟨IsLoop.mem h.1, h.2⟩
  length_le {x u s} h := by
    obtain ⟨m, on, on'⟩ : ∃ m, Between 1 m x ∧ Between u m (u * s) := by
      rcases Set.mem_uIcc.1 h with h | h
      · exact exists_between_of_le (one_le_loop _) h.1 h.2
      · exact (exists_between_of_le (one_le_loop _) h.1 h.2).imp fun _ h => ⟨h.1, h.2.symm⟩
    have e := on.norm_eq
    have e' := on'.norm_eq
    have t := FreeGroup.norm_mul_le m (m⁻¹ * u)
    have t' := FreeGroup.norm_mul_le m (m⁻¹ * (u * s))
    simp only [inv_one, one_mul, inv_mul_cancel_left, mul_inv_cancel_left, norm_inv_mul_comm u m, norm_inv_eq] at *
    omega

/-- The number of times that the algorithm applies a braid to a loop. -/
def iterations (n : ℕ) : ℕ := iterationsFor (8 * n + 5) + 2

theorem iterations_eq (n : ℕ) : iterations n = iterationsFor (disc n).bound + 2 := rfl

theorem disc_invariant (hg : g ∈ Br 0 n) : (disc n).Invariant g := fun k _ hx => IsLoop.smul hx (zpow_mem hg k)

/-- **A number of iterations that is quadratic in the number of pegs reveals the axis,** or else a fixed loop, whatever
the length of the braid. The paper's number is (11.3). -/
theorem exists_onAxis_of_braid (hg : g ∈ Br 0 n) (ha : IsLoop n a) (up : a < g • a) :
    RevealsFixed g (3 * ((8 * n + 6) * (16 * n + 13))) a ∨
      ∃ u, g • u ≠ u ∧ OnAxis g a (3 * ((8 * n + 6) * (16 * n + 13)) : ℕ) 0 u := by
  have : iterationsFor (disc n).bound = 3 * ((8 * n + 6) * (16 * n + 13)) := by
    rw [show (disc n).bound = 8 * n + 5 from rfl, iterationsFor, wedgesFor]; ring
  exact this ▸ (disc n).exists_onAxis (disc_invariant hg) ha up

theorem isLoop_of_return (hr : IsLoop n r) (hs : IsLoop n s) (hu : u ∈ returns r s) : IsLoop n u :=
  (disc n).returns_subset hr hs hu

theorem isLoop_of_nearby (hr : IsLoop n r) (hs : IsLoop n s) (hb : b ∈ nearby r s) : IsLoop n b :=
  hb.elim (isLoop_of_return hr hs) fun ⟨_, hu, hb⟩ => isLoop_of_return hr (isLoop_of_return hr hs hu) hb

/-- Every braid fixes the boundary, so a loop that moves is essential. -/
theorem IsLoop.essential_of_moved (hx : IsLoop n x) (hg : g ∈ Br 0 n) (moved : g • x ≠ x) : Essential n x :=
  ⟨hx, fun e => moved (e ▸ smul_around hg le_rfl le_rfl),
    fun e => moved (by rw [e, smul_inv', smul_around hg le_rfl le_rfl])⟩

/-! ## Turns -/

/-- The full twist in the direction that moves loops up. -/
def turn (n : ℕ) : Braid := (fullTwist n)⁻¹

theorem turn_mem (n : ℕ) : turn n ∈ Br 0 n := inv_mem (fullTwist_mem n)

/-- Turns are central. -/
theorem commute_turn (hg : g ∈ Br 0 n) : Commute (turn n) g := (commute_fullTwist hg).inv_right.symm

theorem turns_smul_comm (hg : g ∈ Br 0 n) (j : ℤ) (x : F) : turn n ^ j • g • x = g • turn n ^ j • x := by
  rw [← mul_smul, ← mul_smul, ((commute_turn hg).zpow_left j).eq]

theorem turn_smul_comm (hg : g ∈ Br 0 n) (x : F) : turn n • g • x = g • turn n • x := by
  simpa using turns_smul_comm hg 1 x

/-- A turn conjugates each loop by the boundary. -/
theorem turn_smul (hx : x ∈ Fr 0 n) : turn n • x = (around 0 n)⁻¹ * x * around 0 n := by
  have mem : around 0 n ∈ Fr 0 n := around_mem_Fr le_rfl le_rfl
  rw [turn, inv_smul_eq_iff, fullTwist_smul (mul_mem (mul_mem (inv_mem mem) hx) mem)]
  simp [mul_assoc]

theorem turn_pow_smul (hx : x ∈ Fr 0 n) (k : ℕ) : turn n ^ k • x = (around 0 n ^ k)⁻¹ * x * around 0 n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, turn_smul (smul_mem_Fr (pow_mem (turn_mem n) k) hx), ih]
    simp [pow_succ, mul_assoc]

theorem Essential.lt_turn (hx : Essential n x) : x < turn n • x := turn_smul hx.mem ▸ hx.interior.lt_conj

/-- Enough turns take any essential loop past any other. -/
theorem Essential.mem_basin_turn (hx : Essential n x) (ha : Essential n a) : x ∈ basin (turn n) a := by
  obtain ⟨i, hi⟩ := hx.interior.exists_lt_conj ha.interior
  obtain ⟨j, hj⟩ := ha.interior.exists_lt_conj hx.interior
  rw [← turn_pow_smul hx.mem, ← act_lt_act (turn n ^ i)⁻¹, inv_smul_smul] at hi
  rw [← turn_pow_smul ha.mem] at hj
  exact ⟨-i, j, by simpa using hi.le, by simpa using hj.le⟩

/-- Loops that start less than a turn apart do not cross along the boundary. -/
theorem essential_of_return (hr : Essential n r) (hs : Essential n s) (close : r < turn n • s)
    (close' : s < turn n • r) (hu : u ∈ returns r s) : Essential n u := by
  have mem : around 0 n ∈ Fr 0 n := around_mem_Fr le_rfl le_rfl
  have key {r s : F} (hr : Essential n r) (hs : Essential n s) (close : s < turn n • r) :
      around 0 n ∉ crossings r s := fun h => by
    have l := (mem_crossings_iff_fromLeft.1 h).resolve_right fun l => l.lt.not_ge (le_around_inv hs.mem)
    rw [turn_smul hr.mem] at close
    have := CircularGroup.cyc_mul ((around 0 n)⁻¹ * r)⁻¹ (Or.inl ⟨(fromLeft_iff.1 l).2.1, close⟩)
    rw [inv_mul_cancel, inv_mul_cancel_left] at this
    exact not_cyc_around (mul_mem (inv_mem (mul_mem (inv_mem mem) hr.mem)) hs.mem) this
  exact ⟨isLoop_of_return hr.toIsLoop hs.toIsLoop hu, fun e => key hr hs close' (e ▸ hu.1),
    fun e => key hs hr close (inv_mem_crossings.1 (e ▸ hu.1))⟩

/-- Among many essential loops `a i` within one turn, and loops `b i` between them, two of each kind have a return in
common. -/
theorem exists_common_return (a b : ℕ → F) (ha : ∀ i ≤ wedgesFor (disc n).bound, Essential n (a i))
    (order : ∀ i < wedgesFor (disc n).bound, a i ≤ b i ∧ b i < a (i + 1))
    (close : a (wedgesFor (disc n).bound) ≤ turn n • a 0) :
    ∃ i < wedgesFor (disc n).bound, ∃ j < wedgesFor (disc n).bound, ∃ u, Essential n u ∧
      Wide (a i) (a (i + 1)) (a j) (a (j + 1)) u ∧ u ∈ returns (a i) (a j) ∧ u ∈ returns (b i) (b j) := by
  have lt (i : ℕ) (hi : i < wedgesFor (disc n).bound) := (order i hi).1.trans_lt (order i hi).2
  have mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ wedgesFor (disc n).bound) : a i ≤ a j :=
    (strictMonoOn_Iic_of_lt_succ (ψ := a) lt).monotoneOn (h.trans hj) hj h
  have within {i j : ℕ} (hi : i < wedgesFor (disc n).bound) (hj : j < wedgesFor (disc n).bound) : a i < turn n • a j :=
    (lt i hi).trans_le (((mono hi le_rfl).trans close).trans ((act_le_act _).2 (mono (Nat.zero_le j) hj.le)))
  obtain ⟨i, hi, j, hj, u, hu, wide⟩ := (disc n).exists_wide a (fun i hi => (ha i hi).toIsLoop) lt
  have mem : u ∈ returns (a i) (a j) := ⟨wide _ _ le_rfl (lt i hi).le le_rfl (lt j hj).le, IsLoop.simple hu⟩
  exact ⟨i, hi, j, hj, u, essential_of_return (ha i hi.le) (ha j hj.le) (within hi hj) (within hj hi) mem, wide, mem,
    wide _ _ (order i hi).1 (order i hi).2.le (order j hj).1 (order j hj).2.le, mem.2⟩

/-! ## Sizes -/

/-- The braid has a word of at most `L` letters. -/
def Short (L : ℕ) (g : Braid) : Prop := ∃ w : Word, braid w = g ∧ w.length ≤ L

theorem short_braid (w : Word) : Short w.length (braid w) := ⟨w, rfl, le_rfl⟩

theorem Short.mono (hg : Short L g) (le : L ≤ L') : Short L' g := hg.imp fun _ h => ⟨h.1, h.2.trans le⟩

theorem Short.inv (hg : Short L g) : Short L g⁻¹ :=
  let ⟨w, e, le⟩ := hg
  ⟨invRev w, by rw [braid_invRev, e], by simpa [invRev]⟩

theorem Short.mul (hg : Short L g) (hh : Short L' h) : Short (L + L') (g * h) :=
  let ⟨v, e, le⟩ := hg
  let ⟨w, e', le'⟩ := hh
  ⟨v ++ w, by rw [braid_append, e, e'], by rw [List.length_append]; omega⟩

theorem Short.zpow (hg : Short L g) (k : ℤ) : Short (k.natAbs * L) (g ^ k) := by
  obtain ⟨w, rfl, le⟩ := hg
  have pow (k : ℕ) : Short (k * L) (braid w ^ k) := ⟨powWord w k, by simp, by simpa using Nat.mul_le_mul_left k le⟩
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using pow k
  · simpa using (pow k).inv

/-- Each letter of a braid adds a constant to the size of a loop. -/
theorem Short.small (hg : Short L g) (hx : Small H x) : Small (H + 3 * L) (g • x) :=
  let ⟨w, e, le⟩ := hg
  e ▸ (hx.smul w).mono (by omega)

/-- The returns of small loops are small. -/
theorem IsLoop.small_of_crossing (hu : IsLoop n u) (hr : Small H r) (hs : Small H s) (h : u ∈ crossings r s) :
    Small (H + n + 1) u := by
  refine hr.of_mem_crossings hs h ?_
  obtain ⟨β, -, k, -, hk, rfl | rfl⟩ := hu.exists_braid <;> simpa

theorem small_of_nearby (lr : IsLoop n r) (ls : IsLoop n s) (hr : Small H r) (hs : Small H s) (hb : b ∈ nearby r s) :
    Small (H + 2 * (n + 1)) b := by
  have lb := isLoop_of_nearby lr ls hb
  obtain hb | ⟨u, hu, hb⟩ := hb
  · exact (lb.small_of_crossing hr hs hb.1).mono (by omega)
  · exact (lb.small_of_crossing (hr.mono (by omega)) ((isLoop_of_return lr ls hu).small_of_crossing hr hs hu.1)
      hb.1).mono (by omega)

/-- Small loops are only a few turns apart, since otherwise they would cross many times along the boundary. -/
theorem lt_turns_of_small (ex : Essential n x) (ea : Essential n a) (hx : Small H x) (ha : Small H a) :
    x < turn n ^ (2 * H + 1 : ℤ) • a := by
  rw [show (2 * H + 1 : ℤ) = (2 * H + 1 : ℕ) by omega, zpow_natCast, turn_pow_smul ea.mem]
  have int : Interior n ((around 0 n ^ (2 * H + 1))⁻¹ * a) := by
    simpa only [zpow_neg, zpow_natCast] using ea.interior.zpow_mul (-(2 * H + 1 : ℕ))
  have wound {y : F} (hy : Interior n y) (k : ℕ) : y < y * around 0 n ^ (k + 1) := by
    induction k with
    | zero => simpa using hy.lt_mul
    | succ k ih =>
      exact ih.trans (by simpa only [zpow_natCast, mul_assoc, ← pow_succ] using (hy.mul_zpow (k + 1 : ℕ)).lt_mul)
  refine lt_of_le_of_lt (not_lt.1 fun lt => ?_) (wound int _)
  -- The loop of such a crossing is a high power of the boundary, made of initial parts of `x` and `a`.
  obtain ⟨p, q, hp, hq, e⟩ :=
    exists_prefixes_of_mem_crossings (mem_crossings.2 (.inr ⟨int.one_lt, lt, ex.interior.lt_inv_pow _⟩))
  have pow (k : ℕ) : k ≤ wind (around 0 n ^ k) := by
    have := int.pos
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, wind_mul, wind_around]; omega
  have := pow (2 * H + 1)
  have := abs_le.1 (hx.winding_le p hp)
  have := abs_le.1 (ha.winding_le q hq)
  replace e := congrArg wind e
  simp only [wind_mul, wind_inv, wind_mk] at e
  omega

end BraidConjugacy
