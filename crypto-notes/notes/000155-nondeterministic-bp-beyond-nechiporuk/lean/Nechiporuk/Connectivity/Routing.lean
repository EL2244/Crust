import Nechiporuk.RankBound
import Nechiporuk.Connectivity.Behrend
import Nechiporuk.Connectivity.SinglePath

/-!
# Stringing an induced matching into a path (Steps 1 to 4 of Section 8.2)

Positions lie in the group Hⁿ, and `α 0`, …, `α q` contain no progression. The input outside the block holds a table `S`
of bits. For each position `p` and each `i < q`, an arc leads from `p` on the left to `p + α i` on the right, and there to
one of two copies of the vertex, according to the bit `S (p, i)`. For a fixed `j`, the arcs from `α i + j` to `2 α i + j`
form an induced matching. The block strings them together, in one round for each `i`:

    α i  ⟶ ⋯ ⟶  α i + j  ⟹  2 α i + j  ⟶ ⋯ ⟶  2 α i  ⟶  α (i + 1).

The layers 0, …, n add `j` one coordinate at a time, and the layers n + 1, …, 2n + 1 take it away again. They replace the
paper's connector. In place of its random block, we translate the odd layers by a vector `d`. An arc of the block reveals
`d`, so this gives |H|ⁿ disjoint blocks.
-/

noncomputable section

namespace Nechiporuk.Connectivity.Routing

variable {H : Type} {n q : ℕ}

/-- A vertex of the graph. -/
structure Vertex (n : ℕ) (H : Type) where
  layer : Fin (2 * n + 2)
  position : Fin n → H
  /-- The coordinate of `j` that has just been added or taken away. -/
  digit : H
  /-- On the right, the bit of the table that the path expects. -/
  bit : Bool
deriving DecidableEq

/-- A vertex as a tuple. -/
def Vertex.equiv : Vertex n H ≃ Fin (2 * n + 2) × (Fin n → H) × H × Bool :=
  ⟨fun ⟨l, p, h, b⟩ => (l, p, h, b), fun (l, p, h, b) => ⟨l, p, h, b⟩, fun _ => rfl, fun _ => rfl⟩

instance [Fintype H] : Fintype (Vertex n H) := .ofEquiv _ Vertex.equiv.symm

theorem card_vertex [Fintype H] : Fintype.card (Vertex n H) = (2 * n + 2) * (Fintype.card H ^ n * (Fintype.card H * 2)) := by
  simpa using Fintype.card_congr (Vertex.equiv (n := n) (H := H))

variable [AddCommGroup H]

/-! ## The layers -/

/-- The part of `j` that is present in the layer `l`. -/
def offset (j : Fin n → H) (l : ℕ) : Fin n → H := fun c => if c < l ∧ c + l ≤ 2 * n then j c else 0

/-- The coordinate of `j` that is added or taken away on entering the layer `l`. -/
def digit (j : Fin n → H) (l : ℕ) : H := ∑ c : Fin n, if c + 1 = l ∨ c + l = 2 * n + 1 then j c else 0

/-- The odd layers are translated by `d`. -/
def shift (d : Fin n → H) (l : ℕ) : Fin n → H := if l % 2 = 1 then d else 0

theorem offset_outer (j : Fin n → H) {l : ℕ} (h : l = 0 ∨ l = 2 * n + 1) : offset j l = 0 :=
  funext fun _ => ite_eq_right (by omega)

theorem offset_middle (j : Fin n → H) {l : ℕ} (h : l = n ∨ l = n + 1) : offset j l = j :=
  funext fun _ => ite_eq_left (by omega)

/-- The digit tells how the position has changed. -/
theorem offset_succ_sub {j j' : Fin n → H} {l : ℕ} (same : digit j (l + 1) = digit j' (l + 1)) :
    offset j (l + 1) - offset j l = offset j' (l + 1) - offset j' l := by
  funext c
  simp only [Pi.sub_apply, offset]
  by_cases changes : c + 1 = l + 1 ∨ c + (l + 1) = 2 * n + 1
  · have value (j : Fin n → H) : digit j (l + 1) = j c :=
      (Fintype.sum_eq_single c fun c' ne => ite_eq_right (by omega)).trans (ite_eq_left changes)
    rw [← value j, same, value]
  · simp only [show (c < l + 1 ∧ c + (l + 1) ≤ 2 * n) ↔ (c < l ∧ c + l ≤ 2 * n) by omega, sub_self]

/-! ## The paths -/

/-- A table has one bit for each arc of each induced matching. -/
abbrev Table (n : ℕ) (H : Type) (q : ℕ) := (Fin n → H) × Fin q → Bool

variable (α : ℕ → Fin n → H) (d : Fin n → H) (S : Table n H q) (j : Fin n → H)

/-- The vertex in round `i` and layer `l` of the path that checks the `j`-th matching against `S`. -/
def station (i : ℕ) (l : Fin (2 * n + 2)) : Vertex n H where
  layer := l
  position := (if l ≤ n then α i else α i + α i) + offset j l + shift d l
  digit := digit j l
  bit := if h : n < l ∧ i < q then S (α i + j, ⟨i, h.2⟩) else false

/-- The vertex of that path at the time `τ ≤ (2n + 2) q`. -/
def path (τ : ℕ) : Vertex n H := station α d S j (τ / (2 * n + 2)) (.ofNat _ τ)

/-- Every path begins its `i`-th round at this vertex. The source is `start α 0`, and the sink is `start α q`. -/
def start (i : ℕ) : Vertex n H := ⟨0, α i, 0, false⟩

theorem exists_round (n τ : ℕ) : ∃ (i : ℕ) (l : Fin (2 * n + 2)), τ = (2 * n + 2) * i + l :=
  ⟨_, .ofNat _ τ, (Nat.div_add_mod τ _).symm⟩

theorem round_le {i l : ℕ} (h : (2 * n + 2) * i + l ≤ (2 * n + 2) * q) : i ≤ q :=
  Nat.le_of_mul_le_mul_left (Nat.le_of_add_right_le h) (by omega)

theorem round_lt {i l : ℕ} (h : (2 * n + 2) * i + l < (2 * n + 2) * q) : i < q :=
  Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_right_lt h)

theorem path_eq (i : ℕ) (l : Fin (2 * n + 2)) : path α d S j ((2 * n + 2) * i + l) = station α d S j i l := by
  obtain ⟨round, layer⟩ := (Nat.div_mod_unique l.pos).2 ⟨Nat.add_comm l ((2 * n + 2) * i), l.2⟩
  exact congrArg₂ _ round (Fin.ext layer)

theorem path_start (i : ℕ) : path α d S j ((2 * n + 2) * i) = start α i :=
  have no_digit : digit j 0 = 0 := Finset.sum_eq_zero fun _ _ => ite_eq_right (by omega)
  (path_eq α d S j i 0).trans (by simp [station, start, offset_outer, shift, no_digit])

/-- The arcs that hold the table. -/
def TableArc (u w : Vertex n H) : Prop := u.layer.val = n ∧ w.layer.val = n + 1 ∧
  ∃ p, ∃ i : Fin q, u.position = p + shift d n ∧ w.position = p + α i + shift d (n + 1) ∧ w.bit = S (p, i)

/-- The arcs that the block supplies: all the steps of the path, except those from left to right. -/
def route : Set (Vertex n H × Vertex n H) :=
  {arc | arc.1.layer.val ≠ n ∧ ∃ τ < (2 * n + 2) * q, arc = (path α d S j τ, path α d S j (τ + 1))}

variable (q) in
/-- The block number `d`. -/
def block : Set (Vertex n H × Vertex n H) := {arc | ∃ (S : Table n H q) (j : _), arc ∈ route α d S j}

variable {α d S j} (free : ProgressionFree α q)
include free

theorem path_injective {τ τ' : ℕ} (hτ : τ ≤ (2 * n + 2) * q) (hτ' : τ' ≤ (2 * n + 2) * q)
    (same : path α d S j τ = path α d S j τ') : τ = τ' := by
  obtain ⟨i, l, rfl⟩ := exists_round n τ
  obtain ⟨i', l', rfl⟩ := exists_round n τ'
  simp only [path_eq, station, Vertex.mk.injEq] at same
  obtain ⟨rfl, position, -⟩ := same
  have double : α i + α i = α i' + α i' := by split_ifs at position <;> simp_all
  rw [free.eq_of_midpoint (round_le hτ) (round_le hτ) (round_le hτ') double]

/-- **Step 1: the matching is induced.** The only arcs of the table that join two vertices of the path are steps of the path.
Such a step is present if the path expects the right bit. -/
theorem tableArc_station {S' : Table n H q} {i i' : ℕ} {l l' : Fin (2 * n + 2)} (hi : i ≤ q) (hi' : i' ≤ q) :
    TableArc α d S (station α d S' j i l) (station α d S' j i' l') ↔
      l.val = n ∧ l'.val = n + 1 ∧ i' = i ∧ ∃ h : i < q, S' (α i + j, ⟨i, h⟩) = S (α i + j, ⟨i, h⟩) := by
  refine and_congr_right fun (left : l.val = n) => and_congr_right fun (right : l'.val = n + 1) => ?_
  simp only [station, left, right, offset_middle j (.inl rfl), offset_middle j (.inr rfl), le_refl, ite_true,
    Nat.not_succ_le_self, ite_false, add_left_inj]
  constructor
  · rintro ⟨_, ⟨m, hm⟩, rfl, position, bit⟩
    have progression : α i + α m = α i' + α i' := add_right_cancel (b := j) (by rw [position]; abel)
    obtain rfl := free.eq_of_midpoint hi hm.le hi' progression
    obtain rfl := free.injOn hm.le hi (add_left_cancel progression)
    exact ⟨rfl, hm, by simpa [hm] using bit⟩
  · rintro ⟨rfl, h, bit⟩
    exact ⟨_, ⟨i', h⟩, rfl, add_right_comm _ _ _, by simpa [h] using bit⟩

/-- **Step 2: the blocks are disjoint.** -/
theorem block_disjoint {d' : Fin n → H} {arc : Vertex n H × Vertex n H} (h : arc ∈ block q α d) (h' : arc ∈ block q α d') :
    d = d' := by
  obtain ⟨S, j, not_left, τ, hτ, rfl⟩ := h
  obtain ⟨S', j', -, τ', hτ', same⟩ := h'
  obtain ⟨i, l, rfl⟩ := exists_round n τ
  obtain ⟨i', l', rfl⟩ := exists_round n τ'
  obtain ⟨tail, head⟩ := Prod.mk.inj same
  simp only [path_eq, station, Vertex.mk.injEq] at tail not_left
  obtain ⟨rfl, tail, -⟩ := tail
  by_cases last : l.val = 2 * n + 1
  · -- At the end of a round, the head of the arc names the round, and then the tail shows `d`.
    have next (i : ℕ) : (2 * n + 2) * i + l + 1 = (2 * n + 2) * (i + 1) := by rw [last]; ring
    simp only [next, path_start] at head
    obtain rfl : i = i' := Nat.succ_injective (free.injOn (round_lt hτ) (round_lt hτ') (congrArg Vertex.position head))
    simpa [last, offset_outer, shift, Nat.add_mod] using tail
  · -- Within a round, the two ends differ by the digit and by ±d.
    have next : l.val + 1 < 2 * n + 2 := by omega
    rw [Nat.add_assoc, Nat.add_assoc, path_eq _ _ _ _ _ ⟨_, next⟩, path_eq _ _ _ _ _ ⟨_, next⟩] at head
    simp only [station, Vertex.mk.injEq, show l.val + 1 ≤ n ↔ l.val ≤ n by omega] at head
    have difference : shift d (l + 1) - shift d l = shift d' (l + 1) - shift d' l := by
      simpa only [add_sub_add_comm, sub_self, offset_succ_sub head.2.2.1, add_right_inj]
        using congrArg₂ (· - ·) head.2.1 tail
    obtain parity | parity := Nat.mod_two_eq_zero_or_one l <;> simpa [shift, Nat.add_mod, parity] using difference

variable [Fintype H] [DecidableEq H] {K L : Type} [Field K] [Field L] {g : BooleanFunction (Vertex n H × Vertex n H)}

open Classical in
/-- **Step 3.** The input is accepted exactly if the table outside the block agrees with `S'` on the `j`-th matching. -/
theorem accepts_iff (hg : DetectsPaths L (start α 0) (start α q) g) (S' : Table n H q) :
    g (combine (block q α d) (fun arc => TableArc α d S arc.1 arc.2) (· ∈ route α d S' j)) ↔
      ∀ i : Fin q, S' (α i + j, i) = S (α i + j, i) := by
  set x : _ → Bool := combine (block q α d) (fun arc => TableArc α d S arc.1 arc.2) (· ∈ route α d S' j) with hx
  have arcs (u w : Vertex n H) : x (u, w) ↔ (u, w) ∈ route α d S' j ∨ TableArc α d S u w := by
    by_cases mem : (u, w) ∈ block q α d
    · have ⟨_, _, not_left, _⟩ := mem
      simp [hx, combine_of_mem mem, show ¬ TableArc α d S u w from fun h => not_left h.1]
    · simp [hx, combine_of_notMem mem, show (u, w) ∉ route α d S' j from fun h => mem ⟨_, _, h⟩]
  have candidate : OnlyCandidate x (path α d S' j) ((2 * n + 2) * q) (·.layer.val = n) := by
    refine ⟨fun τ hτ τ' hτ' => path_injective free hτ hτ', fun u w arc => ?_⟩
    obtain ⟨-, τ, hτ, same⟩ | table := (arcs u w).1 arc
    · exact .inl ⟨τ, hτ, Prod.mk.inj same⟩
    refine or_iff_not_imp_left.2 fun no_step => ⟨table.1, by simp [table.2.1], by_contra fun both => no_step ?_⟩
    simp only [OffPath, not_or, not_forall, not_not] at both
    obtain ⟨⟨τ, hτ, rfl⟩, τ', hτ', rfl⟩ := both
    suffices τ' = τ + 1 from ⟨τ, by omega, rfl, by rw [this]⟩
    obtain ⟨i, l, rfl⟩ := exists_round n τ
    obtain ⟨i', l', rfl⟩ := exists_round n τ'
    rw [path_eq, path_eq, tableArc_station free (round_le hτ) (round_le hτ')] at table
    obtain ⟨_, _, rfl, -⟩ := table
    omega
  have middle (i : Fin q) : x (path α d S' j ((2 * n + 2) * i + n), path α d S' j ((2 * n + 2) * i + n + 1)) ↔
      S' (α i + j, i) = S (α i + j, i) := by
    rw [arcs, path_eq _ _ _ _ _ ⟨n, by omega⟩, Nat.add_assoc, path_eq _ _ _ _ _ ⟨n + 1, by omega⟩,
      tableArc_station free i.2.le i.2.le]
    simp [route, station]
  rw [← path_start α d S' j 0, ← path_start α d S' j q] at hg
  rw [candidate.accepts_iff hg]
  refine ⟨fun present i => (middle i).1 (present _ ?_), fun agree τ hτ => ?_⟩
  · have := Nat.mul_succ _ _ ▸ Nat.mul_le_mul_left (2 * n + 2) i.2
    omega
  obtain ⟨i, l, rfl⟩ := exists_round n τ
  by_cases left : l.val = n
  · rw [left]
    exact (middle ⟨i, round_lt hτ⟩).2 (agree _)
  · exact (arcs _ _).2 (.inl ⟨by rwa [path_eq], _, hτ, rfl⟩)

/-- **Step 4.** With N = |H|ⁿ, each of N disjoint blocks learns N q bits from N accepted inputs. -/
theorem le_AP (hg : DetectsPaths L (start α 0) (start α q) g) :
    (Fintype.card H : ℝ) ^ n * edgesNeeded (Fintype.card H ^ n * q) (Fintype.card H ^ n) ≤ AP K g := by
  classical
  refine Nechiporuk.le_AP fun P computes => ?_
  have each (d : Fin n → H) := P.le_reads_of_identifies (S := Table n H q) computes (block q α d) _ _
    (fun S (j : Fin n → H) => (accepts_iff (S := S) (j := j) free hg S).2 fun _ => rfl)
    fun S S' accepted (p, i) => by simpa using ((accepts_iff free hg S').1 (accepted (p - α i)) i).ge
  simpa [Real.logb_pow] using P.card_mul_le_size (block q α) (fun _ _ _ => block_disjoint free) each

end Nechiporuk.Connectivity.Routing
