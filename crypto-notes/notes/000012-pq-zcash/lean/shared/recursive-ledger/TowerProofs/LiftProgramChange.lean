import TowerProofs.ProgramEmbedding
import TowerProofs.PlainSealSoundness
/-! The lift as a program change: the anchor lanes of lane V equal an entry of a table T of constants that the statement fixes. -/
set_option synthInstance.maxSize 2000
namespace TowerProofs.KeccakPrograms
open SlotProgramsModel Finset
deriving instance DecidableEq for Wire
def Wire.re : Option (ℕ → Q) → Wire → Wire
  | some t, .sum c l p => .sum c (l.mapIdx fun k y => (t k, y.2)) p
  | _, x => x
namespace Prog
variable (U : Prog)
/-- the words after the first four are not read: their wires are 0, their rows go -/
def hide : Prog := let h := fun i => match U.w[i]? with | some (.pub k) => decide (4 ≤ k) | _ => false
  { U with w := U.w.map fun | .pub k => if k < 4 then .pub k else .sum 0 [] [] | x => x, az := U.az.filter fun i => match U.w[i]? with | some (.sum _ l _) => !l.any (h ·.2) | _ => true }
/-- new coefficients for the wires that g names -/
def re (g : ℕ → Option (ℕ → Q)) : Prog := { U with w := U.w.mapIdx fun j => .re (g j) }
def cut (n : ℕ) : Prog := { U with w := U.w.extract 0 n, az := U.az.filter (· < n) }
variable (la : ℕ)
def n0 : ℕ := U.w.size - 2 * (2 ^ (la - la / 2) + 2)
/-- the last wires: for e = 0, 1 a view, the table rows, the zero test -/
def withT (T : ℕ → Q) : Prog := let n := U.n0 la; let m := 2 ^ (la - la / 2) + 2
  U.re fun j => if n ≤ j ∧ 0 < (j - n) % m ∧ (j - n) % m + 1 < m then some fun k => T (2 * (((j - n) % m - 1) * 2 ^ (la / 2) + k) + (j - n) / m) else none
/-- the wire is a product of bits of lane x and their negations -/
def mon (x : ℕ) : ℕ → ℕ → Option (List (ℕ × Bool))
  | 0, _ => none
  | n + 1, i => match U.w[i]? with
    | some (.view m a b) => let M := U.mp.getD m #[]; let z := M.idxOf 1; if a = [x] ∧ b = [] ∧ z < 64 ∧ (∀ j ∈ List.range 128, M.getD j 0 = if j = z then 1 else 0) then some [(z, true)] else none
    | some (.sum c [(d, b)] []) => match mon x n b with | some [(z, true)] => if c = 1 ∧ d = 1 then some [(z, false)] else none | _ => none
    | some (.sum c [] [(p, q)]) => match mon x n p, mon x n q with | some a, some b => if c = 0 then some (a ++ b) else none | _, _ => none
    | _ => none
def unit (x a n : ℕ) (v : ℕ → ℕ) : Bool := (List.range (2 ^ n)).all fun k => U.mon x 9 (v k) = some ((List.range n).map fun j => (a + j, k.testBit j))
/-- x = the lane of the index, u, v = the wires of its two halves -/
def lfOk (x : ℕ) (u v : ℕ → ℕ) : Bool := let n := U.n0 la; let h := la / 2; let m := 2 ^ (la - h); let B := U.cut n
  B.unit x 0 h v && B.unit x h (la - h) u && (List.range 128).all (fun i => (U.mp.getD 0 #[]).getD i 0 = Q.of (2 ^ i)) && (List.range 2).all fun e => let b := n + e * (m + 2)
    (U.w[b]? = some (.view 0 [16 + 4 * e] [18 + 4 * e]) ∧ U.w[b + (m + 1)]? = some (.sum 0 [(1, b)] ((List.range m).map fun i => (u i, b + (i + 1)))) ∧ b + (m + 1) ∈ U.az) &&
    (List.range m).all fun i => U.w[b + (i + 1)]? = some (.sum 0 ((List.range (2 ^ h)).map fun k => (0, v k)) [])
/-- the last 6 la + 3 wires: bits A of the index, V of the bound, borrows G, rows (V + A)(G + A) = G + G', public word 8 = V -/
def bdOk (x : ℕ) : Bool := let b := U.w.size - (6 * la + 3); let G := b + 2 * la; let P := G + la + 1; let R := P + 2 * la
  (la ≤ 15 ∧ U.w[G + 0]? = some (.sum 0 [] []) ∧ U.w[G + la]? = some (.sum 0 [] []) ∧ U.w[R + la]? = some (.pub 8) ∧ U.w[R + la + 1]? = some (.sum 0 ((1, R + la) :: (List.range la).map fun k => (Q.of (2 ^ k), b + la + k)) []) ∧ R + la + 1 ∈ U.az) &&
  (List.range la).all fun k => U.mon x 1 (b + k) = some [(k, true)] ∧ U.mon x 1 (b + la + k) = some [(16 + k, true)] ∧ U.w[P + k]? = some (.sum 0 [(1, b + la + k), (1, b + k)] []) ∧
    U.w[P + la + k]? = some (.sum 0 [(1, G + k), (1, b + k)] []) ∧ U.w[R + k]? = some (.sum 0 [(1, G + k), (1, G + (k + 1))] [(P + k, P + la + k)]) ∧ R + k ∈ U.az
variable {U la} {ln pub : ℕ → K} {val : ℕ → Q}
theorem re_get {g} {j : ℕ} {x : Wire} (e : U.w[j]? = some x) : (U.re g).w[j]? = some (Wire.re (g j) x) := by simp only [re, Array.getElem?_mapIdx, e, Option.map_some]
theorem cut_sat {T} (s : (U.withT la T).Sat ln pub val) : (U.cut (U.n0 la)).Sat ln pub val := by
  refine ⟨fun i x e => ?_, fun i m => s.2.1 i (List.mem_filter.1 m).1, s.2.2⟩
  simp only [cut, Array.getElem?_extract, zero_add] at e
  obtain ⟨l, e⟩ := Option.ite_none_right_eq_some.1 e
  have := s.1 i _ (re_get e); rw [if_neg (by omega)] at this; cases x <;> exact this
theorem mon_ok {x} (s : U.Sat ln pub val) : ∀ n i l, U.mon x n i = some l → val i = if l.all (fun y => (ln x).getLsbD y.1 = y.2) then 1 else 0
  | 0, _, _, h => by cases h
  | n + 1, i, l, h => by
    unfold mon at h; split at h <;> try rw [s.1 i _ ‹_›]
    · obtain ⟨⟨rfl, rfl, z, M⟩, e⟩ := Option.ite_none_right_eq_some.1 h; obtain rfl := Option.some.inj e
      rw [wv, ap, Q.apl_congr _ _ fun j m => M j (List.mem_range.2 m), KL.apl_eq, sum_eq_single_of_mem _ (mem_range.2 (z.trans (by omega))) fun j _ n => by rw [if_neg n]; simp, if_pos rfl, KL.q2_bit, if_pos z]; simp [xs, toK]
    · split at h <;> try cases h
      obtain ⟨⟨rfl, rfl⟩, h⟩ := Option.ite_none_right_eq_some.1 h; cases h
      simp only [wv, List.map_cons, List.map_nil, dotV, mon_ok s _ _ _ ‹_›, List.all_cons, List.all_nil]; rename_i z _ _; rcases Bool.eq_false_or_eq_true ((ln x).getLsbD z) with u | u <;> simp [u, CharTwo.add_self_eq_zero]
    · split at h <;> try cases h
      rename_i a b; obtain ⟨rfl, h⟩ := Option.ite_none_right_eq_some.1 h; cases h
      simp only [wv, List.map_cons, List.map_nil, dotV, Prod.map, mon_ok s _ _ _ a, mon_ok s _ _ _ b, List.all_append, Bool.and_eq_true, ite_and]; split <;> simp
    · cases h
theorem pick {x a n v} (h : U.unit x a n v = true) (s : U.Sat ln pub val) (f : ℕ → Q) : ((List.range (2 ^ n)).map fun k => val (v k) * f k).sum = f ((ln x).toNat / 2 ^ a % 2 ^ n) := by
  have e : ∀ k < 2 ^ n, val (v k) = if k = (ln x).toNat / 2 ^ a % 2 ^ n then 1 else 0 := fun k l => by
    rw [mon_ok s _ _ _ (of_decide_eq_true (List.all_eq_true.1 h k (List.mem_range.2 l)))]
    refine if_congr ?_ rfl rfl
    simp only [List.all_eq_true, List.forall_mem_map, List.mem_range, decide_eq_true_eq]
    refine ⟨fun t => Nat.eq_of_testBit_eq fun j => ?_, fun t j m => by rw [t, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true m, add_comm]; rfl⟩
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases m : j < n
    · rw [← t j m, decide_eq_true m, add_comm]; rfl
    · rw [decide_eq_false m]; exact Nat.testBit_lt_two_pow (l.trans_le (Nat.pow_le_pow_right two_pos (by omega)))
  rw [show (List.map _ _).sum = ∑ k ∈ range (2 ^ n), val (v k) * f k from rfl, sum_congr rfl fun k m => by rw [e k (mem_range.1 m)]]; simp [Nat.mod_lt]
theorem lx {x u v T} (h : U.lfOk la x u v = true) (s : (U.withT la T).Sat ln pub val) : ∃ j < 2 ^ la, j = (ln x).toNat % 2 ^ la ∧ ∀ e < 2, SlotProgramsModel.q2 (ln (16 + 4 * e)) (ln (18 + 4 * e)) = T (2 * j + e) := by
  simp only [lfOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hv, hu⟩, i0⟩, h⟩ := h; have c := cut_sat s
  have a := Nat.mod_lt ((ln x).toNat / 2 ^ (la / 2)) (Nat.two_pow_pos (la - la / 2)); have b := Nat.mod_lt ((ln x).toNat / 2 ^ 0) (Nat.two_pow_pos (la / 2))
  refine ⟨_ * 2 ^ (la / 2) + _, (Nat.add_lt_add_left b _).trans_le ((Nat.succ_mul ..).ge.trans ((Nat.mul_le_mul_right _ a).trans (by rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self ..)]))), by
    rw [pow_zero, Nat.div_one, add_comm, mul_comm, ← Nat.mod_mul, ← pow_add, Nat.add_sub_cancel' (Nat.div_le_self ..)], fun e l => ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h e l
  have md : ∀ i < 2 ^ (la - la / 2) + 2, let j := U.n0 la + e * (2 ^ (la - la / 2) + 2) + i - U.n0 la; j % (2 ^ (la - la / 2) + 2) = i ∧ j / (2 ^ (la - la / 2) + 2) = e := fun i m => by
    rw [add_assoc, Nat.add_sub_cancel_left]; exact ⟨by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt m], by rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt m, zero_add]⟩
  have t : ∀ i < 2 ^ (la - la / 2), val (U.n0 la + e * (2 ^ (la - la / 2) + 2) + (i + 1)) = T (2 * (i * 2 ^ (la / 2) + (ln x).toNat / 2 ^ 0 % 2 ^ (la / 2)) + e) := fun i m => by
    have := s.1 _ _ (re_get (h4 i m)); rw [(md _ (by omega)).1, (md _ (by omega)).2, if_pos (by omega)] at this
    rw [this, ← pick hv c fun k => T (2 * (i * 2 ^ (la / 2) + k) + e)]; simp only [Wire.re, wv, List.map_nil, dotV, ReferenceVerifier.Vk.dotV_eq, zero_add, List.sum_nil, add_zero]
    exact congrArg List.sum (List.ext_getElem (by simp) fun k _ _ => by simp [mul_comm])
  have r := s.1 _ _ (re_get h2); rw [(md _ (by omega)).1, if_neg (by omega), s.2.1 _ h3] at r
  have w : val _ = wv U ln pub val (.view 0 [16 + 4 * e] [18 + 4 * e]) := (s.1 _ _ (re_get h1)).trans (by split <;> rfl)
  simp only [Wire.re, wv, List.map_cons, List.map_nil, ReferenceVerifier.Vk.dotV_eq, List.map_map, Function.comp_def, Prod.map, List.sum_cons, List.sum_nil, one_mul, zero_add, add_zero, w, ap, xs, BitVec.xor_zero] at r
  rw [pick hu c, t _ a, (Q.apl_congr _ _ i0).trans (Q.apl_id _)] at r; simpa using CharTwo.add_eq_zero.1 r.symm
#print axioms lx
end Prog
end TowerProofs.KeccakPrograms
namespace TowerProofs.ReferenceVerifier
open KeccakPrograms
/-- the schedule does not read coefficients -/
theorem Vk.Sched.re {k : Vk} (h : k.Sched) (g) : ({ k with P := k.P.re g } : Vk).Sched := by
  have a : ∀ {i : ℕ} {c l p}, k.P.w[i]? = some (.sum c l p) → ∃ l', (k.P.re g).w[i]? = some (.sum c l' p) ∧ ∀ t ∈ l', ∃ u ∈ l, u.2 = t.2 := fun {i c l p} e => by
    rw [Prog.re_get e]; cases g i; exact ⟨l, rfl, fun t m => ⟨t, m, rfl⟩⟩
    exact ⟨_, rfl, fun t m => have ⟨j, n, z⟩ := List.mem_mapIdx.1 m; ⟨_, List.getElem_mem n, z ▸ rfl⟩⟩
  have b : ∀ l r dn, k.PullOk l dn r → ({ k with P := k.P.re g } : Vk).PullOk l dn r := fun l r => by
    induction r with
    | nil => exact fun _ _ => trivial
    | cons i r ih => exact fun dn ⟨x, ⟨c, ls, ps, e, y, z⟩, w⟩ => have ⟨l', e', m⟩ := a e; ⟨x, ⟨c, l', ps, e', fun t n => have ⟨u, n, q⟩ := m t n; q ▸ y u n, z⟩, ih _ w⟩
  refine ⟨fun i c l p e => ?_, fun l u => b _ _ _ (h.pull l u), h.trm, ⟨h.ord.1, fun i m => ?_⟩, h.az, h.fx, h.id⟩
  · cases x : k.P.w[i]? with
    | none => simp [Prog.re, x] at e
    | some y =>
      cases y <;> try (rw [Prog.re_get x] at e; generalize g i = z at e; cases z <;> cases e; done)
      obtain ⟨l', e', m⟩ := a x; cases e.symm.trans e'
      exact ⟨fun t n => have ⟨u, n, q⟩ := m t n; q ▸ (h.refs _ _ _ _ x).1 u n, (h.refs _ _ _ _ x).2⟩
  · obtain ⟨x, e, y⟩ := h.ord.2 i m
    refine ⟨_, Prog.re_get e, ?_⟩; cases x <;> cases g i <;> exact y
/-- the program for the statement x: the table follows the ns words of the items -/
def Vs.sx (s : Vs) (la : ℕ) (x : ℕ → Q) : Vs := { s with k := { s.k with P := s.k.P.withT la fun i => x (s.k.f.ns + i) } }
theorem Vs.Core.sx {s : Vs} (h : s.Core) (la x) : (s.sx la x).Core := ⟨⟨h.k.cb, h.k.sch.re _, h.k.num⟩, h.num, h.bd, h.ps⟩
#print axioms Vs.Core.sx
end TowerProofs.ReferenceVerifier
