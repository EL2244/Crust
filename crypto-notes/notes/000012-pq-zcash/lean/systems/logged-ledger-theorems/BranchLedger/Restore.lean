import BranchLedger.DummySearch
/-! Restore: the request that sweeps notes of one file passes Approve's tests and has its seats. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace BranchLedgers.Par
variable {W : Type} {P : Par W}
def bitsOf (ps : List ℕ) : ℕ := ps.foldl (fun a p => a ||| 2 ^ p) 0
theorem bitsOf_concat (ps p) : bitsOf (ps ++ [p]) = bitsOf ps ||| 2 ^ p := by simp [bitsOf]
theorem bitsOf_spec (ps : List ℕ) : (∀ q ∉ ps, (bitsOf ps).testBit q = false) ∧ ((∀ p ∈ ps, p < 16) → bitsOf ps < 2 ^ 16) := by
  induction ps using List.reverseRecOn with
  | nil => simp [bitsOf]
  | append_singleton ps p ih =>
    rw [bitsOf_concat]
    refine ⟨fun q h => ?_, fun h => Nat.or_lt_two_pow (ih.2 fun q m => h q (by simp [m])) (Nat.pow_lt_pow_right one_lt_two (h p (by simp)))⟩
    simp only [List.mem_append, List.mem_singleton, not_or] at h
    rw [Nat.testBit_or, ih.1 q h.1, Nat.testBit_two_pow_of_ne (Ne.symm h.2)]; rfl
/-- r with inputs os, no value but the change, signers at places ps in the first groups. -/
def Req.sweep (r : P.Req) (os : List P.Opening) (ps : List ℕ) : P.Req :=
  {r with vbal := 0, kd := r.file.kd, w := (os.map (·.v)).sum, ins := (os[·]?), v := fun _ => 0, seat := (ps[·]?),
          sm := fun g => (2 ^ 64 - ((os.drop (2 * g + 2)).map (·.v)).sum) % 2 ^ 64, acc := fun g => bitsOf (ps.take (g + 1)),
          rem := fun g => (2 ^ r.file.t - 1) / 2 ^ min (g + 1) r.file.t}
theorem restore (r : P.Req) (os : List P.Opening) (ps : List ℕ) (n : 2 ≤ r.n ∧ r.n < 2 ^ 12 ∧ os.length ≤ r.n ∧ 2 * r.file.t - 1 ≤ r.n)
    (file : 1 ≤ r.file.t ∧ r.file.t ≤ 16 ∧ r.file.N ≤ 16) (R : r.file.t ≤ r.R) (own : ∀ o ∈ os, o.kd = r.file.kd ∧ o.Rng)
    (v : r.cap ≤ (os.map (·.v)).sum ∧ (os.map (·.v)).sum < 2 ^ 51) (lmx : r.lmax < 2 ^ 56) (off : r.ow r.n = P.zero)
    (seats : ps.length = r.file.t ∧ ps.Nodup ∧ ∀ p ∈ ps, p < r.file.N ∧ r.file.raw p = none) :
    (r.sweep os ps).Ok ∧ (r.sweep os ps).Seated := by
  have dr : ∀ i, ((os.drop i).map (·.v)).sum = (r.sweep os ps).vin i + ((os.drop (i + 1)).map (·.v)).sum := fun i => by
    by_cases c : i < os.length
    · rw [List.drop_eq_getElem_cons c, List.map_cons, List.sum_cons]; simp [Req.vin, Req.sweep, c]
    · simp [Req.vin, Req.sweep, List.drop_of_length_le (not_lt.mp c), List.drop_of_length_le (Nat.le_succ_of_le (not_lt.mp c)),
        List.getElem?_eq_none (not_lt.mp c)]
  have le : ∀ i, ((os.drop i).map (·.v)).sum < 2 ^ 51 := fun i =>
    (((List.drop_sublist i os).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans_lt v.2
  have t1 : 2 ^ r.file.t ≤ 2 ^ 16 := Nat.pow_le_pow_right two_pos file.2.1
  refine ⟨⟨n.1, n.2.1, v.1, v.2, lmx, by simp [Req.sweep], fun i o h => ⟨(List.getElem?_eq_some_iff.mp h).1.trans_le n.2.2.1,
    own o (List.mem_of_getElem? h)⟩, fun _ => Nat.two_pow_pos _, ⟨rfl, off⟩, fun g hg => ?_, fun g _ => ⟨(bitsOf_spec _).2 fun p m =>
      (seats.2.2 p (List.mem_of_mem_take m)).1.trans_le file.2.2, (Nat.div_le_self _ _).trans_lt (by omega)⟩⟩,
    rfl, file, fun g p h => ⟨((List.getElem?_eq_some_iff.mp h).1.trans_eq seats.1).trans_le R, seats.2.2 p (List.mem_of_getElem? h)⟩,
    fun g _ => ?_, ?_⟩
  · have a := dr (2 * g); have b := dr (2 * g + 1); have c := le (2 * g)
    rw [show 2 * g + 1 + 1 = 2 * g + 2 from rfl] at b
    generalize (r.sweep os ps).vin = f at *
    rcases g with _ | g
    · have z : os.drop (2 * (groups r.n - 1) + 2) = [] := List.drop_of_length_le (by unfold groups; omega)
      simp only [Req.sweep, Req.wg, prev, if_true, z, List.map_nil, List.sum_nil, mul_zero, List.drop_zero, zero_add] at a b c ⊢
      omega
    · simp only [Req.sweep, Req.wg, prev, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, show 2 * g + 2 = 2 * (g + 1) from rfl] at a b c ⊢
      omega
  · have a : (if g = 0 then 0 else (r.sweep os ps).acc (g - 1)) = bitsOf (ps.take g) := by cases g <;> rfl
    have b : (if g = 0 then 2 ^ (r.sweep os ps).file.t - 1 else (r.sweep os ps).rem (g - 1)) =
        (2 ^ r.file.t - 1) / 2 ^ min g r.file.t := by cases g <;> simp [Req.sweep]
    rw [a, b]
    simp only [Req.sweep]
    by_cases c : g < ps.length
    · have e := List.take_succ_eq_append_getElem c
      rw [List.getElem?_eq_getElem c, e, bitsOf_concat, min_eq_left (by omega), min_eq_left (by omega)]
      refine ⟨(bitsOf_spec _).1 _ fun m => ?_, rfl, by rw [Nat.div_div_eq_div_mul, pow_succ]⟩
      exact (List.nodup_append.mp (e ▸ seats.2.1.sublist (List.take_sublist _ _))).2.2 _ m _ List.mem_cons_self rfl
    · rw [List.getElem?_eq_none (by omega), List.take_of_length_le (by omega), List.take_of_length_le (by omega),
        min_eq_right (by omega), min_eq_right (by omega)]
      exact ⟨rfl, rfl⟩
  · simp only [Req.sweep]
    rw [min_eq_right (by unfold groups; omega)]
    exact Nat.div_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
end BranchLedgers.Par
