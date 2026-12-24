import Standards.Sp800132Second
import Theorems.Rfc8018Second

/-! # SP 800-132, second text: the definitions as mathematics, and in the words of the algorithm -/
namespace Standards.Sp800132Second
open Rfc8018Second
variable {B L n m k : Nat}

theorem Segment.toList_of (s : Segment m n) (X : Vector Bool m) : (s.of X).toList = (X.toList.drop s.start).take n :=
  List.ext_getElem (by have := s.within; simp; omega) (by simp [of])

/-- The segments are the contiguous parts. -/
theorem Segment.exists_iff (X : Vector Bool m) (Y : Vector Bool n) :
    (∃ s : Segment m n, s.of X = Y) ↔ Y.toList <:+: X.toList := by
  simp only [← Vector.toList_inj, toList_of]
  constructor
  · rintro ⟨s, e⟩; exact e ▸ (List.take_prefix ..).isInfix.trans (List.drop_suffix ..).isInfix
  · rintro ⟨a, b, e⟩
    exact ⟨⟨a.length, by have := congrArg List.length e; simp at this; omega⟩, by simp [← e]⟩

theorem Segment.disjoint_iff (s : Segment m n) (t : Segment m k) (h : 0 < n ∧ 0 < k) :
    s.Disjoint t ↔ _root_.Disjoint (Finset.Ico s.start (s.start + n)) (Finset.Ico t.start (t.start + k)) := by
  simp only [Finset.disjoint_left, Finset.mem_Ico, Disjoint]
  exact ⟨fun _ _ => by omega, fun H => by have := @H (max s.start t.start); omega⟩

theorem Int_eq (i : BitVec 32) : Int i = bitsMsb i := by ext; simp [Int]

theorem salt_portion {purpose S : Bits} {rv : RBG n} {h} (e : salt purpose rv h = some S) :
    ∃ x ∈ rv, RandomPortion (bitsOfBytesMsb x) S ∧ purpose <+: S := by
  obtain ⟨x, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨x, rfl, ⟨by simpa, (List.suffix_append ..).isInfix⟩, List.prefix_append ..⟩

namespace Member
variable (F : Member B L) (x : Input B)

/-- The bits of `T_i` are sums in GF(2), for any sequence `U` that satisfies the equations of the inner loop. -/
theorem T_eq_sum (i : BitVec 32) (U : ℕ → Text B) (first : (U 0).val = x.S ++ Int i)
    (step : ∀ j, U (j + 1) = F.next x (U j)) (b : Fin (8 * L)) :
    (if (F.T x i)[b] then 1 else 0 : ZMod 2) = ∑ j ∈ Finset.Icc 1 F.C, if (U j).val[b.val]? = some 1 then 1 else 0 := by
  have hU (j : Nat) : (F.next x)^[j] (U 0) = U j := by
    induction j <;> simp_all [Function.iterate_succ_apply', -Function.iterate_succ]
  have e : F.U x i = (List.range F.C).map fun j => U (1 + j) := by
    rw [Member.U, toList_orbit, show (⟨x.S ++ _, _⟩ : Text B) = U 0 from Subtype.ext first.symm]
    simp [hU, List.range_succ_eq_map, Nat.add_comm 1]
  have count (p : ℕ → Prop) [DecidablePred p] (C : Nat) :
      ((List.range C).countP p : ZMod 2) = ∑ j ∈ Finset.range C, if p j then 1 else 0 := by
    induction C <;> simp_all [List.range_succ, Finset.sum_range_succ, List.countP_cons]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, ← count, ← ZMod.natCast_mod]
  simp only [T, e, Fin.getElem_fin, Vector.getElem_ofFn, List.countP_map, Function.comp_def, List.getElem?_toArray]
  generalize List.countP _ _ = c
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]

theorem T_zero (h : F.C = 0) (i) : F.T x i = zeros (8 * L) := by
  ext; simp [T, U, toList_orbit, h]

/-- The algorithm's `len`, `r` and result. -/
theorem PBKDF_steps :
    let hLen := 8 * L
    let len := ⌈(x.kLen / hLen : ℚ)⌉₊
    let r := x.kLen - (len - 1) * hLen
    let T (i : ℕ) := (F.T x (.ofNat 32 i)).toList
    (·.toList) <$> F.PBKDF x =
      if x.kLen > (2 ^ 32 - 1) * hLen then none else some ((List.range' 1 (len - 1)).flatMap T ++ (T len).take r) := by
  intro hLen len r T
  have := F.sizes
  have : NeZero hLen := ⟨by omega⟩
  split
  next h => rw [PBKDF, dif_yes h]; rfl
  next h =>
    have hl := le_ceilDiv_mul x.kLen hLen
    have hl' : ¬ x.kLen ≤ (len - 1) * hLen ∨ len = 0 := by
      by_contra hn; have := ceilDiv_le (Classical.not_not.1 (not_or.1 hn).1); rw [ceilDiv_eq] at this; omega
    rw [ceilDiv_eq] at hl
    have := x.enough
    obtain ⟨m, hm⟩ : ∃ m, len = m + 1 :=
      ⟨len - 1, by by_contra; rw [show ⌈_⌉₊ = 0 from show len = 0 by omega] at hl; omega⟩
    have e : (List.range' 1 (len - 1)).flatMap T ++ (T len).take r =
        (((List.range len).map fun i => F.T x (.ofNat 32 (i + 1))).flatMap (·.toList)).take x.kLen := by
      simp only [r, hm, List.range_succ, List.flatMap_append, List.range'_eq_map_range, List.flatMap_map,
        List.map_append] at *
      rw [List.take_append, List.take_of_length_le (l := List.flatMap _ _) (by simp [List.length_flatMap, hLen] at *; omega)]
      simp [List.length_flatMap, T, hLen, Nat.add_comm 1]
    rw [e, PBKDF, dif_no h]
    refine congrArg some (List.ext_getElem (by simp [List.length_flatMap, Function.comp_def]; exact hl) fun a ha _ => ?_)
    rw [List.getElem_take, getElem_flatMap]
    simp [BitVec.ofNatLT_eq_ofNat]

end Member

/-- A means of protection that recovers what it protected. -/
def Protection.Correct (means : Protection k) : Prop := ∀ K X C, means.protect K X = some C → means.recover K C = some X

theorem Arrangement.DPK_create {path : Path m k} {means : Protection k} (h : means.Correct) {mk} {DPK : Vector Byte n}
    {A} (e : create path means mk (some DPK) = some A) : (·.toList) <$> A.DPK mk = some (bitsOfBytesMsb DPK) := by
  simp only [create, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at e
  obtain ⟨K, hK, _, ⟨rfl⟩, C, hC, rfl⟩ := e
  simp [Arrangement.DPK, hK, h _ _ _ hC, List.take_of_length_le]

theorem recover_reprotect {key : Vector Bool m → Option (Vector Bool k)} {means : Protection k} (h : means.Correct)
    {old new stored stored'} (e : reprotect key means old new stored = some stored') :
    (key new).bind (means.recover · stored') = (key old).bind (means.recover · stored) := by
  simp only [reprotect, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨K, hK, K', hK', X, hX, hC⟩ := e
  simp [hK, hK', hX, h _ _ _ hC]

theorem prefixFound_append (expected data : Bits) : prefixFound expected (expected ++ data) := by simp [prefixFound]

end Standards.Sp800132Second
