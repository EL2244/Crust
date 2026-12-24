import Forms.Sha2

/-! SHA-256 of the library on strings of bits, over any type of eight working variables. -/
namespace Agree.Sha2
open Standards Standards.Fips180

abbrev Eight := Word 32 × Word 32 × Word 32 × Word 32 × Word 32 × Word 32 × Word 32 × Word 32

def Eight.vec (s : Eight) : Vector (Word 32) 8 :=
  #v[s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2]

def Eight.add (s t : Eight) : Eight := (s.1 + t.1, s.2.1 + t.2.1, s.2.2.1 + t.2.2.1, s.2.2.2.1 + t.2.2.2.1,
  s.2.2.2.2.1 + t.2.2.2.2.1, s.2.2.2.2.2.1 + t.2.2.2.2.2.1, s.2.2.2.2.2.2.1 + t.2.2.2.2.2.2.1,
  s.2.2.2.2.2.2.2 + t.2.2.2.2.2.2.2)

/-- The compression of one block, from any sequence `W` that meets the recurrence of the schedule. -/
theorem processBlock_vec (h : Eight) (M : Block 32) (W : Nat → Word 32) (first : ∀ t (h : t < 16), W t = M[t])
    (next : ∀ t, 16 ≤ t → t < 64 → W t = SHA256.σ1 (W (t - 2)) + W (t - 7) + SHA256.σ0 (W (t - 15)) + W (t - 16)) :
    SHA256.processBlock h.vec M =
      (h.add ((List.range 64).foldl (fun s t => SHA256.round (SHA256.K.toArray.getD t 0) (W t) s) h)).vec := by
  have range : List.range 64 = (List.finRange 64).map Fin.val := by decide
  have e : (fun s (t : Fin 64) => SHA256.round SHA256.K[t] (SHA256.schedule M 64)[t] s) =
      fun s (t : Fin 64) => SHA256.round (SHA256.K.toArray.getD t 0) (W t) s := by
    funext s t
    have (K : Vector (Word 32) 64) : K.toArray.getD t 0 = K[t] := by simp
    rw [← schedule64_eq M W first next t t.isLt, this, Fin.getElem_fin (SHA256.schedule M 64)]
  have sum (s : Eight) : #v[s.1 + h.vec[0], s.2.1 + h.vec[1], s.2.2.1 + h.vec[2], s.2.2.2.1 + h.vec[3],
      s.2.2.2.2.1 + h.vec[4], s.2.2.2.2.2.1 + h.vec[5], s.2.2.2.2.2.2.1 + h.vec[6], s.2.2.2.2.2.2.2 + h.vec[7]] =
      (h.add s).vec := by simp [Eight.add, Eight.vec, BitVec.add_comm]
  rw [range, List.foldl_map, ← e]
  exact (SHA256.processBlock_eq ..).trans (sum _)

theorem pad512_eq' (M : Bits) (h) : pad512 M h = M ++ true :: (.replicate ((959 - M.length % 512) % 512) false ++
    (bitsMsb (n := 64) (.ofNat _ M.length)).toList) := by
  obtain ⟨k, hk, hk', e⟩ := pad512_eq M h
  rw [e, show k = (959 - M.length % 512) % 512 by omega]; simp

/-- The digest from a chain `s` of hash values, one for each block of the padded message. -/
theorem SHA256_of_chain (M : Bits) (h) (s : Nat → Eight) (h0 : (s 0).vec = SHA256.H0)
    (hs : ∀ i (hi : i < (pad512 M h).length / 512), (s (i + 1)).vec =
      SHA256.processBlock (s i).vec (parse512 (pad512 M h))[i]) :
    (SHA256 M h).toList = (s ((pad512 M h).length / 512)).vec.toList.flatMap fun x => (bitsMsb x).toList := by
  have e (n) (hn : n ≤ (pad512 M h).length / 512) :
      ((parse512 (pad512 M h)).toList.take n).foldl SHA256.processBlock SHA256.H0 = (s n).vec := by
    induction n with
    | zero => exact h0.symm
    | succ n ih =>
      rw [← List.take_append_getElem (by simp; omega), List.foldl_append, ih (by omega), hs n hn, List.foldl_cons,
        List.foldl_nil, Vector.getElem_toList]
  rw [← e _ (Nat.le_refl _), List.take_of_length_le (by simp), ← SHA256.hashComputation_eq, toList_eight]
  exact toList_append8 ..

end Agree.Sha2
