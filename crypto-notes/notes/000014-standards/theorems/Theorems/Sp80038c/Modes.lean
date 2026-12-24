import Standards.Sp80038a
import Standards.Sp80038c.Lemmas

/-! The modes CBC and CTR of SP 800-38A within CCM. -/
namespace Standards.Sp80038c
open Sp80038a hiding Block counters
variable (CIPH_K : Block → Block) {Tlen : Nat} (F : Formatting Tlen)

theorem cbcMac_eq_CBC {r : Nat} (B : Vector Block (r + 1)) :
    cbcMac CIPH_K B = (CBC_Encryption CIPH_K (zeros 128) B (by simp))[r] := by
  have := foldl_between (a := 2) (b := r + 1)
    (fun k (C : Vector Block (r + 1)) => ∀ j (_ : j < r + 1), k = j + 2 → cbcMac CIPH_K (B.toList.take (j + 1)) = C[j])
    (fun C ⟨j, _⟩ => assign C j (CIPH_K (B⟦j⟧ ^^^ term C (j - 1) ⟨by omega, by omega⟩)))
    (s := assign (.replicate _ (zeros 128)) 1 (CIPH_K (term B 1 (by simp) ^^^ zeros 128)) (by simp)) (by omega)
    (fun j _ e => by
      obtain rfl : j = 0 := by omega
      rw [List.take_succ_eq_append_getElem (by simp)]; simp [cbcMac, term, assign])
    (fun i h C ih j _ e => by
      obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      obtain rfl : i = j + 2 := by omega
      have := ih j (by omega) rfl
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp_all [cbcMac, term, assign]) r (by omega) rfl
  rw [List.take_of_length_le (by simp)] at this
  simpa [CBC_Encryption] using this

/-- The ciphertext is the CTR encryption of `P` under `Ctr₁, …, Ctr_m` and that of `T` under `Ctr₀`. -/
theorem generationEncryption_eq_CTR (N P A h) (hP : 1 ≤ len(P)) {Ctr}
    (hC : F.counters N (ceilDiv len(P) 128) = some Ctr) :
    have := F.validTlen
    let T := MSB Tlen (cbcMac CIPH_K (F.format N A P h).2)
    (generationEncryption CIPH_K F N P A h).toList =
      (CTR_Encryption CIPH_K (sequence _ fun j hj => Ctr[j]'(Nat.lt_succ_of_le hj.2)) (.ofBits 128 P)).toBits ++
      (CTR_Encryption CIPH_K #v[Ctr[0]] ⟨#v[], T, by omega⟩).toBits := by
  obtain ⟨S, S₀, hS, e⟩ := generationEncryption_eq CIPH_K F N P A h
  rw [masks, hC, Option.map_some, ← toList_stream] at hS
  cases hS
  have := count_rest 128 hP
  simp only [e]
  congr 1
  · refine List.ext_getElem (by simp [ceilDiv] at *; omega) fun i _ hi => ?_
    simp only [Vector.length_toList] at hi
    simp only [Blocks.toBits, Vector.getElem_toList, Vector.getElem_append]
    split
    · simp [CTR_Encryption, Blocks.ofBits, sequence, term, segments, block, Nat.div_add_mod]
    · have last : count len(P) 128 - 1 = i / 128 := by omega
      simp [CTR_Encryption, Blocks.ofBits, sequence, term, last]
      congr 2 <;> omega
  · simp [CTR_Encryption, Blocks.toBits, sequence, term, toList_xor, MSB, mac]

end Standards.Sp80038c
