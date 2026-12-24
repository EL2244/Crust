import Theorems.Rfc9380Second.Maps

/-! The functions of section 5 give the one value that the relations allow. -/
namespace Standards.Rfc9380Second
open Entries Spec Finset

theorem ceilLog2_eq {n : ℕ} (h : 2 ≤ n) : ceilLog2 n = Nat.clog 2 n := by
  refine eq_of_forall_ge_iff fun k => ?_
  rw [Nat.clog_le_iff_le_pow (by decide), ceilLog2, Nat.succ_le_iff, Nat.log2_lt (by omega)]; omega

theorem elementLength_eq {p : ℕ} (h : 2 ≤ p) (k : ℕ) : elementLength p k = L p k := by
  rw [elementLength, ceilDiv_eq, ceilLog2_eq h]; rfl

/-- 8.9: `securityLevel r` is the least `k` with `log2(r) / 2 ≤ k`. -/
theorem securityLevel_le_iff {r : ℕ} (h : 2 ≤ r) (k : ℕ) : securityLevel r ≤ k ↔ r ≤ 2 ^ (2 * k) := by
  rw [← Nat.clog_le_iff_le_pow (by decide), ← ceilLog2_eq h, securityLevel, ceilDiv]; omega

theorem residue_eq (p : ℕ) [NeZero p] (tv : Bytes) :
    (residue p tv).toZMod = ∑ t : Fin tv.length, (tv[t].toNat : ZMod p) * 256 ^ t.rev.val := by
  have (e : GF p) : (tv.foldl (fun e b => 256 * e + .ofNat p b.toNat) e).toZMod =
      e.toZMod * 256 ^ tv.length + ∑ t : Fin tv.length, (tv[t].toNat : ZMod p) * 256 ^ t.rev.val := by
    induction tv generalizing e with
    | nil => simp
    | cons b tv ih =>
      rw [List.foldl_cons, ih, GF.toZMod_add, GF.toZMod_mul, show (256 : GF p) = .ofNat p 256 from rfl]
      simp [Fin.sum_univ_succ]; ring
  simpa [residue, show (0 : GF p) = .ofNat p 0 from rfl] using this 0

/-- 5.2. -/
theorem Lawful.hashToField_iff {F : Type} [Field F] [Entries F] [Fact (p F).Prime] [Algebra (ZMod (p F)) F]
    {β : Module.Basis (Fin (m F)) (ZMod (p F)) F} (h : Lawful β) {L count expand DST msg u} :
    hashToField F L expand DST msg count = .ok u ↔
      ∃ bytes, expand msg DST (count * m F * L) = .ok bytes ∧ ∀ i : Fin count, u[i] = elements β bytes i := by
  have (e : Fin (m F) → GF (p F)) : (Entries.element e : F) = ∑ j, (e j).toZMod • β j := by
    rw [← β.sum_repr (Entries.element e)]; simp [← h.entry, h.element]
  unfold hashToField
  cases expand msg DST (count * m F * L) <;> simp [Except.map]
  simp only [Vector.ext_iff, Fin.forall_iff, Vector.getElem_ofFn]
  refine forall₂_congr fun i hi => eq_comm.trans (iff_of_eq (congrArg _ ?_))
  rw [this, elements]
  refine sum_congr rfl fun j _ => congrArg (· • _) ?_
  rw [residue_eq]
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun t => ?_
  simp only [finCongr_apply, finProdFinEquiv, Fin.val_rev, Fin.getElem_fin, Equiv.coe_fn_mk, Fin.val_cast]
  simp [substr, Nat.add_comm, Nat.mul_comm]

theorem numeral_one {n s} : Numeral n 1 s ↔ n < 256 ∧ s = [.ofNat 8 n] := by
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h
    simpa using a.isLt
  · rintro ⟨h, rfl⟩; simpa [Numeral]

theorem numeral_two {n s} : Numeral n 2 s ↔ ∃ h, s = twoBytes n h := by
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 h
    have := a.isLt; have := b.isLt
    simp [twoBytes, Nat.ofDigits, BitVec.toNat_eq]; omega
  · rintro ⟨h, rfl⟩; simp [Numeral, twoBytes, Nat.ofDigits]; omega

private theorem tagged_eq (DST h) : tagged DST h = DST ++ [.ofNat 8 DST.length] := by
  rw [tagged, BitVec.ofNatLT_eq_ofNat]

/-- 5.3.2. -/
theorem expandXof_iff {H msg DST len out} : expandXof H msg DST len = .ok out ↔ Spec.Xof H msg DST out := by
  simp only [expandXof, Spec.Xof, numeral_one, numeral_two, xofInput, tagged_eq, Vector.length_toList]
  split_ifs
  · simp; omega
  · simp; omega
  · have : len < 2 ^ 16 ∧ DST.length < 256 := by omega
    have e (x) : (H x out.toList.length).toList = (H x len).toList := by congr <;> simp
    simp [this.2, show len < 65536 from this.1, e, Vector.toList_inj, eq_comm]

private theorem getElem_chain {b : ℕ} (next) (c : ℕ → Vector Byte b) (hc : ∀ j < 255, c (j + 1) = next (c j) (.ofNat 8 (j + 1)))
    (n i : ℕ) (h : i + n ≤ 255) (t : ℕ) (ht : t < n * b) :
    (chain next n (.ofNat 8 i) (c i)).toList[t]? = (c (i + 1 + t / b)).toList[t % b]? := by
  induction n generalizing i t with
  | zero => omega
  | succ n ih =>
    have b0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; omega)
    rw [chain, show BitVec.ofNat 8 i + 1 = .ofNat 8 (i + 1) from (BitVec.ofNat_add ..).symm, ← hc i (by omega)]
    simp only [Vector.toList_cast, Vector.toList_append]
    rcases Nat.lt_or_ge t b with lt | ge
    · rw [List.getElem?_append_left (by simpa), Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ge
      rw [List.getElem?_append_right (by simp), Vector.length_toList, Nat.add_sub_cancel_left,
        ih _ (by omega) _ (by rw [Nat.succ_mul] at ht; omega), Nat.add_div_left _ b0, Nat.add_mod_left]
      congr 3; omega

/-- 5.3.1. -/
theorem expandXmd_iff {H msg DST len out} : expandXmd H msg DST len = .ok out ↔ Xmd H msg DST out := by
  have := H.sizes
  have : NeZero H.L := ⟨by omega⟩
  simp only [expandXmd, Xmd, numeral_one, numeral_two, xmdInput, tagged_eq, Vector.length_toList, Hashes]
  split_ifs with h₁ h₂ h₃
  · simp; omega
  · simp; omega
  · simp only [false_iff]
    rintro ⟨-, _, _, i, b, ⟨-, rfl⟩, ⟨_, rfl⟩, hi, ⟨h, -⟩, -⟩
    simp [(hi 0 (by omega)).2, twoBytes] at h; omega
  generalize_proofs _ _ p₀ p₁ _
  set b₀ := H _ p₀ with hb₀
  set next := fun (b : Vector Byte H.L) (i : Byte) => H ((b₀ ^^^ b).toList ++ [i] ++ (DST ++ [.ofNat 8 DST.length])) (p₁ b i)
  let c : ℕ → Vector Byte H.L := Nat.rec (.replicate H.L 0) fun j b => next b (.ofNat 8 (j + 1))
  have succ (j) : c (j + 1) = H ((b₀ ^^^ c j).toList ++ .ofNat 8 (j + 1) :: (DST ++ [.ofNat 8 DST.length]))
    (by simp; omega) := by simp [c, next]
  have le := le_ceilDiv_mul len H.L
  have get (t) (ht : t < len) : (chain next (ceilDiv len H.L) 0 (.replicate H.L 0)).toList[t]? =
      (c (1 + t / H.L)).toList[t % H.L]? :=
    getElem_chain next c (fun _ _ => rfl) _ 0 (by simpa using ceilDiv_le (by omega)) t (by omega)
  have xor (b : Vector Byte H.L) : (b₀ ^^^ b).toList = List.zipWith (· ^^^ ·) b₀.toList b.toList := Vector.toList_zipWith
  have zero : (b₀ ^^^ c 0).toList = b₀.toList := by
    rw [xor]; exact List.ext_getElem (by simp) (by simp [c])
  have key : first len (chain next (ceilDiv len H.L) 0 (.replicate H.L 0)).toList (by simpa) = out ↔
      ∀ t < len, out.toList[t]? = (c (1 + t / H.L)).toList[t % H.L]? := by
    rw [← Vector.toList_inj, List.ext_getElem?_iff]
    refine ⟨fun e t ht => by rw [← e, ← get t ht]; simp [ht], fun e t => ?_⟩
    by_cases ht : t < len
    · rw [e t ht, ← get t ht]; simp [ht]
    · simp [ht]
  rw [Except.ok.injEq, key]
  constructor
  · intro e
    refine ⟨by omega, _, _, fun j => [.ofNat 8 j], fun j => if j = 0 then b₀.toList else (c j).toList, ⟨by omega, rfl⟩,
      ⟨by omega, rfl⟩, fun j _ => ⟨by omega, rfl⟩, ⟨by simpa using p₀, by simp [hb₀]⟩,
      ⟨by simpa [zero] using p₁ (c 0) 1, ?_⟩, fun j hj => ?_, by simpa using e⟩
    · simp [succ 0, zero]
    · obtain ⟨j, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by simp at hj; omega⟩
      exact ⟨by simp; omega, by simp [succ (j + 1), xor]⟩
  · rintro ⟨-, _, _, i, b, ⟨-, rfl⟩, ⟨_, rfl⟩, hi, ⟨_, e₀⟩, ⟨_, e₁⟩, e₂, e⟩
    have e₀ : b 0 = b₀.toList := by simp [← e₀, hb₀, (hi 0 (by omega)).2]
    have (j) (hj : j < 255) : b (j + 1) = (c (j + 1)).toList := by
      induction j with
      | zero => simp [← e₁, e₀, (hi 1 (by omega)).2, succ 0, zero]
      | succ j ih =>
        obtain ⟨_, e⟩ := e₂ (j + 2) (by simp; omega)
        simp [← e, e₀, ih (by omega), (hi (j + 2) (by omega)).2, succ (j + 1), xor]
    intro t ht
    rw [e t ht, Nat.add_comm, this _ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))]

end Standards.Rfc9380Second
