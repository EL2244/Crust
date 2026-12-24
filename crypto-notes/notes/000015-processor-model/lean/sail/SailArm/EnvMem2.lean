import SailArm.EnvMem
/-! # Loads and stores of any alignment -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

variable {T : Setup}

theorem pa_inj (a : T.can (·.w) x) (b : T.can f y) (e : T.pa x = T.pa y) : x = y := by
  obtain ⟨a, ha, wa⟩ := a; obtain ⟨b, hb, _⟩ := b
  have := T.aligned _ _ ha; have := T.aligned _ _ hb
  simp only [Setup.pa, ha, hb, Option.map_some, Option.getD_some] at e
  have := T.alone _ _ _ _ ha hb wa (by omega)
  apply BitVec.eq_of_toNat_eq; omega
theorem can_r (a : T.can (·.w) x) : T.can (·.r) x := let ⟨a, ha, wa⟩ := a; ⟨a, ha, (T.wr _ _ ha wa).1⟩
theorem add_succ (va : W) (j : Nat) : va + 1 + BitVec.ofNat 64 j = va + BitVec.ofNat 64 (j + 1) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1]; rfl
theorem mem_store_other (σ : St) (va : W) (bs : List Byte) (h : ∀ j < bs.length, p ≠ T.pa (va + BitVec.ofNat 64 j)) : (store σ T va bs).mem[p]? = σ.mem[p]? := by
  induction bs generalizing σ va with
  | nil => unfold store; rfl
  | cons b r ih =>
    rw [store, ih _ _ fun j hj => add_succ va j ▸ h (j + 1) (by simpa using hj)]
    have := h 0 (by simp)
    simp at this; simp [setByte, Std.ExtHashMap.getElem?_insert, Ne.symm this]
theorem mem_store_at (σ : St) (va : W) (bs : List Byte) (c : Can T (·.w) va bs.length) (l : bs.length ≤ 2 ^ 64) (j) (hj : j < bs.length) :
    (store σ T va bs).mem[T.pa (va + BitVec.ofNat 64 j)]? = some bs[j] := by
  induction bs generalizing σ va j with
  | nil => simp at hj
  | cons b r ih =>
    have c' : Can T (·.w) (va + 1) r.length := c.sub 1 _ (by simp; omega)
    simp only [List.length_cons] at l hj
    rw [store]
    cases j with
    | succ j => rw [← add_succ]; exact ih _ _ c' (by omega) j (by omega)
    | zero =>
      rw [mem_store_other]
      · simp [setByte]
      · intro j hj e
        have := congrArg BitVec.toNat (pa_inj (c 0 (by omega)) (c' j hj) e)
        have := va.isLt
        simp [BitVec.toNat_add] at *; omega
theorem store_append (σ : St) (va : W) (a b : List Byte) : store (store σ T va a) T (va + BitVec.ofNat 64 a.length) b = store σ T va (a ++ b) := by
  induction a generalizing σ va with
  | nil => simp [store]
  | cons x r ih => rw [List.cons_append, store, store, ← ih, add_succ]; rfl
theorem same_store (c : Can T (·.w) va bs.length) : Same T σ (store σ T va bs) :=
  ⟨fun _ _ => get_store .., by rw [get_store], fun p t => mem_store_other _ _ _ fun j hj e => by
    obtain ⟨a, ha, wa⟩ := c j hj
    simp only [Setup.pa, ha, Option.map_some, Option.getD_some] at e
    exact (T.wr _ _ ha wa).2.2 _ (Nat.mod_lt _ (by omega)) (e ▸ t)⟩
theorem Sys.store (h : Sys T σ) (c : Can T (·.w) va bs.length) : Sys T (store σ T va bs) := h.of_same (same_store c) h.toCfg.store
theorem MemRel.store (h : MemRel T m σ) (c : Can T (·.w) va n) (l : n ≤ 2 ^ 64) (e : bs = (List.range n).map (byteOf ws)) :
    MemRel T (m.write va n ws) (store σ T va bs) := fun x cx => by
  have len : bs.length = n := by simp [e]
  unfold Mem.write; split
  · rename_i hx
    have := mem_store_at σ va bs (len ▸ c) (len ▸ l) (x - va).toNat (len ▸ hx)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    rw [this]; simp [e]
  · rename_i hx
    rw [mem_store_other _ _ _ fun j hj e' => hx ?_, h x cx]
    have := pa_inj (c j (len ▸ hj)) cx e'.symm
    subst this; rw [BitVec.add_comm, BitVec.add_sub_cancel]; simp; omega
@[sail_simp] theorem length_bytes (v : BitVec k) : (bytes n v).length = n := by simp [bytes]
theorem feat_store : feat (store σ T va bs) = feat σ := by funext f; simp only [feat, get_store]

@[sail_simp] theorem ofInt_nat (k : Nat) : BitVec.ofInt 64 k = BitVec.ofNat 64 k := BitVec.ofInt_natCast ..
@[sail_spec] theorem unaligned_spec (h : Cfg σ) : AArch64_UnalignedAccessFaults (plain (ty simd) r w nt p tc) va n σ = .ok false σ := WP.eq (by
  cases simd <;> sail_run [plain, ty] <;> sail_rfl)
theorem ty_nv2 : (ty simd == .AccessType_NV2) = false := by cases simd <;> rfl
theorem plain_ty : (plain t a b c d e).acctype = t := rfl
theorem toNat_add_small (va : W) (k : Nat) (h : k < 2 ^ 64) : (va + BitVec.ofNat 64 k).toNat = (va.toNat + k) % 2 ^ 64 := by simp [BitVec.toNat_add]

theorem rdMem_halves (m : Mem) (va : W) (k : Nat) : rdMem m (va + BitVec.ofNat 64 k) k +++ rdMem m va k = (rdMem m va (k + k)).setWidth (k * 8 + k * 8) := by
  apply BitVec.eq_of_toNat_eq
  have := readNat_lt m va k
  have := readNat_lt m va (k + k)
  rw [BitVec.toNat_append, BitVec.toNat_setWidth, toNat_rdMem, toNat_rdMem, toNat_rdMem, ← Nat.shiftLeft_add_eq_or_of_lt ‹_›, Nat.mod_eq_of_lt (by rwa [← Nat.add_mul]),
    readNat_add, Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]

theorem eq_rdMem {x : BitVec (n * 8)} (h : ∀ j < n, x.extractLsb' (8 * j) 8 = mem (va + BitVec.ofNat 64 j)) : x = rdMem mem va n :=
  ext_bytes fun j hj => (h j hj).trans (slice_rdMem _ _ _ _ hj).symm
theorem halves4 (m va) : rdMem m (va + 4#64) 4 +++ rdMem m va 4 = rdMem m va 8 := rdMem_halves m va 4
theorem halves8 (m va) : rdMem m (va + 8#64) 8 +++ rdMem m va 8 = rdMem m va 16 := rdMem_halves m va 8
set_option allowUnsafeReducibility true in
attribute [irreducible] rdMem bytes
set_option maxHeartbeats 1000000 in
theorem memRead2_spec (h : Sys T σ) (m : MemRel T mem σ) (c : Can T (·.r) va n) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hp : p = true → n = 8 ∨ n = 16) :
    Mem_read__2 va n (plain (ty simd) true false nt true tc) p false σ = .ok (rdMem mem va n) (load σ T va n) := by
  refine WP.eq ?_
  have hc := h.toCfg
  have cs (j k : Nat) (hj : j + k ≤ n) := c.sub j k hj
  have cf (k : Nat) (hj : k ≤ n) := c.first k hj
  have al2 := isAligned va 2 (by omega); have al4 := isAligned va 4 (by omega); have al8 := isAligned va 8 (by omega)
  have al1 := isAligned va 1 (by omega); have al16 := isAligned va 16 (by omega)
  simp only [Int.cast_ofNat_Int] at al1 al2 al4 al8 al16
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> cases p <;> (try (simp at hp; done)) <;>
    sail_run! [plain_ty, ty_nv2, al1, al2, al4, al8, al16, cs, cf] using [memSingleRead_spec (T := T) (mem := mem)]
  all_goals try simp (disch := rfl) only [load_load']
  all_goals try exact ⟨trivial, trivial⟩
  all_goals first
    | with_reducible exact ⟨rfl, rfl⟩
    | (refine ⟨?_, by first | trivial | rfl⟩; with_reducible_and_instances exact halves4 mem va)
    | (refine ⟨?_, by first | trivial | rfl⟩; with_reducible_and_instances exact halves8 mem va)
    | (refine ⟨?_, by first | trivial | rfl⟩
       first | refine eq_rdMem (n := 2) fun j hj => ?_ | refine eq_rdMem (n := 4) fun j hj => ?_ | refine eq_rdMem (n := 8) fun j hj => ?_ | refine eq_rdMem (n := 16) fun j hj => ?_
       have r1 (x) : rdMem mem x 1 = mem x := by simpa using slice_rdMem mem x 1 0 (by omega)
       have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
       rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
         first | omega | simp (disch := omega) only [sail_simp, seval, r1, BitVec.add_zero])
    | skip

theorem store_append' (σ : St) (va x : W) (a b : List Byte) (h : x = va + BitVec.ofNat 64 a.length) : store (store σ T va a) T x b = store σ T va (a ++ b) :=
  h ▸ store_append ..
set_option maxHeartbeats 1000000 in
theorem memSet2_spec {v : BitVec (n * 8)} (h : Sys T σ) (c : Can T (·.w) va n) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hp : p = true → n = 8 ∨ n = 16) :
    Mem_set__2 va n (plain (ty simd) false true nt true tc) p false v σ = .ok () (store σ T va (bytes n v)) := by
  refine WP.eq ?_
  have hc := h.toCfg
  have cs (j k : Nat) (hj : j + k ≤ n) := c.sub j k hj
  have cf (k : Nat) (hj : k ≤ n) := c.first k hj
  have al2 := isAligned va 2 (by omega); have al4 := isAligned va 4 (by omega); have al8 := isAligned va 8 (by omega)
  have al1 := isAligned va 1 (by omega); have al16 := isAligned va 16 (by omega)
  simp only [Int.cast_ofNat_Int] at al1 al2 al4 al8 al16
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> cases p <;> (try (simp at hp; done)) <;>
    sail_run! [plain_ty, ty_nv2, al1, al2, al4, al8, al16, cs, cf, feat_store] using [memSingleSet_spec]
  all_goals first
    | with_reducible exact ⟨rfl, rfl⟩
    | (refine ⟨rfl, ?_⟩
       simp (disch := simp [length_bytes]) only [store_append']
       congr 1
       simp (disch := omega) only [bytes, List.range, List.range.loop, List.map, List.cons_append, List.nil_append, sail_simp, seval])

theorem memRead_spec (h : Sys T σ) (m : MemRel T mem σ) (c : Can T (·.r) va n) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    Mem_read va n (plain (ty simd) true false nt true tc) σ = .ok (rdMem mem va n) (load σ T va n) := WP.eq (by
  sail_run using [memRead2_spec h m c hn]; sail_rfl)
theorem memReadPair_spec (h : Sys T σ) (m : MemRel T mem σ) (c : Can T (·.r) va n) (hn : n = 8 ∨ n = 16) :
    Mem_read__1 va n (plain (ty simd) true false nt true tc) true σ = .ok (rdMem mem va n) (load σ T va n) := WP.eq (by
  sail_run using [memRead2_spec h m c]; sail_rfl)
theorem memSet_spec {v : BitVec (n * 8)} (h : Sys T σ) (c : Can T (·.w) va n) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    Mem_set va n (plain (ty simd) false true nt true tc) v σ = .ok () (store σ T va (bytes n v)) := WP.eq (by
  sail_run using [memSet2_spec h c hn]; sail_rfl)
theorem memSetPair_spec {v : BitVec (n * 8)} (h : Sys T σ) (c : Can T (·.w) va n) (hn : n = 8 ∨ n = 16) :
    Mem_set__1 va n (plain (ty simd) false true nt true tc) true v σ = .ok () (store σ T va (bytes n v)) := WP.eq (by
  sail_run using [memSet2_spec h c]; sail_rfl)
@[sail_spec] theorem spAlign_spec (h : Cfg σ) (a : (get σ SP_EL0).toNat % 16 = 0) : CheckSPAlignment () σ = .ok () σ := WP.eq (by
  have : get σ SP_EL0 = Align_bits (get σ SP_EL0) 16 := by
    have := isAligned (get σ SP_EL0) 16 (by omega); simpa [a, IsAligned__1] using this
  sail_run! [h.el, ← this] <;> sail_rfl)

end SailArm
