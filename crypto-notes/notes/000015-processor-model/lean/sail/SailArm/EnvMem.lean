import SailArm.Env
/-! # Loads and stores -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

open Sail.ConcurrencyInterfaceV1
variable {T : Setup}
/-- n bytes of our memory -/
def rdMem (m : Mem) (va : W) (n : Nat) : BitVec (n * 8) := BitVec.ofNat _ (m.readNat va n)
def bytes (n : Nat) (v : BitVec k) : List Byte := (List.range n).map fun j => v.extractLsb' (8 * j) 8
def Can (T : Setup) (f : Page → Bool) (va : W) (n : Nat) : Prop := ∀ j < n, T.can f (va + BitVec.ofNat 64 j)

theorem Can.sub (h : Can T f va n) (k m : Nat) (l : k + m ≤ n) : Can T f (va + BitVec.ofNat 64 k) m := fun j hj => by
  have := h (k + j) (by omega); rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
theorem Can.first (h : Can T f va n) (m : Nat) (l : m ≤ n) : Can T f va m := fun j hj => h j (by omega)
theorem Can.head (h : Can T f va n) (l : 0 < n) : T.can f va := by simpa using h 0 l

theorem pa_add (T : Setup) (va : W) (j : Nat) (h : va.toNat % 4096 + j < 4096) : T.pa (va + BitVec.ofNat 64 j) = T.pa va + j := by
  have := va.isLt
  have e : (va + BitVec.ofNat 64 j).toNat = va.toNat + j := by simp; omega
  simp only [Setup.pa, Setup.at, e, show (va.toNat + j) / 4096 = va.toNat / 4096 by omega]; omega

theorem readNat_lt (m : Mem) (va : W) (n : Nat) : m.readNat va n < 2 ^ (n * 8) := by
  induction n generalizing va with
  | zero => simp [Mem.readNat]
  | succ n ih => have := ih (va + 1); have := (m va).isLt; rw [Mem.readNat, Nat.add_mul n, Nat.pow_add]; omega
theorem readNat_add (m : Mem) (va : W) (a b : Nat) : m.readNat va (a + b) = m.readNat va a + 2 ^ (a * 8) * m.readNat (va + BitVec.ofNat 64 a) b := by
  induction a generalizing va with
  | zero => simp [Mem.readNat]
  | succ a ih =>
    rw [show a + 1 + b = a + b + 1 by omega, Mem.readNat, ih, Mem.readNat, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1]
    rw [Nat.add_mul a, Nat.pow_add]; grind
theorem toNat_rdMem (m va n) : (rdMem m va n).toNat = m.readNat va n := by simp [rdMem, Nat.mod_eq_of_lt (readNat_lt ..)]

theorem readBytes_spec (f : Nat → Byte) (n p : Nat) (σ : St) (h : ∀ j < n, σ.mem[p + j]? = some (f j)) :
    ∃ v : BitVec (8 * n), (PreSail.readBytes n p : SailM _) σ = .ok (v, none) σ ∧ ∀ j < n, v.extractLsb' (8 * j) 8 = f j := by
  induction n generalizing p f with
  | zero => exact ⟨_, rfl, nofun⟩
  | succ n ih =>
    have h0 : (PreSail.readByte p : SailM _) σ = .ok (f 0) σ := by
      have := h 0 (by omega)
      simp only [PreSail.readByte, Bind.bind, EStateM.bind, getThe, MonadState.get, MonadStateOf.get, EStateM.get]
      simp_all [Pure.pure, EStateM.pure]
    cases n with
    | zero => exact ⟨f 0, by rw [PreSail.readBytes]; simp only [Bind.bind, EStateM.bind, h0]; rfl, fun j hj => by simp [show j = 0 by omega]⟩
    | succ n =>
      obtain ⟨v, e, hv⟩ := ih (fun j => f (j + 1)) (p + 1) fun j hj => by have := h (j + 1) (by omega); rwa [Nat.add_assoc, Nat.add_comm 1]
      refine ⟨(v.append (f 0)).cast (by omega), ?_, fun j hj => ?_⟩
      · rw [PreSail.readBytes]; simp only [Bind.bind, EStateM.bind, h0, e]; rfl
        all_goals simp
      · cases j with
        | zero => ext i hi; simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, hi]
        | succ j => rw [← hv j (by omega)]; ext i hi; simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, hi, show ¬ 8 * (j + 1) + i < 8 by omega]; congr 1; omega

theorem slice_rdMem (m : Mem) (va : W) (n j : Nat) (h : j < n) : (rdMem m va n).extractLsb' (8 * j) 8 = m (va + BitVec.ofNat 64 j) := by
  apply BitVec.eq_of_toNat_eq
  obtain ⟨k, rfl⟩ : ∃ k, n = j + (k + 1) := ⟨n - j - 1, by omega⟩
  have := readNat_lt m va j; have := (m (va + BitVec.ofNat 64 j)).isLt
  rw [BitVec.extractLsb'_toNat, toNat_rdMem, readNat_add, Nat.shiftRight_eq_div_pow, Nat.mul_comm 8, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt ‹_›, Mem.readNat]; omega
theorem ext_bytes {x y : BitVec (n * 8)} (h : ∀ j < n, x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
  ext i hi
  have := congrArg (·.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [← BitVec.getLsbD_eq_getElem, Nat.mod_lt, Nat.div_add_mod] using this

theorem ram (T : Setup) {d : AddressDescriptor} (c : T.can f va) (e : d.paddress.address.toNat = T.pa va) :
    d.paddress.address.extractLsb' 16 40 ≠ 0x2C00#40 ∧ d.paddress.address.extractLsb' 16 40 ≠ 0x3C00#40 := by
  obtain ⟨a, ha, _⟩ := c
  have := T.ram _ _ ha; have := T.aligned _ _ ha
  simp only [Setup.pa, ha, Option.map_some, Option.getD_some] at e
  constructor <;> intro x <;> have := congrArg BitVec.toNat x <;> simp [e, Nat.shiftRight_eq_div_pow] at this <;> omega

theorem physRead_spec (f : Nat → Byte) {d : AddressDescriptor} (c : T.can g va) (e : d.paddress.address.toNat = T.pa va)
    (h : ∀ j < n, σ.mem[T.pa va + j]? = some (f j)) (q : ∀ v : BitVec (8 * n), (∀ j < n, v.extractLsb' (8 * j) 8 = f j) → Q (CreatePhysMemRetStatus .Fault_None, v) τ)
    (k : (PreSail.record (AccessDescriptor_to_Access_kind acc) (T.pa va) n false : SailM _) σ = .ok () τ) (m : τ.mem = σ.mem) :
    WP (PhysMemRead d n acc ti) σ Q F := by
  obtain ⟨v, r, hv⟩ := readBytes_spec f n _ τ (m ▸ h)
  have := ram T c e
  sail_run [this] until [Armv9.ConcurrencyInterfaceV1.sail_mem_read]
  refine WP.of_eq (v := .Ok (v, none)) (τ := τ) ?_ ?_
  · simp only [Armv9.ConcurrencyInterfaceV1.sail_mem_read, PreSail.sail_mem_read, read_request, e, Bind.bind, EStateM.bind, k, r]; rfl
  · sail_run; exact q v hv

/-- bytes at the physical addresses p, p + 1, .. -/
def storeP (σ : St) (p : Nat) : List Byte → St
  | [] => σ
  | b :: r => storeP (setByte σ p b) (p + 1) r
theorem store_eq (σ : St) (va : W) (bs : List Byte) (h : va.toNat % 4096 + bs.length ≤ 4096) : store σ T va bs = storeP σ (T.pa va) bs := by
  induction bs generalizing σ va with
  | nil => unfold store; rfl
  | cons b r ih =>
    cases r with
    | nil => unfold store store; rfl
    | cons c r =>
      simp only [List.length_cons] at h
      have e : (va + 1).toNat % 4096 = va.toNat % 4096 + 1 := by have := va.isLt; simp [BitVec.toNat_add]; omega
      rw [store, ih _ _ (by simp only [List.length_cons]; omega), show T.pa (va + 1) = T.pa va + 1 from pa_add T va 1 (by omega)]; rfl
/-- the same without the list of accesses -/
def poke (σ : St) (p : Nat) : List Byte → St
  | [] => σ
  | b :: r => poke { σ with mem := σ.mem.insert p b } (p + 1) r
theorem poke_eq (σ : St) (p : Nat) (bs : List Byte) : poke { σ with accesses := σ.accesses ++ (List.range bs.length).map fun j => (p + j, true) } p bs = storeP σ p bs := by
  induction bs generalizing σ p with
  | nil => simp [poke, storeP]
  | cons b r ih => rw [storeP, ← ih, poke]; simp [setByte, List.range_succ_eq_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
theorem forM_write (σ : St) (p : Nat) (bs : List Byte) :
    (List.forM (bs.zipIdx.map fun x : Byte × Nat => (p + x.2, x.1)) fun ((a, v) : Nat × Byte) => (PreSail.writeByte a v : SailM _)) σ = .ok () (poke σ p bs) := by
  induction bs generalizing σ p with
  | nil => rfl
  | cons b r ih =>
    have := ih { σ with mem := σ.mem.insert p b } (p + 1)
    rw [List.zipIdx_cons, List.zipIdx_succ, List.map_cons, List.map_map, poke, ← this]
    have : ((fun x : Byte × Nat => (p + x.2, x.1)) ∘ fun ((a, i) : Byte × Nat) => (a, i + 1)) = fun x : Byte × Nat => (p + 1 + x.2, x.1) := by funext x; simp; omega
    rw [this]; rfl
theorem writeBytes_spec (σ : St) (p : Nat) (v : BitVec (8 * n)) : (PreSail.writeBytes p v : SailM _) σ = .ok true (poke σ p (bytes n v)) := by
  have : List.ofFn (fun i : Fin n => (p + i.val, v.extractLsb' (8 * i.val) 8)) = (bytes n v).zipIdx.map fun x => (p + x.2, x.1) := by
    apply List.ext_getElem <;> simp [bytes]
  have e := forM_write σ p (bytes n v)
  simp only [PreSail.writeBytes, this, Bind.bind, EStateM.bind] at *; rw [e]; rfl
def ty (simd : Bool) : AccessType := if simd then .AccessType_ASIMD else .AccessType_GPR
theorem record_data {acc : AccessDescriptor} (h : acc.acctype = ty simd) :
    (PreSail.record (AccessDescriptor_to_Access_kind acc) p n st : SailM _) σ = .ok () { σ with accesses := σ.accesses ++ (List.range n).map fun j => (p + j, st) } := by
  cases simd <;> simp only [AccessDescriptor_to_Access_kind, h, ty] <;> rfl
theorem physWrite_spec {d : AddressDescriptor} {v : BitVec (8 * n)} (simd : Bool) (c : T.can g va) (e : d.paddress.address.toNat = T.pa va) (k : acc.acctype = ty simd) :
    PhysMemWrite d n acc ti v σ = .ok (CreatePhysMemRetStatus .Fault_None) (storeP σ (T.pa va) (bytes n v)) := by
  have := ram T c e
  refine WP.eq ?_
  sail_run [this] until [Armv9.ConcurrencyInterfaceV1.sail_mem_write]
  refine WP.of_eq (v := .Ok (some true)) (τ := storeP σ (T.pa va) (bytes n v)) ?_ ?_
  · simp only [Armv9.ConcurrencyInterfaceV1.sail_mem_write, PreSail.sail_mem_write, write_request, e, Bind.bind, EStateM.bind, record_data k, writeBytes_spec, ← poke_eq, bytes, List.length_map, List.length_range]; rfl
  · sail_run; sail_rfl

theorem align_toNat (x : W) (k : Nat) (h : 0 < k) : (Align_bits x k).toNat = x.toNat / k * k := by
  have : x.toNat / k * k < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) x.isLt
  have e : Align_int x.toNat k = (x.toNat / k * k : Nat) := by
    simp only [Align_int, fdiv_int]; rw [if_neg (by simp; omega), if_neg (by simp)]; rfl
  simp only [Align_bits, Slice_int, get_slice_int, sail_simp, e]
  simp only [BitVec.extractLsb'_toNat, BitVec.ofInt_natCast, BitVec.toNat_ofNat]; simp; omega
theorem isAligned (x : W) (k : Nat) (h : 0 < k) : IsAligned__1 x k = decide (x.toNat % k = 0) := by
  have := Nat.div_add_mod x.toNat k
  rw [IsAligned__1, Bool.eq_iff_iff, beq_iff_eq, ← BitVec.toNat_inj, align_toNat x k h, Nat.mul_comm]; simp; omega
@[sail_spec] theorem allIn_spec {n : Nat} (h : 0 < n) (h' : n ≤ 16) : AllInAlignedQuantity x n 16 σ = .ok (decide (x.toNat % 16 + n ≤ 16)) σ := by
  refine WP.eq ?_; sail_run; refine ⟨?_, rfl⟩
  have := x.isLt
  rw [Bool.eq_iff_iff, beq_iff_eq, ← BitVec.toNat_inj]
  have a := fun x => align_toNat x 16 (by omega)
  simp only [show ((16 : Nat) : Int) = 16 from rfl] at a
  simp [a, BitVec.toNat_sub, BitVec.toNat_add]; omega

theorem load_eq (h : va.toNat % 4096 + n ≤ 4096) : { σ with accesses := σ.accesses ++ (List.range n).map fun j => (T.pa va + j, false) } = load σ T va n := by
  unfold load span; congr 2; exact List.map_congr_left fun j hj => by rw [pa_add T va j (by have := List.mem_range.1 hj; omega)]
theorem trans_data (h : Sys T σ) (simd write nt tc : Bool) (c : T.can (if write then (·.w) else (·.r)) va) (e : acc = plain (ty simd) (!write) write nt true tc)
    (q : ∀ d, Found T va d → Normal d → Q d σ) : WP (AArch64_TranslateAddress va acc a size) σ Q F := by
  obtain ⟨d, r, f, n⟩ := h.mmu.data σ .refl h.toCfg simd write nt tc a size va c
  exact .of_eq (e ▸ r) (q d f n)

set_option maxHeartbeats 2000000
theorem memSingleRead_spec (h : Sys T σ) (m : MemRel T mem σ) (c : Can T (·.r) va n) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (al : va.toNat % 16 + n ≤ 16) (al' : feat σ .FEAT_LSE2 = false → va.toNat % n = 0) :
    AArch64_MemSingle_read__1 va n (plain (ty simd) true false nt true tc) a p σ = .ok (rdMem mem va n) (load σ T va n) := by
  refine WP.eq ?_
  have hc := h.toCfg
  have c0 := c.head (by omega)
  sail_run! [plain, isAligned _ n (by omega)] until [AArch64_TranslateAddress]
  all_goals first | omega | (simp_all; done) | skip
  all_goals
    refine trans_data h simd false nt _ c0 rfl fun d ⟨f1, f2⟩ ⟨n1, n2, n3, n4, n5⟩ => ?_
    sail_run! [f1, n1, n2, n3, n4, n5, hc.sample] until [PhysMemRead]
  all_goals first | (simp_all; done) | skip
  all_goals
    refine physRead_spec (fun j => mem (va + BitVec.ofNat 64 j)) c0 f2 (fun j hj => pa_add T va j (by omega) ▸ m _ (c j hj)) (fun v hv => ?_)
      ((record_data (simd := simd) rfl).trans (congrArg _ (load_eq (T := T) (va := va) (n := n) (by omega)))) (mem_load ..)
    sail_run
    refine ⟨ext_bytes fun j hj => ?_, rfl⟩
    rw [slice_rdMem _ _ _ _ hj, ← hv j hj]; ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi]; omega

theorem memSingleSet_spec {v : BitVec (n * 8)} (h : Sys T σ) (c : Can T (·.w) va n) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (al : va.toNat % 16 + n ≤ 16) (al' : feat σ .FEAT_LSE2 = false → va.toNat % n = 0) :
    AArch64_MemSingle_set__1 va n (plain (ty simd) false true nt true tc) a p v σ = .ok () (store σ T va (bytes n v)) := by
  refine WP.eq ?_
  have hc := h.toCfg
  have c0 := c.head (by omega)
  rw [store_eq _ _ _ (by simp [bytes]; omega)]
  sail_run! [plain, isAligned _ n (by omega)] until [AArch64_TranslateAddress]
  all_goals first | omega | (simp_all; done) | skip
  all_goals
    refine trans_data h simd true nt _ c0 rfl fun d ⟨f1, f2⟩ ⟨n1, n2, n3, n4, n5⟩ => ?_
    sail_run! [f1, n1, n2, n3, n4, n5, hc.sample] using [physWrite_spec simd c0 f2]
  all_goals first | (simp_all; done) | skip
  all_goals
    refine ⟨rfl, ?_⟩; congr 1; simp only [bytes]; refine List.map_congr_left fun j hj => ?_
    ext i hi; simp at hj; simp [← BitVec.getLsbD_eq_getElem, hi]; omega

end SailArm
