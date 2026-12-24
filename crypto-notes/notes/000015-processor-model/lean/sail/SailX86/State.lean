import SailX86.Relation
import SailX86.Tactic
/-! # Updates of Sail's state, and what they keep -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
theorem Sys.toTotal (h : Sys T σ) : Total σ := h.toCfg.toTotal
def setByte (σ : St) (p : Nat) (b : Byte) : St := { σ with mem := σ.mem.insert p b }
/-- bytes stored at va, va + 1, .. -/
def store (σ : St) (T : Setup) (va : W) : List Byte → St
  | [] => σ
  | b :: r => store (setByte σ (T.pa va) b) T (va + 1) r

def free (r : Register) : Bool := scratch r && r != ss_shadow && r != __mxcsr
theorem ne_of_pred {p : Register → Bool} (h : p r = true) (h' : p r' = false) : r ≠ r' := fun e => by subst e; simp [h] at h'
theorem scratch_of_work (h : work r = true) : scratch r = true := by simp [scratch, h]
theorem scratch_of_free (h : free r = true) : scratch r = true := by simp [free] at h; exact h.1.1
@[sail_simp] theorem get_setByte (σ p b r) : get (setByte σ p b) r = get σ r := rfl
theorem regs_store (σ : St) (T va bs) : (store σ T va bs).regs = σ.regs := by
  induction bs generalizing σ va with
  | nil => rfl
  | cons b r ih => exact ih _ _
@[sail_simp] theorem get_store (σ T va bs r) : get (store σ T va bs) r = get σ r := by simp only [get, regs_store]
def setG (σ : St) (n : Nat) (v : W) : St := set σ GPR ((get σ GPR).set! n v)
theorem get_setG (σ n v r) (h : GPR ≠ r) : get (setG σ n v) r = get σ r := get_set_ne _ _ h
@[sail_simp] theorem mem_setG (σ n v) : (setG σ n v).mem = σ.mem := rfl
open Lean Meta in
simproc getSetG (get (setG _ _ _) _) := fun e => do
  let_expr get s r := e | return .continue
  let_expr setG σ n v := s | return .continue
  unless r.isConst && !r.isConstOf ``GPR do return .continue
  return .visit { expr := mkApp2 (mkConst ``get) σ r, proof? := mkApp5 (mkConst ``get_setG) σ n v r (mkApp3 (mkConst ``reg_ne) (mkConst ``GPR) r rflFalse) }
theorem G_set' (σ r v n) (h : r ≠ GPR) : G (set σ r v) n = G σ n := by unfold G; rw [get_set_ne _ _ h]
open Lean Meta in
simproc set_G (G (set _ _ _) _) := fun e => do
  let_expr G s n := e | return .continue
  let_expr set σ r v := s | return .continue
  unless r.isConst && !r.isConstOf ``GPR do return .continue
  return .visit { expr := mkApp2 (mkConst ``G) σ n, proof? := mkApp5 (mkConst ``G_set') σ r v n (mkApp3 (mkConst ``reg_ne) r (mkConst ``GPR) rflFalse) }
attribute [sail_simp] getSetG set_G
@[sail_simp] theorem G_store (σ T va bs m) : G (store σ T va bs) m = G σ m := by simp only [G, get_store]
theorem G_setG (σ v) (h : n < 16) (h' : m < 16) : G (setG σ n v) m = if n = m then v else G σ m := by
  unfold G setG; rw [get_set_same]; split
  · subst_vars; simp [h]
  · simp [*]
def setZ (σ : St) (n : Nat) (v : BitVec 512) : St := set σ ZMM ((get σ ZMM).set! n v)
theorem get_setZ (σ n v r) (h : ZMM ≠ r) : get (setZ σ n v) r = get σ r := get_set_ne _ _ h
@[sail_simp] theorem mem_setZ (σ n v) : (setZ σ n v).mem = σ.mem := rfl
open Lean Meta in
simproc getSetZ (get (setZ _ _ _) _) := fun e => do
  let_expr get s r := e | return .continue
  let_expr setZ σ n v := s | return .continue
  unless r.isConst && !r.isConstOf ``ZMM do return .continue
  return .visit { expr := mkApp2 (mkConst ``get) σ r, proof? := mkApp5 (mkConst ``get_setZ) σ n v r (mkApp3 (mkConst ``reg_ne) (mkConst ``ZMM) r rflFalse) }
theorem Z_set' (σ r v n) (h : r ≠ ZMM) : Z (set σ r v) n = Z σ n := by unfold Z; rw [get_set_ne _ _ h]
open Lean Meta in
simproc set_Z (Z (set _ _ _) _) := fun e => do
  let_expr Z s n := e | return .continue
  let_expr set σ r v := s | return .continue
  unless r.isConst && !r.isConstOf ``ZMM do return .continue
  return .visit { expr := mkApp2 (mkConst ``Z) σ n, proof? := mkApp5 (mkConst ``Z_set') σ r v n (mkApp3 (mkConst ``reg_ne) r (mkConst ``ZMM) rflFalse) }
attribute [sail_simp] getSetZ set_Z
@[sail_simp] theorem Z_store (σ T va bs m) : Z (store σ T va bs) m = Z σ m := by simp only [Z, get_store]
theorem Z_setZ (σ v) (h : n < 32) (h' : m < 32) : Z (setZ σ n v) m = if n = m then v else Z σ m := by
  unfold Z setZ; rw [get_set_same]; split
  · subst_vars; simp [h]
  · simp [*]
def setK (σ : St) (n : Nat) (v : W) : St := set σ KREG ((get σ KREG).set! n v)
theorem get_setK (σ n v r) (h : KREG ≠ r) : get (setK σ n v) r = get σ r := get_set_ne _ _ h
@[sail_simp] theorem mem_setK (σ n v) : (setK σ n v).mem = σ.mem := rfl
open Lean Meta in
simproc getSetK (get (setK _ _ _) _) := fun e => do
  let_expr get s r := e | return .continue
  let_expr setK σ n v := s | return .continue
  unless r.isConst && !r.isConstOf ``KREG do return .continue
  return .visit { expr := mkApp2 (mkConst ``get) σ r, proof? := mkApp5 (mkConst ``get_setK) σ n v r (mkApp3 (mkConst ``reg_ne) (mkConst ``KREG) r rflFalse) }
theorem K_set' (σ r v n) (h : r ≠ KREG) : K (set σ r v) n = K σ n := by unfold K; rw [get_set_ne _ _ h]
open Lean Meta in
simproc set_K (K (set _ _ _) _) := fun e => do
  let_expr K s n := e | return .continue
  let_expr set σ r v := s | return .continue
  unless r.isConst && !r.isConstOf ``KREG do return .continue
  return .visit { expr := mkApp2 (mkConst ``K) σ n, proof? := mkApp5 (mkConst ``K_set') σ r v n (mkApp3 (mkConst ``reg_ne) r (mkConst ``KREG) rflFalse) }
attribute [sail_simp] getSetK set_K
@[sail_simp] theorem K_store (σ T va bs m) : K (store σ T va bs) m = K σ m := by simp only [K, get_store]
theorem K_setK (σ v) (h : n < 8) (h' : m < 8) : K (setK σ n v) m = if n = m then v else K σ m := by
  unfold K setK; rw [get_set_same]; split
  · subst_vars; simp [h]
  · simp [*]
@[sail_simp] theorem G_setZ (σ n z m) : G (setZ σ n z) m = G σ m := G_set' _ _ _ _ (by decide +kernel)
@[sail_simp] theorem G_setK (σ n z m) : G (setK σ n z) m = G σ m := G_set' _ _ _ _ (by decide +kernel)
@[sail_simp] theorem Z_setG (σ n z m) : Z (setG σ n z) m = Z σ m := Z_set' _ _ _ _ (by decide +kernel)
@[sail_simp] theorem Z_setK (σ n z m) : Z (setK σ n z) m = Z σ m := Z_set' _ _ _ _ (by decide +kernel)
@[sail_simp] theorem K_setG (σ n z m) : K (setG σ n z) m = K σ m := K_set' _ _ _ _ (by decide +kernel)
@[sail_simp] theorem K_setZ (σ n z m) : K (setZ σ n z) m = K σ m := K_set' _ _ _ _ (by decide +kernel)

theorem Total.of_regs {σ τ : St} (h : Total σ) (e : τ.regs = σ.regs) : Total τ := fun r => e ▸ h r
theorem Total.store (h : Total σ) : Total (store σ T va bs) := h.of_regs (regs_store ..)
theorem Cfg.congr (h : Cfg σ) (t : Total τ) (e : ∀ r, free r = false → get τ r = get σ r) : Cfg τ := by
  cases h
  constructor <;> first | assumption | (simp (disch := decide +kernel) only [e]; assumption)
theorem Cfg.set (h : Cfg σ) (hr : free r = true) : Cfg (set σ r v) := h.congr (h.toTotal.set _ _) fun _ e => get_set_ne _ _ (ne_of_pred hr e)
theorem Cfg.set_ss_shadow (h : Cfg σ) : Cfg (SailX86.set σ ss_shadow (0 : Nat)) := by
  have t := h.toTotal
  cases h; constructor <;> first | exact t.set _ _ | (simp only [getSet]; first | done | assumption)
theorem Cfg.set___mxcsr {v : BitVec 32} (h : Cfg σ) (a : v.extractLsb' 16 16 = 0#16) : Cfg (SailX86.set σ __mxcsr v) := by
  have t := h.toTotal
  cases h; constructor <;> first | exact t.set _ _ | (simp only [getSet]; first | done | assumption)
theorem Cfg.store (h : Cfg σ) : Cfg (store σ T va bs) := h.congr h.toTotal.store fun _ _ => get_store ..
theorem Same.refl : Same T σ σ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
theorem Same.trans (a : Same T σ τ) (b : Same T τ υ) : Same T σ υ :=
  ⟨fun r h => (b.regs r h).trans (a.regs r h), fun p h => (b.tables p h).trans (a.tables p h)⟩
theorem Sys.of_same (h : Sys T σ) (s : Same T σ τ) (c : Cfg τ) : Sys T τ := ⟨c, fun υ s' => h.mmu υ (s.trans s')⟩
theorem Need.of_same {f : Need} (s : Same T σ τ) (h : f.holds σ) : f.holds τ := by
  have e := s.regs
  cases f <;> simp (disch := decide +kernel) only [Need.holds, e] <;> exact h
theorem same_set (hr : scratch r = true) : Same T σ (set σ r v) := ⟨fun _ e => get_set_ne _ _ (ne_of_pred hr e), fun _ _ => rfl⟩
theorem Same.set (h : Same T σ τ) (hr : scratch r = true) : Same T σ (set τ r v) := h.trans (same_set hr)
theorem Sys.set (h : Sys T σ) (hr : free r = true) : Sys T (set σ r v) := h.of_same (same_set (scratch_of_free hr)) (h.toCfg.set hr)
theorem Sys.set_ss_shadow (h : Sys T σ) : Sys T (SailX86.set σ ss_shadow (0 : Nat)) := h.of_same (same_set (by decide +kernel)) h.toCfg.set_ss_shadow
theorem Sys.set___mxcsr {v : BitVec 32} (h : Sys T σ) (a : v.extractLsb' 16 16 = 0#16) : Sys T (SailX86.set σ __mxcsr v) := h.of_same (same_set (by decide +kernel)) (h.toCfg.set___mxcsr a)
theorem MemRel.set (h : MemRel T m σ) : MemRel T m (set σ r v) := h
def Keeps (σ τ : St) : Prop := ∀ r, work r = false → get τ r = get σ r
theorem Keeps.refl : Keeps σ σ := fun _ _ => rfl
theorem Keeps.set (h : Keeps σ τ) (hr : work r = true) : Keeps σ (set τ r v) := fun x e => (get_set_ne _ _ (ne_of_pred hr e)).trans (h x e)
theorem Keeps.store (h : Keeps σ τ) : Keeps σ (store τ T va bs) := fun x e => (get_store ..).trans (h x e)
/-- The instruction that is being decoded -/
def Code (T : Setup) (pc : W) (bs : List Byte) (σ : St) : Prop := CodeAt T pc bs σ ∧ get σ insn_start = pc
theorem Code.set (h : Code T pc bs σ) (hr : work r = true) : Code T pc bs (set σ r v) := ⟨h.1, (get_set_ne _ _ (ne_of_pred hr (by decide +kernel))).trans h.2⟩
theorem Total.setG (h : Total σ) : Total (setG σ n v) := h.set _ _
theorem Cfg.setG (h : Cfg σ) : Cfg (setG σ n v) := h.set (by decide +kernel)
theorem Sys.setG (h : Sys T σ) : Sys T (setG σ n v) := h.set (by decide +kernel)
theorem MemRel.setG (h : MemRel T m σ) : MemRel T m (setG σ n v) := h
theorem Keeps.setG (h : Keeps σ τ) : Keeps σ (setG τ n v) := h.set (by decide +kernel)
theorem Same.setG (h : Same T σ τ) : Same T σ (setG τ n v) := h.set (by decide +kernel)
theorem Code.setG (h : Code T pc bs σ) : Code T pc bs (setG σ n v) := h.set (by decide +kernel)
theorem Total.setZ (h : Total σ) : Total (setZ σ n v) := h.set _ _
theorem Cfg.setZ (h : Cfg σ) : Cfg (setZ σ n v) := h.set (by decide +kernel)
theorem Sys.setZ (h : Sys T σ) : Sys T (setZ σ n v) := h.set (by decide +kernel)
theorem MemRel.setZ (h : MemRel T m σ) : MemRel T m (setZ σ n v) := h
theorem Keeps.setZ (h : Keeps σ τ) : Keeps σ (setZ τ n v) := h.set (by decide +kernel)
theorem Same.setZ (h : Same T σ τ) : Same T σ (setZ τ n v) := h.set (by decide +kernel)
theorem Code.setZ (h : Code T pc bs σ) : Code T pc bs (setZ σ n v) := h.set (by decide +kernel)
theorem Total.setK (h : Total σ) : Total (setK σ n v) := h.set _ _
theorem Cfg.setK (h : Cfg σ) : Cfg (setK σ n v) := h.set (by decide +kernel)
theorem Sys.setK (h : Sys T σ) : Sys T (setK σ n v) := h.set (by decide +kernel)
theorem MemRel.setK (h : MemRel T m σ) : MemRel T m (setK σ n v) := h
theorem Keeps.setK (h : Keeps σ τ) : Keeps σ (setK τ n v) := h.set (by decide +kernel)
theorem Same.setK (h : Same T σ τ) : Same T σ (setK τ n v) := h.set (by decide +kernel)
theorem Code.setK (h : Code T pc bs σ) : Code T pc bs (setK σ n v) := h.set (by decide +kernel)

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
theorem forM_write (σ : St) (p : Nat) (bs : List Byte) :
    (List.forM (bs.zipIdx.map fun x : Byte × Nat => (p + x.2, x.1)) fun ((a, v) : Nat × Byte) => (PreSail.writeByte a v : SailM _)) σ = .ok () (storeP σ p bs) := by
  induction bs generalizing σ p with
  | nil => rfl
  | cons b r ih =>
    have := ih (setByte σ p b) (p + 1)
    rw [List.zipIdx_cons, List.zipIdx_succ, List.map_cons, List.map_map, storeP, ← this]
    have : ((fun x : Byte × Nat => (p + x.2, x.1)) ∘ fun ((a, i) : Byte × Nat) => (a, i + 1)) = fun x : Byte × Nat => (p + 1 + x.2, x.1) := by funext x; simp; omega
    rw [this]; rfl
theorem writeBytes_spec (σ : St) (p : Nat) (v : BitVec (8 * n)) : (PreSail.writeBytes p v : SailM _) σ = .ok true (storeP σ p (bytes n v)) := by
  have : List.ofFn (fun i : Fin n => (p + i.val, v.extractLsb' (8 * i.val) 8)) = (bytes n v).zipIdx.map fun x => (p + x.2, x.1) := by
    apply List.ext_getElem <;> simp [bytes]
  have e := forM_write σ p (bytes n v)
  simp only [PreSail.writeBytes, this, Bind.bind, EStateM.bind] at *; rw [e]; rfl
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
  ⟨fun _ _ => get_store .., fun p t => mem_store_other _ _ _ fun j hj e => by
    obtain ⟨a, ha, wa⟩ := c j hj
    simp only [Setup.pa, ha, Option.map_some, Option.getD_some] at e
    exact (T.wr _ _ ha wa).2.2 _ (Nat.mod_lt _ (by omega)) (e ▸ t)⟩
theorem Same.store (h : Same T σ τ) (c : Can T (·.w) va bs.length) : Same T σ (store τ T va bs) := h.trans (same_store c)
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
theorem getLsbD_rdMem (m : Mem) (va : W) (n i : Nat) : (rdMem m va n).getLsbD i = (decide (i < n * 8) && (m (va + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)) := by
  by_cases h : i < n * 8
  · rw [← slice_rdMem m va n (i / 8) (by omega)]; simp [h, Nat.mod_lt, Nat.div_add_mod]
  · simp [h, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]
/-- a part of an access -/
theorem rdMem_sub (m : Mem) (va : W) (N k n : Nat) (h : k + n ≤ N) : rdMem m (va + BitVec.ofNat 64 k) n = (rdMem m va N).extractLsb' (8 * k) (n * 8) := by
  ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', getLsbD_rdMem, hi, show 8 * k + i < N * 8 by omega, decide_true, Bool.true_and]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (8 * k + i) / 8 = k + i / 8 by omega, show (8 * k + i) % 8 = i % 8 by omega]
theorem rdMem_first (m : Mem) (va : W) (N n : Nat) (h : n < N) : rdMem m va n = (rdMem m va N).extractLsb' 0 (n * 8) := by
  simpa using rdMem_sub m va N 0 n (by omega)
theorem word_eq (m : Mem) (a : W) (n i : Nat) : m.word a n i = (rdMem m a n).extractLsb' (64 * i) 64 := by
  have : m.word a n i = (rdMem m (a + BitVec.ofNat 64 (8 * i)) (min 8 (n - 8 * i))).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq; simp [Mem.word, toNat_rdMem]
  rw [this]; ext j hj
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, getLsbD_rdMem, hj, decide_true, Bool.true_and]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show (64 * i + j) / 8 = 8 * i + j / 8 by omega, show (64 * i + j) % 8 = j % 8 by omega]
  congr 1; apply decide_eq_decide.2; omega
theorem byteOf_eq (ws : List W) (j : Nat) : byteOf ws j = (ws.getD (j / 8) 0).extractLsb' (8 * (j % 8)) 8 := by
  apply BitVec.eq_of_toNat_eq; simp [byteOf]
@[sail_simp] theorem slice_wide (x : BitVec n) (h : lo + k ≤ m) : (x.setWidth m).extractLsb' lo k = x.extractLsb' lo k := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, show lo + i < m by omega]
@[sail_simp] theorem wide_slice (x : BitVec n) (h : m ≤ k) : (x.extractLsb' lo k).setWidth m = x.extractLsb' lo m := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, hi, show i < k by omega]
@[sail_simp] theorem slice_app_lo (x : BitVec n) (y : BitVec m) (h : lo + k ≤ m) : @BitVec.extractLsb' (no_index (n + m)) lo k (@HAppend.hAppend _ _ (no_index (BitVec (n + m))) _ x y) = y.extractLsb' lo k := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, hi, show lo + i < m by omega]
@[sail_simp] theorem slice_app_hi (x : BitVec n) (y : BitVec m) (h : m ≤ lo) : @BitVec.extractLsb' (no_index (n + m)) lo k (@HAppend.hAppend _ _ (no_index (BitVec (n + m))) _ x y) = x.extractLsb' (lo - m) k := by
  ext i hi; simp [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, hi, show ¬ lo + i < m by omega, show lo + i - m = lo - m + i by omega]

set_option allowUnsafeReducibility true in
attribute [irreducible] set get setG setZ setK store G Z K

end SailX86
