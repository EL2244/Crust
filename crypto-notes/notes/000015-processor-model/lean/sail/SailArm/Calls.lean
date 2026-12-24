import SailArm.Follows
import Compose.Core
import Isa.Bytes
/-! # Calls and segments on Sail's run -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

/-! ## Statements (trusted) -/

/-- The code lies below 2^55, in pages that can be read and executed (and so not written). -/
def Hosts (I : Isa.Image) (base : W) (T : Setup) : Prop :=
  base.toNat + I.bytes.length ≤ 2 ^ 55 ∧ ∀ a : W, (a - base).toNat < I.bytes.length → T.can (·.r) a ∧ T.can (·.x) a

/-- The processor has what the word at a needs. -/
def Has (T : Setup) (σ : St) (a : W) : Prop := ∀ w, CodeAt T a w σ → ∀ f ∈ needs w, f.holds T σ

/-- Our machine runs from s to s' with the events es under the observer o, for some choice of the values that it leaves unspecified, and Sail follows from σ step by step: after each step the states are
related (so no exception was taken), Sail has read and written the bytes of the events so far (by physical address), and changed no others.  What our states hold above bit 128 of vectors and bit 16 of
predicates is not said of Sail. -/
def Ran (T : Setup) (o : Observer) (s : State) (σ : St) (es : List Event) (s' : State) : Prop :=
  ∃ u, runM A64.fetch o es.length u s = some (s', es) ∧ ∀ k ≤ es.length, ∃ t ρ, runM A64.fetch o k u s = some (t, es.take k) ∧ sailSteps k σ = .ok () ρ ∧ Rel T t ρ ∧ Same T σ ρ ∧
    (∀ a, (∀ e ∈ es.take k, e.isStore → ∀ j < e.size, a ≠ T.pa (e.addr + BitVec.ofNat 64 j)) → ρ.mem[a]? = σ.mem[a]?) ∧
    ρ.accesses = σ.accesses ++ (es.take k).flatMap fun e => span T e.addr e.size e.isStore

/-- Image.Aapcs, for the run that Sail follows from any related state, on pages that allow the accesses of the signature and a processor that has the instructions of the trace -/
def AapcsOn (I : Isa.Image) (places : W → Prop) (o : Observer) (g : Sig) (spec : List (List Byte) → W → List (List Byte) → Prop) : Prop :=
  I.Possible places ∧ ∀ base, I.At places base → ∃ (trace : List W → List Event) (pad : List W → W → List Event) (regs : (Loc → W) → List Byte → Loc → W) (stack : (Loc → W) → List Byte → List Byte),
    (∀ x r, Image.Idle (pad x r)) ∧ ∀ T s σ, Rel T s σ → Hosts I base T → (∀ e ∈ trace (addrs g s.reg) ++ pad (addrs g s.reg) (s.reg link), Has T σ e.rip) →
      (∀ e, Safe (I.symbols base) I.program g s.reg e → Allowed T e) → (s.reg link).toNat < 2 ^ 55 →
      A64.Pre (I.symbols base) I.program g s → I.In base s.mem → Apart base I.bytes.length (floor g s.reg) g.stack →
      (∀ i a, g.args[i]? = some a → a.out = true → Apart base I.bytes.length (s.reg (A64.argReg i)) a.size) →
      ∃ s' es, Ran T o s σ es s' ∧ es = trace (addrs g s.reg) ++ pad (addrs g s.reg) s'.rip ∧
        A64.Post g s s' ∧
        spec (bufs g false s.reg s.mem) (s'.reg A64.ret) (bufs g true s.reg s'.mem) ∧
        (∀ e ∈ es, Safe (I.symbols base) I.program g s.reg e ∧ I.Runs base e) ∧
        (g.clears = true →
          (∀ l, l ≠ A64.ret → s'.reg l = regs s.reg (s.mem.bytes (floor g s.reg) g.stack) l) ∧
          s'.mem.bytes (floor g s.reg) g.stack = stack s.reg (s.mem.bytes (floor g s.reg) g.stack))

/-- Image.Valid, in the same way, for a contract that names its exit -/
def ValidOn (I : Isa.Image) (places : W → Prop) (o : Observer) (c : Contract) (f : List W → List W) (P : List W → Prop) : Prop :=
  c.exit ≠ .any ∧ I.Possible places ∧ ∀ base, I.At places base → ∃ (trace : (Nat → W) → List W → List Event) (pad : (Nat → W) → List W → W → List Event), (∀ β x r, Image.Idle (pad β x r)) ∧
    ∀ β x T s σ r, Rel T s σ → Hosts I base T → c.exit.Is (I.symbols base) β x (f x) r → r.toNat < 2 ^ 55 →
      (∀ e ∈ trace β (c.pub.map (x.getD · 0)) ++ pad β (c.pub.map (x.getD · 0)) r, Has T σ e.rip) → (∀ e, Event.Safe β (c.all I.program) e → Allowed T e) →
      Layout (I.symbols base) I.program c β → c.Pre (I.symbols base) I.program β x s → P x →
      I.In base s.mem → (∀ r ∈ c.regions, r.w = true → Apart base I.bytes.length (addr β r.base r.lo) (r.hi - r.lo)) →
      ∃ s' es, Ran T o s σ es s' ∧ es = trace β (c.pub.map (x.getD · 0)) ++ pad β (c.pub.map (x.getD · 0)) s'.rip ∧
        c.Post (I.symbols base) I.program β x (f x) s s' ∧ ∀ e ∈ es, Event.Safe β (c.all I.program) e ∧ I.Runs base e

/-- Sail as the processor of Compose, for other contracts; the instructions that run lie at addresses with K -/
def OnSail (I : Isa.Image) (base : W) (o : Observer) (K : W → Prop) : Compose.Cpu := fun s may Q => I.In base s.mem →
  ∀ T σ, Rel T s σ → Hosts I base T → (∀ a, K a → Has T σ a) → (∀ st a, may st a → T.can (if st then (·.w) else (·.r)) a) →
    ∃ s' es, Ran T o s σ es s' ∧ Q s' ∧ ∀ e ∈ es, I.Runs base e ∧ K e.rip ∧ ∀ j < e.size, may e.isStore (e.addr + BitVec.ofNat 64 j)

/-- The premises on Sail can hold for every state of ours whose flags are bits, with the code in the first 2 MB, loads from the first 4 MB and stores to the upper half of them. -/
def Hosted (I : Isa.Image) (base : W) : Prop := ∀ s : State, (∀ l ∈ [nLoc, zLoc, cLoc, vLoc, ditLoc], (s.reg l).toNat < 2) →
  ∃ T σ, Rel T s σ ∧ Hosts I base T ∧ (∀ a, Has T σ a) ∧ ∀ e : Event, e.size = 0 ∨ e.addr.toNat + e.size ≤ 2 ^ 22 ∧ (e.isStore → 2 ^ 21 ≤ e.addr.toNat) → Allowed T e

/-! ## Proofs -/

theorem runM_take (h : runM F o n u s = some (s', es)) (k e) (he : es[k]? = some e) : ∃ t, runM F o k u s = some (t, es.take k) ∧ t.rip = e.rip := by
  induction k generalizing n u s es with
  | zero =>
    cases n with
    | zero => cases h; cases he
    | succ n => obtain ⟨_, _, _, a, _, rfl⟩ := runsM.succ h; cases he; exact ⟨s, rfl, (step_at a).symm⟩
  | succ k ih =>
    cases n with
    | zero => cases h; cases he
    | succ n =>
      obtain ⟨_, _, _, a, b, rfl⟩ := runsM.succ h
      obtain ⟨t, c, d⟩ := ih b he
      exact ⟨t, by simp only [runM, a, c, List.take_succ_cons], d⟩

theorem take_all {G : W → Prop} (h : runM F o n u s = some (s', es)) (g : ∀ e ∈ es, G e.rip) (g' : G s'.rip) (k) (l : k ≤ es.length) : ∃ t, runM F o k u s = some (t, es.take k) ∧ G t.rip := by
  by_cases c : k < es.length
  · obtain ⟨t, a, b⟩ := runM_take h k _ (List.getElem?_eq_getElem c); exact ⟨t, a, b ▸ g _ (List.getElem_mem c)⟩
  · cases Nat.le_antisymm l (Nat.le_of_not_lt c); exact ⟨s', by rw [List.take_length, runM_length h]; exact h, g'⟩
theorem carry {I : Isa.Image} {base : W} {Q : State → List Event → Prop} (R : Rel T s σ) (H : Hosts I base T)
    (h : ∀ u, ∃ n s' es, runM A64.fetch o n u s = some (s', es) ∧ Q s' es) (k : ∀ s' es, Q s' es → s'.rip.toNat < 2 ^ 55 ∧ ∀ e ∈ es, Allowed T e ∧ I.Runs base e ∧ Has T σ e.rip) :
    ∃ s' es, Ran T o s σ es s' ∧ Q s' es := by
  obtain ⟨u, F⟩ := follows T o s σ R
  obtain ⟨n, s', es, r, q⟩ := h u
  obtain ⟨b, E⟩ := k _ _ q
  have low (e) (he : e ∈ es) : e.rip.toNat < 2 ^ 55 := by
    have := (E e he).2.1; have := H.1; have := e.rip.isLt
    simp only [Image.Runs, BitVec.toNat_sub] at *; omega
  refine ⟨s', es, ⟨u, runM_length r ▸ r, fun j l => ?_⟩, q⟩
  obtain ⟨t, c, d⟩ := take_all (G := (·.toNat < 2 ^ 55)) r low b j l
  obtain ⟨ρ, a⟩ := F j t _ c d fun e m => let ⟨x, y, z⟩ := E e (List.mem_of_mem_take m); ⟨x, low e (List.mem_of_mem_take m), (H.2 _ y).1, (H.2 _ y).2, z⟩
  exact ⟨t, ρ, c, a⟩

theorem aapcs_on {I : Isa.Image} (h : I.Aapcs places o g spec) : AapcsOn I places o g spec := ⟨h.2.1, fun base b =>
  let ⟨trace, pad, regs, stack, i, h⟩ := h.2.2 base b
  ⟨trace, pad, regs, stack, i, fun _ s _ R H N A l p m a a' => carry R H (fun u => h s u p m a a') fun _ _ q =>
    ⟨q.2.1.rip ▸ l, fun e he => ⟨A e (q.2.2.2.1 e he).1, (q.2.2.2.1 e he).2, N e (q.2.1.rip ▸ q.1 ▸ he)⟩⟩⟩⟩
theorem exit_eq {v : Val} (n : v ≠ .any) (a : v.Is env β x y r) (b : v.Is env β x y r') : r' = r := by cases v <;> first | exact b.trans a.symm | exact absurd rfl n
theorem valid_on {I : Isa.Image} {P : List W → Prop} (a64 : I.a64 = true) (n : c.exit ≠ .any) (h : I.Valid places o c f P) : ValidOn I places o c f P := ⟨n, h.1, fun base b =>
  let ⟨trace, pad, i, h⟩ := h.2 base b
  ⟨trace, pad, i, fun β x _ s _ _ R H X l N A L p q m a => carry R H (fun u => by simpa only [Image.fetch, a64, if_true] using h β x s u L p q m a) fun _ _ q =>
    have z := exit_eq n X q.2.1.rip
    ⟨z ▸ l, fun e he => ⟨A e (q.2.2 e he).1, (q.2.2 e he).2, N e (z ▸ q.1 ▸ he)⟩⟩⟩⟩
theorem on_sail {I : Isa.Image} {base : W} {K : W → Prop} {may : Compose.May} {Q : State → Prop} (h : I.In base s.mem → ∀ u, ∃ n s' es, runM A64.fetch o n u s = some (s', es) ∧
    (Q s' ∧ ∀ e ∈ es, I.Runs base e ∧ K e.rip ∧ ∀ j < e.size, may e.isStore (e.addr + BitVec.ofNat 64 j)) ∧ s'.rip.toNat < 2 ^ 55) : OnSail I base o K s may Q := fun m _ _ R H N M =>
  let ⟨s', es, a, b⟩ := carry R H (h m) fun _ _ q => ⟨q.2, fun e he => ⟨fun j hj => M _ _ ((q.1.2 e he).2.2 j hj), (q.1.2 e he).1, N _ (q.1.2 e he).2.1⟩⟩
  ⟨s', es, a, b.1⟩

theorem hosted {I : Isa.Image} {base : W} (small : base.toNat + I.bytes.length ≤ 2 ^ 21) : Hosted I base := fun s bits => by
  obtain ⟨σ, R, N⟩ := witness s bits
  have pg (va : W) (h : va.toNat < 2 ^ 21) : twoBlocks.at va = some ⟨0x40000000 + 4096 * (va.toNat / 4096), true, false, true⟩ := if_pos (by omega)
  have pg' (va : W) (h : 2 ^ 21 ≤ va.toNat) (h' : va.toNat < 2 ^ 22) : twoBlocks.at va = some ⟨0x40000000 + 4096 * (va.toNat / 4096), true, true, false⟩ := (if_neg (by omega)).trans (if_pos (by omega))
  refine ⟨twoBlocks, σ, R, ⟨by omega, fun a l => ?_⟩, fun _ _ _ f _ => N f, fun e h j hj => ?_⟩
  · have l : a.toNat < 2 ^ 21 := by have := a.isLt; simp only [BitVec.toNat_sub] at l; omega
    exact ⟨⟨_, pg a l, rfl⟩, ⟨_, pg a l, rfl⟩⟩
  · obtain ⟨h, h'⟩ := h.resolve_left (by omega)
    have t : (e.addr + BitVec.ofNat 64 j).toNat = e.addr.toNat + j := by simp; omega
    by_cases c : (e.addr + BitVec.ofNat 64 j).toNat < 2 ^ 21
    · cases st : e.isStore
      · exact ⟨_, pg _ c, rfl⟩
      · have := h' st; omega
    · cases e.isStore <;> exact ⟨_, pg' _ (by omega) (by omega), rfl⟩

end SailArm
