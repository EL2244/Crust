import SailX86.Call
import SailX86.State
import Isa.LinkSound
/-! # From runs of our model to calls on Sail -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem step_parts (h : stepM X86.fetch o u s = some (s', e)) : ∃ i n μ, current s = some (i, n) ∧ i.effect = some μ ∧
    Micro.step { μ with leaks := μ.leaks ++ (i.seenBy o).shown μ } (fun _ => 0) (s.rip + BitVec.ofNat 64 n) u s = some (s', e) := by
  cases d : current s with
  | none => unfold current at d; simp [stepM, Isa.Core.step, Env.seenBy, X86.fetch, d] at h
  | some z =>
    unfold current at d
    simp only [stepM, Isa.Core.step, Env.seenBy, X86.fetch, d, Option.map_some, sem, effect_seenBy] at h
    cases m : z.1.effect with
    | none => simp [m] at h
    | some μ => exact ⟨z.1, z.2, μ, rfl, m, by simpa only [m, Option.map_some] using h⟩
theorem mask_shown (ho : .accessMask ∈ o) (h : stepM X86.fetch o u s = some (s', e)) (c : current s = some (i, n)) (a : Shows.accessMask i ≠ []) :
    e.leaks.getD (maskAt o i) 0 = s.reg (Loc.k i.mask) := by
  obtain ⟨_, _, μ, c', m, h⟩ := step_parts h
  cases c.symm.trans c'
  have k : Shows.accessMask i = [.reg (Loc.k i.mask)] := by
    unfold Shows.accessMask at a ⊢; split at a
    · rename_i b; rw [if_pos b, Vec.kreg]
    · exact absurd rfl a
  obtain ⟨ld, l⟩ : ∃ ld, e.leaks = (μ.leaks ++ (i.seenBy o).shown μ).map (E.eval (fun _ => 0) (s.rip + BitVec.ofNat 64 n) s.reg ld) := by
    unfold Micro.step at h
    obtain ⟨_, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h; cases μ.acc <;> exact ⟨_, rfl⟩
  have sh : (i.seenBy o).shown μ = ([LeakRule.reload, .prefetch, .bitMask].flatMap fun r => if o.contains r then r.shows i μ else []) ++ (.reg (Loc.k i.mask) ::
      (LeakRule.all.drop 4).flatMap fun r => if o.contains r then r.shows i μ else []) := by
    simp only [Instr.shown, shows_seenBy]
    show List.flatMap _ ([LeakRule.reload, .prefetch, .bitMask] ++ .accessMask :: LeakRule.all.drop 4) = _
    rw [List.flatMap_append, List.flatMap_cons (x := LeakRule.accessMask), show (i.seenBy o).sees = o from rfl, if_pos (List.contains_iff_mem.2 ho), show LeakRule.shows i μ .accessMask = _ from k]; rfl
  rw [l, sh, ← List.append_assoc, maskAt, m, Option.map_some, Option.getD_some, List.map_append, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp; rfl
theorem code_kept (h : stepM X86.fetch o u s = some (s', e)) (A : Allowed T e) : e.rip = s.rip ∧ ∀ a, T.can (·.x) a → s'.mem a = s.mem a := by
  obtain ⟨_, _, _, -, -, h⟩ := step_parts h
  refine ⟨(Link.step_mem h).1, fun a ⟨y, hy, x⟩ => (Link.step_mem h).2 a fun st l => ?_⟩
  have := A _ l
  rw [if_pos st, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  obtain ⟨z, hz, w⟩ := this
  rw [hy] at hz; cases hz; exact (T.wr _ _ hy w).2.1 x
theorem rip_eq (base : W) (e : Event) : e.rip = base + BitVec.ofNat 64 (e.rip - base).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
theorem bytes_kept {m m' : Mem} (H : Pages T I base) (k : ∀ a, T.can (·.x) a → m' a = m a) (r : I.Runs base e) :
    m'.bytes e.rip 15 = m.bytes e.rip 15 ∧ ∀ j < 15, T.can (·.r) (e.rip + BitVec.ofNat 64 j) ∧ T.can (·.x) (e.rip + BitVec.ofNat 64 j) := by
  have c (j) (hj : j < 15) := H ((e.rip - base).toNat + j) (by unfold Image.Runs at r; omega)
  simp only [BitVec.ofNat_add, ← BitVec.add_assoc, ← rip_eq] at c
  exact ⟨List.map_congr_left fun j hj => k _ (c j (List.mem_range.1 hj)).2, c⟩
theorem stays {m : Mem} (H : Pages T I base) : ∀ {n u s s' es}, (∀ a, T.can (·.x) a → s.mem a = m a) → runM X86.fetch o n u s = some (s', es) →
    (∀ e ∈ es, Allowed T e ∧ I.Runs base e ∧ Has σ m e.rip) → Stays T σ o n u s
  | 0, _, _, _, _, _, _, _ => trivial
  | n + 1, u, s, s', es, k, a, E => by
    unfold runM at a
    split at a; · cases a
    rename_i s1 e h1
    split at a; · cases a
    rename_i s2 es' h2
    cases a
    obtain ⟨A, r, g⟩ := E e (.head _)
    obtain ⟨er, k1⟩ := code_kept h1 A
    obtain ⟨b1, b2⟩ := bytes_kept H k r
    intro _ _ h
    cases h1.symm.trans h
    refine ⟨⟨A, fun i n c => ⟨fun j hj => er ▸ b2 j (by have := (Link.decode_take c).2.1; omega), ?_⟩⟩, stays H (fun a x => (k1 a x).trans (k a x)) h2 fun e' he => E e' (.tail _ he)⟩
    have := g i n
    unfold current at c; rw [← er, b1] at *; exact this c
theorem Walk.goes (ho : .accessMask ∈ o) {m : Mem} {F : Event → Prop} (H : Pages T I base) (w : Walk T o s σ es s' τ) (k : ∀ a, T.can (·.x) a → s.mem a = m a)
    (E : ∀ e ∈ es, Allowed T e ∧ I.Runs base e ∧ F e) : Goes T o I base m F s σ es s' τ := by
  induction w with
  | done r => exact .done r
  | @more s σ i n u s1 e σ1 es s' τ r c h1 a b f l w ih =>
    obtain ⟨A, q, g⟩ := E e (.head _)
    obtain ⟨er, k1⟩ := code_kept h1 A
    have d : decode (m.bytes e.rip 15) = some (i, n) := by rw [← (bytes_kept H k q).1, er]; exact c
    have : due i s e = dueAt o m e := funext fun j => propext ⟨fun x => ⟨i, n, d, x.1, fun a b => mask_shown ho h1 c a ▸ x.2 a b⟩, fun ⟨_, _, d', x, y⟩ => by
      cases d.symm.trans d'; exact ⟨x, fun a b => mask_shown ho h1 c a ▸ y a b⟩⟩
    exact .more r h1 q g a b f (this ▸ l) (ih (fun a x => (k1 a x).trans (k a x)) fun e' he => E e' (.tail _ he))
/-- What holds of all runs of ours on the image holds of the run that Sail follows. -/
theorem carry (S : Walks) (ho : .accessMask ∈ o) {F : Event → Prop} {Q : State → List Event → Prop} (R : Rel T s σ) (H : Pages T I base) (A : ∀ e, F e → Allowed T e)
    (G : ∀ u, ∃ n s' es, runM X86.fetch o n u s = some (s', es) ∧ Q s' es ∧ ∀ e ∈ es, F e ∧ I.Runs base e) (N : ∀ s' es, Q s' es → ∀ e ∈ es, F e → Has σ s.mem e.rip) :
    ∃ τ s' es, Goes T o I base s.mem F s σ es s' τ ∧ Q s' es := by
  obtain ⟨u, S⟩ := S T o s σ R
  obtain ⟨n, s', es, r, q, E⟩ := G u
  obtain ⟨τ, w⟩ := S n s' es r (stays H (fun _ _ => rfl) r fun e he => ⟨A e (E e he).1, (E e he).2, N _ _ q e he (E e he).1⟩)
  exact ⟨τ, s', es, w.goes ho H (fun _ _ => rfl) fun e he => ⟨A e (E e he).1, (E e he).2, (E e he).1⟩, q⟩

theorem sysV_of (S : Walks) (ho : .accessMask ∈ o) (h : I.SysV al o g spec) : SysVOn I al o g spec := ⟨h.2.1, fun base hb => by
  obtain ⟨tr, pad, regs, stack, idle, h⟩ := h.2.2 base hb
  refine ⟨tr, pad, regs, stack, idle, fun T σ s R H N A p i a b => ?_⟩
  obtain ⟨τ, s', _, x, rfl, z⟩ := carry S ho R H A (fun u => let ⟨n, s', es, r, e, q1, q2, q3, q4⟩ := h s u p i a b; ⟨n, s', es, r, And.intro e (And.intro q1 (And.intro q2 q4)), q3⟩)
    fun _ _ q e he _ => N e (q.2.1.rip ▸ q.1 ▸ he)
  exact ⟨τ, s', x, z⟩⟩
theorem exit_eq {v : Val} (n : v ≠ .any) (a : v.Is env β x y r) (b : v.Is env β x y r') : r' = r := by cases v <;> first | exact b.trans a.symm | exact absurd rfl n
theorem valid_of (S : Walks) (ho : .accessMask ∈ o) (x86 : I.a64 = false) (ex : c.exit ≠ .any) (h : I.Valid al o c f P) : ValidOn I al o c f P := ⟨ex, h.1, fun base hb => by
  obtain ⟨tr, pad, idle, h⟩ := h.2 base hb
  simp only [Image.fetch, x86, Bool.false_eq_true, if_false] at h
  refine ⟨tr, pad, idle, fun T σ β x s r R H X N A l p q i a => ?_⟩
  obtain ⟨τ, s', _, x, rfl, z⟩ := carry S ho R H A (fun u => let ⟨n, s', es, r, e, q1, q2⟩ := h β x s u l p q i a; ⟨n, s', es, r, And.intro e q1, q2⟩)
    fun _ _ q e he _ => N e (exit_eq ex X q.2.rip ▸ q.1 ▸ he)
  exact ⟨τ, s', x, z⟩⟩
theorem ends_of (S : Walks) (ho : .accessMask ∈ o) {K : W → Prop} {may : Compose.May} {Q : State → Prop}
    (G : I.In base s.mem → ∀ u, ∃ n s' es, runM X86.fetch o n u s = some (s', es) ∧ Q s' ∧ ∀ e ∈ es, (K e.rip ∧ ∀ j < e.size, may e.isStore (e.addr + BitVec.ofNat 64 j)) ∧ I.Runs base e) :
    Ends I base o K s may Q := fun m T σ R H N M => by
  obtain ⟨τ, s', es, x, z⟩ := carry (Q := fun s' _ => Q s') S ho R H (fun e k j hj => M _ _ (k.2 j hj)) (G m) fun _ _ _ _ _ k => N _ k.1
  exact ⟨es, τ, s', x, z⟩

end SailX86
