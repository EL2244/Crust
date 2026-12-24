import SailX86.Words
import SailX86.Whole
import SailX86.Compiled
import SailX86.Rare
import SailX86.Lanes
import SailX86.Products
import SailX86.Blocks
import SailX86.Shuffles
import SailX86.Masks
import SailX86.Doubles
import SailX86.Mixed
/-! # Every instruction that the decoder reads, and every list of bytes -/
noncomputable section
namespace SailX86
open Sail Sail.ConcurrencyInterfaceV1 _root_.X86 _root_.X86.Functions Register Isa Isa.Core Isa.X86 Isa.X86.Dec

variable {T : Setup}
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

theorem legacy_ok : ∀ r ∈ legacyRows, r.Sound := by
  simp only [legacyRows, List.forall_mem_append]; exact ⟨⟨⟨⟨⟨legacyMoves_ok, legacyAlu_ok⟩, legacyBits_ok⟩, legacyCompiled_ok⟩, legacyRare_ok⟩, legacyMixed_ok⟩
theorem vex_all : ∀ r ∈ vexRows, r.Sound := by
  simp only [vexRows, List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨vexBits_ok, vexMoves_ok⟩, vexArith_ok⟩, vexVMoves_ok⟩, vexPerm_ok⟩, vexLanes_ok⟩, vexProducts_ok⟩, vexBlocks_ok⟩, vexShuffles_ok⟩, vexMasks_ok⟩, vexMixed_ok⟩, vexDoubles_ok⟩
theorem evex_all : ∀ r ∈ evexRows, r.Sound := by
  simp only [evexRows, List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨evexArith_ok, evexBits_ok⟩, evexVMoves_ok⟩, evexPerm_ok⟩, evexLanes_ok⟩, evexProducts_ok⟩, evexBlocks_ok⟩, evexShuffles_ok⟩, evexMasks_ok⟩, evexMixed_ok⟩

theorem look_ok (h : look bs = some (i, bs.length)) : Executes bs (needs bs i) i ∧ strip i = i := by
  unfold look at h
  split at h <;> (try replace h := (Option.ite_none_left_eq_some.1 h).2) <;> obtain ⟨r, a, e⟩ := Option.map_eq_some_iff.1 h <;> obtain ⟨rfl, l⟩ := Prod.mk.inj e <;> have m := List.mem_of_find?_eq_some a <;> have c := List.find?_some a
  · exact evex_all r m bs _ ‹_› c l.symm
  · exact vex_all r m bs _ ‹_› c l.symm
  · exact legacy_ok r m bs _ ‹_› c l.symm
  · obtain rfl : r = bs := (List.isPrefixOf_iff_prefix.1 c).eq_of_length l
    exact ⟨(nopCs r 0 (by simp only [longNops, List.mem_cons, List.not_mem_nil, or_false] at m; exact if_pos m) rfl).mono nofun, rfl⟩
theorem decode_len (h : decode bs = some (i, n)) : (bs.take n).length = n ∧ n ≤ 15 ∧ look (bs.take n) = some (i, n) := by
  obtain ⟨k, m, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.mem_range'_1] at b m
  obtain ⟨rfl, b⟩ := b
  exact ⟨List.length_take_of_le b, by omega, a⟩

/-- What the decoder reads, Sail runs: x is the instruction under any observer. -/
theorem decode_refines (h : decode bs = some (strip x, n)) : Refines (bs.take n) x := by
  obtain ⟨l, -, a⟩ := decode_len h
  exact (look_ok (bs := bs.take n) (by rw [l]; exact a)).1.refines fun _ => id
theorem decode_strip (h : decode bs = some (i, n)) : strip i = i := by
  obtain ⟨l, -, a⟩ := decode_len h
  exact (look_ok (bs := bs.take n) (by rw [l]; exact a)).2
theorem decode_pos (h : decode bs = some (i, n)) : 0 < n := by
  obtain ⟨-, -, a⟩ := decode_len h
  cases n with
  | zero => cases a
  | succ => omega

theorem sailSteps_add (h : sailSteps a σ = .ok () τ) (h' : sailSteps b τ = .ok () υ) : sailSteps (a + b) σ = .ok () υ := by
  induction a generalizing σ with
  | zero => cases h; rwa [Nat.zero_add]
  | succ a ih =>
    rw [Nat.succ_add]; simp only [sailSteps, Bind.bind, EStateM.bind] at h ⊢
    split at h
    · exact ih h
    · cases h
theorem sailSteps_one (h : sailStep σ = .ok () τ) : sailSteps 1 σ = .ok () τ := by simp only [sailSteps, Bind.bind, EStateM.bind, h]; rfl
theorem one_step (o : Observer) (s : State) (σ : St) (R : Rel T s σ) (s0 : Same T σ0 σ) :
    ∃ u0, ∀ s1 e, stepM X86.fetch o u0 s = some (s1, e) → Inside T σ0 s e →
      ∃ τ, sailStep σ = .ok () τ ∧ Rel T s1 τ ∧ Frame T e σ τ ∧ Same T σ τ ∧ ∃ x k, current s = some (x, k) ∧ Logs (due x s e) e σ τ := by
  by_cases ex : ∃ u s1 e, stepM X86.fetch o u s = some (s1, e) ∧ Inside T σ0 s e
  case neg => exact ⟨fun _ => 0, fun s1 e a b => absurd ⟨_, s1, e, a, b⟩ ex⟩
  obtain ⟨u, s1, e, h1, al, nd⟩ := ex
  cases d : current s with
  | none => unfold current at d; simp [stepM, Isa.Core.step, Env.seenBy, X86.fetch, d] at h1
  | some z =>
    obtain ⟨x, n⟩ := z
    obtain ⟨pg, ft⟩ := nd x n d
    unfold current at d
    obtain ⟨len, n15, -⟩ := decode_len d
    have n0 := decode_pos d
    have st (u) : stepM X86.fetch o u s = (sem (x.seenBy o)).bind fun μ => μ.step (fun _ => 0) (s.rip + BitVec.ofNat 64 ((s.mem.bytes s.rip 15).take n).length) u s := by
      simp only [stepM, Isa.Core.step, Env.seenBy, X86.fetch, d, len, Option.map_some]; cases sem (x.seenBy o) <;> rfl
    rw [st] at h1
    obtain ⟨μ, hμ, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨u', s'', τ, q, r⟩ := decode_refines (x := x.seenBy o) (d.trans (by rw [← decode_strip d]; rfl)) T σ s s1 e μ _ u R ⟨by omega, fun i b hb => by
        have hi : i < n := len ▸ (List.getElem?_eq_some_iff.1 hb).1
        refine ⟨(pg i hi).2, (R.mem _ (pg i hi).1).trans ?_⟩
        rw [← hb, List.getElem?_take_of_lt hi]; simp [Mem.bytes, show i < 15 by omega]⟩
      (fun f hf => Need.of_same s0 (ft f (by simpa [needs, Instr.seenBy, List.head?_take, show n ≠ 0 by omega] using hf))) hμ h1 al
    refine ⟨u', fun s1 e' w _ => ?_⟩
    rw [st, hμ, Option.bind_some, q] at w; cases w
    exact ⟨τ, r.1, r.2.1, r.2.2.1, r.2.2.2.1, x, n, rfl, r.2.2.2.2⟩

def iter (f : α → α) : Nat → α → α
  | 0, z => z
  | t + 1, z => iter f t (f z)
theorem follows (T o s σ) (R : Rel T s σ) : ∃ u, ∀ n s' es, runM X86.fetch o n u s = some (s', es) → Stays T σ o n u s →
    ∃ τ, Walk T o s σ es s' τ ∧ sailSteps n σ = .ok () τ ∧ Rel T s' τ ∧ Same T σ τ ∧
      (∀ a, (∀ e ∈ es, e.isStore → ∀ j < e.size, a ≠ T.pa (e.addr + BitVec.ofNat 64 j)) → τ.mem[a]? = σ.mem[a]?) ∧ ∃ L, get τ __log = L ++ get σ __log ∧ Told o n u s L := by
  have H (z : State × St) : ∃ (u0 : Loc → W) (z' : State × St), Rel T z.1 z.2 → Same T σ z.2 → ∀ s1 e, stepM X86.fetch o u0 z.1 = some (s1, e) → Inside T σ z.1 e →
      z'.1 = s1 ∧ sailStep z.2 = .ok () z'.2 ∧ Rel T s1 z'.2 ∧ Frame T e z.2 z'.2 ∧ Same T z.2 z'.2 ∧ ∃ x k, current z.1 = some (x, k) ∧ Logs (due x z.1 e) e z.2 z'.2 := by
    by_cases c : Rel T z.1 z.2 ∧ Same T σ z.2
    case neg => exact ⟨fun _ => 0, z, fun a b => absurd ⟨a, b⟩ c⟩
    obtain ⟨u0, q⟩ := one_step o z.1 z.2 c.1 c.2
    by_cases d : ∃ s1 e, stepM X86.fetch o u0 z.1 = some (s1, e) ∧ Inside T σ z.1 e
    case neg => exact ⟨u0, z, fun _ _ s1 e a b => absurd ⟨s1, e, a, b⟩ d⟩
    obtain ⟨s1, e, a, b⟩ := d
    obtain ⟨τ, r⟩ := q s1 e a b
    exact ⟨u0, (s1, τ), fun _ _ s1' e' a' _ => by rw [a] at a'; cases a'; exact ⟨rfl, r⟩⟩
  obtain ⟨U, H⟩ := Classical.skolem.1 H
  obtain ⟨Nx, H⟩ := Classical.skolem.1 H
  suffices ∀ n (z : State × St) s' es, Rel T z.1 z.2 → Same T σ z.2 → runM X86.fetch o n (fun t => U (iter Nx t z)) z.1 = some (s', es) → Stays T σ o n (fun t => U (iter Nx t z)) z.1 →
      ∃ τ, Walk T o z.1 z.2 es s' τ ∧ sailSteps n z.2 = .ok () τ ∧ Rel T s' τ ∧ Same T z.2 τ ∧
        (∀ a, (∀ e ∈ es, e.isStore → ∀ j < e.size, a ≠ T.pa (e.addr + BitVec.ofNat 64 j)) → τ.mem[a]? = z.2.mem[a]?) ∧
        ∃ L, get τ __log = L ++ get z.2 __log ∧ Told o n (fun t => U (iter Nx t z)) z.1 L from
    ⟨fun t => U (iter Nx t (s, σ)), fun n s' es a b => this n (s, σ) s' es R .refl a b⟩
  intro n
  induction n with
  | zero => intro z s' es r _ a _; cases a; exact ⟨z.2, .done r, rfl, r, .refl, fun _ _ => rfl, [], rfl, rfl⟩
  | succ n ih =>
    intro z s' es r sm a E
    unfold runM at a
    split at a; · cases a
    rename_i s1 e h1
    split at a; · cases a
    rename_i s2 es' h2
    cases a
    obtain ⟨E1, E2⟩ := E s1 e h1
    obtain ⟨rfl, r1, R1, F1, S1, x, k, c, A, a1, a2⟩ := H z r sm s1 e h1 E1
    obtain ⟨υ, w, r2, R2, S2, F2, B, g1, g2⟩ := ih (Nx z) _ _ R1 (sm.trans S1) h2 E2
    exact ⟨υ, .more r c h1 r1 S1 F1 ⟨A, a1, a2⟩ w, Nat.add_comm .. ▸ sailSteps_add (sailSteps_one r1) r2, R2, S1.trans S2, fun a ha => (F2 a fun e' he => ha e' (.tail _ he)).trans (F1 a (ha e (.head _))),
      B ++ A, by rw [g1, a1, List.append_assoc], x, k, _, e, A, B, c, h1, a2, g2, rfl⟩
/-- Sail follows our model on whatever code the memory holds. -/
theorem simulates : Simulates := fun T o s σ R => let ⟨u, h⟩ := follows T o s σ R; ⟨u, fun n s' es a b => let ⟨τ, k⟩ := h n s' es a b; ⟨τ, k.2⟩⟩
theorem walks : Walks := fun T o s σ R => let ⟨u, h⟩ := follows T o s σ R; ⟨u, fun n s' es a b => let ⟨τ, k⟩ := h n s' es a b; ⟨τ, k.1⟩⟩

/-- Content: the bytes of add rax, [rdi + 8] are read; Witness.lean shows that the relation holds of some states. -/
example : decode [0x48, 0x03, 0x47, 0x08] = some (sI .add [.r 0 64, .mem { base := some 7, disp := 8, size := 8 }], 4) := by decide +kernel

end SailX86
