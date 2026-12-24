import SailArm.Ours
/-! # From forms to programs -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

variable {T : Setup}

def Form.off (F : Form) (w : BitVec 32) : Option W := (F.row.read w).off
def Form.fits (F : Form) (w : BitVec 32) (i : Ins) : Bool := w &&& F.row.mask == F.row.value && (F.row.read w).ok && (F.row.read w).ins == i
theorem Form.refines {F : Form} (h : F.fits w i = true) : Refines w i (F.off w) := by
  simp only [Form.fits, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨a, b⟩, rfl⟩ := h
  exact (F.sound w a b).refines (fine_ok a F.fine).1 (fine_ok a F.fine).2

/-- The pairs adrp, add -/
def Adr : Prop := ∀ w w' d pc t, Resolves w w' d pc t → ∃ o, RefinesAdr w w' d o ∧ t = (pc &&& ~~~0xfff#64) + o

def linked (I : Image) (a : Nat) (ops : List Operand) : Option W → Bool
  | none => true
  | some o => match ops with
    | [.label (.code j)] => BitVec.ofNat 64 (4 * I.pos.getD j 0) == BitVec.ofNat 64 (4 * a) + o
    | _ => false

def noNext : E → Bool
  | .next => false
  | .op _ a b c => noNext a && noNext b && noNext c
  | .sel x _ => noNext x
  | _ => true
theorem eval_noNext (e : E) (h : noNext e = true) : e.eval sym nx reg ld = e.eval sym nx' reg ld := by
  induction e with
  | next => cases h
  | op o a b c ia ib ic => simp only [noNext, Bool.and_eq_true] at h; simp only [E.eval, ia h.1.1, ib h.1.2, ic h.2]
  | sel x _ ix => simp only [E.eval, ix h]
  | _ => rfl
/-- falls through and does not read the next address -/
def falls (μ : Micro) : Bool := (μ.next matches .fall) && μ.acc.all (fun x => noNext x.addr && x.store.all noNext) && μ.sets.all (noNext ·.2) && μ.leaks.all noNext && μ.require.all noNext
theorem falls_step (h : falls μ = true) (nx' : W) (h' : μ.step sym nx u s = some (s', e)) : s'.rip = nx ∧ μ.step sym nx' u s = some ({ s' with rip := nx' }, e) := by
  obtain ⟨acc, sets, undef, leaks, req, next⟩ := μ
  simp only [falls, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  cases next <;> try cases h0
  have m (l : List E) (h : ∀ x ∈ l, noNext x = true) ld : l.map (E.eval sym nx' s.reg ld) = l.map (E.eval sym nx s.reg ld) := List.map_congr_left fun x hx => eval_noNext x (h x hx)
  have m' ld : sets.map (fun p => (p.1, E.eval sym nx' s.reg ld p.2)) = sets.map fun p => (p.1, E.eval sym nx s.reg ld p.2) := List.map_congr_left fun x hx => by rw [eval_noNext _ (h2 x hx)]
  unfold Micro.step at *
  cases acc with
  | none => simp only [m _ h3, m _ h4, m'] at *; split at h' <;> cases h'; exact ⟨rfl, if_pos ‹_›⟩
  | some x =>
    simp only [Option.all_some, Bool.and_eq_true, List.all_eq_true] at h1
    simp only [m _ h3, m _ h4, m', m _ h1.2, eval_noNext (nx := nx') (nx' := nx) _ h1.1] at *
    obtain ⟨c, h'⟩ := Option.ite_none_right_eq_some.1 h'; cases h'; exact ⟨rfl, if_pos c⟩
def nopW : BitVec 32 := 0xd503201f#32

/-- fs: for each instruction the forms to try -/
def check (I : Image) : List Instr → List (List Form) → List Nat → Nat → List (BitVec 32) → Bool
  | [], _, _, _, _ => true
  | x :: xs, fs :: hs, a :: b :: ps, k, w :: ws => a == k && match x.mn with
    | .a (.adr _) => match x.ops, ws with
      | [.mem { sym := some _, disp := _, base := none, index := none, size := 0, bcast := false, rel := false }], _ :: ws' => b == k + 2 && check I xs hs (b :: ps) (k + 2) ws'
      | _, _ => false
    | .a i => marked i w && I.holes.all (fun h => h < k || b ≤ h) && (b == k + 1 || k < b && (i == .b || i == .ret || i == .udf || (A64.sem i x.ops).all falls && ws.take (b - (k + 1)) == List.replicate (b - (k + 1)) nopW)) && (i == .udf || fs.any fun F => F.fits w i && linked I k x.ops (F.off w) && (i != .b || x.ops matches [.label _])) &&
        check I xs hs (b :: ps) b (ws.drop (b - (k + 1)))
    | _ => false
  | _, _, _, _, _ => false

/-- What the check says of one instruction. -/
def Row (I : Image) (x : Instr) (a b : Nat) (W : Nat → Option (BitVec 32)) : Prop :=
  ∃ i w, x.mn = .a i ∧ W a = some w ∧ (marked i w = true ∧ a < b) ∧ (i = .udf ∨
    ((b = a + 1 ∨ (i = .b ∨ i = .ret) ∨ ((A64.sem i x.ops).all falls = true ∧ ∀ t, a < t → t < b → W t = some nopW)) ∧ ∃ off, ((∀ d, i ≠ .adr d) ∧ ∀ t, a ≤ t → t < b → t ∉ I.holes) ∧ Refines w i off ∧ linked I a x.ops off = true ∧ (i = .b → ∃ l, x.ops = [.label l])) ∨
    (b = a + 2 ∧ ∃ w' d l disp, W (a + 1) = some w' ∧ i = .adr d ∧ x.ops = [.mem { sym := some l, disp }]))

theorem check_row (xs ps k) (ws : List (BitVec 32)) {hs} (h : check I xs hs ps k ws = true) (j x) (hx : xs[j]? = some x) :
    ∃ a b, ps[j]? = some a ∧ ps[j + 1]? = some b ∧ Row I x a b fun t => if k ≤ t then ws[t - k]? else none := by
  fun_induction check I xs hs ps k ws generalizing j with
  | case1 => simp at hx
  | case2 x0 xs fs hs a b ps k w ws ih1 ih2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    have lift {d : Nat} {ws' : List (BitVec 32)} (e : (w :: ws).drop d = ws') {x a' b'} (r : Row I x a' b' fun t => if a + d ≤ t then ws'[t - (a + d)]? else none) :
        Row I x a' b' fun t => if a ≤ t then (w :: ws)[t - a]? else none := by
      have m (t v) (h : (if a + d ≤ t then ws'[t - (a + d)]? else none) = some v) : (if a ≤ t then (w :: ws)[t - a]? else none) = some v := by
        split at h
        · rw [if_pos (by omega), ← h, ← e, List.getElem?_drop]; congr 1; omega
        · cases h
      obtain ⟨i, w, p, q, z, r⟩ := r
      refine ⟨i, w, p, m _ _ q, z, r.imp id (.imp (fun ⟨g, r⟩ => ⟨g.imp id (.imp id fun ⟨p, q⟩ => ⟨p, fun t u v => m _ _ (q t u v)⟩), r⟩) fun ⟨e, w', d, l, disp, s, t⟩ => ⟨e, w', d, l, disp, m _ _ s, t⟩)⟩
    split at h
    · split at h
      · rename_i d hd _ _ l disp w' ws' ho
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, h3⟩ := h
        cases j with
        | zero => cases hx; exact ⟨_, _, rfl, rfl, _, w, hd, by simp, ⟨rfl, by omega⟩, .inr (.inr ⟨rfl, w', _, l, disp, by simp, rfl, ho⟩)⟩
        | succ j => obtain ⟨a', b', p, q, r⟩ := ih1 ws' h3 j hx; exact ⟨a', b', p, q, lift (d := 2) rfl r⟩
      · cases h
    · rename_i i na hi
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hm, hh⟩, h0⟩, h1⟩, h3⟩ := h
      cases j with
      | zero =>
        cases hx; refine ⟨_, _, rfl, rfl, _, w, hi, by simp, ⟨hm, by omega⟩, ?_⟩
        by_cases u : i = .udf
        · exact .inl u
        · obtain ⟨F, _, ⟨f, g⟩, lab⟩ := h1.resolve_left u
          refine .inr (.inl ⟨h0.imp id fun h => h.2.imp (·.resolve_right u) fun ⟨p, q⟩ => ⟨p, fun t l l' => ?_⟩, _, ⟨fun d e => na d e, fun t l l' m => by have := List.all_eq_true.1 hh t m; simp at this; omega⟩, Form.refines f, g, fun e => by simp only [e, bne_self_eq_false, Bool.false_eq_true, false_or] at lab; split at lab <;> first | exact ⟨_, ‹_›⟩ | cases lab⟩)
          have := congrArg (·[t - (a + 1)]?) q
          simp only [List.getElem?_take, List.getElem?_replicate, show t - (a + 1) < b - (a + 1) by omega, if_true] at this
          dsimp only; rw [if_pos (by omega), show t - a = t - (a + 1) + 1 by omega, List.getElem?_cons_succ, this]
      | succ j =>
        obtain ⟨a', b', p, q, r⟩ := ih2 h3 j hx
        obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - (a + 1), by omega⟩
        exact ⟨a', b', p, q, lift (d := d + 1) (by rw [show a + (d + 1) - (a + 1) = d by omega]; rfl) r⟩
    · cases h
  | case3 => cases h

theorem sailSteps_add (h : sailSteps a σ = .ok () τ) (h' : sailSteps b τ = .ok () υ) : sailSteps (a + b) σ = .ok () υ := by
  induction a generalizing σ with
  | zero => cases h; simpa using h'
  | succ a ih =>
    rw [Nat.add_right_comm]; simp only [sailSteps, Bind.bind, EStateM.bind] at *
    split at h
    · exact ih h
    · cases h
theorem sailSteps_one (h : sailStep σ = .ok () τ) : sailSteps 1 σ = .ok () τ := by simp only [sailSteps, Bind.bind, EStateM.bind, h]; rfl
theorem sailSteps_two (h : (sailStep >>= fun _ => sailStep) σ = .ok () τ) : sailSteps 2 σ = .ok () τ := by
  simp only [Bind.bind, EStateM.bind] at h; split at h
  · exact sailSteps_add (sailSteps_one ‹_›) (sailSteps_one h)
  · cases h

theorem CodeAt.frame (c : CodeAt T pc w σ) (A : Allowed T e) (F : Frame T e σ τ) : CodeAt T pc w τ := by
  refine ⟨c.1, c.2.1, fun i hi => (F _ fun st j hj h => ?_).trans (c.2.2 i hi)⟩
  have a := A j hj; rw [if_pos st] at a
  have x : T.can (·.x) (pc + BitVec.ofNat 64 i) := by
    obtain ⟨p, hp, q⟩ := c.2.1; refine ⟨p, ?_, q⟩
    have := c.1; have := pc.isLt
    rw [← hp]; unfold Setup.at; congr 1; simp; omega
  rw [← pa_add T pc i (by have := c.1; omega)] at h
  have e := pa_inj a x h.symm
  obtain ⟨p, hp, q⟩ := a; obtain ⟨p', hp', q'⟩ := x
  rw [e, hp'] at hp; cases hp; exact (T.wr _ _ hp' q).2.1 q'

theorem step_rip (h : Micro.step μ sym nx u s = some (s', e)) : e.rip = s.rip := by
  unfold Micro.step at h; dsimp only at h; split at h <;> simp at h <;> obtain ⟨_, _, rfl⟩ := h <;> rfl

theorem jump_next (hi : i = .b ∨ i = .ret) (lab : i = .b → ∃ l, ops = [.label l]) (h : A64.sem i ops = some μ) (h' : μ.step sym nx u s = r) : μ.step sym nx' u s = r := by
  rcases hi with rfl | rfl
  · simp only [A64.sem] at h; split at h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨t, ht, rfl⟩ := h
      obtain ⟨l, e⟩ := lab rfl; cases e; cases ht; exact h'
    · cases h
  · cases h; exact h'
theorem mask_page (x : W) : x &&& ~~~0xfff#64 = BitVec.ofNat 64 (x.toNat / 4096 * 4096) := by
  have : x &&& ~~~0xfff#64 = (x >>> 12) <<< 12 := by
    ext i hi; simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
      show 0xfff#64 = BitVec.ofNat 64 (2 ^ 12 - 1) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases h : i < 12 <;> simp [h]; congr 1; omega
  rw [this]; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
theorem page_add (base x : W) (h : base.toNat % 4096 = 0) : (base + x) &&& ~~~0xfff#64 = base + (x &&& ~~~0xfff#64) := by
  rw [mask_page, mask_page]; apply BitVec.eq_of_toNat_eq; simp; omega

theorem pos_le {I : Image} (h : I.pos.all (· ≤ I.words.length) = true) (i b) (pb : I.pos[i + 1]? = some b) : b ≤ I.words.length := by
  simpa using List.all_eq_true.1 h b (List.mem_of_getElem? pb)
theorem pad_steps (N : Refines nopW .nop none) (k : Nat) (s : State) (σ : St) (R : Rel T s σ) (C : ∀ j < k, CodeAt T (s.rip + BitVec.ofNat 64 (4 * j)) nopW σ)
    (B : s.rip.toNat + 4 * k < 2 ^ 55) : ∃ τ, sailSteps k σ = .ok () τ ∧ Rel T { s with rip := s.rip + BitVec.ofNat 64 (4 * k) } τ ∧ τ.mem = σ.mem ∧ Same T σ τ ∧ τ.accesses = σ.accesses := by
  induction k generalizing s σ with
  | zero => exact ⟨σ, rfl, by simpa using R, rfl, .refl, rfl⟩
  | succ k ih =>
    obtain ⟨_, _, τ, z, a, b, c, d, g⟩ := N T σ s { s with rip := s.rip + 4 } ⟨s.rip, 0, 0, false, []⟩ {} { mn := .a .nop, ops := [] } (fun _ => 0) (fun _ => 0) R (by simpa using C 0 (by omega)) nofun rfl nofun rfl rfl nofun
      (by simp; omega)
    cases z
    have m : τ.mem = σ.mem := Std.ExtHashMap.ext_getElem? fun p => c p nofun
    have e (j) : s.rip + 4 + BitVec.ofNat 64 (4 * j) = s.rip + BitVec.ofNat 64 (4 * (j + 1)) := by rw [BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm 4]; rfl
    obtain ⟨υ, a', b', c', d', g'⟩ := ih _ τ b (fun j hj => by have := C (j + 1) (by omega); exact e j ▸ ⟨this.1, this.2.1, m ▸ this.2.2⟩) (by simp; omega)
    exact ⟨υ, Nat.add_comm .. ▸ sailSteps_add (sailSteps_one a) a', e k ▸ b', c'.trans m, d.trans d', g'.trans (g.trans (List.append_nil _))⟩

/-- The event is one of an instruction of p, with an access to pages that allow it, on a processor that has the instruction. -/
def Inside (p : Program) (I : Image) (T : Setup) (env : Env) (σ : St) (e : Event) : Prop :=
  Allowed T e ∧ ∃ i < p.code.length, e.rip = env.sym (.code i) ∧ ∀ f ∈ needs (I.words.getD (I.pos.getD i 0) 0), f.holds T σ
theorem one_step {env : Env} {base : W} (A : Adr) (N : Refines nopW .nop none) (h : check I p.code fs I.pos 0 I.words = true) (hp : I.pos.all (· ≤ I.words.length) = true)
    (L : Loaded env p) (l : I.loaded p T env.sym base σ) (R : Rel T s σ) (h1 : Isa.Core.step env u s = some (s1, e)) (nxt : s1.rip.toNat < 2 ^ 55) (E : Inside p I T env σ e) :
    ∃ u' s2 τ, Isa.Core.step env u' s = some (s2, e) ∧ sailSteps (sailCount env [e]) σ = .ok () τ ∧ Rel T s2 τ ∧ Frame T e σ τ ∧ Same T σ τ ∧ Touched T e σ τ := by
  obtain ⟨lb, S, J, C, E0, Z⟩ := l
  obtain ⟨al, i, hi, hr, nd⟩ := E
  have hc := L i _ (List.getElem?_eq_getElem hi)
  obtain ⟨a, b, pa, pb, i0, w, mn, hw, ⟨-, ab⟩, row⟩ := check_row _ _ _ _ h i _ (List.getElem?_eq_getElem hi)
  simp only [Nat.zero_le, if_true, Nat.sub_zero] at hw row
  have sa : env.sym (.code i) = base + BitVec.ofNat 64 (4 * a) := by simp [S, pa]
  have sb : env.sym (.code (i + 1)) = base + BitVec.ofNat 64 (4 * b) := by simp [S, pb]
  have rip : s.rip = env.sym (.code i) := by
    unfold Isa.Core.step at h1; split at h1; · cases h1
    split at h1; · cases h1
    rw [← hr, step_rip h1]
  have st (u) : Isa.Core.step env u s = (sem p.code[i]).bind fun μ => μ.step env.sym (base + BitVec.ofNat 64 (4 * b)) u s := by
    unfold Isa.Core.step; rw [rip, hc, sb]; dsimp only; cases sem p.code[i] <;> rfl
  rw [st] at h1
  obtain ⟨μ0, hμ0, h1⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨μ, lks, hμ, h1, back⟩ := unseen_step mn hμ0 h1
  rw [sa] at rip
  have one : ∃ u' s2 τ, μ.step env.sym (base + BitVec.ofNat 64 (4 * b)) u' s = some (s2, { e with leaks := lks }) ∧ sailSteps (if i0 = .b ∨ i0 = .ret then 1 else b - a) σ = .ok () τ ∧ Rel T s2 τ ∧ Frame T e σ τ ∧ Same T σ τ ∧ Touched T e σ τ := by
    rcases row with rfl | ⟨hb, off, ⟨na, nh⟩, r, l, lab⟩ | ⟨rfl, w', d, l, disp, hw', rfl, ho⟩
    · cases hμ
    · have lk : Linked off p.code[i].ops env.sym s.rip := by
        rintro o rfl; unfold linked at l; dsimp only at l; split at l
        · rename_i l' h'; refine ⟨_, _, h', rfl, fun _ _ => ?_⟩; rw [eval_sym, S, eq_of_beq l, rip, BitVec.add_assoc]
        · cases l
      have at_ (t v) (h : I.words[t]? = some v) (l : a ≤ t) (l' : t < b) : CodeAt T (base + BitVec.ofNat 64 (4 * t)) v σ := E0 t v h (nh t l l') ▸ C t (List.getElem?_eq_some_iff.1 h).1
      have go {s1} := r T σ s s1 { e with leaks := lks } μ { p.code[i] with sees := [] } env.sym u R (rip ▸ at_ _ _ hw (Nat.le_refl _) ab) (by simpa [pa, hw] using nd) mn lk ((sem_blind mn).trans hμ)
      have e4 : s.rip + 4 = base + BitVec.ofNat 64 (4 * (a + 1)) := by rw [rip, BitVec.add_assoc]; exact congrArg _ (BitVec.ofNat_add ..).symm
      by_cases j : i0 = .b ∨ i0 = .ret
      · obtain ⟨u', s2, τ, z, x⟩ := go (jump_next j lab hμ h1) al nxt
        exact ⟨u', s2, τ, jump_next j lab hμ z, by rw [if_pos j]; exact sailSteps_one x.1, x.2⟩
      rw [if_neg j]
      rcases hb with rfl | hb | ⟨f, pad⟩
      · obtain ⟨u', s2, τ, z, x⟩ := go (e4 ▸ h1) al nxt
        exact ⟨u', s2, τ, e4 ▸ z, by rw [Nat.add_sub_cancel_left]; exact sailSteps_one x.1, x.2⟩
      · exact absurd hb j
      · rw [hμ] at f
        obtain ⟨rp, h1'⟩ := falls_step f (s.rip + 4) h1
        obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - (a + 1), by omega⟩
        have lw := (List.getElem?_eq_some_iff.1 hw).1
        have ld : a + d < I.words.length := by
          cases d with
          | zero => exact lw
          | succ d => exact (List.getElem?_eq_some_iff.1 (pad (a + (d + 1)) (by omega) (by omega))).1
        obtain ⟨u', s2, τ, z, x1, x2, x3, x4, x5⟩ := go h1' al (by rw [e4]; simp; omega)
        obtain ⟨rq, z'⟩ := falls_step f (base + BitVec.ofNat 64 (4 * (a + 1 + d))) z
        obtain ⟨υ, y1, y2, y3, y4, y5⟩ := pad_steps N d _ τ x2 (fun j hj => by
          rw [rq, e4, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]; exact (at_ _ _ (pad _ (by omega) (by omega)) (by omega) (by omega)).frame al x3) (by rw [rq, e4]; simp; omega)
        refine ⟨u', _, υ, z', by rw [show a + 1 + d - a = 1 + d by omega]; exact sailSteps_add (sailSteps_one x1) y1, ?_, fun p h => y3 ▸ x3 p h, x4.trans y4, y5.trans x5⟩
        rwa [rq, e4, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add] at y2
    · have l' := (List.getElem?_eq_some_iff.1 hw').1
      obtain ⟨o, r, hs⟩ := A _ _ _ _ _ (Z i _ d l disp (List.getElem?_eq_getElem hi) mn ho)
      simp only [List.getD, pa, Option.getD_some] at r
      refine (r T σ s s1 { e with leaks := lks } μ { p.code[i] with sees := [] } l disp env.sym u R (rip ▸ C a (by omega)) ?_ ?_ mn ho ((sem_blind mn).trans hμ) ?_ ?_).elim fun τ x => ⟨u, s1, τ, h1, by rw [if_neg nofun, Nat.add_sub_cancel_left]; exact sailSteps_two x.1, x.2⟩
      · rw [rip, BitVec.add_assoc, show BitVec.ofNat 64 (4 * a) + 4 = BitVec.ofNat 64 (4 * (a + 1)) from (BitVec.ofNat_add ..).symm]; exact C _ l'
      · rw [hs, sa, rip]
      · rwa [rip, BitVec.add_assoc, show BitVec.ofNat 64 (4 * a) + 8 = BitVec.ofNat 64 (4 * (a + 2)) from (BitVec.ofNat_add ..).symm]
      · rw [rip]; simp; omega
  obtain ⟨u', s2, τ, z, r1, x⟩ := one
  have c : sailCount env [e] = (if i0 = .b ∨ i0 = .ret then 1 else b - a) := by
    simp only [sailCount, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, Nat.add_zero]; rw [hr, hc]; simp only [mn, Mn.a.injEq]; congr 1
    have lb' : b ≤ I.words.length := pos_le hp i b pb
    rw [sa, sb]; simp [BitVec.toNat_sub]; omega
  exact ⟨u', s2, τ, by rw [st, hμ0]; exact back _ _ z, c ▸ r1, x⟩

/-- A chain of steps of another machine, one for each event -/
inductive Chain (R : α → Event → α → Prop) : α → List Event → α → Prop
  | nil : Chain R a [] a
  | cons : R a e b → Chain R b es c → Chain R a (e :: es) c
def iter (f : α → α) : Nat → α → α
  | 0, z => z
  | t + 1, z => iter f t (f z)
theorem step_at {env : Env} (h : Isa.Core.step env u s = some (s', e)) : e.rip = s.rip := by
  unfold Isa.Core.step at h; split at h; · cases h
  split at h; · cases h
  exact step_rip h
/-- rn iterates st -/
structure Runs (st : (Loc → W) → State → Option (State × Event)) (rn : Nat → (Nat → Loc → W) → State → Option (State × List Event)) : Prop where
  zero : ∀ u s, rn 0 u s = some (s, [])
  succ : ∀ {n u s s' es}, rn (n + 1) u s = some (s', es) → ∃ s1 e es', st (u 0) s = some (s1, e) ∧ rn n (fun t => u (t + 1)) s1 = some (s', es') ∧ es = e :: es'
  rip : ∀ {u s s' e}, st u s = some (s', e) → e.rip = s.rip
theorem runs (env : Env) : Runs (Isa.Core.step env) (run env) := ⟨fun _ _ => rfl, fun h => by
  simp only [run] at h; split at h; · cases h
  split at h <;> cases h; exact ⟨_, _, _, ‹_›, ‹_›, rfl⟩, step_at⟩
/-- From a choice for each step to a choice for the run -/
theorem follow {α : Type} {a : α} {st : (Loc → W) → State → Option (State × Event)} {rn : Nat → (Nat → Loc → W) → State → Option (State × List Event)} (K : Runs st rn) {Inv : State → α → Prop} {Ok : Event → Prop} {G : W → Prop} {R : α → Event → α → Prop} (g : ∀ e, Ok e → G e.rip)
    (H : ∀ s a, Inv s a → ∃ u, ∀ s1 e, st u s = some (s1, e) → G s1.rip → Ok e → ∃ b, Inv s1 b ∧ R a e b) (i : Inv s a) :
    ∃ u, ∀ n s' es, rn n u s = some (s', es) → G s'.rip → (∀ e ∈ es, Ok e) → ∃ b, Inv s' b ∧ Chain R a es b := by
  have H (z : State × α) : ∃ (u : Loc → W) (z' : State × α), Inv z.1 z.2 → ∀ s1 e, st u z.1 = some (s1, e) → G s1.rip → Ok e → z'.1 = s1 ∧ Inv s1 z'.2 ∧ R z.2 e z'.2 := by
    by_cases c : Inv z.1 z.2
    case neg => exact ⟨fun _ => 0, z, fun a => absurd a c⟩
    obtain ⟨u, q⟩ := H _ _ c
    by_cases d : ∃ s1 e, st u z.1 = some (s1, e) ∧ G s1.rip ∧ Ok e
    case neg => exact ⟨u, z, fun _ s1 e a b c => absurd ⟨s1, e, a, b, c⟩ d⟩
    obtain ⟨s1, e, a, b, o⟩ := d
    obtain ⟨τ, r⟩ := q s1 e a b o
    exact ⟨u, (s1, τ), fun _ s1' e' a' _ _ => by rw [a] at a'; cases a'; exact ⟨rfl, r⟩⟩
  obtain ⟨U, H⟩ := Classical.skolem.1 H
  obtain ⟨Nx, H⟩ := Classical.skolem.1 H
  suffices ∀ n (z : State × α) s' es, Inv z.1 z.2 → rn n (fun t => U (iter Nx t z)) z.1 = some (s', es) → G s'.rip → (∀ e ∈ es, Ok e) → ∃ b, Inv s' b ∧ Chain R z.2 es b from
    ⟨_, fun n s' es => this n (s, a) s' es i⟩
  intro n
  induction n with
  | zero => intro z s' es i a _ _; cases (K.zero _ _).symm.trans a; exact ⟨_, i, .nil⟩
  | succ n ih =>
    intro z s' es i a B E
    obtain ⟨s1, e, es', h1, h2, rfl⟩ := K.succ a
    have nx : G s1.rip := by
      cases n with
      | zero => cases (K.zero _ _).symm.trans h2; exact B
      | succ n =>
        obtain ⟨_, _, _, h3, _, rfl⟩ := K.succ h2
        exact K.rip h3 ▸ g _ (E _ (.tail _ (.head _)))
    obtain ⟨rfl, i1, r⟩ := H z i s1 e h1 nx (E e (.head _))
    obtain ⟨b, i2, c⟩ := ih (Nx z) _ _ i1 h2 B fun e' he => E e' (.tail _ he)
    exact ⟨b, i2, .cons r c⟩

theorem Image.loaded.frame {I : Image} {base : W} (l : I.loaded p T sym base σ) (A : Allowed T e) (F : Frame T e σ τ) : I.loaded p T sym base τ :=
  let ⟨lb, S, J, C, E⟩ := l; ⟨lb, S, J, fun k h => (C k h).frame A F, E⟩
theorem simulates (A : Adr) (N : Refines nopW .nop none) (h : check I p.code fs I.pos 0 I.words = true) (hp : I.pos.all (· ≤ I.words.length) = true) : Simulates p I := by
  intro T base env s σ L l R
  obtain ⟨u, H⟩ := follow (runs env) (Inv := fun s ρ => I.loaded p T env.sym base ρ ∧ Rel T s ρ ∧ Same T σ ρ) (Ok := Inside p I T env σ) (G := (·.toNat < 2 ^ 55))
    (R := fun ρ e τ => sailSteps (sailCount env [e]) ρ = .ok () τ ∧ Frame T e ρ τ ∧ Touched T e ρ τ) (fun e ⟨_, i, hi, hr, _⟩ => by
      obtain ⟨a, _, pa, _, _, _, _, hw, _⟩ := check_row _ _ _ _ h i _ (List.getElem?_eq_getElem hi)
      simp only [Nat.zero_le, if_true, Nat.sub_zero] at hw
      have := (List.getElem?_eq_some_iff.1 hw).1; have := l.1
      rw [hr, l.2.1]; simp [pa]; omega)
    (fun s ρ ⟨l, R, S⟩ => by
      by_cases ex : ∃ u s1 e, Isa.Core.step env u s = some (s1, e) ∧ s1.rip.toNat < 2 ^ 55 ∧ Inside p I T env σ e
      case neg => exact ⟨fun _ => 0, fun s1 e a b c => absurd ⟨_, s1, e, a, b, c⟩ ex⟩
      obtain ⟨u, s1, e, a, b, al, i, hi, hr, nd⟩ := ex
      obtain ⟨u', s2, τ, z, r, R', F, S', K⟩ := one_step A N h hp L l R a b ⟨al, i, hi, hr, fun f hf => Need.of_same S (nd f hf)⟩
      exact ⟨u', fun _ _ a' _ _ => by rw [z] at a'; cases a'; exact ⟨τ, ⟨l.frame al F, R', S.trans S'⟩, r, F, K⟩⟩) ⟨l, R, .refl⟩
  refine ⟨u, fun n s' es r B E => ?_⟩
  obtain ⟨τ, ⟨-, R', S⟩, c⟩ := H n s' es r B E
  suffices sailSteps (sailCount env es) σ = .ok () τ ∧ _ ∧ _ from ⟨τ, this.1, R', S, this.2⟩
  clear r E R' S H l R
  induction c with
  | nil => exact ⟨rfl, fun _ _ => rfl, (List.append_nil _).symm⟩
  | cons x _ ih => exact ⟨sailSteps_add (a := sailCount env [_]) x.1 ih.1, fun a h => (ih.2.1 a fun e' he => h e' (.tail _ he)).trans (x.2.1 a (h _ (.head _))),
      by rw [ih.2.2, x.2.2, List.flatMap_cons, List.append_assoc]⟩

theorem marks (h : check I p.code fs I.pos 0 I.words = true) : Marked p I := fun k x hx => by
  obtain ⟨a, b, pa, pb, i, w, mn, hw, m, row⟩ := check_row _ _ _ _ h k x hx
  simp only [Nat.zero_le, if_true, Nat.sub_zero] at hw row
  refine ⟨i, a, b, w, mn, pa, pb, hw, m.1, ?_⟩
  rcases row with e | ⟨rfl | (e | e) | ⟨_, e⟩, _⟩ | ⟨_, _, d, _, _, _, e, _⟩
  · exact .inr (.inr (.inl e))
  · exact .inr (.inr (.inr (.inr fun t _ _ => by omega)))
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr (.inr (.inr e)))
  · exact .inr (.inr (.inr (.inl ⟨d, e⟩)))

open Lean Meta Elab Command in
/-- hints h for forms image: defines h, for each instruction the forms whose mask fits its word -/
elab "hints " n:ident " for " f:ident i:ident : command => liftTermElabM do
  let env ← getEnv
  let rec items (e : Expr) (fuel : Nat) (acc : Array Expr) : MetaM (Array Expr) := do
    let fuel + 1 := fuel | throwError "long"
    let .ok v := Kernel.whnf env {} e | throwError "kernel"
    if v.isAppOf ``List.nil then return acc else items v.appArg! fuel (acc.push v.appFn!.appArg!)
  let num (e : Expr) : MetaM Nat := do return (← evalNat? e).get!
  let bv (e : Expr) := num (mkApp2 (mkConst ``BitVec.toNat) (toExpr 32) e)
  let fs ← items (mkConst (← realizeGlobalConstNoOverload f)) 1000 #[]
  let ms ← fs.mapM fun F => do return (F, ← bv (mkApp (mkConst ``Row.mask) (mkApp (mkConst ``Form.row) F)), ← bv (mkApp (mkConst ``Row.value) (mkApp (mkConst ``Form.row) F)))
  let I := mkConst (← realizeGlobalConstNoOverload i)
  let ws ← (← items (mkApp (mkConst ``Image.words) I) 100000 #[]).mapM (bv ·)
  let ps ← (← items (mkApp (mkConst ``Image.pos) I) 100000 #[]).mapM (num ·)
  let t := mkConst ``Form; let tl := mkApp (mkConst ``List [0]) t
  let rows ← ps.pop.mapM fun a => mkListLit t ((ms.filter fun (_, m, v) => ws[a]! &&& m == v).map (·.1)).toList
  let v ← mkListLit tl rows.toList
  addDecl <| .defnDecl { name := (← getCurrNamespace) ++ n.getId, levelParams := [], type := ← inferType v, value := v, hints := .abbrev, safety := .safe }

end SailArm
