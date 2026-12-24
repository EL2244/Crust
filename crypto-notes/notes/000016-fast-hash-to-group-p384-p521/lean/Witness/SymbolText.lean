import Proof.Claims.SymbolText

/-! # The premises of `Symbol.Gives` can hold: a memory with the program and the number 2 -/
namespace Symbol.Witness
open NistP.Edge NistP.Edge.Sym

def memory : Mem :=
  (text.data.map fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩ : Block)).toArray.push
    ⟨(Array.replicate 48 (.byte 0)).set! 0 (.byte 2), true, 8, none⟩
def at' : Val := .ptr ⟨2, 0, 48, 0⟩
def u : Sum := inverse "p384_invert_is_square" 6

theorem loaded : text.Loaded memory := fun g d h => by
  match g, h with
  | 0, h | 1, h => cases h; rfl

theorem holds : Words memory ⟨2, 0, 48, 0⟩ 8 [2, 0, 0, 0, 0, 0] := fun i w h => by
  have : ∀ i < 6, ∀ j < 8, memory.cell 2 (0 + 8 * i + j) =
      .byte (UInt8.ofNat ((([2, 0, 0, 0, 0, 0] : List Word).getD i 0).toNat >>> (8 * j))) := by decide +kernel
  have l := (List.getElem?_eq_some_iff.1 h).1
  refine ⟨w.isLt, fun j hj => ?_⟩
  rw [this i l j hj, List.getD_eq_getElem?_getD, h]; rfl

theorem premises : Ins memory u.objs u.params [at', at'] [2, 0, 0, 0, 0, 0] ∧
    (u.params.zip [at', at']).Pairwise (PairOk u) := by
  refine ⟨⟨_, _, [], _, rfl, rfl, by decide +kernel, fun _ => by decide +kernel, fun _ => rfl, rfl, nofun, rfl,
    _, _, _, [], rfl, rfl, by decide +kernel, nofun, nofun, rfl, holds, rfl, rfl⟩, ?_⟩
  refine .cons (fun b hb => ?_) (.cons nofun .nil)
  cases List.mem_singleton.1 hb
  rintro _ _ _ _ _ _ _ _ _ _ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩
  exact ⟨nofun, fun _ _ h => by rcases h with h | h <;> simp [u, inverse, array] at h⟩

/-- The call ends, says that 2 is a square and leaves (p + 1)/2. -/
theorem half (X : Outside) : Call text X "p384_invert_is_square" [at', at'] memory (u.Gives memory [at', at']
    [0x80000000, 0x7fffffff80000000, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x7fffffffffffffff,
     0xffffffffffffffff]) := by
  refine Eq.mp (congrArg (fun r => Call text X _ _ memory (u.Gives memory _ r)) ?_)
    (Twin.returns_inverse (.inl rfl) Twin.Inverse384.agrees _ X _ _ loaded premises.1 premises.2)
  decide +kernel

theorem premises_one : Ins memory (one "" 6).objs (one "" 6).params [at'] [2, 0, 0, 0, 0, 0] :=
  ⟨_, _, _, [], rfl, rfl, by decide +kernel, nofun, nofun, rfl, holds, rfl, rfl⟩

theorem premises_two : Ins memory (two "" 6).objs (two "" 6).params [at', at', at'] ([2, 0, 0, 0, 0, 0] ++ [2, 0, 0, 0, 0, 0]) ∧
    ((two "" 6).params.zip [at', at', at']).Pairwise (PairOk (two "" 6)) := by
  refine ⟨⟨_, _, [], _, rfl, rfl, by decide +kernel, fun _ => by decide +kernel, fun _ => rfl, rfl, nofun, rfl,
    _, _, _, _, rfl, rfl, by decide +kernel, nofun, nofun, rfl, holds, rfl,
    _, _, _, [], rfl, rfl, by decide +kernel, nofun, nofun, rfl, holds, rfl, rfl⟩, ?_⟩
  simp only [two, List.zip_cons_cons, List.zip_nil_right, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> (rintro _ _ _ _ _ _ _ _ _ _ ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩; simp [array])

/-- The other mask is not returned. -/
theorem not_zero : ¬Returns (one "p384_is_square" 6) [2, 0, 0, 0, 0, 0] [0] := fun h => by
  have X : Outside := fun _ _ _ => none
  obtain ⟨v, _, ⟨_, r⟩, -, -, y, e, i, -⟩ := h X memory [at'] loaded premises_one (by simp [one])
  obtain ⟨v', _, ⟨_, r'⟩, -, -, y', e', i', -⟩ :=
    Twin.returns_one (.inl rfl) Twin.One384.agrees _ X memory [at'] loaded premises_one (by simp [one])
  cases i; cases i'
  obtain rfl : v = v' := by cases r.symm.trans r'; rfl
  exact absurd (e'.trans e.symm) (by decide +kernel)

open Classical in
/-- The step of the text, as a function outside. -/
noncomputable def outside : Outside := fun _ args m =>
  if h : ∃ r : Val × Mem, ∃ w : Regs, Ins m once.objs once.params args w.words ∧
    Ran text (fun _ _ _ => none) "step" args m r.1 r.2 ∧ once.Gives m args (step w).words r.1 r.2 then some h.choose else none

/-- The premise of `ReturnsOver` can hold, -/
theorem steps (w : Regs) : Gives frame outside once w.words (step w).words := fun m args ld I pw => by
  obtain ⟨v, m', r, k⟩ := Twin.returns_step w (fun _ _ _ => none) m args ld I pw
  have h : ∃ r : Val × Mem, ∃ w : Regs, Ins m once.objs once.params args w.words ∧
    Ran text (fun _ _ _ => none) "step" args m r.1 r.2 ∧ once.Gives m args (step w).words r.1 r.2 := ⟨(v, m'), w, I, r, k⟩
  have e : h.choose = (v, m') := by
    obtain ⟨_, -, ⟨_, a⟩, -⟩ := h.choose_spec
    obtain ⟨_, b⟩ := r
    have := a.symm.trans b
    simp only [Option.some.injEq, Prod.mk.injEq, Except.ok.injEq, State.mk.injEq] at this
    exact Prod.ext this.1 this.2.2.1
  refine ⟨v, m', ⟨[.call "step" args], ?_⟩, k⟩
  unfold Runs
  rw [means.call, show frame.funcs.lookup once.name = none by decide +kernel]
  show Option.map _ (Option.map _ (outside "step" args m)) = _
  rw [outside, dite_eq_left h, e]; rfl

/-- together with that of `symbol_frame_quiet`, -/
theorem tame : Tame outside ["step"] [] := fun f _ args m v m' e => by
  unfold outside at e
  split at e
  case isFalse => cases e
  rename_i h
  obtain ⟨w, I, -, size, frame, -⟩ := h.choose_spec
  rw [Option.some.inj e] at size frame
  simp only at size frame
  match args, I with
  | [_], ⟨_, p, _, _, e0, rfl, ok, opened, _⟩ =>
    cases e0
    have out : ∀ b o, Outside' once [.ptr p] b o → b = p.blk ∧ p.off ≤ o ∧ o < p.off + 40 := by
      rintro b o ⟨i, r, q, s, hm, hs, hb⟩
      cases List.mem_singleton.1 hm; cases hs; exact hb
    have far : ∀ b, ¬b < m.size → m[b]? = none ∧ m'[b]? = none := fun b hb =>
      ⟨Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)⟩
    refine ⟨size, fun b hb => ?_, fun b o ne => ?_, nofun⟩
    · by_cases lt : b < m.size
      · obtain ⟨sh, cells⟩ := frame b lt
        have nb : b ≠ p.blk := fun e => by
          have := opened rfl
          simp only [Mem.opened, ← e, Array.getElem?_eq_getElem lt, Option.any_some, Option.map_some, Option.getD_some] at this hb
          rw [this] at hb; cases hb
        have lt' : b < m'.size := size ▸ lt
        simp only [shape, Array.getElem?_eq_getElem lt, Array.getElem?_eq_getElem lt', Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at sh ⊢
        have : m'[b].cells = m[b].cells := Array.ext sh.1 fun o h1 h2 => by
          simpa [Mem.cell, lt, lt', h1, h2] using cells o fun h => nb (out b o h).1
        cases hx : m'[b]; cases hy : m[b]; simp_all
      · rw [(far b lt).1, (far b lt).2]
    · by_cases lt : b < m.size
      · obtain ⟨rfl, h1, h2⟩ := out b o (Classical.byContradiction fun h => ne ((frame b lt).2 o h))
        simp only [Mem.ok, Array.getElem?_eq_getElem lt, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, array] at ok
        obtain ⟨⟨⟨a, b⟩, -⟩, -⟩ := ok
        have := of_decide_eq_true b
        exact ⟨p, List.mem_singleton.2 rfl, rfl, by omega, by omega⟩
      · simp [Mem.cell, far b lt] at ne

/-- and over such a step the other mask is not returned either. -/
theorem not_zero_over : ¬ReturnsOver (one "p384_is_square" 6) [2, 0, 0, 0, 0, 0] [0] := fun h => by
  obtain ⟨v, _, ⟨_, r⟩, -, -, y, e, i, -⟩ := h outside steps memory [at'] loaded premises_one (by simp [one])
  obtain ⟨v', _, ⟨_, r'⟩, -, -, y', e', i', -⟩ := Twin.gives_one (Twin.frame_parts steps) (.inl rfl) Twin.One384.agrees' _
    memory [at'] loaded premises_one (by simp [one])
  cases i; cases i'
  obtain rfl : v = v' := by cases r.symm.trans r'; rfl
  exact absurd (e'.trans e.symm) (by decide +kernel)

end Symbol.Witness
