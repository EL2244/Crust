import Isa.Forks
import Isa.AbiSound
import Isa.A64.AbiSound
/-! # The trace fixes the way of every branch -/
namespace Isa
open Core X86

variable {env : Env} {p : Program}

theorem micro_step {μ : Micro} {sym nx u s s' e} (h : μ.step sym nx u s = some (s', e)) : e.rip = s.rip ∧
    ∀ c t, μ.next = .branch c t → s'.rip =
      if c.eval sym nx s.reg (μ.loaded sym nx s) = 0 then nx else t.eval sym nx s.reg (μ.loaded sym nx s) := by
  obtain ⟨acc, sets, undef, leaks, require, next⟩ := μ
  cases acc <;> simp only [Micro.step, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨-, rfl, rfl⟩ := h <;> exact ⟨rfl, fun _ _ e => by cases e; rfl⟩

theorem step_rip {u s s' e} (h : step env u s = some (s', e)) : e.rip = s.rip := by
  unfold step at h
  split at h; · cases h
  split at h; · cases h
  exact (micro_step h).1

/-- A step goes to the target or to the next instruction, as `taken` says. -/
theorem step_taken (a : Alone env p) (f : forks p = true) {u s s' e} (h : step env u s = some (s', e)) :
    ∃ i j, s.rip = env.sym (.code i) ∧ i < p.code.length ∧ j < p.code.length ∧ j ≠ i + 1 ∧
      (∀ t : State, t.rip = s.rip → (taken env t).isSome = (taken env s).isSome) ∧
      ∀ b, taken env s = some b → s'.rip = env.sym (.code (if b then j else i + 1)) ∧
        ∀ v t t' e', t.rip = s.rip → step env v t = some (t', e') → ∀ c, taken env t = some c →
          t'.rip = env.sym (.code (if c then j else i + 1)) := by
  have h0 := h
  unfold step at h
  split at h; · cases h
  rename_i ins nx hc
  split at h; · cases h
  rename_i μ hμ
  obtain ⟨i, hi, hr⟩ := a.only _ _ hc
  have l := a.loaded i p.code[i] (List.getElem?_eq_getElem hi)
  rw [← hr, hc] at l
  cases l
  have g := List.all_eq_true.1 f (p.code[i], i) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))
  simp only [hμ, Option.map_some] at g
  have tk : ∀ t : State, t.rip = s.rip → taken env t = match μ.next with
      | .branch c _ => some (c.eval env.sym (env.sym (.code (i + 1))) t.reg (μ.loaded env.sym (env.sym (.code (i + 1))) t) != 0)
      | _ => none := fun t ht => by simp only [taken, ht, hc, hμ, Option.bind_eq_bind, Option.bind_some]; split <;> simp only [*]
  have some : ∀ t : State, t.rip = s.rip → (taken env t).isSome = (taken env s).isSome := fun t ht => by
    rw [tk t ht, tk s rfl]; split <;> rfl
  cases hn : μ.next with
  | branch c tg =>
    rw [hn] at g
    split at g
    · rename_i j e
      cases e
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at g
      have go : ∀ v (t : State) t' e', t.rip = s.rip → step env v t = .some (t', e') → ∀ b, taken env t = .some b →
          t'.rip = env.sym (.code (if b then j else i + 1)) := fun v t t' e' ht hs b hb => by
        rw [tk t ht, hn] at hb
        cases hb
        simp only [step, ht, hc, hμ] at hs
        rw [(micro_step hs).2 _ _ hn]
        simp only [E.eval, bne_iff_ne, ne_eq, ite_not]
        exact (apply_ite (fun k => env.sym (.code k)) _ _ _).symm
      exact ⟨i, j, hr, hi, g.2, g.1, some, fun b hb => ⟨go u s s' e rfl h0 b hb, go⟩⟩
    · cases g
    · rename_i _ k; exact absurd rfl (k _ _)
  | fall => exact ⟨i, i, hr, hi, hi, by omega, some, fun b hb => by rw [tk s rfl, hn] at hb; cases hb⟩
  | jump _ => exact ⟨i, i, hr, hi, hi, by omega, some, fun b hb => by rw [tk s rfl, hn] at hb; cases hb⟩

/-- In a program in which no conditional branch has the next instruction for its target, two runs with the same trace that
end outside the program take every branch the same way. -/
theorem ways_eq (a : Alone env p) (f : forks p = true) : ∀ n {u v s t s' t' tr},
    run env n u s = some (s', tr) → run env n v t = some (t', tr) → Outside env p s'.rip → Outside env p t'.rip →
    ways env n u s = ways env n v t
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, u, v, s, t, s', t', tr, hs, ht, os, ot => by
    unfold run at hs ht
    split at hs; · cases hs
    rename_i s1 e1 h1
    split at hs; · cases hs
    rename_i s2 r1 h2
    split at ht; · cases ht
    rename_i t1 e2 k1
    split at ht; · cases ht
    rename_i t2 r2 k2
    cases hs
    obtain ⟨rfl, q⟩ := Prod.mk.inj (Option.some.inj ht)
    obtain ⟨rfl, rfl⟩ := List.cons.inj q
    have same : t.rip = s.rip := (step_rip k1).symm.trans (step_rip h1)
    simp only [ways, h1, k1, ways_eq a f n h2 k2 os ot, List.cons.injEq, and_true]
    obtain ⟨i, j, -, hi, hj, ne, so, go⟩ := step_taken a f h1
    cases hb : taken env s with
    | none => have := so t same; rw [hb] at this; cases hc : taken env t <;> simp_all
    | some b =>
      have := so t same
      cases hc : taken env t with
      | none => simp_all
      | some c =>
        obtain ⟨x, y⟩ := go b hb
        have y := y _ t t1 _ same k1 c hc
        cases n with
        | zero => cases h2; exact absurd x (os _ (by split <;> omega))
        | succ n =>
          have next : s1.rip = t1.rip := by
            unfold run at h2 k2
            split at h2; · cases h2
            rename_i _ _ m1
            split at h2; · cases h2
            split at k2; · cases k2
            rename_i _ _ m2
            split at k2; · cases k2
            cases h2
            exact (step_rip m1).symm.trans ((List.cons.inj (Prod.mk.inj (Option.some.inj k2)).2).1 ▸ step_rip m2)
          have := a.apart _ _ (by split <;> omega) (by split <;> omega) (x.symm.trans (next.trans y))
          cases b <;> cases c <;> simp_all

/-- Two calls of a `SysV` function with the same stack pointer and pointer arguments, from outside the program, take every
branch the same way, if no branch has the next instruction for its target. -/
theorem SysV.same_ways {g spec} (h : SysV env p g spec) (a : Alone env p) (f : forks p = true) {s t : State} (u v)
    (hs : g.Pre env p s) (ht : g.Pre env p t) (ha : g.addrs s.reg = g.addrs t.reg)
    (os : Outside env p (s.mem.word (s.reg rsp) 8 0)) (ot : Outside env p (t.mem.word (t.reg rsp) 8 0)) :
    ∃ n s' t' tr, run env n u s = some (s', tr) ∧ run env n v t = some (t', tr) ∧ g.Post s s' ∧ g.Post t t' ∧
      ways env n u s = ways env n v t :=
  let ⟨n, s', t', tr, x, y, z, w⟩ := h.two_runs u v hs ht ha
  ⟨n, s', t', tr, x, y, z, w, ways_eq a f n x y (z.rip ▸ os) (w.rip ▸ ot)⟩

/-- The same for an `Aapcs` function. -/
theorem A64.Aapcs.same_ways {g spec} (h : A64.Aapcs env p g spec) (a : Alone env p) (f : forks p = true) {s t : State} (u v)
    (hs : A64.Pre env p g s) (ht : A64.Pre env p g t) (ha : A64.addrs g s.reg = A64.addrs g t.reg)
    (os : Outside env p (s.reg A64.link)) (ot : Outside env p (t.reg A64.link)) :
    ∃ n s' t' tr, run env n u s = some (s', tr) ∧ run env n v t = some (t', tr) ∧ A64.Post g s s' ∧ A64.Post g t t' ∧
      ways env n u s = ways env n v t :=
  let ⟨n, s', t', tr, x, y, z, w⟩ := h.two_runs u v hs ht ha
  ⟨n, s', t', tr, x, y, z, w, ways_eq a f n x y (z.rip ▸ os) (w.rip ▸ ot)⟩

end Isa
