import SailArm.All
/-! # The machine that fetches from memory -/
noncomputable section
namespace SailArm
open Sail Armv9 Armv9.Functions Register Isa Isa.Core Isa.A64 Isa.A64.Decode

variable {T : Setup}
theorem runsM : Runs (stepM f o) (runM f o) := ⟨fun _ _ => rfl, fun h => by
  simp only [runM] at h; split at h; · cases h
  split at h <;> cases h; exact ⟨_, _, _, ‹_›, ‹_›, rfl⟩, step_at⟩
theorem runM_length (r : runM F o n u s = some (s', es)) : es.length = n := by
  induction n generalizing u s es with
  | zero => cases r; rfl
  | succ n ih => obtain ⟨_, _, _, _, h, rfl⟩ := runsM.succ r; exact congrArg (· + 1) (ih h)
theorem can_near {pc : W} (al : pc.toNat % 4 = 0) (c : T.can f pc) (i) (hi : i < 4) : T.can f (pc + BitVec.ofNat 64 i) := by
  obtain ⟨p, hp, q⟩ := c; refine ⟨p, ?_, q⟩
  have := pc.isLt
  rw [← hp]; unfold Setup.at; congr 1; simp; omega
theorem four (a b c d : Byte) (i) (hi : i < 4) (f : Nat → Byte) (h0 : f 0 = a) (h1 : f 1 = b) (h2 : f 2 = c) (h3 : f 3 = d) : f i = BitVec.extractLsb' (n := 8 + 8 + 8 + 8) (8 * i) 8 (d ++ c ++ b ++ a) := by
  subst h0 h1 h2 h3
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> ext j hj <;>
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and] <;> (repeat' split) <;> first | omega | (congr 1; omega)
theorem fetched {pc : W} (M : MemRel T m σ) (al : pc.toNat % 4 = 0) (r : T.can (·.r) pc) (x : T.can (·.x) pc) : CodeAt T pc (m (pc + 3) ++ m (pc + 2) ++ m (pc + 1) ++ m pc) σ := by
  refine ⟨al, x, fun i hi => ?_⟩
  rw [← pa_add T pc i (by omega), M _ (can_near al r i hi)]
  exact congrArg some (four _ _ _ _ i hi (fun j => m (pc + BitVec.ofNat 64 j)) (by rw [BitVec.add_zero]) rfl rfl rfl)
/-- Executable bytes are the same in both. -/
def SameCode (T : Setup) (σ τ : St) : Prop := ∀ pc w, CodeAt T pc w τ ↔ CodeAt T pc w σ
theorem SameCode.frame (A : Allowed T e) (F : Frame T e σ τ) : SameCode T σ τ := fun _ _ =>
  ⟨fun c => c.frame A fun p h => (F p h).symm, fun c => c.frame A F⟩

theorem follows : Follows := by
  intro T o s σ R
  obtain ⟨u, H⟩ := follow (runsM (f := A64.fetch) (o := o)) (Inv := fun s ρ => Rel T s ρ ∧ Same T σ ρ ∧ SameCode T σ ρ)
    (Ok := fun e => Allowed T e ∧ e.rip.toNat < 2 ^ 55 ∧ T.can (·.r) e.rip ∧ T.can (·.x) e.rip ∧ ∀ w, CodeAt T e.rip w σ → ∀ f ∈ needs w, f.holds T σ) (G := (·.toNat < 2 ^ 55))
    (R := fun ρ e τ => sailStep ρ = .ok () τ ∧ Frame T e ρ τ ∧ Touched T e ρ τ) (fun _ h => h.2.1)
    (fun s ρ ⟨R, S, C⟩ => by
      by_cases ex : ∃ u s1 e, stepM A64.fetch o u s = some (s1, e) ∧ s1.rip.toNat < 2 ^ 55 ∧
        Allowed T e ∧ e.rip.toNat < 2 ^ 55 ∧ T.can (·.r) e.rip ∧ T.can (·.x) e.rip ∧ ∀ w, CodeAt T e.rip w σ → ∀ f ∈ needs w, f.holds T σ
      case neg => exact ⟨fun _ => 0, fun s1 e a b c => absurd ⟨_, s1, e, a, b, c⟩ ex⟩
      obtain ⟨u, s1, e, a, b, al, -, r, x, nd⟩ := ex
      rw [step_at a] at r x nd
      have st (u) : stepM A64.fetch o u s = if s.rip.toNat % 4 = 0 then (decode (s.mem (s.rip + 3) ++ s.mem (s.rip + 2) ++ s.mem (s.rip + 1) ++ s.mem s.rip)).bind fun i =>
          (sem (i.seenBy o)).bind fun μ => μ.step (fun _ => 0) (s.rip + 4) u s else none := by
        simp only [stepM, Isa.Core.step, Env.seenBy, A64.fetch]; split
        all_goals rename_i h; split at h <;> simp_all
        obtain ⟨i, hi, rfl, rfl⟩ := h; simp only [hi, Option.bind_some]; cases sem (i.seenBy o) <;> rfl
      rw [st] at a
      obtain ⟨p4, a⟩ := Option.ite_none_right_eq_some.1 a
      obtain ⟨i, hi, a⟩ := Option.bind_eq_some_iff.1 a
      obtain ⟨μ, hμ, a⟩ := Option.bind_eq_some_iff.1 a
      have c := fetched R.mem p4 r x
      obtain ⟨u', s2, τ, z, y, R', F, S', K⟩ := decode_refines hi T ρ s s1 e μ o _ u R c (fun f hf => Need.of_same S (nd _ ((C _ _).1 c) f hf)) hμ a al b
      refine ⟨u', fun _ _ a' _ _ => ?_⟩
      rw [st, if_pos p4, hi, Option.bind_some, hμ, Option.bind_some, z] at a'; cases a'
      exact ⟨τ, ⟨R', S.trans S', fun pc w => (SameCode.frame al F pc w).trans (C pc w)⟩, y, F, K⟩) ⟨R, .refl, fun _ _ => .rfl⟩
  refine ⟨u, fun n s' es r B E => ?_⟩
  obtain ⟨τ, ⟨R', S, -⟩, c⟩ := H n s' es r B E
  cases runM_length r
  suffices sailSteps es.length σ = .ok () τ ∧ _ ∧ _ from ⟨τ, this.1, R', S, this.2⟩
  clear r E R' S H R
  induction c with
  | nil => exact ⟨rfl, fun _ _ => rfl, (List.append_nil _).symm⟩
  | cons x _ ih => exact ⟨by rw [List.length_cons, Nat.add_comm]; exact sailSteps_add (sailSteps_one x.1) ih.1, fun a h => (ih.2.1 a fun e' he => h e' (.tail _ he)).trans (x.2.1 a (h _ (.head _))),
      by rw [ih.2.2, x.2.2, List.flatMap_cons, List.append_assoc]⟩

end SailArm
