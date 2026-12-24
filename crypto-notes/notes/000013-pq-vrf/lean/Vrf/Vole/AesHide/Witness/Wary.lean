import Vrf.Vole.AesHide.Statement.Wrappers
import Vrf.Vole.AesHide.Proof.Quiet
/-! # The wrapper, written out -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk
variable {P : Params} {G Pf : Type} {RG : G → Type}

theorem mem_salted (z : Z P) (s) : s ∈ salted z ↔ z = .inl (.salt s) := by
  rcases z with z | z
  · cases z <;> simp [salted, eq_comm]
  · simp [salted]
abbrev Logged (P : Params) (RG : G → Type) (Pf : Type) := Log (Ask.Reply (S := P.St) (W := Bits P.S.Wit) RG (V P) Pf)
theorem early_cons (e) (L : Logged P RG Pf) : Early (e :: L) ↔ Early L ∨ ∃ s w π, e = ⟨.prove s w, some π⟩ ∧
    (∃ σ, ⟨.hash (.inl (.salt s)), σ⟩ ∈ L) ∧ ¬ ∃ w' π', ⟨.prove s w', some π'⟩ ∈ L := by
  constructor
  · rintro ⟨_ | ⟨x, a⟩, b, s, w, π, σ, h, h₁, h₂⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact .inr ⟨s, w, π, rfl, ⟨σ, h₁⟩, fun ⟨_, _, h⟩ => h₂ _ _ h⟩
    · exact .inl ⟨a, b, s, w, π, σ, (List.cons.inj h).2, h₁, h₂⟩
  · rintro (⟨a, b, s, w, π, σ, rfl, h⟩ | ⟨s, w, π, rfl, ⟨σ, h₁⟩, h₂⟩)
    exacts [⟨e :: a, b, s, w, π, σ, rfl, h⟩, ⟨[], L, s, w, π, σ, rfl, h₁, fun _ _ h => h₂ ⟨_, _, h⟩⟩]
/-- Both wrappers, for any verifier. -/
def watcher (verify : P.St → Pf → Prog (Z P) (V P) Bool) : (c : Ask G (Z P) P.St (Bits P.S.Wit)) → List P.St × List P.St × Prop →
    Asker RG (V P) P.St (Bits P.S.Wit) Pf (c.Reply RG (V P) Pf × List P.St × List P.St × Prop)
  | .other g, u => (·, u) <$> call (Ask.other g)
  | .hash z, u => (·, salted z ++ u.1, u.2) <$> call (Ask.hash z)
  | .prove s w, u => do
    let some π ← call (R := Ask.Reply RG (V P) Pf) (Ask.prove s w) | pure (none, u)
    let _ ← (verify s π).via fun z => call (Ask.hash z)
    pure (some π, u.1, s :: u.2.1, u.2.2 ∨ s ∈ u.1 ∧ s ∉ u.2.1)
theorem watcher_eq (verify : P.St → Pf → Prog (Z P) (V P) Bool) (B : Asker RG (V P) P.St (Bits P.S.Wit) Pf Prop) (u) (L : Logged P RG Pf)
    (h₁ : ∀ s, s ∈ u.1 ↔ ∃ σ, ⟨.hash (.inl (.salt s)), σ⟩ ∈ L) (h₂ : ∀ s, s ∈ u.2.1 ↔ ∃ w π, ⟨.prove s w, some π⟩ ∈ L)
    (h₃ : u.2.2 ↔ Early L) : (fun r => r.1 ∨ r.2.2.2) <$> B.serve (watcher verify) u =
      (fun r => r.1 ∨ Early r.2) <$> (record B L).via (checking verify) := by
  induction B generalizing u L with
  | ret a => exact congrArg (fun x => Prog.ret (a ∨ x)) (propext h₃)
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b u L h₁ h₂ h₃)
  | ask c k ih =>
    rcases c with x | z | ⟨s, w⟩
    · exact congrArg (Prog.ask _) (funext fun v => ih v u (⟨_, v⟩ :: L) (by simpa using h₁) (by simpa using h₂) (by simpa [early_cons] using h₃))
    · refine congrArg (Prog.ask _) (funext fun v => ih v _ (⟨_, v⟩ :: L) (fun s => ?_) (by simpa using h₂) (by simpa [early_cons] using h₃))
      simp only [List.mem_append, mem_salted, h₁, List.mem_cons, exists_or]
      refine or_congr_left ⟨?_, fun ⟨_, h⟩ => ?_⟩
      · rintro rfl; exact ⟨v, rfl⟩
      · cases h; rfl
    · refine congrArg (Prog.ask _) (funext fun v => ?_)
      rcases v with _ | π
      · exact ih none u (⟨.prove s w, none⟩ :: L) (by simpa using h₁) (by simpa using h₂) (by simpa [early_cons] using h₃)
      · have := ih (some π) (u.1, s :: u.2.1, u.2.2 ∨ s ∈ u.1 ∧ s ∉ u.2.1) (⟨.prove s w, some π⟩ :: L) (by simpa using h₁) (fun s' => by
          simp only [List.mem_cons, h₂, exists_or]
          refine or_congr_left ⟨?_, fun ⟨_, _, h⟩ => ?_⟩
          · rintro rfl; exact ⟨w, π, rfl⟩
          · cases h; rfl) (by
          rw [early_cons, h₁, h₂]
          refine or_congr h₃ ⟨fun h => ⟨s, w, π, rfl, h⟩, fun ⟨_, _, _, e, h⟩ => ?_⟩
          cases e; exact h)
        simp only [Prog.bind, Option.elim_some]
        generalize ((verify s π).via fun z => call (Ask.hash z) : Asker RG (V P) P.St (Bits P.S.Wit) Pf Bool) = c
        clear ih
        induction c with
        | ret => exact this
        | draw l _ ih => exact congrArg (Prog.draw l) (funext ih)
        | ask x _ ih => exact congrArg (Prog.ask x) (funext ih)
theorem waryExact : WaryExact := fun P G RG => by
  have e : ¬ Early ([] : Logged P RG (Proof (ops P))) ∧ ¬ Early ([] : Logged P RG (Proof (opsTwo P))) :=
    ⟨fun ⟨_, _, _, _, _, _, h, _⟩ => by simp at h, fun ⟨_, _, _, _, _, _, h, _⟩ => by simp at h⟩
  refine ⟨mem_salted, fun B => .trans ?_ (watcher_eq _ B ([], [], False) [] (by simp) (by simp) (by simp [e])),
    fun B => .trans ?_ (watcher_eq _ B ([], [], False) [] (by simp) (by simp) (by simp [e]))⟩
  · rw [wary, show waryHost = watcher (RG := RG) (ops P).verify from funext fun c => by
      cases c; exacts [rfl, rfl, funext fun _ => congrArg (Prog.ask _) (funext fun v => by cases v <;> rfl)]]
  · rw [waryTwo, show waryTwoHost = watcher (RG := RG) (opsTwo P).verify from funext fun c => by
      cases c; exacts [rfl, rfl, funext fun _ => congrArg (Prog.ask _) (funext fun v => by cases v <;> rfl)]]
theorem twoPins : TwoPins := fun _ => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ _ => rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem systemPins : SystemPins := fun P t => by
  refine ⟨rfl, rfl, fun _ => rfl, fun O F => ⟨trivial, fun s s' => ⟨fun h => h.elim id (·.1), .inl⟩, fun _ => rfl, fun _ _ => if_pos trivial,
    fun _ _ _ => PMF.pure_bind .., rfl, fun l => ⟨fun s g => ?_, fun e => ?_, fun _ => rfl⟩⟩⟩
  · simp only [Ops.system, Outer.fixed, true_and, id]
    rcases e : l.find? fun y => decide (y.1 = s) with _ | y <;> erw [e]
    exacts [(PMF.pure_bind ..).trans (Math.fixed_map ..), rfl]
  · simp only [Ops.system, Outer.fixed, List.filterMap_some]; rfl
end Vrf.Vole.Cipher
