import Vrf.Nizk.Statement.Reductions
/-! # Systems side by side, each on oracles of its own -/
noncomputable section
namespace Vrf.Nizk
open Classical Common
variable {I : Type} {S W Z P K : I → Type} {V : (i : I) → Z i → Type} {rel : (i : I) → S i → W i → Prop}
/-- The entry, if it has the index `i`. -/
def pick {A : I → Type} (i : I) (x : Σ j, A j) : Option (A i) := if h : x.1 = i then some (h ▸ x.2) else none
abbrev All (V : (i : I) → Z i → Type) : (Σ i, Z i) → Type := fun z => V z.1 z.2
def part (V : (i : I) → Z i → Type) (i : I) : Into (V i) (All V) := ⟨Sigma.mk i, fun _ => .refl _, sigma_mk_injective⟩
/-- If one part allows one witness only for each statement, the rule holds for all parts. -/
def System.pi (Γ : (i : I) → System (rel i) (V i) (P i) (K i)) :
    System (fun (s : Σ i, S i) (w : Σ i, W i) => ∃ w' ∈ pick s.1 w, rel s.1 s.2 w') (All V) (Σ i, P i) (Σ i, K i) where
  prove s w := (pick s.1 w).elim (pure none) fun w => Option.map (Sigma.mk s.1) <$> (part V s.1).up ((Γ s.1).prove s.2 w)
  verify s π := (pick s.1 π).elim (pure false) fun π => (part V s.1).up ((Γ s.1).verify s.2 π)
  once := ∃ i, (Γ i).once
  same s s' := ∃ y ∈ pick s'.1 s, (Γ s'.1).same y s'.2
  σ := (i : I) → (Γ i).σ
  start i := (Γ i).start
  set u z := (Γ z.1).set (u z.1) z.2
  simulate s u := (fun r => (r.1.map (Sigma.mk s.1), Function.update u s.1 r.2)) <$> (part V s.1).up ((Γ s.1).simulate s.2 (u s.1))
  secret w := ⟨w.1, (Γ w.1).secret w.2⟩
  guess u x := ((Γ x.1.1).guess (u x.1.1) ⟨x.1.2, x.2⟩).map fun g => (⟨_, g.1⟩, ⟨_, g.2⟩)
  extract L s π := (pick s.1 π).bind fun π => ((Γ s.1).extract ((part V s.1).log L) s.2 π).map (Sigma.mk s.1)
variable {G S W Z P K α : Type} {RG : G → Type} {V : Z → Type}
/-- The same calls without the guesses. -/
def muteHost : (c : Try G Z S P) → Trier RG V S W P K (c.Reply RG V W K) | .guesses => pure [] | c => call c
def mute (X : Trier RG V S W P K α) : Trier RG V S W P K α := X.via muteHost
def Trier.Quiet (X : Trier RG V S W P K α) : Prop := Law.Calls (· matches .guesses) X 0
end Vrf.Nizk
