import WalletProgram.KeyPhaseLaws
/-! What founding needs of honest devices, all members honest. -/
namespace LedgerRules.ConsentProgram
open LedgerRules.HushGames
variable {N : Net} {E : ConsentProgram.Env} (L : Link N E) (U : Univ L.prog) (G : HushGames.Env N)
/-- lf, sh: the parts by place; R1: the roster before the shares -/
structure LawFd (γ : Grp N) : Type where
  (lf sh : Nat → E.Pt) (R1 : E.Ro)
  r1 : ∀ b, (L.fn0 γ.gp b).ros1 ((List.range γ.mem.length).map lf) = some R1
  leaf : ∀ {m p : Nat}, γ.mem[m]? = some (some p) → ∃ y, Ans L G p (γ.gp, .leaf) (.part γ.label) (.part false (lf m), y)
  share : ∀ {m p : Nat}, γ.mem[m]? = some (some p) → ∃ y, Ans L G p (γ.gp, .share R1) (.part γ.label) (.part true (sh m), y)
  enrol : ∀ {m p : Nat}, γ.mem[m]? = some (some p) → let R := E.ros2 R1 ((List.range γ.mem.length).map sh)
    ∃ d y, Ans L G p (γ.gp, .enrol R) (.enrol γ.label (N.avk (N.many (L.ro γ.gp R))) γ.t γ.mem.length) (.card d, y) ∧ ∀ b, (L.fn0 γ.gp b).fit R d = true
  lab : ∀ {p g q a t n y}, Drew U G p (g, q) (.enrol γ.label a t n) y → (∃ r, q = .enrol r) ∧ ∀ x ∈ g, x.1 = γ.label
end LedgerRules.ConsentProgram
