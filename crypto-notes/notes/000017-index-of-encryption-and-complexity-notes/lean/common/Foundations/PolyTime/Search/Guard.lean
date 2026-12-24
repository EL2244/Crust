import Foundations.PolyTime.Search.FewConst

/-! Defines quantities bounded by one constant across all parameters. Proves that a conjunction of p and q, or q
itself when it implies p, is decided by deciding p and deciding q where p holds. -/

noncomputable section

namespace Pke.Unif

variable {α α' : Type} {e : α → Tree} {e' : α' → Tree} {m n : α → ℕ} {p q : α → Prop}

/-- One constant bounds all the numbers `n a`. The encoding of the parameters appears as an argument so that
`ptime` treats this as a goal. -/
def UConst (_e : α → Tree) (n : α → ℕ) : Prop := ∃ d, ∀ a, n a ≤ d

theorem UConst.const (d : ℕ) : UConst e fun _ => d := ⟨d, fun _ => le_rfl⟩
/-- To decide a conjunction, it suffices to decide `p`, and to decide `q` on the parameters satisfying `p`. -/
theorem PDec.and' (hp : PDec e p) (hq : PDec (sub e p) fun x => q x.1) : PDec e fun a => p a ∧ q a :=
  (hp.dand hq).congr fun _ => exists_prop.symm
/-- If `q` implies a decided property `p`, it suffices to decide `q` on the parameters satisfying `p`. -/
theorem PDec.of_guard (hp : PDec e p) (hq : PDec (sub e p) fun x => q x.1) (imp : ∀ a, q a → p a) : PDec e q :=
  (hp.and' hq).congr fun a => (and_iff_right_of_imp (imp a)).symm

@[ptime] theorem PTime.bodd {i : α → ℕ} (hi : PTime e i) : PTime e fun a => (i a).bodd :=
  PTime.congr (f := fun a => Decidable.decide (i a % 2 = 1)) (by ptime) fun a => by
    rw [Nat.mod_two_of_bodd]
    cases (i a).bodd <;> rfl
@[ptime] theorem PTime.finOfNat [∀ a, NeZero (n a)] (hn : PTime e n) (hm : PTime e m) :
    PTime e fun a => Fin.ofNat (n a) (m a) := hm.modNat hn
@[ptime] theorem PTime.range' (hm : PTime e m) (hn : PTime e n) : PTime e fun a => List.range' (m a) (n a) :=
  PTime.congr (f := fun a => (List.range (n a)).map (m a + ·)) (by ptime) fun _ => List.range'_eq_map_range
/-! ## Options -/
section Option
variable {β : α → Type} [∀ a, Coded (β a)] {o : ∀ a, Option (β a)} {p : ∀ a, β a → Prop}

@[ptime] theorem PDec.bexOption (ho : PTime e o) (hp : PDec (ext e β) fun x => p x.1 x.2) :
    PDec e fun a => ∃ b ∈ o a, p a b := (UFew.ofOption ho).bex hp
@[ptime] theorem PDec.ballOption (ho : PTime e o) (hp : PDec (ext e β) fun x => p x.1 x.2) :
    PDec e fun a => ∀ b ∈ o a, p a b := (UFew.ofOption ho).ball hp
@[ptime] theorem PDec.memOption {x : ∀ a, β a} (hx : PTime e x) (ho : PTime e o) : PDec e fun a => x a ∈ o a :=
  .eq ho hx.some
end Option

end Pke.Unif
