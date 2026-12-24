import Vrf.Vole.CipherSound.Witness.Broken
/-! # The premises of Theorem B hold together at nine trees, 112 bits and commitments of 136 bits -/
noncomputable section
namespace Vrf.Vole.Cipher.Witness
open Classical Common Fintype Polynomial Qrom
attribute [local irreducible] List.finRange

/-- The statement s asks for a product of two bits and for s = 0. The first message shows s 0. -/
@[reducible] def shows : Params := { pair with Y := Math.Gf 128, shown := (· 0) }
abbrev doom : shows.R.Doom 0 := Symmetric.failing shows.R rfl
abbrev outer := Outer.fixed shows.R ((), fun _ _ => ())
/-- The name keeps s 0 and the salt nothing. A further oracle and AES-256 give s 1. -/
def split : Split shows fun _ : Unit => Blk where
  name s := ![s 0, 0]
  resolve s := do
    let a : Blk ← call (R := Two (V shows) fun _ : Unit => Blk) (.inr ())
    let b ← Core.left (aes256 0 0); pure ![s 0, toGf (a + b)]
  n := 1
  strip _ := 0
  join _ y := ![y, 0]
def proof : Proof (ops shows) := ⟨(), 0, 0, fun _ => 0, 0, (), 0, (), nofun, 0, 1, (0 : Fin (2 ^ 32))⟩
def proofNamed : Proof split.toNames.ops := ⟨(), 0, 0, fun _ => 0, 0, (), 0, (), nofun, 0, 1, (0 : Fin (2 ^ 32))⟩
def proofSplit : Proof split.ops := ⟨(), 0, 0, fun _ => 0, 0, (), 0, (), nofun, 0, 1, (0 : Fin (2 ^ 32))⟩
/-- A side world with one random bit. -/
abbrev side : Env Unit fun _ => Bool := .random fun _ => unif Bool
/-- It hashes a salt, and hands in a fixed proof. -/
def player : Prog (Z shows ⊕ Unit) (Two (V shows) fun _ => Bool) (shows.St × Proof (ops shows)) :=
  (fun _ => (1, proof)) <$> Core.left (hash (P := shows) (.salt 1))
def sidePlayer : Prog (Unit ⊕ Z shows) (Two (fun _ => Bool) (V shows)) (shows.St × Proof (ops shows)) :=
  (fun _ => (1, proof)) <$> Core.right (hash (P := shows) (.salt 1))
def named {β : Type} (π : β) : Prog ((Z shows ⊕ Unit) ⊕ Unit) (Two (Two (V shows) fun _ => Blk) fun _ => Bool) (shows.St × β) :=
  (fun _ => (1, π)) <$> Core.left (Core.left (hash (P := shows) (.salt 1)))

theorem zero_true : outer.rel (0 : shows.St) 0 := fun _ =>
  ⟨fun _ => show algebraMap F2 (Math.Gf 128) 0 + algebraMap F2 _ 0 * algebraMap F2 _ 0 = 0 by simp, fun _ _ _ => rfl⟩
theorem untrue {s : shows.St} (h : s ≠ 0) : doom.False s () () := fun _ _ => .inr (Function.ne_iff.1 h)
theorem counted {Q α : Type} {R : Q → Type} {p : Prog Q R α} {a o} (h : Law.Calls o p 1) : Counted a o 1 1 1 1 p :=
  ((closed _ _ _ p a o).2 _ _ _ _ ((closed _ _ _ p a o).1 1 h)).1 _ _ _ _ zero_le_one zero_le_one zero_le_one le_rfl
/-- The set is sound with B = 122.5, has a true and a false statement, and dooms those with no witness. -/
theorem set_met : shows.Sound ∧ (122.5 : ℝ) ≤ 128.8 ∧ Aes.Holds shows.G (2 ^ shows.c) (2 ^ (122.5 : ℝ)) (2 ^ (-140 : ℝ)) ∧
    max 2 (shows.dm + 1) * shows.thr * 2 ^ 64 ≤ card shows.G.Chal ∧ outer.Dooms doom ∧ outer.rel (0 : shows.St) 0 ∧ doom.False (1 : shows.St) () () := by
  obtain ⟨-, -, -, k, ex, gr, -⟩ := premises_at 9 112 136 (by decide) (by decide) (by decide) (by decide) (by decide)
  have ch := (Crt.exact_sets (9, 112) (by decide)).2.2.1
  have one : Set.range shows.quad = {(sample' 9 112 136).quad ()} := Set.range_const
  exact ⟨⟨⟨k.trees, k.depth, k.lead, k.masks, k.short, k.eno, k.few, k.sno, k.lane, by decide⟩, ex.inj,
      ⟨fun _ => gr.quad (), fun s _ _ k _ _ => ⟨C (s k), by simp, fun _ => eval_C.symm⟩⟩, by decide,
      one ▸ Set.finite_singleton _, by simp [one]⟩, by norm_num, Aes.crate.1 _ ⟨rfl, by decide⟩ _ le_rfl,
    le_of_le_of_eq (by decide) (ch.symm.trans (@Nat.card_eq_fintype_card _ (_))),
    fun s n _ _ _ => untrue fun e => n ⟨0, (show s = (0 : shows.St) from e) ▸ zero_true⟩, zero_true, untrue one_ne_zero⟩
/-- Names that read a further oracle and a cipher are in order, with or without the split, a simulator exists, and players with one call keep their counts. -/
theorem names_met : split.Ok ∧ split.toNames.Ok ∧ (Quantum.Tabled side Qrom.all ∧ Nonempty (Faker (ops shows))) ∧
    (Law.Calls Sum.isLeft player 1 ∧ Select.Player Qrom.all Qrom.all 1 1 1 player) ∧
    (Law.Calls Sum.isRight sidePlayer 1 ∧ Counted (Sum.elim Qrom.all Qrom.all) Sum.isRight 1 1 1 1 sidePlayer) ∧
    (Law.Calls (Sum.elim Sum.isLeft fun _ => false) (named proofNamed) 1 ∧ Select.Player Qrom.all Sum.isLeft 1 1 1 (named proofNamed)) ∧
    Law.Calls (Sum.elim Sum.isLeft fun _ => false) (named proofSplit) 1 ∧ Select.Player Qrom.all Sum.isLeft 1 1 1 (named proofSplit) :=
  have ok : split.toNames.Ok := ⟨fun _ _ _ => trivial, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    Nat.one_le_two_pow, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  ⟨⟨ok, fun _ => rfl⟩, ok, ⟨Quantum.Lifting.tabled_random .., ⟨faker _⟩⟩, ⟨⟨le_rfl, fun _ => trivial⟩, counted ⟨le_rfl, fun _ => trivial⟩⟩,
    ⟨⟨le_rfl, fun _ => trivial⟩, counted ⟨le_rfl, fun _ => trivial⟩⟩,
    ⟨⟨le_rfl, fun _ => trivial⟩, counted ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => trivial⟩, counted ⟨le_rfl, fun _ => trivial⟩⟩
/-- With no proof of work, a false statement that is its own name has a proof with a nonzero challenge. -/
theorem guess_met : ∃ (P : Params) (A : Names P fun _ : Unit => Blk) (D : P.R.Doom 0) (y : P.St × Proof A.ops), A.Ok ∧ 2 ^ 64 ≤ P.thr ∧
    y.2.later.c ≠ 0 ∧ D.False y.1 () () ∧ ∀ t, val t (A.resolve (A.name y.1)) = y.1 :=
  ⟨{ shows with thr := 2 ^ 64 }, ⟨id, pure, 0⟩, doom, (1, ⟨(), 0, 0, fun _ => 0, 0, (), 0, (), nofun, 0, 1, (0 : Fin (2 ^ 32))⟩),
    ⟨fun _ => trivial, fun _ => trivial, Nat.zero_le _, fun _ => trivial⟩, le_rfl,
    fun e => one_ne_zero (congrFun e ⟨⟨(0 : Fin 9), 0⟩, trivial⟩), untrue one_ne_zero, fun _ => rfl⟩
end Vrf.Vole.Cipher.Witness
