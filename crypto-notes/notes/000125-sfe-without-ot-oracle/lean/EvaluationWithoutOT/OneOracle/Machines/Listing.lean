import EvaluationWithoutOT.OneOracle.Machines.Programs

/-!
# An oracle that runs programs

A *listing* takes the name of a program, with its input and some padding, and runs it on the random oracle, provided
that this costs no more than the length of the query. So a listing gives an adversary nothing that it could not have had
from the random oracle, and it makes every listed program efficient.
-/

noncomputable section
namespace EvaluationWithoutOT
open Complexity Shared

variable {Ω Q R C β ι Z : Type} (W : RandomOracle Ω Q R) (ok : Set Q)

namespace RandomOracle

/-- `f` is computed with at most `n` queries from `ok`, each of price at most `n`. -/
def Affords (n : ℕ) (f : (Q → R) → β) : Prop := Queryable (ok ∩ W.cheap n) n f

/-- `F` makes an oracle on strings out of the random oracle, and a query costs at most its length. -/
def Thrifty (F : (Q → R) → Oracle) : Prop := ∀ z, W.Affords ok z.length (F · z)

/-- The protocols `π κ` have polynomial size, and their messages and outputs are short. -/
def Runs [Coded Z] (π : ℕ → QueryProtocol Q R Z) : Prop :=
  ∃ b, PolyBounded b ∧ ∀ κ, (π κ).Within (ok ∩ W.cheap (b κ)) (b κ) ∧
    ∀ o p v, (((π κ).say p v).run o).length ≤ b κ ∧ codeLength (((π κ).output p v).run o) ≤ b κ

open Classical in
def listing [Coded C] (f : C → (Q → R) → Bool) (o : Q → R) : Oracle := fun z =>
  ∃ c, encode c = z ∧ W.Affords ok z.length (f c) ∧ f c o = true

variable {W ok} {n t : ℕ} {F F' : (Q → R) → Oracle}

theorem Affords.mono {f : (Q → R) → β} (h : W.Affords ok n f) (le : n ≤ t) : W.Affords ok t f :=
  Queryable.mono h (fun _ hq => ⟨hq.1, le_trans hq.2 le⟩) le

theorem Thrifty.affords {g : Oracle → β} (h : W.Thrifty ok F) (reads : Reads n g) (le : n * n ≤ t) :
    W.Affords ok t fun o => g (F o) :=
  (Queryable.through reads fun z hz => (h z).mono hz).mono
    (fun _ hq => ⟨hq.1, le_trans hq.2 ((Nat.le_mul_self n).trans le)⟩) le

theorem Thrifty.univ (h : W.Thrifty ok F) : W.Thrifty Set.univ F := fun z =>
  Queryable.mono (h z) (fun _ hq => ⟨trivial, hq.2⟩) le_rfl

theorem thrifty_const (O : Oracle) : W.Thrifty ok fun _ => O := fun _ => Queryable.const _

theorem Thrifty.join (h : W.Thrifty ok F) (h' : W.Thrifty ok F') : W.Thrifty ok fun o => join (F o) (F' o)
  | [] => Queryable.const _
  | false :: z => (h z).mono (Nat.le_succ _)
  | true :: z => (h' z).mono (Nat.le_succ _)

section
variable [Coded C] {f g : C → (Q → R) → Bool}

theorem listing_encode {c : C} (h : W.Affords ok (codeLength c) (f c)) (o : Q → R) :
    W.listing ok f o (encode c) = f c o := by
  rw [Bool.eq_iff_iff]
  simp only [listing, decide_eq_true_eq]
  exact ⟨fun ⟨_, e, _, yes⟩ => encode_injective e ▸ yes, fun yes => ⟨c, rfl, h, yes⟩⟩

theorem thrifty_listing (f : C → (Q → R) → Bool) : W.Thrifty ok (W.listing ok f) := by
  intro z
  by_cases h : ∃ c, encode c = z ∧ W.Affords ok z.length (f c)
  · obtain ⟨c, rfl, h⟩ := h
    exact Queryable.congr h fun o => (listing_encode h o).symm
  · refine (Queryable.const false).congr fun o => Eq.symm ?_
    simp only [listing, decide_eq_false_iff_not]
    exact fun ⟨c, e, cheap, _⟩ => h ⟨c, e, cheap⟩

theorem listing_congr {z : BitString} (h : ∀ c, encode c = z → f c = g c) (o : Q → R) :
    W.listing ok f o z = W.listing ok g o z := by
  simp only [listing, decide_eq_decide]
  exact exists_congr fun c => and_congr_right fun e => by rw [h c e]

end

/-! ## The listing of the honest protocols -/

/-- A function is efficient if the oracle tells each bit of its value, on a call with enough padding. -/
theorem efficient_of_bits {α β : Type} [Coded α] [Coded β] [Readable β] {O : Oracle} {f : ℕ → α → β} {b : ℕ → ℕ}
    (hb : PolyBounded b) (short : ∀ κ x, codeLength (f κ x) ≤ b κ) {call : ℕ × α × ℕ × ℕ → BitString}
    (hcall : PolyTime call) (bits : ∀ κ x j, ∀ pad ≥ b κ, O (call (κ, x, j, pad)) = (encode (f κ x)).getD j false) :
    Efficient .uniform O f := by
  obtain ⟨c, hc⟩ := hb
  exact ⟨fun x => f x.1 x.2.2, fun _ => [],
    polyTimeWith_of_bits (n := fun x => x.1 ^ c + c) (q := fun ((κ, _, x), j) => call (κ, x, j, κ ^ c + c))
      (by polytime) (by polytime) (fun _ => (short ..).trans (hc _)) fun _ _ => bits _ _ _ _ (hc _),
    fun _ => ⟨le_rfl, fun _ => rfl⟩⟩

/-- A call names a protocol, a view and one of the protocol's four parts. It asks for the bit `j` of the result, and is
padded. -/
def honestProgram [Coded Z] (honest : ι → ℕ → QueryProtocol Q R Z) : ι × ℕ × (Party × View) × ℕ × ℕ × ℕ → (Q → R) → Bool
  | (i, κ, (p, v), part, j, _padding), o =>
    let P := (honest i κ).run o
    ([encode P.rounds, encode P.length, encode (P.say p v), encode (P.output p v)].getD part []).getD j false

/-- One listing makes all the honest protocols efficient. The oracle `O` may have it behind any prefix `w`. -/
theorem exists_honest_listing [Coded ι] [Coded Z] [Readable Z] {honest : ι → ℕ → QueryProtocol Q R Z}
    (runs : ∀ i, W.Runs ok (honest i)) :
    ∃ H, W.Thrifty ok H ∧ ∀ o (w : BitString) (O : Oracle), (∀ z, O (w ++ z) = H o z) →
      ∀ i, Protocol.IsEfficient .uniform O fun κ => (honest i κ).run o := by
  refine ⟨W.listing ok (honestProgram honest), thrifty_listing _, fun o w O hO i => ?_⟩
  obtain ⟨b, hb, size⟩ := runs i
  -- A part `f` of the protocol is efficient, because the padding pays for its queries.
  have efficient {α β : Type} [Coded α] [Coded β] [Readable β] (part : ℕ) (φ : α → Party × View) (hφ : PolyTime φ)
      (f : ℕ → α → (Q → R) → β)
      (runs : ∀ κ x j pad o, (encode (f κ x o)).getD j false = honestProgram honest (i, κ, φ x, part, j, pad) o)
      (cheap : ∀ κ x, W.Affords ok (b κ) (f κ x)) (short : ∀ κ x, codeLength (f κ x o) ≤ 4 * b κ + 1) :
      Efficient .uniform O fun κ x => f κ x o := by
    refine efficient_of_bits (b := fun κ => 4 * b κ + 1) (by fun_prop) short
      (call := fun (κ, x, j, pad) => w ++ encode (i, κ, φ x, part, j, pad)) (by polytime) fun κ x j pad padded => ?_
    have affords := (Queryable.map (cheap κ x) fun y => (encode y).getD j false).congr (runs κ x j pad)
    refine (hO _).trans ((listing_encode (Affords.mono affords ?_) o).trans (runs ..).symm)
    simp only [codeLength_mk, codeLength_unary] at padded ⊢
    omega
  have blank : PolyTime fun _ : Unit => (alice, (⟨[], [], []⟩ : View)) := (PTime.const _).polyTime
  exact
    { rounds := efficient 0 _ blank (fun κ _ _ => (honest i κ).rounds) (by intros; rfl) (fun _ _ => Queryable.const _)
        fun κ _ => by have := (size κ).1.rounds; rw [codeLength_unary]; omega
      length := efficient 1 _ blank (fun κ _ _ => (honest i κ).length) (by intros; rfl) (fun _ _ => Queryable.const _)
        fun κ _ => by have := (size κ).1.length; rw [codeLength_unary]; omega
      say := efficient 2 id PTime.self.polyTime (fun κ x o => ((honest i κ).say x.1 x.2).run o) (by intros; rfl)
        (fun κ _ => Queryable.run ((size κ).1.say _ _)) fun κ _ => codeLength_bitString ((size κ).2 _ _ _).1
      output := efficient 3 id PTime.self.polyTime (fun κ x o => ((honest i κ).output x.1 x.2).run o) (by intros; rfl)
        (fun κ _ => Queryable.run ((size κ).1.output _ _)) fun κ _ => ((size κ).2 _ _ _).2.trans (by omega) }

end RandomOracle
end EvaluationWithoutOT
