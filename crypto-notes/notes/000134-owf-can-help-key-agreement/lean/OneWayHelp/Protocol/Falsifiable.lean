import OneWayHelp.Machines.Primitives
import OneWayHelp.Machines.Random
import OneWayHelp.Statements
import Shared.Probability.Extractors.Trevisan

/-!
# The helper is a falsifiable primitive

Its challenger does not need the tables, so it is efficient. And it has an efficient implementation, in which no block
is safe and Bob's reply is his secret key (Section 8.1).
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

set_option synthInstance.maxSize 1024

/-! ## The challenger -/

/-- The challenger's verdict. -/
def Helper.challenger {κ : Param} (Z : Helper κ) (B : Attack κ) : Law Bool :=
  law fun k : KeyA κ × KeyB κ =>
    let c := Z.challenge k.1 k.2
    decide (B.key (c, Z.opened k.1 k.2 (B.passwords c)) = k.2)

theorem offersRandom_challenger {α Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {O : α → Q → A} {κ : α → Param}
    {Z : ∀ a, Helper (κ a)} {B : ∀ a, Attack (κ a)} (hκ : PTime e κ) (hZ : Offers e Z O) (hB : Offers e B O) :
    OffersRandom e (fun a => (Z a).challenger (B a)) O :=
  have verdict : OPPT e (fun a => (Z a).challenger (B a)) O := by oracletime
  have tell : OTime (ext (ext e fun _ => Bool) fun _ => Unit) (fun p => p.1.2) fun p => O p.1.1 :=
    PTime.var.weaken.oTime
  verdict.offersRandom (Ω := fun _ => Bool) (fun _ b => b) tell

theorem helper_falsifiable : helper.Falsifiable := by
  have short := shortAnswers_helper.prod_id shortAnswers_attacks
  have both := short.offers (fun p : _ × ℕ => enc p.2) Prod.fst
  have hn : PTime (fun p : ((∀ κ, Helper κ) × ∀ n, Attack (.ceil n)) × ℕ => enc p.2) fun p => p.2 := PTree.self
  refine ⟨fun Z n => (Z (.ceil n)).challenger, short.blackBoxPPT (Θ := fun _ : ℕ => Bool) ⟨⟨0, true⟩, .nat, .bool⟩
    (offersRandom_challenger (ptime_ceil hn) (both.fst.apply (ptime_ceil hn)) (both.snd.apply hn)), fun Z B d => ?_⟩
  simp only [Helper.challenger, Law.pr_bind, pr_law, decide_eq_true_eq]
  rfl

/-! ## An efficient implementation -/

namespace Insecure
variable (κ : Param) {n : ℕ}

theorem two_pow_eq : 2 ^ (4 * κ.val.log2) = κ.val ^ 4 := by
  obtain ⟨_, k, -, rfl⟩ := κ
  rw [Nat.log2_two_pow, pow_mul']

/-- A row or column index is written in the first bits of a secret key. -/
def line (x : Str n) : Line κ :=
  ⟨num fun i : Fin (4 * κ.val.log2) => orZero x i.val, (num_lt _).trans_eq (two_pow_eq κ)⟩

/-- The passwords are disjoint substrings of Alice's key. -/
def passwords (a : Str n) (j : Index κ) : Password κ := fun i => orZero a (finProdFinEquiv (finProdFinEquiv j, i)).val

/-- The insecure implementation. -/
def implementation : Helper κ where
  genA a := (0, line κ a)
  row _ _ := none
  list q j := (passwords κ q.1 j, 0)
  dec q := some q.2.2
  genB b := (0, line κ b)
  col _ _ := none
  req _ _ := none
  reply q := q.1

theorem law_line (le : 4 * κ.val.log2 ≤ n) : law (line κ : Str n → _) = unif (Line κ) :=
  let number : Str (4 * κ.val.log2) ≃ Line κ := (binEquiv _).symm.trans (finCongr (two_pow_eq κ))
  (law_comp (law_orZero_comp Fin.val_injective fun i : Fin (4 * κ.val.log2) => i.2.trans_le le) number).trans
    (law_bijective number.bijective)

theorem law_passwords (le : κ.val ^ 9 ≤ n) : law (passwords κ : Str n → _) = unif (Index κ → Password κ) := by
  let place : Index κ × Fin κ.val ≃ Fin (κ.val ^ 4 * κ.val ^ 4 * κ.val) :=
    (finProdFinEquiv.prodCongr (.refl _)).trans finProdFinEquiv
  have room : κ.val ^ 4 * κ.val ^ 4 * κ.val = κ.val ^ 9 := by ring
  exact (law_comp (law_orZero_comp (d := n) (Fin.val_injective.comp place.injective)
    fun i => (place i).2.trans_le (by omega)) (Equiv.curry ..)).trans (law_bijective (Equiv.curry ..).bijective)

theorem hasTables : (implementation κ).HasTables fun _ _ => none where
  row _ _ _ := rfl
  col _ _ _ := rfl
  safe _ _ _ _ := nofun
  required _ _ _ _ := nofun
  uniformIndex := by
    have room : 4 * κ.val.log2 ≤ κ.val ^ 5 := (Nat.lt_two_pow_self.le.trans_eq (two_pow_eq κ)).trans
      (Nat.pow_le_pow_right (NeZero.pos _) (by omega))
    have cell : (law fun k : KeyA κ × KeyB κ => (line κ k.1, line κ k.2)) = unif (Index κ) := by
      rw [law_pair, law_line κ (Nat.le_add_left ..), law_line κ room, unif_prod_unif]
    exact (law_comp cell fun j => (((0, 0) : Session κ), j)).trans (Law.bind_const (unif (KeyA κ × KeyB κ)) _).symm
  uniformPasswords := Law.ext' fun φ => by
    change ((unif (KeyA κ × KeyB κ)).ex fun k => φ ((0, 0), k.2, fun _ => 0, passwords κ k.1)) =
      (unif (KeyA κ × KeyB κ)).ex fun k => (unif (Index κ → Password κ)).ex fun p => φ ((0, 0), k.2, fun _ => 0, p)
    simp only [ex_unif_pair, Law.ex_const]
    have uniform : law (passwords κ : KeyA κ → _) = unif _ := law_passwords κ (by omega)
    exact (Law.ex_comm ..).trans (Law.ex_congr _ fun b => ex_unif_comp uniform fun p => φ ((0, 0), b, fun _ => 0, p))
  correct := (Law.pr_eq_zero _ fun _ h => h rfl).trans_le (by positivity)

section
variable {α : Type} {e : α → Tree} {κ : α → Param} {n : α → ℕ} {x : ∀ a, Str (n a)} (hκ : PTime e κ) (hx : PTime e x)
include hκ hx

@[ptime] theorem ptime_line : PTime e fun a => line (κ a) (x a) :=
  PTime.finMk (PTime.num (by ptime) ((hκ.subtypeVal.powConst 4).pbound.of_le fun a => (two_pow_eq (κ a)).le))

@[ptime] theorem ptime_passwords {j : ∀ a, Index (κ a)} (hj : PTime e j) :
    PTime e fun a => passwords (κ a) (x a) (j a) := by unfold passwords; polytime

end

/-- A family of functions, one for each security parameter, takes polynomial time. -/
def Fast {X Y : Param → Type} [∀ κ, Coded (X κ)] [∀ κ, Coded (Y κ)] (f : ∀ κ, X κ → Y κ) : Prop :=
  PTime (ext enc X) fun p => f p.1 p.2

theorem Fast.sumMap {X X' Y Y' : Param → Type} [∀ κ, Coded (X κ)] [∀ κ, Coded (X' κ)] [∀ κ, Coded (Y κ)]
    [∀ κ, Coded (Y' κ)] {f : ∀ κ, X κ → Y κ} {g : ∀ κ, X' κ → Y' κ} (hf : Fast f) (hg : Fast g) :
    Fast fun κ => Sum.map (f κ) (g κ) := by
  unfold Fast at hf hg ⊢
  polytime

theorem polyTime : PolyTime (ask implementation) := by
  have hκ : PTime (enc : Param → Tree) fun κ => κ.val := PTree.self
  have genA : Fast fun κ => (implementation κ).genA := by unfold Fast implementation; polytime
  have row : Fast fun κ => (implementation κ).row := by unfold Fast implementation; polytime
  have list : Fast fun κ => (implementation κ).list := by unfold Fast implementation; polytime
  have dec : Fast fun κ => (implementation κ).dec := by unfold Fast implementation; polytime
  have genB : Fast fun κ => (implementation κ).genB := by unfold Fast implementation; polytime
  have col : Fast fun κ => (implementation κ).col := by unfold Fast implementation; polytime
  have req : Fast fun κ => (implementation κ).req := by unfold Fast implementation; polytime
  have reply : Fast fun κ => (implementation κ).reply := by unfold Fast implementation; polytime
  have all := (genA.sumMap (row.sumMap (list.sumMap dec))).sumMap (genB.sumMap (col.sumMap (req.sumMap reply)))
  exact PTime.polyTime (PTree.self.fst.node all :)

end Insecure

/-- **Theorem 5.1, first sentence.** -/
theorem helperIsFalsifiablePrimitive : HelperIsFalsifiablePrimitive :=
  ⟨helper_falsifiable, Insecure.implementation, fun κ => ⟨_, Insecure.hasTables κ⟩, Insecure.polyTime⟩

end OneWayHelp
