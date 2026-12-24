import Vrf.Select.Proof.GrindTop
import Vrf.Qrom.Proof.Hide.Unread
/-! # Witnesses and controls for the expansion lemma and for grinding by a cipher -/
noncomputable section
namespace Vrf.Select.Witness
open Classical Common Quantum Function Finset Vrf.Qrom
open scoped ENNReal

/-- One string out of 2^128 is a thin set above 2^-150. A constant expander may be crowded, and another
is not. -/
def Sized : Prop := let L : Unit → Fin (2 ^ 256) → Set (Fin (2 ^ 128)) := fun _ _ => {0}; let r : ℝ := (1 + 1 / 2 ^ 19) * (1 / 2 ^ 128)
  Thin L (1 / 2 ^ 128) ∧ (1 : ℝ) / 2 ^ 150 ≤ 1 / 2 ^ 128 ∧ Crowded L r (fun _ => 0) ∧ ¬ Crowded L r fun _ => 1
/-- The number of contexts is needed: with a context for each expander, all expanders are crowded. -/
def ContextsNeeded : Prop := ∀ (D Y : Type) [Fintype D] [Nonempty D] [Fintype Y] [Nonempty Y],
  let L : (D → Y) → D → Set Y := fun c s => {c s}
  Thin L (1 / Fintype.card Y) ∧ ∀ r < (1 : ℝ), ∀ H, Crowded L r H
/-- Many digests are needed: with one digest, half of the expanders are crowded. -/
def DigestsNeeded : Prop := let L : Unit → Unit → Set Bool := fun _ _ => {true}
  Thin L (1 / 2) ∧ Core.mass (unif (Unit → Bool)) {H | Crowded L ((1 + 1 / 2 ^ 19) * (1 / 2)) H} = 1 / 2
/-- Distinct counters are needed: with one counter used twice, all ciphers are crowded on a set of density 1/2. -/
def CountersNeeded : Prop := ∀ (D : Type) [Fintype D] [Nonempty D], let L : Unit → D → Set (Bool → Bool) := fun _ _ => {y | y true = y false}
  Thin L (1 / 2) ∧ ∀ r < (1 : ℝ), ∀ π, Crowded L r (counterMode (fun _ => true) π)
/-- The blocks whose first 32 bits are zero have density 2^-32, and the identity cipher is dense on them. -/
def Zeros : Prop := let T : Unit → Fin (2 ^ 32) → Set (Fin (2 ^ 32) × ZMod (2 ^ 96)) := fun _ _ => {y | y.1 = 0}
  (∀ h i, Core.mass (unif _) (T h i) ≤ 1 / 2 ^ 32) ∧ Dense T ((1 + 1 / 2 ^ 20) * (1 / 2 ^ 32)) fun _ => 1
/-- Each call of the cipher calls F, and at F = 0 the cipher is π. -/
def RoutePins : Prop := ∀ (Z G H I R : Type) (V : Z → Type) (RG : G → Type) [AddCommGroup R] (π : H → Equiv.Perm (I × R)),
  (∀ c, ¬ Law.Calls all (route (V := V) (RG := RG) π (.inr c)) 0) ∧ shifted π 0 = π ∧
    ∀ F h i r, shifted π F h (i, r) = π h (i, r + F (h, i))
variable {H I R : Type} [AddCommGroup R]
/-- The chain with no digest, whose last call is the grinding call. -/
def valid (T : H → I → Set (I × R)) (π : H → Equiv.Perm (I × R)) :
    Chain (WithF (fun _ : Empty => Unit) H I R) (H × I) (J := 0) fun _ => Unit :=
  ⟨Sum.elim Empty.elim id, fun _ _ => False, fun _ _ => False, fun _ _ _ => (), fun _ _ _ => (),
    fun g _ k => π k.1 (k.2, g (.inr k)) ∈ T k.1 k.2⟩
/-- The premises of GrindDigests hold together, with no bad tables: off the dense ciphers the chain is Ok, and the player that tries one
counter is counted and passes only on a hit. -/
def Together : Prop := ∀ (H I R : Type) [AddCommGroup R] [Fintype H] [Fintype I] [Fintype R] (T : H → I → Set (I × R))
  [∀ c, Fintype (WithF (fun _ : Empty => Unit) H I R c)] [∀ π k, Fintype ((valid T π).Cell k)] (r : ℝ) (h : H) (i : I),
  let p : Prog _ (WithCipher (fun _ : Empty => Unit) (fun _ : Empty => Unit) H I R) (I × R) := .ask (.inr (h, true, i, 0)) .ret
  Counted (Sum.elim (Sum.elim all all) all) (Sum.elim (Sum.elim all fun _ => false) all) 1 0 0 1 p ∧ Tabled Env.closed all ∧
  ∀ π, ¬ Dense T r π → all ∘ (valid T π).cell = Sum.elim all all ∧ (valid T π).Ok (lawF fun _ => .pure ()) all r ∧ (valid T π).Apart ∧
    Implies (lawF fun _ => .pure ()) Env.closed (p.via (route π)) (· ∈ T h i) fun g _ => (valid T π).Hit g Fin.elim0 (h, i)
def ExpandClaim : Prop := Sized ∧ ContextsNeeded ∧ DigestsNeeded ∧ CountersNeeded ∧ Zeros ∧ RoutePins ∧ Together

theorem mass_one {Y : Type} [Fintype Y] [Nonempty Y] (y : Y) : Core.mass (unif Y) {y} = 1 / Fintype.card Y := by
  rw [mass_eq, show (fun w => ind (w ∈ ({y} : Set Y))) = fun w => ind (w = y) from rfl, mean_ind_eq, unif_apply]; simp
theorem all_crowded {C D Y : Type} [Fintype D] [Nonempty D] {L : C → D → Set Y} {r : ℝ} (h : r < 1) {str} (c)
    (u : ∀ s, str s ∈ L c s) : Crowded L r str := ⟨c, by
  rw [filter_true_of_mem fun s _ => u s, card_univ]
  exact mul_lt_of_lt_one_left (Nat.cast_pos.2 Fintype.card_pos) h⟩
theorem none_crowded {C D Y : Type} [Fintype D] {L : C → D → Set Y} {r : ℝ} (h : 0 ≤ r) {str}
    (u : ∀ c s, str s ∉ L c s) : ¬ Crowded L r str := fun ⟨c, v⟩ => by
  rw [filter_false_of_mem fun s _ => u c s, card_empty, Nat.cast_zero] at v
  exact absurd v (not_lt.2 (by positivity))
theorem all_dense [Fintype R] {T : H → I → Set (I × R)} {r : ℝ} (hr : r < 1) {π : H → Equiv.Perm (I × R)} (h i)
    (u : ∀ f, π h (i, f) ∈ T h i) : Dense T r π := ⟨h, i, by
  rw [filter_true_of_mem fun s _ => u s, card_univ]
  exact mul_lt_of_lt_one_left (Nat.cast_pos.2 Fintype.card_pos) hr⟩
theorem sized : Sized := by
  refine ⟨fun _ _ => (mass_one _).trans_le (by rw [Fintype.card_fin]; norm_num), by norm_num,
    all_crowded (by norm_num) () fun _ => rfl, none_crowded (by positivity) fun _ _ => one_ne_zero⟩
theorem digestsNeeded : DigestsNeeded := by
  refine ⟨fun _ _ => (mass_one _).trans_le (by simp), ?_⟩
  have : {H : Unit → Bool | Crowded (fun (_ _ : Unit) => {true}) ((1 + 1 / 2 ^ 19) * (1 / 2)) H} = {fun _ => true} := by
    ext H
    refine ⟨fun u => funext fun s => ?_, fun e => all_crowded (by norm_num) () fun s => congrFun e s⟩
    by_contra n
    exact none_crowded (by positivity) (fun _ _ => n) u
  exact (congrArg _ this).trans ((mass_one _).trans (by simp))
theorem countersNeeded : CountersNeeded := fun D _ _ => ⟨fun _ _ => by
  rw [mass_unif, show Finset.card _ = 2 by
    convert (by decide : (univ.filter fun y : Bool → Bool => y true = y false).card = 2); rfl]
  norm_num, fun _ h _ => all_crowded h () fun _ => rfl⟩
theorem zeros : Zeros := by
  refine ⟨fun _ _ => mass_le (by positivity) ?_, ?_⟩
  · rw [mean_unif_prod]
    refine (le_of_eq (congrArg _ (funext fun a => Common.mean_const _ (ind (a = 0))))).trans (le_of_mass (T := {0}) ?_)
    exact (mass_one _).trans_le (by rw [Fintype.card_fin]; norm_num)
  · exact all_dense (by norm_num) () 0 fun _ => rfl
theorem routePins : RoutePins := fun _ _ _ _ _ _ _ _ π => ⟨fun ⟨_, b, _, _⟩ u => by cases b <;> exact absurd u.1 (by simp),
  funext fun h => Equiv.ext fun y => by simp [shifted, Equiv.prodCongrRight], fun _ _ _ _ => rfl⟩
theorem together : Together := by
  intro H I R _ _ _ _ T _ _ r h i p
  refine ⟨(Counted.classical (p := p) (h := 1) ⟨le_rfl, fun _ => trivial⟩).mono zero_le_one le_rfl le_rfl le_rfl,
    stillTabled _ _ _ _ fun x => x.elim, fun π u => ⟨funext fun c => by cases c <;> rfl,
    ⟨fun _ _ e => e.elim, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ v => v, fun _ _ _ _ => ⟨rfl, fun _ e => e.elim⟩, fun g m k => ?_⟩,
    fun _ _ _ e => e.elim,
    fun g _ y hy t => ⟨fun j => j.elim0, ?_⟩⟩⟩
  · rw [tables_fresh _ ⟨.inr k, rfl⟩]
    refine mean_le _ fun w _ => le_trans (le_of_eq (congrArg _ (funext fun f => ind_congr ?_)))
      (share_le (fun f => π k.1 (k.2, f) ∈ T k.1 k.2) fun v => u ⟨k.1, k.2, by convert v⟩)
    simp only [valid, Chain.put, Sum.elim_inr, id]
    exact iff_of_eq (congrArg (fun f => π k.1 (k.2, f) ∈ T k.1 k.2) ((dif_pos rfl).trans (@update_self _ _ (_) _ _ _)))
  · have : y = π h (i, 0 + g (.inr (h, i))) := by simpa [Env.law, Env.closed, Env.fixed, given, p, Prog.via, route, Prog.bind, pure, lawWith] using hy
    rw [this, zero_add] at t; exact t
theorem expandClaim : ExpandClaim := ⟨sized, fun _ _ _ _ _ _ => ⟨fun _ _ => (mass_one _).le, fun _ h H => all_crowded h H fun _ => rfl⟩,
  digestsNeeded, countersNeeded, zeros, routePins, together⟩
end Vrf.Select.Witness
