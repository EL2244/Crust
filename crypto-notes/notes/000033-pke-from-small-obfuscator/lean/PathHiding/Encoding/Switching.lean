import PathHiding.Encoding.Isolation

/-!
# Switching the small garblings, one at a time (Lemma 11.8)

The view shows which gate a recipe yields on the actual slot, and nothing else about the recipe.
-/

noncomputable section
set_option synthInstance.maxSize 4096
namespace PathHiding
open Complexity Cryptography Garbling

/-- Comparing with a fixed threshold takes one gate for each bit. -/
theorem hasCirc_below (w t : ℕ) : HasCirc (fun j : Str w => if num j < t then (1 : F2) else 0) w := by
  induction w generalizing t with
  | zero =>
    exact (IsProj.const (if num (0 : Str 0) < t then (1 : F2) else 0)).hasCirc.congr fun j => by rw [Subsingleton.elim j 0]
  | succ w ih =>
    refine ((HasCirc.op (fun top rest => if t ≤ 2 ^ w then if top = 0 then rest else 0 else if top = 0 then 1 else rest)
      ((IsProj.apply (Fin.last w)).hasCirc (s := 0)) ((ih (if t ≤ 2 ^ w then t else t - 2 ^ w)).comp_proj
        (f := fun j : Str (w + 1) => Fin.init j) (.pi fun i => IsProj.apply i.castSucc))).mono (by omega)).congr fun j => ?_
    have := num_lt (Fin.init j)
    have top : (j (Fin.last w)).val = if j (Fin.last w) = 0 then 0 else 1 := (by decide : ∀ b : F2, b.val = if b = 0 then 0 else 1) _
    rw [num_succ, top]
    split_ifs <;> first | rfl | omega

theorem SmallTest.below {X : Type} [Bits X] {B j k w t : ℕ} {f : X → Str w} (short : AtMost B j w) (hf : Small B k f) :
    SmallTest B (j + k + 1) fun x => num (f x) < t :=
  ⟨(Small.comp (hasCirc_below w t) f short hf).congr fun _ => ite_congr rfl (fun _ => rfl) fun _ => rfl⟩

namespace Setting
variable (A : Setting) {j k : ℕ}

/-- What stays fixed while the recipes of a node on the path are switched. -/
structure Surroundings where
  depth : ℕ
  depth_le : depth ≤ A.d
  other : A.ChildKeys
  childLabels : Str A.N
  slots : A.Slots

namespace Surroundings
variable {A} (X : A.Surroundings)

def address (j : A.Gate) : A.Address := Fin.append (bin _ X.depth) j

def slot (j : A.Gate) : A.Slot := A.slot X.slots (X.address j)

def messages (shares : A.Gate → A.Shares) : A.Address → A.Messages :=
  A.pathMessages X.depth X.other (A.labels X.childLabels) shares

/-- The view when the child on the path has the given recipes. -/
def view (recipe : A.Gate → A.Recipe) : Law A.View :=
  (unif (Str A.N)).bind fun key => A.view X.depth (X.messages (A.shares recipe key)) X.slots

/-- The shares of gate `j` that the reader obtains. -/
def usedShares (j : A.Gate) (recipe : A.Recipe) (coins : Str A.N) (ξ : A.Cell) : Share A.N A.slotCircuit :=
  share A.G A.slotCircuit (bits recipe) coins ξ (bit ξ (X.slot j))

end Surroundings

/-- The small garblings, computed from their key punctured at `j` and from the used shares of gate `j`. -/
def fromUsedShares (recipe : A.Gate → A.Recipe) (j : A.Gate)
    (p : (Fin A.gateBits → Str A.N) × (A.Cell → Share A.N A.slotCircuit)) (j' : A.Gate) : A.Shares := fun ξ v =>
  if j' = j then p.2 ξ
  else share A.G A.slotCircuit (bits (recipe j')) (puncturedPrf A.G (Str A.N) (dummy j p.1 0) j') ξ v

/-- Of one small garbling, only the used shares matter. -/
theorem only_used_shares_matter : ∃ e, ∀ {A : Setting} (X : A.Surroundings) (gate : A.Gate) (recipe recipe' : A.Gate → A.Recipe),
    Small A.size j recipe → Small A.size k recipe' → (∀ j ≠ gate, recipe' j = recipe j) →
      X.view recipe' ∼[A.budget, e] (law fun key =>
        ((keyTree A.G (Str A.N)).coPath key gate, X.usedShares gate (recipe' gate) (prf A.G (Str A.N) key gate))).bind
          fun p => A.view X.depth (X.messages (A.fromUsedShares recipe gate p)) X.slots :=
  ⟨_, fun {A} X gate recipe recipe' _ _ same => .fix (ρ := unif (Str A.N)) fun key =>
    unused_messages_hidden.choose_spec A X.depth X.depth_le (X.address gate) (left_append _ _)
      (X.messages (A.shares recipe' key)) (X.messages (A.fromUsedShares recipe gate
        ((keyTree A.G (Str A.N)).coPath key gate, X.usedShares gate (recipe' gate) (prf A.G (Str A.N) key gate))))
      X.slots (by small) (by small) <| by
      funext g ξ v
      refine ite_congr rfl (fun _ => rfl) fun used => funext fun b => Prod.ext rfl (ite_congr rfl (fun layer => ?_) fun _ => rfl)
      beta_reduce
      by_cases onPath : b = A.turn X.depth
      · simp only [ite_eq_left onPath, fromUsedShares, Plan.shares, puncturedPrf, TreeProgram.value_dummy]
        by_cases here : right g = gate
        · have address : g = X.address gate := by
            rw [Surroundings.address, ← layer, ← here]
            exact (Fin.append_castAdd_natAdd).symm
          rw [ite_eq_left here, here, not_not.1 fun ne => used ⟨address, ne⟩]
          rfl
        · rw [ite_eq_right here, ite_eq_right here, same _ here]
          rfl
      · simp only [ite_eq_right onPath]⟩

/-- With uniform coins, the used shares show only which gate the recipe yields. -/
theorem usedShares_alike : ∃ e, ∀ {A : Setting} (X : A.Surroundings) (gate : A.Gate) {recipe recipe' : A.Recipe},
    A.follow recipe (X.slot gate) = A.follow recipe' (X.slot gate) →
      law (X.usedShares gate recipe) ∼[A.budget, e] law (X.usedShares gate recipe') :=
  ⟨_, fun {A} X gate recipe recipe' same =>
    share_alike.choose_spec (C := A.slotCircuit) (h := bits recipe) (h' := bits recipe') (x := bits (X.slot gate))
      A.secureGenerator (by small) (by rw [Plan.run_slotCircuit, Plan.run_slotCircuit, same])⟩

theorem feasible_fromUsedShares : ∃ e, ∀ {A : Setting} (X : A.Surroundings) (gate : A.Gate) (recipe : A.Gate → A.Recipe),
    Small A.size j recipe → Feasible A.budget e fun p => A.view X.depth (X.messages (A.fromUsedShares recipe gate p)) X.slots :=
  ⟨_, fun {A} X gate recipe _ => (feasible_view.choose_spec A X.depth X.depth_le
    (fun p => X.messages (A.fromUsedShares recipe gate p)) (by small) (by small)).comp (·, X.slots) (by small)⟩

/-- **Lemma 11.8.** One recipe may be exchanged for another that yields the same gate. -/
theorem switch_one : ∃ e, ∀ {A : Setting} (X : A.Surroundings) (gate : A.Gate) (recipe recipe' : A.Gate → A.Recipe),
    Small A.size j recipe → Small A.size k recipe' → (∀ j ≠ gate, recipe' j = recipe j) →
      A.follow (recipe gate) (X.slot gate) = A.follow (recipe' gate) (X.slot gate) →
        X.view recipe ∼[A.budget, e] X.view recipe' :=
  ⟨_, fun {A} X gate recipe recipe' program program' elsewhere same =>
    ((only_used_shares_matter.choose_spec X gate recipe recipe program program fun _ _ => rfl).trans
      ((exchange_at_puncture.choose_spec A.secureGenerator gate _ _ (usedShares_alike.choose_spec X gate same)
        (by small) (by small) (by small) (by small)).bind (feasible_fromUsedShares.choose_spec X gate recipe program))).trans
      (only_used_shares_matter.choose_spec X gate recipe recipe' program program' elsewhere).symm⟩

/-- All recipes may be exchanged, by moving a threshold across the gates. -/
theorem switch_all : ∃ e, ∀ {A : Setting} (X : A.Surroundings) (recipe recipe' : A.Gate → A.Recipe),
    Small A.size j recipe → Small A.size k recipe' →
      (∀ j, A.follow (recipe j) (X.slot j) = A.follow (recipe' j) (X.slot j)) → X.view recipe ∼[A.budget, e] X.view recipe' :=
  ⟨_, fun {A} X recipe recipe' _ _ same =>
    (Alike.hybrid (n := 2 ^ A.gateBits) (fun t => X.view fun j => if num j < t then recipe' j else recipe j) (by small)
      fun t lt => switch_one.choose_spec X (bin _ t) _ _ (by small [SmallTest.below]) (by small [SmallTest.below])
        (fun j ne => ite_congr (propext (by have : num j ≠ t := fun eq => ne (by rw [← eq, bin_num]); omega))
          (fun _ => rfl) fun _ => rfl)
        (by simpa [num_bin lt] using same (bin _ t))).congr (by simp) (by simp [num_lt])⟩

end Setting
end PathHiding
