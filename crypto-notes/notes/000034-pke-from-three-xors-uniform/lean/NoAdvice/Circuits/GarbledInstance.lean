import Mathlib
import ThreeXors.IndependentFactors.ShallowCircuit.LabelsOfSmallDepth

/-! # The instance that a garbled circuit stands for

An instance of the hint problem is garbled, with its labels as the keys of the inputs. The result is read as a new
instance. Its hidden bits are the values and the active keys of the gates, and its labels are what the active rows
encrypt. This file names the parts of the new instance, since an algorithm has to draw them. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Pke.Keys Pke.WeakPrfs

/-- The coins of the garbler: those for the evaluation points of every key, both labels of every new hidden bit, and
both keys of every gate. -/
abbrev GarblerCoins (I Γ Ω : Type) (lam : ℕ) : Type :=
  (I ⊕ Γ → F2 → Ω) × (Γ × Option (Fin lam) → F2 → V lam) × (Γ → F2 → V lam)

/-- The coins that stay fixed while the inactive rows are replaced: those for the evaluation points of the active keys,
the active keys of the gates, the inactive labels and the active labels. -/
abbrev ActiveCoins (I Γ Ω : Type) (lam : ℕ) : Type :=
  (I ⊕ Γ → Ω) × (Γ → V lam) × (Γ × Option (Fin lam) → F2 → V lam) × (Γ × Option (Fin lam) → V lam)

/-- The coins of a new instance: the active keys (in two parts), the active labels, the other keys, the other rows. -/
abbrev InstanceCoins (I Γ Ω : Type) (lam : ℕ) : Type :=
  (I ⊕ Γ → Ω) × (Γ → V lam) × (Γ × Option (Fin lam) → V lam) × (I ⊕ Γ → F2 → Ω × V lam) × (Row Γ → Labels lam)

variable {X I Γ Hl Ω : Type} {lam : ℕ} (N : Net X I Γ (I × Option (Fin lam))) (dec : V lam → Hl → Labels lam)
  (H : Ω × V lam → Row Γ × F2 → Hl)

/-- The values of the gates, and the bits of their active keys A. -/
def hiddenBits (val : Γ → F2) (A : Γ → V lam) (v : Γ × Option (Fin lam)) : F2 := v.2.elim (val v.1) (A v.1)

/-- The helpers and the rows. Under the active keys κ the active rows encrypt y, and the other rows are given. -/
def publicRows [DecidableEq Γ] (ν : I ⊕ Γ → F2) (κ : I ⊕ Γ → Ω × V lam) (y : Γ × Option (Fin lam) → V lam)
    (p : (I ⊕ Γ → F2 → Ω × V lam) × (Row Γ → Labels lam)) : (Row Γ → Hl × Hl) × (Row Γ → Labels lam) :=
  (helpers N H (plant₂ κ ν p.1), fun τ => if τ = activeRow N ν τ.1 then
    masked N (fun k q => dec k.2 (H k q)) (fun v _ => κ v) (fun τ o => y (τ.1, o)) τ else p.2 τ)

/-- The new instance and its hidden bits, for an old instance with the hidden bits x and the given labels, at which the
gates have the values `val`. -/
def newInstance [DecidableEq Γ] (x : I → F2) (val : Γ → F2) (labels : I → V lam) (ξ : InstanceCoins I Γ Ω lam) :
    ((Row Γ → Hl × Hl) × (Row Γ → Labels lam)) × (Γ × Option (Fin lam) → F2) :=
  (publicRows N dec H (Sum.elim x val) (fun u => (ξ.1 u, Sum.elim labels ξ.2.1 u)) ξ.2.2.1 ξ.2.2.2,
    hiddenBits val ξ.2.1)

variable {N} {x : I → F2} {val : Γ → F2} {labels : I → V lam}

/-- The value and the active key of an input are among the hidden bits too, since the circuit outputs them. -/
theorem hiddenBits_place (out : ∀ q : I × Option (Fin lam), q.2.elim (x q.1) (labels q.1) = val (N.out q)) (A u o) :
    hiddenBits val A (place N u o) = o.elim (Sum.elim x val u) (Sum.elim labels A u) := by
  cases u
  exacts [(out (_, o)).symm, rfl]

/-- The labels of the new instance are y. -/
theorem openRows_publicRows [DecidableEq Γ]
    (out : ∀ q : I × Option (Fin lam), q.2.elim (x q.1) (labels q.1) = val (N.out q)) (W : I ⊕ Γ → Ω) (A y p) :
    openRows' N dec
      (publicRows N dec H (Sum.elim x val) (fun u => (W u, Sum.elim labels A u)) y p, hiddenBits val A) = y :=
  funext fun v => by
    simp only [openRows', hiddenBits_place out, Option.elim_none, Option.elim_some, publicRows, masked, activeRow,
      ite_true, helpers, plant₂]
    rw [add_assoc, add_assoc fun o => y (v.1, o)]
    exact congrFun (LinearBits.add_add_cancel_right ..) v.2

variable [Fintype I] [Fintype Γ] [Finite Ω] [Nonempty Ω]

/-- A new instance with its labels, when the active keys and all the labels are drawn first. -/
theorem law_newInstance [DecidableEq Γ]
    (out : ∀ q : I × Option (Fin lam), q.2.elim (x q.1) (labels q.1) = val (N.out q)) :
    (law fun p : InstanceCoins I Γ Ω lam × _ =>
      let new := newInstance N dec H x val labels p.1
      (new.1, plant₂ (openRows' N dec new) new.2 p.2)) =
    law fun q : ActiveCoins I Γ Ω lam × _ =>
      (publicRows N dec H (Sum.elim x val) (fun u => (q.1.1 u, Sum.elim labels q.1.2.1 u)) q.1.2.2.2 q.2,
        plant₂ q.1.2.2.2 (hiddenBits val q.1.2.1) q.1.2.2.1) := by
  simp only [newInstance, openRows_publicRows _ _ out]
  exact (law_equiv ⟨fun q : ActiveCoins I Γ Ω lam × _ => ((q.1.1, q.1.2.1, q.1.2.2.2, q.2), q.1.2.2.1),
    fun p => ((p.1.1, p.1.2.1, p.2, p.1.2.2.1), p.1.2.2.2), fun _ => rfl, fun _ => rfl⟩ _).symm

variable (N x val labels)

/-- A garbled circuit, when the active keys and all the labels are drawn first. -/
theorem law_garble (g : X → F2) :
    (law fun p : GarblerCoins I Γ Ω lam × (I → F2 → V lam) =>
      garble' N dec H p.1.2.1 g fun u a => (p.1.1 u a, Sum.elim (plant₂ labels x p.2) p.1.2.2 u a)) =
    law fun q : ActiveCoins I Γ Ω lam × (I ⊕ Γ → F2 → Ω × V lam) =>
      garble' N dec H (plant₂ q.1.2.2.2 (hiddenBits val q.1.2.1) q.1.2.2.1) g
        (plant₂ (fun u => (q.1.1 u, Sum.elim labels q.1.2.1 u)) (Sum.elim x val) q.2) := by
  classical
  let ν := Sum.elim x val
  let κ (A : Γ → V lam) := Sum.elim labels A
  let c := hiddenBits (lam := lam) val
  -- A uniform pair is a uniform pair in which one entry is drawn again. We apply this to the keys and to the labels.
  have redrawn (W : I ⊕ Γ → F2 → Ω) : (law fun p : (_ × _) × _ => garble' N dec H p.1.1 g fun u a =>
        (W u a, Sum.elim (plant₂ labels x p.2) p.1.2 u a)) =
      law fun q : _ × (_ × _) × _ => garble' N dec H (plant₂ q.2.1.2 (c q.1) q.2.1.1) g fun u a =>
        (W u a, plant₂ (κ q.1) ν q.2.2 u a) := by
    let G (L) (key : I ⊕ Γ → F2 → V lam) := garble' N dec H L g fun u a => (W u a, key u a)
    change (law fun p : (_ × _) × _ => G p.1.1 (Sum.elim (plant₂ labels x p.2) p.1.2)) =
      law fun q : _ × (_ × _) × _ => G (plant₂ q.2.1.2 (c q.1) q.2.1.1) (plant₂ (κ q.1) ν q.2.2)
    calc _ = law fun q : _ × _ × _ => G q.2.1 (Sum.elim (plant₂ labels x q.2.2) q.1) :=
          (law_equiv (Equiv.prodAssoc ..).symm _).symm.trans (law_left_comm _)
      _ = law fun q : (_ × _) × _ × _ =>
            G q.2.1 (Sum.elim (plant₂ labels x q.2.2) (plant₂ q.1.2 val q.1.1)) :=
          (law_comp_fst (fun _ => law_plant₂ val) _).symm
      _ = law fun q : _ × _ × _ => G q.2.1 (plant₂ (κ q.1) ν q.2.2) := by
          rw [← law_comp (law_of_surjective (AddMonoidHom.mk' (fun q : _ × _ × (I ⊕ Γ → F2 → V lam) =>
            ((fun w => q.2.2 (.inr w), q.1), q.2.1, fun i => q.2.2 (.inl i))) fun _ _ => rfl)
              fun p => ⟨(p.1.2, p.2.1, Sum.elim p.2.2 p.1.1), rfl⟩)]
          exact law_congr fun q => congrArg _ (funext fun u => by cases u <;> rfl)
      _ = _ := law_prod_congr fun A => (law_comp_fst (fun _ => law_plant₂ (c A)) _).symm
  -- Then we apply it to the coins of the evaluation points, and join these coins to their keys.
  let join : ActiveCoins I Γ Ω lam × (I ⊕ Γ → F2 → Ω × V lam) ≃
      ((I ⊕ Γ → F2 → Ω) × (I ⊕ Γ → Ω)) × (Γ → V lam) × _ × (I ⊕ Γ → F2 → V lam) :=
    ⟨fun q => ((fun u a => (q.2 u a).1, q.1.1), q.1.2.1, q.1.2.2, fun u a => (q.2 u a).2),
      fun p => ((p.1.2, p.2.1, p.2.2.1), fun u a => (p.1.1 u a, p.2.2.2 u a)), fun _ => rfl, fun _ => rfl⟩
  calc _ = law fun p : (I ⊕ Γ → F2 → Ω) × (_ × _) × _ => garble' N dec H p.2.1.1 g fun u a =>
          (p.1 u a, Sum.elim (plant₂ labels x p.2.2) p.2.1.2 u a) :=
        (law_equiv (Equiv.prodAssoc ..).symm _).symm
    _ = law fun q : (I ⊕ Γ → F2 → Ω) × _ × (_ × _) × _ =>
          garble' N dec H (plant₂ q.2.2.1.2 (c q.2.1) q.2.2.1.1) g fun u a =>
            (q.1 u a, plant₂ (κ q.2.1) ν q.2.2.2 u a) := law_prod_congr redrawn
    _ = law fun q : ((I ⊕ Γ → F2 → Ω) × (I ⊕ Γ → Ω)) × _ × (_ × _) × _ =>
          garble' N dec H (plant₂ q.2.2.1.2 (c q.2.1) q.2.2.1.1) g fun u a =>
            (plant₂ q.1.2 ν q.1.1 u a, plant₂ (κ q.2.1) ν q.2.2.2 u a) :=
        (law_comp_fst (fun _ => law_plant₂ ν) _).symm
    _ = _ := by
        rw [← law_equiv join]
        refine law_congr fun q => congrArg _ (funext₂ fun u a => ?_)
        simp only [plant₂, ν]
        split_ifs <;> rfl

end NoAdvice
