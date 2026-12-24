import MinRankToLPN.Garbling.Inputs.Literals
import MinRankToLPN.Garbling.Inputs.PlainPad

/-!
# The polynomial of the inputs

Each pad of the merging identity is made of many independent samples, one along each conjunction of `g + 1` literals. A product in the
noise of a sample is thereby multiplied by `g + 1` literals, and we give one of them to each factor. So the factors are affine functions
of the input, and the cross terms again have degree `g + 1`. Since the degree does not grow from one generation to the next, the paper's
local assignments are not needed.
-/

noncomputable section
namespace MinRankToLPN.Pads
open Complexity Cryptography PlainMinRank
open Function (partialInv)

variable {K B S V : Type} [Field K] [Algebra F2 K] [Fintype B] [Fintype S] [AddCommGroup V] [Module F2 V]
  {g r m k M D pads H size : ℕ}

/-- The constants that are added to the merged factors. Those for the binary factors will be uniform. -/
def constants (ρ : Str g) : Fin (g + 1) → Fin m → K := Fin.cons 0 fun u => ρ u • 1

/-- The factors of the samples `ξ`, each switched by its literal, at the input `z`. -/
def factorsAt (ξ : Fin pads × Term g M → Sample K B S g r m k) (z : Str M) (u : Fin (g + 1)) (j : Fin pads) :
    Term g M × Fin r → B → S → Fin m → K := fun p a ℓ => literal (p.1 u) z • (ξ (j, p.1)).factor u p.2 a ℓ

variable (L : Layout (Term g M × Fin r) B S g D pads H) (π : (Fin pads × Term g M) × Fin k ↪ Fin size)

/-- Spreads the table of each sample over the positions, and adds it along its conjunction. -/
def along : (Fin pads × Term g M → Cell g B S → V) →+ Str M → Fin D → V :=
  .mk' (fun Y z => ∑ p : Fin pads × Term g M, value p.2 z • L.spread p.1 (Y p)) fun Y Y' => funext fun z => by
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

theorem along_apply (Y : Fin pads × Term g M → Cell g B S → V) (z : Str M) :
    along L Y z = ∑ p : Fin pads × Term g M, value p.2 z • L.spread p.1 (Y p) := rfl

theorem along_eq_spread (Y : Fin pads × Term g M → Cell g B S → V) (z : Str M) :
    along L Y z = ∑ j, L.spread j (∑ t, value t z • Y (j, t)) := by
  simp only [along_apply, Fintype.sum_prod_type, map_sum, ZMod.map_smul]

theorem degLE_along (Y : Fin pads × Term g M → Cell g B S → V) : DegLE (along L Y) (g + 1) :=
  DegLE.sum _ fun _ _ => degLE_value_smul _ _

/-- The sum of all the cross terms. -/
def crossTerms (ρ : Str g) (ξ : Fin pads × Term g M → Sample K B S g r m k) (z : Str M) : Word K D m :=
  ∑ j, L.spread j (L.cross (constants ρ) (factorsAt ξ z) j)

/-- A cross term is a product of `g + 1` factors, each affine in the input. -/
theorem degLE_cross (ρ : Str g) (ξ : Fin pads × Term g M → Sample K B S g r m k) (j : Fin pads) :
    DegLE (fun z => L.cross (constants ρ) (factorsAt ξ z) j) (g + 1) := by
  have entry (u e) : DegLE (fun z => L.entry (constants ρ u) (factorsAt ξ z u) e) 1 := by
    rcases e with _ | e
    · exact DegLE.const (constants ρ u)
    rcases h : partialInv L.padding e.2.1 with _ | p <;> simp only [Layout.entry, Option.elim, h, factorsAt]
    · exact DegLE.const 0
    · exact ((degLE_literal (p.1 u)).smul (DegLE.const (d := 0) ((ξ (e.1, p.1)).factor u p.2 e.2.2.1 e.2.2.2)) :)
  refine degLE_pi.2 fun c => DegLE.sum _ fun w _ => ?_
  have product := DegLE.prod Finset.univ fun u _ => entry u (w u)
  exact ((DegLE.const (d := 0) (L.merger.cross j c w)).smul product).mono (by simp)

/-- The public vectors of a sample belong to the first literal of its conjunction. -/
def publicVectors : (Fin pads × Term g M → Fin k → Cell g B S → V) →+ Literal M → Fin size → Str M → Fin D → V :=
  .mk' (fun A ℓ n z => (partialInv π n).elim 0 fun e => if e.1.2 0 = ℓ then value e.1.2 z • L.spread e.1.1 (A e.1 e.2) else 0)
    fun A A' => funext fun ℓ => funext fun n => funext fun z => by
      simp only [Pi.add_apply, map_add, smul_add]
      cases partialInv π n
      · exact (add_zero 0).symm
      · simp only [Option.elim]
        split_ifs
        exacts [rfl, (add_zero 0).symm]

/-- The pads of the inputs. -/
def inputPads (ρ : Str g) (ξ : Fin pads × Term g M → Sample K B S g r m k) : InputPads K D m M size where
  sum := crossTerms L ρ ξ + along L fun p => (ξ p).word
  vectors := publicVectors L π fun p => (ξ p).vectors
  secret _ n := (partialInv π n).elim 0 fun e => (ξ e.1).secret e.2

theorem degLE_sum (ρ : Str g) (ξ : Fin pads × Term g M → Sample K B S g r m k) : DegLE (inputPads L π ρ ξ).sum (g + 1) :=
  have spread (j : Fin pads) := (degLE_cross L ρ ξ j).linearMap (F2.linearMap (L.spread (V := Fin m → K) j))
  have cross : DegLE (crossTerms L ρ ξ) (g + 1) := DegLE.sum Finset.univ fun j _ => spread j
  cross.add (degLE_along L _)

/-- The public vectors of a literal have degree `g + 1`, and vanish wherever it is inactive. -/
theorem degLE_publicVectors (A : Fin pads × Term g M → Fin k → Cell g B S → V) (ℓ : Literal M) (n : Fin size) :
    DegLE (publicVectors L π A ℓ n) (g + 1) ∧ ∀ x, x ℓ.1 ≠ ℓ.2 → publicVectors L π A ℓ n x = 0 := by
  simp only [publicVectors, AddMonoidHom.mk'_apply]
  cases partialInv π n
  · exact ⟨DegLE.const 0, fun _ _ => rfl⟩
  simp only [Option.elim]
  split_ifs with first
  · exact ⟨degLE_value_smul _ _, fun x h => by rw [value_eq_zero 0 (first ▸ h), zero_smul]⟩
  · exact ⟨DegLE.const 0, fun _ _ => rfl⟩

/-- What is left of a sample when the secrets of the literals that are active at `x` have been used. -/
def Sample.opened (ξ : Sample K B S g r m k) (x : Str M) (t : Term g M) : Cell g B S → Fin m → K :=
  if x (t 0).1 = (t 0).2 then ξ.noise else ξ.word

/-- The polynomial is opened sample by sample. -/
theorem opened_inputPads (ρ : Str g) (ξ : Fin pads × Term g M → Sample K B S g r m k) (x : Str M) :
    (inputPads L π ρ ξ).opened x = crossTerms L ρ ξ + along L fun p => (ξ p).opened x p.2 := by
  have cancelled (ℓ) : codeword ((inputPads L π ρ ξ).vectors ℓ) ((inputPads L π ρ ξ).secret ℓ) =
      along L fun p => if p.2 0 = ℓ then codeword (ξ p).vectors (ξ p).secret else 0 := by
    funext z
    refine (Finset.sum_apply ..).trans ((sum_partialInv π (fun o => (o.elim 0 fun e => (ξ e.1).secret e.2) • o.elim 0 fun e =>
      if e.1.2 0 = ℓ then value e.1.2 z • L.spread e.1.1 ((ξ e.1).vectors e.2) else 0) (zero_smul F2 _)).trans ?_)
    rw [Fintype.sum_prod_type, along_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases first : p.2 0 = ℓ
    · simp only [Option.elim, ite_eq_left first, codeword, map_sum, ZMod.map_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    · simp only [Option.elim, ite_eq_right first, map_zero, smul_zero, Finset.sum_const_zero]
  simp only [InputPads.opened, cancelled]
  rw [← map_sum, inputPads, add_assoc, ← map_add]
  refine congrArg (fun Y => _ + along L Y) (funext fun p => ?_)
  rw [Pi.add_apply, Finset.sum_apply, Finset.sum_eq_single (p.2 0).1 (fun i _ ne => ite_eq_right fun h => ne (by rw [h])) (by simp),
    Sample.opened]
  by_cases active : x (p.2 0).1 = (p.2 0).2
  · rw [ite_eq_left active, ite_eq_left (by rw [active])]
    exact add_add_cancel_middle _ _
  · rw [ite_eq_right active, ite_eq_right fun h => active (congrArg Prod.snd h).symm, add_zero]

end MinRankToLPN.Pads
