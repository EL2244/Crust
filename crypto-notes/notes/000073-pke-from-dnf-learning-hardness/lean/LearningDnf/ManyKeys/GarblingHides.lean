import LearningDnf.ManyKeys.Blur
import LearningDnf.ManyKeys.GarbledCircuit

/-! # What the garbled circuit hides

The ciphertexts under the inactive label of a node w hide all multiples of X w + (the value of w). The equations of a gate
differ from X k + (coordinate k of the hidden point) only by such multiples, for the gate's predecessors. So the garbled
circuit hides every polynomial of low degree that vanishes at the hidden point. This is the first half of Step 4 in the
paper. -/

noncomputable section
set_option synthInstance.maxSize 4096
namespace LearningDnf.ManyKeys
open Pke Finset

variable {T f μ C L L' ℓ nodes : ℕ} {Piece κ Rest Col : Type} [Fintype Piece] [Fintype κ] [Fintype Rest]
  {H : HardInstances κ nodes L'} (σ : H.Secret)

/-- The polynomials of low degree that are switched on when node w has the wrong value. -/
def inactive (Col : Type) (T : ℕ) (w : H.Node) : Submodule F2 (Tables Col (Coordinate H.Node κ)) :=
  (low Col _ (T + 1)).map (LinearMap.mulLeft F2 fun _ X => X (w, none) + H.value σ w)

/-- A function of two nodes that vanishes at their true values is switched on only when one of them has the wrong value. -/
theorem mem_of_vanishing {W : Submodule F2 (Tables Col (Coordinate H.Node κ))} {a b : H.Node} (left : inactive σ Col T a ≤ W)
    (right : inactive σ Col T b ≤ W) {r : Tables Col (Coordinate H.Node κ)} (degree : ∀ α, DegLE (r α) T) {F : F2 → F2 → F2}
    (vanishes : F (H.value σ a) (H.value σ b) = 0) : (fun α X => r α X * F (X (a, none)) (X (b, none))) ∈ W := by
  have expand (x y x₀ y₀ : F2) : F x₀ y₀ = 0 → F x y = (x + x₀) * (F 0 y + F 1 y) + (y + y₀) * (F x₀ 0 + F x₀ 1) := by
    rcases F2.eq_zero_or_one x with rfl | rfl <;> rcases F2.eq_zero_or_one y with rfl | rfl <;>
      rcases F2.eq_zero_or_one x₀ with rfl | rfl <;> rcases F2.eq_zero_or_one y₀ with rfl | rfl <;>
      (generalize F 0 0 = p, F 0 1 = q, F 1 0 = s, F 1 1 = t; revert p q s t; decide)
  refine sup_le left right <| Submodule.mem_sup.2 ⟨_,
    ⟨fun α X => r α X * (F 0 (X (b, none)) + F 1 (X (b, none))), fun α => ?_, rfl⟩,
    _, ⟨fun α X => r α X * (F (H.value σ a) 0 + F (H.value σ a) 1), fun α => (degree α).mul (DegLE.const _), rfl⟩, ?_⟩
  · exact (degree α).mul ((DegLE.apply _).select (f := fun y _ => F 0 y + F 1 y) (e := 0) fun _ => DegLE.const _)
  · funext α X
    rw [expand (X (a, none)) (X (b, none)) _ _ vanishes]
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, Pi.add_apply]
    ring

/-- The two labels of node w, where the inactive one is taken from Z. -/
def labels (w : H.Node) (Z : F2 → κ → F2) : F2 → κ → F2 := fun b => if b = H.value σ w then H.label σ w else Z b

/-- The inactive label of a node changes its equations only where an earlier node has the wrong value. -/
theorem equations_sub_mem (w : H.Node) (r : κ → low Col (Coordinate H.Node κ) T) (Z : F2 → κ → F2) :
    equations H w r (H.known σ, labels σ w Z) - equations H w r (H.known σ, fun _ => H.label σ w) ∈
      ⨆ (v) (_ : H.rank v < H.rank w), inactive σ Col T v := by
  obtain ⟨F, hF⟩ : ∃ F : κ → F2 → F2 → F2, ∀ β d₀ d₁,
    F β d₀ d₁ = H.rule w β d₀ d₁ (H.known σ, labels σ w Z) - H.rule w β d₀ d₁ (H.known σ, fun _ => H.label σ w) :=
      ⟨_, fun _ _ _ => rfl⟩
  have difference : equations H w r (H.known σ, labels σ w Z) - equations H w r (H.known σ, fun _ => H.label σ w) =
      ∑ β, fun α X => (r β).1 α X * F β (X (H.left w β, none)) (X (H.right w β, none)) := funext₂ fun α X => by
    simp only [Pi.sub_apply, equations, equation, Finset.sum_apply, ← sum_sub_distrib, hF]
    exact sum_congr rfl fun β _ => by ring
  rw [difference]
  refine Submodule.sum_mem _ fun β _ => ?_
  rcases H.acyclic w β with ⟨left, right⟩ | free
  · have earlier {v} (h : H.rank v < H.rank w) : inactive σ Col T v ≤ ⨆ (v) (_ : H.rank v < H.rank w), inactive σ Col T v :=
      le_iSup₂ (f := fun v (_ : H.rank v < H.rank w) => inactive σ Col T v) v h
    refine mem_of_vanishing σ (earlier left) (earlier right) (r β).2 (F := F β) ?_
    rw [hF, H.follows σ w β (labels σ w Z) (ite_eq_left rfl), H.follows σ w β (fun _ => H.label σ w) rfl, sub_self]
  · have zero (d₀ d₁) : F β d₀ d₁ = 0 := by rw [hF, free _ _ _ (labels σ w Z) fun _ => H.label σ w, sub_self]
    simp only [zero, mul_zero]
    exact Submodule.zero_mem _

variable (G : SplitGenerator T f μ C Piece κ (Rest × Monomial (T + 1) (Coordinate H.Node κ)) L')

/-- The garbled circuit for fixed multipliers r of the equations, as a function of each node's inactive label and samples. -/
def withMultipliers (r : H.Node → κ → low (Blocks T f × Rest) (Coordinate H.Node κ) T)
    (k : H.Node → (F2 → κ → F2) × (F2 → G.Ω)) :
    Tables (Blocks T f × Rest) (Coordinate H.Node κ) :=
  ∑ w, (ciphers G w (labels σ w (k w).1) (k w).2 + equations H w (r w) (H.known σ, labels σ w (k w).1))

/-- Adding a polynomial that vanishes at the hidden point is the same as changing the multipliers, except where some node
has the wrong value. -/
theorem exists_change_of_multipliers {Δ : Tables (Blocks T f × Rest) (Coordinate H.Node κ)} (degree : ∀ α, DegLE (Δ α) T)
    (vanishes : ∀ α, Δ α (hiddenPoint H σ) = 0) : ∃ change, ∀ r k,
      withMultipliers σ G r k + Δ - withMultipliers σ G (r + change) k ∈ ⨆ w, inactive σ (Blocks T f × Rest) T w := by
  choose ρ ρ_degree expand using fun α => exists_combination (degree α) (hiddenPoint H σ)
  refine ⟨fun w β => ⟨fun α => ρ α (w, some β), fun α => ρ_degree α _⟩, fun r k => ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : H.Node → κ → F2 → F2 → F2, ∀ w β d₀ d₁,
    F w β d₀ d₁ = H.label σ w β - H.rule w β d₀ d₁ (H.known σ, labels σ w (k w).1) := ⟨_, fun _ _ _ _ => rfl⟩
  have mem : ∑ w, ((fun α X => (X (w, none) + H.value σ w) * ρ α (w, none) X) +
      ∑ β, fun α X => ρ α (w, some β) X * F w β (X (H.left w β, none)) (X (H.right w β, none))) ∈
        ⨆ w, inactive σ (Blocks T f × Rest) T w := by
    refine Submodule.sum_mem _ fun w _ => Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun β _ => ?_)
    · exact Submodule.mem_iSup_of_mem w ⟨fun α => ρ α (w, none), fun α => (ρ_degree α _).mono T.le_succ, rfl⟩
    · refine mem_of_vanishing σ (le_iSup _ _) (le_iSup _ _) (fun α => ρ_degree α _) ?_
      rw [hF, H.follows σ w β (labels σ w (k w).1) (ite_eq_left rfl), sub_self]
  refine Eq.subst (motive := (· ∈ ⨆ w, inactive σ (Blocks T f × Rest) T w)) (funext₂ fun α X => Eq.symm ?_) mem
  simp only [withMultipliers, hF, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, expand α X, vanishes, zero_add,
    Fintype.sum_prod_type, Fintype.sum_option, equations, equation, Submodule.coe_add]
  simp only [hiddenPoint, Option.elim, add_mul, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_comm (ρ α (_, none) X)]
  ring

variable (short : len ((Rest × Monomial (T + 1) (Coordinate H.Node κ) → Blocks T f → Piece → V μ → F2) ×
    (Rest × Monomial (T + 1) (Coordinate H.Node κ) → Blocks T f → F2)) + 1 ≤ 2 ^ ℓ)
include short

/-- The inactive label is uniform, so its header says nothing about the key of its sample. -/
theorem ciphers_hide (le : L + ℓ + 2 ≤ L') (w : H.Node) (E : Tables (Blocks T f × Rest) (Coordinate H.Node κ)) :
    Hides L (inactive σ (Blocks T f × Rest) T w) (fun _ => ()) fun k : (F2 → κ → F2) × (F2 → G.Ω) =>
      ciphers G w (labels σ w k.1) k.2 + E := by
  classical
  rintro _ ⟨h, degree, rfl⟩
  choose coefficient expand using fun α => (degree α).exists_tuple
  simp only [LinearMap.mulLeft_apply]
  unfold labels
  generalize H.value σ w = ν
  have other : ν + 1 ≠ ν := by revert ν; decide
  have both (b : F2) : b = ν ∨ b = ν + 1 := by clear other; revert ν b; decide
  -- New coins: the unused entry, the active sample, the header of the inactive sample, and the inactive sample.
  let coins : ((κ → F2) × G.Ω × (κ → F2)) × G.Ω ≃ (F2 → κ → F2) × (F2 → G.Ω) :=
    ⟨fun p => (fun b => if b = ν then p.1.1 else p.1.2.2 + G.key p.2, fun b => if b = ν then p.1.2.1 else p.2),
      fun k => ((k.1 ν, k.2 ν, k.1 (ν + 1) + G.key (k.2 (ν + 1))), k.2 (ν + 1)),
      fun p => by simp only [ite_true, ite_eq_right other, add_add_cancel_right],
      fun k => Prod.ext (funext fun b => by rcases both b with e | e <;> simp only [e, ite_true, ite_eq_right other, add_add_cancel_right])
        (funext fun b => by rcases both b with e | e <;> simp only [e, ite_true, ite_eq_right other])⟩
  have split (p) : ciphers G w (fun b => if b = ν then H.label σ w else (coins p).1 b) (coins p).2 =
      cipher G w ν (H.label σ w + G.key p.1.2.1) (G.table p.1.2.1, G.pad p.1.2.1) +
        cipher G w (ν + 1) p.1.2.2 (G.table p.2, G.pad p.2) := by
    rw [ciphers, show (univ : Finset F2) = {ν, ν + 1} from Finset.ext fun b => by simpa using both b, sum_pair other.symm]
    simp only [coins, Equiv.coe_fn_mk, ite_true, ite_eq_right other, add_add_cancel_right]
  rw [← law_equiv coins, ← law_equiv coins (Ω := (F2 → κ → F2) × (F2 → G.Ω))]
  simp only [split]
  refine Indist.law_prod fun ⟨_, active, header⟩ => ?_
  dsimp only
  generalize cipher G w ν (H.label σ w + G.key active) (G.table active, G.pad active) = A
  have hidden := Alike.process (G.hides fun a y => coefficient (y, a.1) a.2)
    (f := fun D => ((), A + cipher G w (ν + 1) header D + E))
    ((IsAffine.localCirc (by unfold cipher; fun_prop)).mono short) le
  rw [law_map, law_map] at hidden
  refine (law_congr fun ω => congrArg (Prod.mk ()) (funext₂ fun α X => ?_)).subst (motive := fun μ => Alike L μ _) hidden
  have switch : X (w, none) + (ν + 1) + 1 = X (w, none) + ν := by rw [← add_assoc, add_add_cancel_right]
  simp only [Pi.add_apply, Pi.mul_apply, cipher, expand, switch, mul_add, sum_add_distrib, mul_sum, mul_assoc,
    mul_comm (coefficient _ _)]
  abel

/-- For fixed multipliers, treat the nodes in order. The inactive label of a gate occurs in its equations, but only in a
remainder that the predecessors hide. -/
theorem withMultipliers_blurred (few : Fintype.card H.Node ≤ 2 ^ ℓ) (le : L + 2 * ℓ + 2 ≤ L') (r) :
    Alike L (law (withMultipliers σ G r))
      ((blur (⨆ w, inactive σ (Blocks T f × Rest) T w) (fun _ (_ : H.Node) => ()) (withMultipliers σ G r)).map Prod.snd) := by
  have := blur_triangular (L := L) (M := ⊥) H.rank
    (R := fun w k => ciphers G w (labels σ w k.1) k.2 + equations H w (r w) (H.known σ, labels σ w k.1))
    (fun w => ciphers_hide σ G short (L := L + ℓ) (by omega) w (equations H w (r w) (H.known σ, fun _ => H.label σ w)))
    (fun w k => Submodule.mem_sup_right (by rw [add_sub_add_left_eq_sub]; exact equations_sub_mem σ w (r w) k.1)) few le_rfl
  rw [blur_bot, bot_sup_eq] at this
  exact Indist.map_proj this IsProj.id.snd

/-- **The garbled circuit hides the polynomials of degree T that vanish at the hidden point,** even given the secret. -/
theorem garbled_hides (few : Fintype.card H.Node ≤ 2 ^ ℓ) (le : L + 2 * ℓ + 3 ≤ L')
    {Δ : Tables (Blocks T f × Rest) (Coordinate H.Node κ)} (degree : ∀ α, DegLE (Δ α) T)
    (vanishes : ∀ α, Δ α (hiddenPoint H σ) = 0) : Alike L (law fun p => garbled G σ p + Δ) (law (garbled G σ)) := by
  have blurred := withMultipliers_blurred (L := L + 1) σ G short few (by omega)
  obtain ⟨change, same⟩ := exists_change_of_multipliers σ G degree vanishes
  have each (r) : Alike L (law fun k => withMultipliers σ G r k + Δ) (law (withMultipliers σ G (r + change))) := by
    refine Alike.join ?_ (Indist.symm (blurred _))
    rw [← blur_congr (same r)]
    simpa only [blur, law_map, add_right_comm _ Δ] using Indist.map_shift (blurred r) (IsShift.id.add_const Δ)
  let regroup : (H.Node → (F2 → κ → F2) × (F2 → G.Ω)) × (H.Node → κ → low (Blocks T f × Rest) (Coordinate H.Node κ) T) ≃
      (H.Node → F2 → κ → F2) × GarblingCoins G :=
    ⟨fun p => (fun w => (p.1 w).1, fun w => (p.1 w).2, p.2), fun p => (fun w => (p.1 w, p.2.1 w), p.2.2),
      fun _ => rfl, fun _ => rfl⟩
  rw [← law_equiv regroup, ← law_equiv (((Equiv.refl _).prodCongr (Equiv.addRight change)).trans regroup) (garbled G σ)]
  exact Indist.law_prod' each

end LearningDnf.ManyKeys
