import SecretSBoxes.Circuits
import SecretSBoxes.Requirements
import Shared.Cryptography.OneWay.XorLemma

/-!
# A hard-core bit for a planted distribution (Fact 6.8)

If the hidden bits are hard to find, one of them is slightly hard to guess. By the XOR lemma, its sum over many independent
copies is very hard to guess. That sum has to become a hidden bit with a label of its own, and we make the label from the
second halves of the old ones.
-/

noncomputable section
namespace SecretSBoxes
open Complexity Cryptography Fintype

variable {R I : Type} [Bits R] [Fintype I] {m Z T : ℕ} {ε : ℝ}

/-- If a string is hard to find, then one of its bits is slightly hard to guess. -/
theorem exists_hard_bit {μ : Law (R × (I → F2))} {η : ℝ} (hard : Unpredictable μ (card I * Z) (3 / 4))
    (few : card I * η < 1 / 4) : ∃ q, Unpredictable (μ.map fun p => (p.1, p.2 q)) Z (1 - η) := by
  by_contra easy
  simp only [Unpredictable, not_exists, not_forall, not_le, Law.pr_map] at easy
  choose A small accurate using easy
  have some_error := μ.pr_exists_le_card_mul_const (E := fun q p => ¬A q p.1 = p.2 q) (p := η)
    fun q => by rw [Law.pr_not]; linarith [accurate q]
  have no_error := hard (fun x q => A q x) (.pi_const small)
  simp only [← not_forall, Law.pr_not, funext_iff] at some_error no_error
  linarith

/-! ## Independent copies -/

/-- The parameters and the hidden bits of `ν` independent copies. -/
def copies (ν : ℕ) (μ : Law (R × (I → F2))) : Law ((Fin ν → R) × (Fin ν × I → F2)) :=
  (μ.iid (Fin ν)).map fun p => (fun i => (p i).1, fun q => (p q.1).2 q.2)

/-- Each copy keeps its labels. -/
def labelsOfCopies (ν : ℕ) (φ : R × (I → F2) → I → Str m) (p : (Fin ν → R) × (Fin ν × I → F2)) (q : Fin ν × I) : Str m :=
  φ (p.1 q.1, fun i => p.2 (q.1, i)) q.2

theorem labelsOfCopies_circuit (ν : ℕ) {φ : R × (I → F2) → I → Str m} (small : HasCirc φ T) :
    HasCirc (labelsOfCopies ν φ) (ν * T) := by
  have flatten : IsProj fun (y : Fin ν → I → Str m) (q : Fin ν × I) => y q.1 q.2 := by fun_prop
  exact (flatten.comp_circ (.pi_const fun i => small.comp_proj
    (f := fun p : (Fin ν → R) × (Fin ν × I → F2) => (p.1 i, fun q => p.2 (i, q))) (by fun_prop))).mono (by simp)

/-- The sum of the hidden bits in the set `P` is hard to guess. -/
def HidesSum (μ : Law (R × (I → F2))) (φ : R × (I → F2) → I → Str m) (P : Finset I) (Z : ℕ) (ε : ℝ) : Prop :=
  Unpredictable ((planted μ φ).map fun p => (p.1, ∑ q ∈ P, p.2 q)) Z ε

/-- The conclusion of the XOR lemma, as a statement about one larger planted distribution. -/
theorem copies_hide_sum {μ : Law (R × (I → F2))} {φ : R × (I → F2) → I → Str m} {q : I} {ν : ℕ}
    (hard : Unpredictable (xorOfCopies ((planted μ φ).map fun p => (p.1, p.2 q)) ν) Z ε) :
    HidesSum (copies ν μ) (labelsOfCopies ν φ) (Finset.univ ×ˢ {q}) Z ε := by
  intro A small
  refine le_trans (le_of_eq ?_) (hard (fun x => A (fun i => (x i).1, fun q => (x q.1).2 q.2)) (small.comp_proj (by fun_prop)))
  simp only [xorOfCopies, planted, copies, Law.iid, Law.pi_map, Law.pi_bind, ← law_pi_eq_pi, Law.pr_map, Law.pr_bind,
    Law.ex_map, pr_law, Finset.sum_product, Finset.sum_singleton]
  exact Law.ex_congr _ fun p => (pr_unif_equiv (Equiv.curry (Fin ν) I (Str m)).symm _).symm

/-! ## A sum of hidden bits as a further hidden bit -/

/-- The first half of a string. -/
def front (y : Str (m + m)) : Str m := fun i => y (Fin.castAdd m i)

/-- The second half of a string. -/
def back (y : Str (m + m)) : Str m := fun i => y (Fin.natAdd m i)

variable (P : Finset I) (φ : R × (I → F2) → I → Str (m + m))

/-- The new hidden bit is called `none`, and the parameter gains a uniform string `c q` for each old one. -/
def withSum (m : ℕ) (μ : Law (R × (I → F2))) : Law ((R × (I → Str m)) × (Option I → F2)) :=
  μ.bind fun p => law fun c => ((p.1, c), fun o => o.elim (∑ q ∈ P, p.2 q) p.2)

/-- The old bits keep the first halves of their labels. The label of the new one is a sum of second halves. -/
def labelsWithSum (p : (R × (I → Str m)) × (Option I → F2)) (o : Option I) : Str m :=
  let old := φ (p.1.1, fun q => p.2 (some q))
  o.elim (∑ q ∈ P, (back (old q) + p.2 (some q) • p.1.2 q)) fun q => front (old q)

/-- The new instance, made from an old one and a uniform string `Δ`. The two strings of the new bit differ by `Δ`. -/
def addSum (Δ : Str m) (x : R × (I → F2 → Str (m + m))) : (R × (I → Str m)) × (Option I → F2 → Str m) :=
  ((x.1, fun q => back (x.2 q 0) + back (x.2 q 1) + Δ),
    fun o => o.elim (fun b => ∑ q ∈ P, back (x.2 q 0) + b • Δ) fun q b => front (x.2 q b))

omit [Bits R] in
/-- It has exactly the right distribution. -/
theorem law_addSum (ρ : R) (V : I → F2) :
    (law fun c : Str m × (I → Str (m + m)) => addSum P c.1 (ρ, plant V (φ (ρ, V)) c.2)) =
      law fun c : (I → Str m) × (Option I → Str m) =>
        let V' (o : Option I) := o.elim (∑ q ∈ P, V q) V
        ((ρ, c.1), plant V' (labelsWithSum P φ ((ρ, c.1), V')) c.2) := by
  classical
  let shown (c : Str m × (I → Str (m + m))) (q : I) := back (φ (ρ, V) q) + back (c.2 q) + c.1
  let label (c : I → Str m) := ∑ q ∈ P, (back (φ (ρ, V) q) + V q • c q)
  let change (c : Str m × (I → Str (m + m))) : (I → Str m) × (Option I → Str m) :=
    (shown c, fun o => o.elim (label (shown c) + c.1) fun q => front (c.2 q))
  have injective : Function.Injective change := fun c c' same => by
    obtain ⟨same_shown, same_noise⟩ := Prod.mk.inj same
    have same_shift : c.1 = c'.1 := by simpa [same_shown] using congrFun same_noise none
    refine Prod.ext same_shift (funext fun q => funext (Fin.addCases (congrFun (congrFun same_noise (some q))) ?_))
    exact congrFun (show back (c.2 q) = back (c'.2 q) by simpa [shown, same_shift] using congrFun same_shown q)
  have uniform := law_bijective ((bijective_iff_injective_and_card change).2 ⟨injective, by
    simp only [card_prod, card_fun, card_option, card_fin]
    ring⟩)
  refine Eq.trans (law_congr fun c => ?_) (law_comp uniform _)
  have zero_entries : ∑ q ∈ P, back (plant V (φ (ρ, V)) c.2 q 0) = label (shown c) + (∑ q ∈ P, V q) • c.1 := by
    simp only [label, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases F2.eq_zero_or_one (V q) with h | h <;> simp [plant, shown, h, ← add_assoc]
  refine Prod.ext (Prod.ext rfl (funext fun q => ?_)) (funext₂ fun o b => ?_)
  · rcases F2.eq_zero_or_one (V q) with h | h <;> simp [addSum, change, shown, plant, h, add_comm]
  cases o with
  | some q => exact apply_ite front _ _ _
  | none =>
    change ∑ q ∈ P, back (plant V (φ (ρ, V)) c.2 q 0) + b • c.1 =
      if b = ∑ q ∈ P, V q then label (shown c) else label (shown c) + c.1
    rw [zero_entries]
    rcases F2.eq_zero_or_one (∑ q ∈ P, V q) with h | h <;> rcases F2.eq_zero_or_one b with rfl | rfl <;> simp [h]

theorem addSum_circuit (Δ : Str m) (few : card I < m) : HasCirc (addSum (R := R) P Δ) (4 * (m * m)) := by
  have half (q : I) (b : F2) := wires (fun x : R × (I → F2 → Str (m + m)) => back (x.2 q b)) (by unfold back; fun_prop)
  have parameter := (wires fun x : R × (I → F2 → Str (m + m)) => x.1).prodMk
    (HasCirc.pi_const fun q => ((half q 0).add (half q 1)).add (wires fun _ => Δ))
  have new := HasCirc.pi_const fun b : F2 => (HasCirc.sum P fun q _ => half q 0).add (wires fun _ => b • Δ)
  have old := wires (fun (x : R × (I → F2 → Str (m + m))) q b => front (x.2 q b)) (by unfold front; fun_prop)
  have join : IsProj fun (y : (F2 → Str m) × (I → F2 → Str m)) (o : Option I) => o.elim y.1 y.2 :=
    .pi fun o => .elim o IsProj.id.fst IsProj.id.snd
  refine (parameter.prodMk (join.comp_circ (new.prodMk old))).mono ?_
  simp only [len_fun, len_F2, card_fin, ZMod.card, mul_one, zero_add, add_zero]
  nlinarith [Nat.mul_le_mul_right m few, Nat.mul_le_mul_right m P.card_le_univ]

theorem labelsWithSum_circuit {φ : R × (I → F2) → I → Str (m + m)} (small : HasCirc φ T) (few : card I < m) :
    HasCirc (labelsWithSum P φ) (T + 3 * (m * m)) := by
  let X := ((R × (I → Str m)) × (Option I → F2)) × (I → Str (m + m))
  have old := small.comp_proj (f := fun p : (R × (I → Str m)) × (Option I → F2) => (p.1.1, fun q => p.2 (some q)))
    (by fun_prop)
  have new := HasCirc.sum P fun q _ => (wires (fun x : X => back (x.2 q)) (by unfold back X; fun_prop)).add
    ((wires (fun x : X => x.1.2 (some q)) (by unfold X; fun_prop)).smul (wires (fun x : X => x.1.1.2 q) (by unfold X; fun_prop)))
  have kept := wires (fun (x : X) q => front (x.2 q)) (by unfold front X; fun_prop)
  have join : IsProj fun (y : Str m × (I → Str m)) (o : Option I) => o.elim y.1 y.2 :=
    .pi fun o => .elim o IsProj.id.fst IsProj.id.snd
  refine (old.share (join.comp_circ (new.prodMk kept))).mono ?_
  simp only [len_fun, len_F2, card_fin, mul_one, zero_add, add_zero]
  nlinarith [Nat.mul_le_mul_right m few.le, Nat.mul_le_mul_right m P.card_le_univ]

/-- The new hidden bit is as hard to guess as the sum was. -/
theorem HidesSum.new_bit {μ : Law (R × (I → F2))} {φ : R × (I → F2) → I → Str (m + m)} {P : Finset I}
    (hard : HidesSum μ φ P (Z + 4 * (m * m)) ε) (few : card I < m) :
    Unpredictable ((planted (withSum P m μ) (labelsWithSum P φ)).map fun p => (p.1, p.2 none)) Z ε := by
  intro A small
  refine le_trans (le_of_eq ?_) ((unif (Str m)).ex_le_const fun Δ => hard _ (small.comp (addSum_circuit P Δ few)))
  simp only [planted, withSum, Law.pr_map, Law.pr_bind, Law.ex_bind]
  rw [Law.ex_comm]
  refine Law.ex_congr _ fun p => ?_
  have same := congrArg (Law.pr · fun x => A x = ∑ q ∈ P, p.2 q) (law_addSum P φ p.1 p.2)
  simp only [pr_law, pr_unif_prod] at same
  exact same.symm

end SecretSBoxes
