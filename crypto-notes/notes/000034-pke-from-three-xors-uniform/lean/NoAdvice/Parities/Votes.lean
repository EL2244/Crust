import NoAdvice.Parities.Formulas
import NoAdvice.Method.XorLemma
import ThreeXors.AnyPredicate.NoisyParities.MajorityOverRows

/-! # Correcting errors by majority

A pseudorandom table hides a uniform table r, and a shallow function recovers each bit of r up to a rare error. With a
constant number of votes, all of r is recovered with probability 3/4. So the recovered table is weakly pseudorandom, and
by the XOR lemma a sum of many such tables is secure. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice
open Pke Unif Finset NoisyParity

variable {α : Type} {e : α → Unif.Tree}

/-- A sum of products of inner products. -/
def innerForm {J K U : Type} [Fintype J] [Fintype K] [Fintype U] (r k : J × K × U → F2) : F2 :=
  ∑ t, ∏ l, ∑ v, r (t, l, v) * k (t, l, v)

section Shallow
variable {X J U : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (Idx (X a))] [∀ a, Coded (J a)] [∀ a, Fintype (J a)]
  [∀ a, Coded (U a)] [∀ a, Fintype (U a)] {Z : α → ℕ} (hX : Listed e fun a => Idx (X a)) (wide : ∀ a, 2 < Z a)
include hX wide

/-- An inner form of affine functions is a shallow formula. -/
theorem Formula.innerForm {K : Type} [Coded K] [Fintype K] [Nonempty K] {κ : ℕ} {r k : ∀ a, X a → J a × K × U a → F2}
    (hr : UAffine (ext e fun a => J a × K × U a) fun p x => r p.1 x p.2)
    (hk : UAffine (ext e fun a => J a × K × U a) fun p x => k p.1 x p.2) (hJ : Listed e J) (hU : Listed e U)
    (few : Fintype.card K ≤ 2 ^ κ) (sizes : ∀ a, Fintype.card (J a) < Z a ∧ Fintype.card (U a) < Z a) :
    Formula e Z (2 + κ + 1) fun a x => innerForm (r a x) (k a x) := by
  have factors : UAffine (ext (ext e fun a => J a × K × U a) fun _ => Fin 2)
      fun q x => if q.2 = 0 then r q.1.1 x q.1.2 else k q.1.1 x q.1.2 :=
    UAffine.ite (c := fun q : Σ _ : Σ a, J a × K × U a, Fin 2 => q.2 = 0) (by ptime) (hr.pull Sigma.fst ptree_ext)
      (hk.pull Sigma.fst ptree_ext)
  have cells : Formula (ext e fun a => J a × K × U a) (fun p => Z p.1) 1 fun p x => r p.1 x p.2 * k p.1 x p.2 :=
    (Formula.prod_two (f := fun (p : Σ a, J a × K × U a) i x => if i = 0 then r p.1 x p.2 else k p.1 x p.2)
      (.affine factors) hX.weaken fun p => wide p.1).congr (by simp [Fin.prod_univ_two])
  have inner := Formula.sum (e := ext (ext e J) fun _ => K) (Z := fun q => Z q.1.1)
    (f := fun q v x => r q.1.1 x (q.1.2, q.2, v) * k q.1.1 x (q.1.2, q.2, v))
    (cells.pull (fun s : Σ q : Σ _ : Σ a, J a, K, U q.1.1 => ⟨s.1.1.1, s.1.1.2, s.1.2, s.2⟩)
      (PTree.self.fst.fst.fst.node (PTree.self.fst.fst.snd.node (PTree.self.fst.snd.node PTree.self.snd))))
    hU.weaken.weaken hX.weaken.weaken fun q => (sizes q.1.1).2
  have terms := Formula.prod (e := ext e J) (Z := fun p => Z p.1)
    (f := fun p l x => ∑ v, r p.1 x (p.2, l, v) * k p.1 x (p.2, l, v)) κ few inner hX.weaken fun p => wide p.1
  exact Formula.sum (f := fun a t x => ∏ l, ∑ v, r a x (t, l, v) * k a x (t, l, v)) terms hJ hX fun a => (sizes a).1

/-- The majority of 2^(l + 1) - 1 bits is the sum of all products of 2^l of them. -/
theorem Formula.majority {m l D : ℕ} {f : ∀ a, Fin (2 * m + 1) → X a → F2} (votes : m + 1 = 2 ^ l)
    (h : Formula (ext e fun _ => Fin (2 * m + 1)) (fun p => Z p.1) D fun p => f p.1 p.2)
    (few : ∀ a, 2 ^ (2 * m + 1) < Z a) : Formula e Z (D + l + 1) fun a x => majority fun j => f a j x := by
  let Sets := {T : Finset (Fin (2 * m + 1)) // #T = m + 1}
  obtain ⟨member, product⟩ :
      ∃ member : Sets → Fin (m + 1) → Fin (2 * m + 1), ∀ T (x : _ → F2), ∏ j ∈ T.1, x j = ∏ i, x (member T i) :=
    ⟨fun T i => (Fintype.equivFinOfCardEq ((Fintype.card_coe T.1).trans T.2)).symm i,
      fun T x => (prod_coe_sort T.1 x).symm.trans (prod_of_surjective _ (Equiv.surjective _) _)⟩
  refine (Formula.sum (f := fun a (T : Sets) x => ∏ i, f a (member T i) x)
    (.prod (f := fun (p : Σ _ : α, Sets) i => f p.1 (member p.2 i)) l (by simp [votes])
      (h.pull (fun q : Σ _ : Σ _ : α, Sets, Fin (m + 1) => ⟨q.1.1, member q.1.2 q.2⟩) (by ptree)) hX.weaken
      fun _ => wide _) (.const _) hX
    fun a => lt_of_le_of_lt ((Fintype.card_subtype_le _).trans (by simp)) (few a)).congr fun a x => ?_
  rw [Obf.majority_eq_esymm ⟨_, votes⟩]
  exact (sum_subtype _ (by simp) _).trans (sum_congr rfl fun T _ => product T _)

end Shallow

variable [HasInput α] {Ω β W Y A : α → Type} [∀ a, Coded (Ω a)] [∀ a, Finite (Ω a)] [∀ a, Nonempty (Ω a)]
  [∀ a, Coded (β a)] [∀ a, Finite (β a)] [∀ a, Nonempty (β a)] [∀ a, Coded (W a)] [∀ a, Finite (W a)]
  [∀ a, Nonempty (W a)] [∀ a, Coded (Y a)] [∀ a, Finite (Y a)] [∀ a, Nonempty (Y a)] [∀ a, Coded (A a)]
  [∀ a, Fintype (A a)] {ν : α → ℕ}

/-- The sum of many weak tables looks uniform beside their public strings, which need not be uniform themselves. -/
theorem Advantage.sum_beside {X : ∀ a, Ω a → β a} {T : ∀ a, Ω a → A a → F2}
    (h : Advantage e (fun _ => 1 / 4) (fun a => law fun ω => (X a ω, T a ω)) fun _ => unif _) (hA : Listed e A)
    (hν : PTime e ν) (small : Negligible e fun a => 1 / 2 ^ ν a) (hΩ : Coins e Ω)
    (hX : PTime (ext e Ω) fun p => X p.1 p.2) (hT : PTime (ext e Ω) fun p => T p.1 p.2) :
    Secure e (fun a => law fun ω : Fin (ν a) → Ω a => (fun l => X a (ω l), fun i => ∑ l, T a (ω l) i))
    fun a => law fun p : (Fin (ν a) → Ω a) × (A a → F2) => (fun l => X a (p.1 l), p.2) := by
  obtain ⟨σ, hσ, hτ⟩ := hA.exists_equivFin
  have hM := PTime.fintypeCard hA
  have next := Advantage.next_bit (X := X) (Y := fun a ω j => T a ω ((σ a).symm j)) hM
    ((h.map fun a y => (y.1, fun j => y.2 ((σ a).symm j))).congr (fun _ => rfl)
      fun a => (law_pair_unif law_id fun _ => law_restrict (σ a).symm.injective).symm)
  have bits := next.sum (ν := fun p => ν p.1) (fun _ => by norm_num) hν.weaken (by ptime) (by unfold splice; ptime)
  have sum := advantage_of_next_bit (X := fun a (ω : Fin (ν a) → Ω a) l => X a (ω l))
    (Y := fun a ω j => ∑ l, T a (ω l) ((σ a).symm j)) (θ := fun a => (2 * (1 / 4)) ^ ν a) hM
    (fun _ => by positivity) fun D => by
      refine ((bits.pull (e' := ext (ext e fun a => Fin (Fintype.card (A a))) fun _ => Unif.Tree) Sigma.fst).test
        fun q x => D.guess q.2 (fun l => (x l).1, fun i => ∑ l, (x l).2 i)).mono fun ⟨⟨a, p⟩, s⟩ => le_of_eq ?_
      have linear (y : Fin (ν a) → V (Fintype.card (A a))) :
          splice p (fun j => ∑ l, y l j) 0 = fun i => ∑ l, splice p (y l) 0 i :=
        funext fun i => by by_cases lt : i.1 < p.1 <;> simp only [splice, lt, ite_true, ite_false] <;> simp
      simp only [corr, linear]
  refine ((sum.secure ((small.mul hM.pbound).mono fun a => by rw [← one_div_pow]; norm_num)).map
    fun a y => (y.1, fun i => y.2 (σ a i))).congr (fun a => law_congr fun ω => by simp) fun a => ?_
  exact (law_comp_snd (fun _ => law_restrict (σ a).injective)
    fun p : (Fin (ν a) → Ω a) × (A a → F2) => (fun l => X a (p.1 l), p.2)).symm

/-- T is pseudorandom, and T' nearly equals it. Each copy shows r + T for every vote, and its value is the majority of
the tables r + T + T'. -/
theorem LooksUniform.votes {T T' : ∀ a, W a → Y a → A a → F2} {m : ℕ} {ζ : α → ℕ}
    (h : LooksUniform e fun a (ω : W a × Y a) => (ω.1, T a ω.1 ω.2))
    (near : ∀ a w i, ((unif (Y a)).pr fun y => T a w y i ≠ T' a w y i) ≤ 1 / 2 ^ ζ a)
    (few : ∀ a, Fintype.card (A a) * (4 / 2 ^ ζ a : ℝ) ^ (m + 1) ≤ 1 / 4) (hA : Listed e A) (hν : PTime e ν)
    (small : Negligible e fun a => 1 / 2 ^ ν a) (hW : Coins e W) (hY : Coins e Y)
    (hT : PTime (ext (ext e W) fun p => Y p.1) fun q => T q.1.1 q.1.2 q.2)
    (hT' : PTime (ext (ext e W) fun p => Y p.1) fun q => T' q.1.1 q.1.2 q.2) :
    Secure e
      (fun a => law fun ω : Fin (ν a) → DcOne (A a) (W a × Y a) m =>
        (fun l j => (((ω l).2 j).1, fun i => (ω l).1 i + T a ((ω l).2 j).1 ((ω l).2 j).2 i),
          fun i => ∑ l, majority fun j =>
            (ω l).1 i + (T a ((ω l).2 j).1 ((ω l).2 j).2 i + T' a ((ω l).2 j).1 ((ω l).2 j).2 i)))
      fun a => law fun p : (Fin (ν a) → DcOne (A a) (W a × Y a) m) × (A a → F2) =>
        (fun l j => (((p.1 l).2 j).1, fun i => (p.1 l).1 i + T a ((p.1 l).2 j).1 ((p.1 l).2 j).2 i), p.2) := by
  let shown (a) (ω : DcOne (A a) (W a × Y a) m) (j) := ((ω.2 j).1, fun i => ω.1 i + T a (ω.2 j).1 (ω.2 j).2 i)
  let value (a) (ω : DcOne (A a) (W a × Y a) m) (i) :=
    majority fun j => ω.1 i + (T a (ω.2 j).1 (ω.2 j).2 i + T' a (ω.2 j).1 (ω.2 j).2 i)
  have hidden : LooksUniform e fun a ω => (shown a ω, ω.1) := by
    have each : LooksUniform (ext e fun _ => Fin (2 * m + 1)) fun p (ω : W p.1 × Y p.1) => (ω.1, T p.1 ω.1 ω.2) :=
      Secure.pull h Sigma.fst ptree_ext
    have all : Secure e (fun a => law fun (ω : Fin (2 * m + 1) → W a × Y a) j => ((ω j).1, T a (ω j).1 (ω j).2))
        fun a => law fun y : Fin (2 * m + 1) → W a × (A a → F2) => y :=
      (LooksUniform.pi (fun a (_ : Fin (2 * m + 1)) (ω : W a × Y a) => (ω.1, T a ω.1 ω.2)) each :)
    refine (Secure.step all fun a (r : A a → F2) y => (fun j => ((y j).1, fun i => r i + (y j).2 i), r)).congr
      (fun _ => rfl) fun a => Eq.symm ?_
    exact law_bijective
      (Function.bijective_iff_has_inverse.2 ⟨fun p => (p.2, fun j => ((p.1 j).1, fun i => p.2 i + (p.1 j).2 i)),
        fun _ => by simp only [add_add_cancel_left], fun _ => by simp only [add_add_cancel_left]⟩)
  have close : Advantage e (fun _ => 1 / 4) (fun a => law fun ω => (shown a ω, value a ω))
      fun a => law fun ω => (shown a ω, ω.1) := .of_close fun a E =>
    (close_of_agree (fun ω => (shown a ω, value a ω)) (fun ω => (shown a ω, ω.1)) (fun ω => value a ω = ω.1)
      (fun _ same => by rw [same]) E).trans
      ((dc_rare (NoisyTools.Thin.mix (e := fun w y i => T a w y i + T' a w y i) fun w i =>
        (Law.pr_mono _ fun _ => (by decide : ∀ p q : F2, p + q = 1 → p ≠ q) _ _).trans (near a w i))).trans (few a))
  refine Advantage.sum_beside (X := shown) (T := value) ((close.trans hidden).mono fun _ => (add_zero _).le) hA hν small
    (by ptime) (by unfold shown; ptime) ?_
  unfold value
  generalize (majority : (Fin (2 * m + 1) → F2) → F2) = vote
  ptime

end NoAdvice
