import OneHardCode.Hinting.OneWay
import Shared.Algebra.Polynomial.Lagrange

/-!
# A label for each value of each bit of the key

A two-sided bit gets its labels through the message. A one-sided bit has only an entry for the value one. Since the number of
active entries is fixed, the bit is zero exactly if that many *other* entries are active. So its label for the value zero is shared
among the other entries, by Shamir's scheme with this threshold. (This is "Labels for all coordinates" in Section 13.12.)
-/

noncomputable section
namespace OneHardCode.Hinting
open Complexity Cryptography Fintype

variable {U X 𝔽 : Type} [AddCommGroup U] [Fintype X] [Field 𝔽] [Fintype 𝔽] [Algebra F2 𝔽] {M k weight size w z : ℕ} {ε : ℝ}

/-- If some change of the coins flips the inactive label and nothing that is opened, then this label is uniform. -/
theorem law_of_flip {Ω O : Type} [AddCommGroup Ω] [Finite Ω] (opened : Ω → O) (label : Ω → F2 → F2) (b : F2) (compute : O → F2)
    (d : Ω) (right : ∀ ω, label ω b = compute (opened ω)) (same : ∀ ω, opened (ω + d) = opened ω)
    (flips : ∀ ω, label (ω + d) (b + 1) = 1 + label ω (b + 1)) :
    (law fun ω => (opened ω, label ω)) =
      (law opened).bind fun o => law fun c : F2 => (o, fun β => if β = b then compute o else c) := by
  refine Eq.symm ((Law.bind_congr _ fun ω => (law_shift (label ω (b + 1)) _).symm).trans
    ((Draws.second fun c => ?_).trans ((unif F2).bind_const _)))
  have table (ω) : (fun β => if β = b then compute (opened ω) else label ω (b + 1)) = label ω := funext fun β => by
    split_ifs with h
    exacts [h ▸ (right ω).symm, congrArg _ (F2.add_one_eq_of_ne h)]
  rcases F2.eq_zero_or_one c with rfl | rfl
  · exact law_congr fun ω => by simp only [zero_add, table]
  · exact Eq.trans (law_congr fun ω => by rw [← table (ω + d), same, flips]) (law_shift d _)

variable (𝔽) in
/-- There is a random message, table and pair of labels for the bit `key`. What the hidden key reads determines the active label,
and is independent of the other. -/
def Labelled (key : U × (X → F2) → F2) (weight size : ℕ) : Prop :=
  ∃ (ν : Law ((U → F2) × (X → 𝔽) × (F2 → F2))) (compute : (F2 × (X → 𝔽)) × (X → F2) → F2), Ands compute size ∧
    (∀ R ∈ ν.support, Affine R.1) ∧ ∀ u x, (active x).card = weight →
      (ν.map fun R => ((R.1 u, fun a => x a • R.2.1 a), R.2.2)) = (ν.map fun R => (R.1 u, fun a => x a • R.2.1 a)).bind fun o =>
        law fun c : F2 => (o, fun β => if β = key (u, x) then compute (o, x) else c)

omit [Fintype 𝔽] in
/-- For a two-sided bit, the message is the active label. -/
theorem labelled_twoSided (g : U → F2) (hg : Affine g := by affine) : Labelled 𝔽 (fun p : U × (X → F2) => g p.1) weight size :=
  ⟨law fun t : F2 → F2 => (fun u => t (g u), 0, t), fun p => p.1.1, .of_affine (by affine),
    always_map fun t _ => (AffineIn.map hg (affine_of_bit t) :), fun u x _ =>
    law_of_flip (fun t : F2 → F2 => (t (g u), fun a => x a • (0 : 𝔽))) id (g u) Prod.fst (fun β => if β = g u then 0 else 1)
      (fun _ => rfl) (by simp) (by simp [add_comm])⟩

/-- A small circuit interpolates through the active entries of a table, by Lagrange's formula. -/
theorem exists_interpolation [DecidableEq X] (θ : X → 𝔽) (target : 𝔽) :
    ∃ interpolate : (X → 𝔽) × (X → F2) → 𝔽, Ands interpolate (card X * (card X * (dim 𝔽 * dim 𝔽))) ∧
      ∀ (h : X → 𝔽) x, interpolate (fun b => x b • h b, x) = (Lagrange.interpolate (active x) θ h).eval target := by
  let factor (b b' : X) (on : F2) : 𝔽 := if b' ≠ b ∧ on = 1 then (target - θ b') / (θ b - θ b') else 1
  have term (b) (s : Finset X) :
      Ands (fun p : (X → 𝔽) × (X → F2) => p.1 b * ∏ b' ∈ s, factor b b' (p.2 b')) (s.card * (dim 𝔽 * dim 𝔽)) := by
    induction s using Finset.induction_on with
    | empty => exact .of_affine (f := fun p : (X → 𝔽) × (X → F2) => p.1 b * 1) (by affine)
    | insert b' s new ih =>
      refine ((((Ands.affine _ (affine_of_bit (factor b b'))).pre fun p : (X → 𝔽) × (X → F2) => p.2 b').map₂ ih (· * ·)).congr
        fun p => by rw [Finset.prod_insert new, mul_left_comm]).mono ?_
      rw [Finset.card_insert_of_notMem new, Nat.succ_mul]
      omega
  refine ⟨fun p => ∑ b, p.1 b * ∏ b', factor b b' (p.2 b'), Ands.sum _ fun b => term b _, fun h x => ?_⟩
  rw [Lagrange.eval_interpolate]
  refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (Finset.sum_filter ..).symm
  rcases F2.eq_zero_or_one (x b) with e | e <;> simp only [e, zero_smul, one_smul, zero_mul, zero_ne_one, ite_true, ite_false]
  exact congrArg _ ((Finset.prod_filter ..).symm.trans (Finset.prod_congr (Finset.ext (by simp [active])) fun _ _ => rfl))

/-- For a one-sided bit `a`, the label of one is its own entry. The label of zero is the value at its own point of a polynomial of
degree below `weight`, whose other values are the other entries. -/
theorem labelled_oneSided (large : card X ≤ card 𝔽) (a : X) :
    Labelled 𝔽 (fun p : U × (X → F2) => p.2 a) weight (card X * (card X * (dim 𝔽 * dim 𝔽))) := by
  classical
  obtain ⟨θ⟩ := Function.Embedding.nonempty_of_card_le large
  obtain ⟨interpolate, ands, value⟩ := exists_interpolation θ (θ a)
  obtain ⟨φ, one⟩ := Module.Projective.exists_dual_eq_one F2 (one_ne_zero' 𝔽)
  let shares (ω : Polynomial.degreeLT 𝔽 weight × 𝔽) (b : X) : 𝔽 := if b = a then ω.2 else ω.1.1.eval (θ b)
  let label (ω : Polynomial.degreeLT 𝔽 weight × 𝔽) (β : F2) : F2 := φ (if β = 1 then ω.2 else ω.1.1.eval (θ a))
  refine ⟨law fun ω => (fun _ => 0, shares ω, label ω), fun p => φ (interpolate (p.1.2, p.2)),
    (ands.pre fun p : (F2 × (X → 𝔽)) × (X → F2) => (p.1.2, p.2)).post fun y => φ y, always_map fun _ _ => .const 0,
    fun u x count => ?_⟩
  subst count
  have flip := law_of_flip (fun ω => ((0 : F2), fun b => x b • shares ω b)) label (x a) fun o => φ (interpolate (o.2, x))
  simp only [value] at flip
  rcases F2.eq_zero_or_one (x a) with off | on
  · -- The active entries determine the polynomial, and the bit's own entry is not opened.
    refine flip (0, 1) (fun ω => ?_) (fun ω => Prod.ext rfl (funext fun b => ?_)) (by simp [label, off, one, add_comm])
    · rw [← Lagrange.eq_interpolate_of_eval_eq _ θ.injective.injOn (Polynomial.mem_degreeLT.1 ω.1.2) fun b mem =>
        (ite_eq_right fun e : b = a => by simp [active, e, off] at mem).symm]
      simp [label, off]
    · by_cases e : b = a <;> simp [shares, e, off]
  · -- One share is missing, so some polynomial `δ` changes the secret and no share that is opened.
    have mem : a ∈ active x := by simp [active, on]
    obtain ⟨δ, low, node⟩ :=
      Polynomial.exists_mem_degreeLT_eval_eq (s := active x) θ.injective.injOn fun b => if b = a then 1 else 0
    refine flip (⟨δ, low⟩, 0) (fun ω => ?_) (fun ω => Prod.ext rfl (funext fun b => ?_))
      (by simp [label, on, one, node a mem, add_comm])
    · rw [Lagrange.eval_interpolate_at_node _ θ.injective.injOn mem]
      simp [label, shares, on]
    · rcases F2.eq_zero_or_one (x b) with e | e
      · simp [e]
      · simp +contextual [shares, node b (by simp [active, e])]

variable (U X 𝔽 weight) in
/-- The hidden key is written as `M` bits, and each of them has labels. -/
theorem exists_labelled_key [Module F2 U] [Finite U] (long : dim U + card X ≤ M) (large : card X ≤ card 𝔽) :
    ∃ (key : U × (X → F2) → Str M) (back : Str M → U × (X → F2)), Affine back ∧ (∀ p, back (key p) = p) ∧
      ∀ i, Labelled 𝔽 (fun p => key p i) weight (card X * (card X * (dim 𝔽 * dim 𝔽))) := by
  obtain ⟨name⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (dim U) ⊕ X) (β := Fin M) (by simpa using long)
  refine ⟨fun p => Function.extend name (Sum.elim (coords U p.1) p.2) 0,
    fun y => ((coords U).symm fun i => y (name (.inl i)), fun a => y (name (.inr a))), by affine,
    by simp [name.injective.extend_apply], fun i => ?_⟩
  by_cases named : ∃ s, name s = i
  · obtain ⟨j | a, rfl⟩ := named <;> simp only [name.injective.extend_apply]
    exacts [labelled_twoSided fun u => coords U u j, labelled_oneSided large a]
  · simp only [Function.extend_apply' _ _ _ named]
    exact labelled_twoSided fun _ => 0

/-- The public string, the table of all labels, and the key. The circuit `out` gives the active labels. The others are uniform. -/
def withTable {P : Type} (out : P × Str M → Fin M × Fin k → F2) (p : P × Str M) : Law ((P × (Fin M × Fin k → F2 → F2)) × Str M) :=
  law fun inactive : Fin M × Fin k → F2 => ((p.1, fun i β => if β = p.2 i.1 then out p i else inactive i), p.2)

/-- A key is hard to find from a circuit that computes its labels, even given the table of all labels. -/
inductive OneWayHints (M k size : ℕ) (ε : ℝ) : Prop
  | intro (P : Type) [AddCommGroup P] [Module F2 P] [Finite P] (out : P × Str M → Fin M × Fin k → F2) (ρ : Law (P × Str M))
    (short : dim P ≤ size) (ands : Ands out size)
    (hard : ∀ n finder, Ands finder n → ((ρ.bind (withTable out)).pr fun p => finder p.1 = p.2) ≤ (n + 1) * ε)

/-- **Encrypt the labels.** Their table is drawn independently of the hidden key, so it is of no use to a finder. -/
theorem Planted.oneWayHints (h : Planted (Fin M × Fin k → F2) (Fin M × Fin k → 𝔽) w z ε) (long : 2 * w ≤ M) (large : w ≤ card 𝔽)
    (cost : M * k * (w * (w * (dim 𝔽 * dim 𝔽)) + w * dim 𝔽) + z ≤ size) : OneWayHints M k size ε := by
  classical
  obtain ⟨T, U, X, D, ρ, weight, ⟨hU, hX, hT, gates⟩, valid, hard⟩ := h
  obtain ⟨key, back, linear, inverse, labelled⟩ := exists_labelled_key U X 𝔽 weight (M := M) (by omega) (hX.trans large)
  choose ν compute ands message joint using fun i : Fin M × Fin k => labelled i.1
  let write (r : Run T U X (Fin M × Fin k → F2) (Fin M × Fin k → 𝔽)) (o : Fin M × Fin k → F2 × (X → 𝔽)) : T :=
    r.put (fun i => (o i).1, fun a i => (o i).2 a)
  -- The circuit decrypts, clears the inactive entries, and computes each label.
  let Opened := (T × Str M) × (Fin M × Fin k → F2) × (X → Fin M × Fin k → 𝔽)
  have circuit := (gates.pre fun p : T × Str M => (p.1, (back p.2).1, (back p.2).2, 0)).share <| .pi
    (f := fun (p : Opened) i => compute i ((p.2.1 i, fun a => (back p.1.2).2 a • p.2.2 a i), (back p.1.2).2)) fun i =>
    (Ands.pi fun a => ands_select (fun (b : F2) (y : 𝔽) => b • y) (fun p : Opened => (back p.1.2).2 a) fun p => p.2.2 a i).share
      ((ands i).pre fun p => ((p.1.2.1 i, p.2), (back p.1.1.2).2))
  refine ⟨T, _,
    ρ.bind fun r => (Law.pi ν).map fun R => (write r fun i => ((R i).1 r.u, fun a => r.x a • (R i).2.1 a), key (r.u, r.x)),
    by omega, circuit.mono (le_trans (by simp only [card_prod, card_fin]; gcongr) cost), fun n finder finds => ?_⟩
  -- Fix the table of labels, and wire it into the finder.
  refine le_trans ?_ ((Law.pi ν).ex_le_const_support fun R mem => hard (fun u i => (R i).1 u) (fun a i => (R i).2.1 a) n _
    (.pi fun i => message i _ (Law.mem_support_pi.1 mem i)) ((finds.pre fun t => (t, fun i => (R i).2.2)).post back linear))
  refine le_of_le_of_eq (ρ.ex_mono_support fun r mem => ?_) (Law.ex_comm _ _ _)
  -- For each hidden key, this table has the right law.
  obtain ⟨⟨-, opens, entries⟩, count⟩ := valid r mem
  have masked (m a i) : r.x a • (D (r.put m, r.u, r.x, 0)).2 a i = r.x a • m.2 a i := by
    rcases F2.eq_zero_or_one (r.x a) with e | e <;> simp [e, entries]
  have all := congrArg (fun μ => (Law.pi μ).pr fun c => finder (write r fun i => (c i).1, fun i => (c i).2) = key (r.u, r.x))
    (funext fun i => joint i r.u r.x count)
  simp only [law, Law.pi_bind, Law.pi_map, ← unif_pi] at all
  refine le_trans (le_of_eq (Eq.trans ?_ all.symm)) ((Law.pi ν).pr_mono fun R found => (congrArg back found).trans (inverse _))
  simp only [Law.ex_map, withTable, write, inverse, opens, masked, smul_smul, F2.mul_self]
  rfl

end OneHardCode.Hinting
