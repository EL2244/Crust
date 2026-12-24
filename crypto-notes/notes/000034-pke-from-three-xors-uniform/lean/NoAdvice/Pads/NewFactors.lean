import NoAdvice.Pads.FewerFactors

/-! # Computing the few factors

A table differs from the sum of its values at moved points by a sum of blind tables. Halving the degree in these
differences gives the new factors. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace NoAdvice.Teams
open Pke Pke.Keys Pke.Halving.Bx Pke.BiasedNoise Pke.BiasedNoise.Node Unif Finset

variable {L : Type} [Fintype L] [Coded L] {Q : ℕ} (τ : Teams L Q) {α : Type} {e : α → Unif.Tree} {n c t N : α → ℕ}
  {R G P : ∀ a, Finset (Fin (n a))}

section FixedWindows
variable {H : ∀ a, τ.Window → Finset (Fin (n a))} {T : ∀ a, Table (Fin (n a))} (hn : PTime e n) (hH : PTime e H)
include hn hH

omit [Coded L] in
theorem ptime_away (hT : PTime e T) (q : Fin (Q + 1)) (S : Finset τ.Member) :
    PTime e fun a => away (H a) q S (T a) := by
  have := hT.listed
  refine PTime.congr (f := fun a x => ∑ d ∈ moves (H a) ({q} ×ˢ S), T a (x + d)) (by unfold moves; ptime) fun a => ?_
  funext x
  rw [away, Finset.sum_apply]
  rfl

variable (apart : ∀ a j j', j ≠ j' → Disjoint (H a j) (H a j'))
include apart

omit [Coded L] in
/-- The difference between a table and the sum of its moved values is decomposed by Gaussian elimination. -/
theorem blindSum_away (hT : PTime e T) (q : Fin (Q + 1)) (S : Finset τ.Member) :
    BlindSum e (fun a j (x x' : V (n a)) => ∀ y ∉ H a j, x y = x' y) (fun _ => Fintype.card τ.Member)
      fun a x => away (H a) q S (T a) x + T a x := by
  have hX := hT.listed
  have moved := τ.ptime_away hn hH hT q S
  obtain ⟨U, hU, blind, eq⟩ := exists_tables (e := e) (T := fun a x => away (H a) q S (T a) x + T a x)
    (fun _ (j : τ.Window) _ => if j ∈ ({q} : Finset _) ×ˢ S then 1 else 0) (fun a j x x' => ∀ y ∉ H a j, x y = x' y)
    (.lam hX (.add (.const _) moved.unlam hT.unlam)) (by ptime) (by ptime) fun a => by
      obtain ⟨U, blind, eq⟩ := exists_eq_sum_moves (apart a) ({q} ×ˢ S) (T a)
      refine ⟨U, blind, fun x => ?_⟩
      have sign (k : ℕ) (y : F2) : (-1 : ℤ) ^ k • y = y := by
        rcases neg_one_pow_eq_or ℤ k with s | s <;> simp only [s, one_smul, neg_smul, CharTwo.neg_eq]
      simp only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_mem]
      rw [eq x, sign, away, Finset.sum_apply]
      exact (add_comm ..).trans (add_add_cancel_right _ _)
  simp only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_mem] at eq
  exact ((BlindSum.sum_const (T := fun j a => U a j) (({q} : Finset _) ×ˢ S) hX
    fun j => .of_blind j (by ptime) fun a => blind a j).mono fun _ => by simpa using card_le_univ S).congr eq

/-- For fixed windows, a product of tables is a computed sum of blind products, plus products of few moved values. -/
theorem exists_products (inside : ∀ a j, H a j ⊆ G a) {h : ∀ a, L → Table (Fin (n a))}
    (hX : Listed e fun a => V (n a)) (hh : PTime e h) :
    ∃ B, BlindSum e (fun a j (x x' : V (n a)) => ∀ y ∉ H a j, x y = x' y) (fun _ => τ.terms) B ∧
      ∀ a, (fun x => ∏ l, h a l x) + B a ∈ vals (G a) (H a) τ.team (h a) (Q + 1) ^ deg (Fintype.card L) Q := by
  have each (l) : PTime e fun a => h a l := by ptime
  let v (l a) := away (H a) ⟨0, Q.succ_pos⟩ (τ.team l) (h a l)
  have mem (l a) : v l a ∈ vals (G a) (H a) τ.team (h a) 1 ^ 1 := by
    have := away_mul_mem (inside a) (apart a) (R := τ.team) (q := ⟨0, Q.succ_pos⟩) (e := 0) (σ := 1) (h := h a)
      (Submodule.one_le.1 le_rfl) (zero_mem _) l
    rwa [one_mul, zero_add (h a l)] at this
  have hη (l) := τ.blindSum_away hn hH apart (each l) ⟨0, Q.succ_pos⟩ (τ.team l)
  have start := LowDegree.start (R := fun a j (x x' : V (n a)) => ∀ y ∉ H a j, x y = x' y)
    (η := fun l a x => v l a x + h a l x) (z := v) hX (fun a => graded (G := G a) (H := H a) (R := τ.team) (h := h a) 1)
    (fun l => τ.ptime_away hn hH (each l) _ _) mem
  simp only [add_add_cancel_left] at start
  refine LowDegree.rounds (G := fun a q σ => σ ∈ vals (G a) (H a) τ.team (h a) (q + 1) ^ deg (Fintype.card L) q) start
    τ.few (fun _ _ => zero_mem _) (fun _ _ _ _ => add_mem) fun q lt σ hσ memσ d M small => ?_
  have product (l) : PTime e fun a => σ a * (v l a + h a l) := .lam hX (.mul (.const _) hσ.unlam (hη l).ptime.unlam)
  exact LowDegree.halve (i := deg (Fintype.card L) q) (j := deg (Fintype.card L) q + 1)
    (z := fun l a => away (H a) ⟨q + 1, Nat.succ_lt_succ lt⟩ (τ.team l) (σ a * (v l a + h a l)))
    (fun a => graded (G := G a) (H := H a) (R := τ.team) (h := h a) (q + 1 + 1)) hσ
    (fun l => τ.ptime_away hn hH (product l) _ _) (fun a => vals_pow_mono (Nat.le_succ _) le_rfl (memσ a))
    (fun l a => away_mul_mem (inside a) (apart a) (q := ⟨q + 1, Nat.succ_lt_succ lt⟩) (memσ a)
      (vals_mono (Nat.le_add_left 1 q) (by simpa only [pow_one] using mem l a)) l)
    (fun _ => Fintype.card_pos) hη (fun l => τ.blindSum_away hn hH apart (product l) _ _) M small

end FixedWindows

/-- **Lemma 10.2(b), the factors.** An array of sums of products blind to D is, up to remainders, one of sums of
products blind to H. -/
theorem exists_fewer {Row : α → Type} [∀ a, Coded (Row a)] [∀ a, Finite (Row a)] {T : ∀ a, Row a × V (n a) → F2}
    {H : ∀ a, τ.Window → V (n a) → Finset (Fin (n a))} {D : ∀ a, L → V (n a) → Finset (Fin (n a))}
    {col : ∀ a, Fin (n a) → Fin (c a)} (hT : BlindSum e (fun a => Moving (D a)) N T) (hn : LogSize e n) (hR : PTime e R)
    (hH : PTime e H) (rule : ∀ a, IsRule (R a) (G a) (H a)) (hRG : ∀ a, Disjoint (R a) (G a))
    (hRP : ∀ a, Disjoint (R a) (P a)) (absorbs : ∀ a, τ.Absorbs (R a) (G a) (P a) (col a) (t a) (H a) (D a)) :
    ∃ B : ∀ a, Row a × V (n a) → F2, BlindSum e (fun a => Moving (H a)) (fun a => N a * τ.terms) B ∧
      ∀ a r, (fun x => T a (r, x) + B a (r, x)) ∈ Keys.Node.thin ∅ (fun _ : Unit => P a) (fun _ => col a) (t a) := by
  obtain ⟨I, g, hX, hg, few, blind, eq⟩ := hT
  have ⟨_, _, _, _⟩ := hn
  -- We treat each product, each table and each value of the coordinates in R separately.
  obtain ⟨B, hB, mem⟩ := τ.exists_products (e := ext (ext e I.T) fun p => Row p.1 × V (n p.1)) (n := fun q => n q.1.1)
    (G := fun q => G q.1.1) (H := fun q j => H q.1.1 j q.2.2)
    (h := fun q l x => g q.1.1 q.1.2 l (q.2.1, (R q.1.1).piecewise q.2.2 x)) (by ptime) (by ptime)
    (fun q => (rule _).disjoint _) (fun q j => (rule _).subset j _) (by ptime) (by unfold Finset.piecewise; ptime)
  have glued := BlindSum.subst (e := ext e I.T) (n := fun _ => τ.terms) (T := fun p k => B ⟨p, k⟩)
    (R := fun p (k : Row p.1 × V (n p.1)) j (x x' : V (n p.1)) => ∀ y ∉ H p.1 j k.2, x y = x' y) hB (.const _)
    (R' := fun p => Moving (Row := Row p.1) (H p.1)) id (fun p x => (x.1, (R p.1).piecewise x.2 fun _ => 0))
    (fun _ x => x.2) (by unfold Finset.piecewise; ptime) (by ptime) fun p j x x' ⟨row, same⟩ =>
      ⟨Prod.ext row (funext fun y => ite_congr rfl
        (fun mem => same y fun mem' => disjoint_left.1 (hRG _) mem ((rule _).subset _ _ mem')) fun _ => rfl),
        by rwa [(rule p.1).reads j ((R p.1).piecewise x.2 fun _ => 0) x.2 fun _ => piecewise_eq_of_mem _ _ _]⟩
  refine ⟨_, (BlindSum.sum (R := fun a => Moving (H a)) (n := fun _ => τ.terms)
    (T := fun a i x => B ⟨⟨a, i⟩, x.1, (R a).piecewise x.2 fun _ => 0⟩ x.2) glued hg.listed hX).mono
    fun a => Nat.mul_le_mul_right _ (few a), fun a r => ?_⟩
  convert sum_mem fun i (_ : i ∈ univ) => LocalGenerators.Nd.glue_mem_thin (hRP a) fun w =>
    absorbs a (fun l x => g a i l (r, x)) (overwrite (R a) w 0) (fun l x x' same => blind a i l _ _ ⟨rfl, same⟩)
      (mem ⟨⟨a, i⟩, r, overwrite (R a) w 0⟩) using 1
  funext x
  have back : (R a).piecewise ((R a).piecewise x fun _ => 0) x = x := funext fun y => by
    by_cases mem : y ∈ R a <;> simp [mem]
  simp only [Finset.sum_apply, Pi.add_apply, sum_add_distrib]
  exact congrArg₂ (· + ·) ((congrArg (fun x => T a (r, x)) back.symm).trans (eq ..)) rfl

end NoAdvice.Teams
