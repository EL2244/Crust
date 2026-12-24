import ThreeXors.Pads.Splitting.IteratedExpansion
import ThreeXors.Pads.Splitting.ProductsOfComputedFactors

/-! # Many products become few, at any cuts

Theorem 18.17, with bounds on the circuits for the factors (`exists_splitting_with_circuits`). For suitable disjoint
windows, a sum of many products of tables blind to them equals a constant number of products at prescribed cuts, plus a
leftover. The windows lie in the last of several disjoint sets of coordinates, and depend only on the coordinates in the
earlier sets. -/

open scoped Classical

noncomputable section
namespace Pke.LocalGenerators.Nd
open Finset Function Pke.Keys Pke.Keys.Node

section
variable {X Key : Type} [Fintype X] [DecidableEq X] [Bits Key] {g h t : ℕ} [NeZero g] {Y : Finset X}
  {G : Fin (h + 1) → Finset X} {K : ℕ} (col : X → Fin K)

/-- The choice of the windows `Zf`, and the preparation of the factors for Lemma 18.19. The point `host x` keeps the
coordinates of `x` that determine the windows. Once the coordinates in `Y` are fixed, the factors of a sum of products
for these windows are blind to `Y`, and they are jointly blind in the paper's sense. -/
theorem exists_factors (hY : ∀ i, Disjoint Y (G i)) (hG : Pairwise fun i i' => Disjoint (G i) (G i'))
    (hK : 2 * g ^ ((g + 1) * h) * (logCard G g 0 h + t + 1) ≤ K) :
    ∃ (host : (X → F2) → X → F2) (Zf : (X → F2) → (Fin h → Fin g) → Finset X),
      (∀ c, Pairwise (onFun Disjoint (Zf c))) ∧
      (∀ x (i : Fin h), ∀ d ∈ G i.castSucc, host x d = x d) ∧ (∀ c l, Zf c l ⊆ G (Fin.last h)) ∧
      (∀ c c', (∀ i : Fin h, ∀ d ∈ G i.castSucc, c d = c' d) → Zf c = Zf c') ∧
      ∀ {ι : Type} {La s : ℕ} (f : (X → F2) → ι → Key → Table X),
        (∀ c k, Forehead.HasForm (f c k) (Zf c) (Fin La → F2) s) →
        ∃ φ : Key → ι → (Fin La → F2) → (Y → F2) → (Fin h → Fin g) → Table X,
          (∀ y k n b l, φ y k n b l ∈ Bl Y) ∧ (∀ k n b l x, HasCirc (fun y => φ y k n b l x) s) ∧
          (∀ y k x, f (host x) k y x = ∑ n, ∏ l, φ y k n (fun c => x c) l x) ∧
          ∀ b : ∀ i : Fin h, Fin g → G i.castSucc → F2, (∀ i, Injective (b i)) → ∃ T, #T = t ∧ ∀ y k n b₀ l z z',
            (∀ (i : Fin h) (c : G i.castSucc), z c = b i (l i) c) →
            (∀ c ∉ Node.columns (G (Fin.last h)) col T, z c = z' c) → φ y k n b₀ l z = φ y k n b₀ l z' := by
  classical
  -- The windows are the unions of the columns that `exists_systems` assigns to the strings on the earlier sets.
  obtain ⟨cols, disj, common⟩ := exists_systems (N := fun i : Fin h => G i.castSucc → F2) (le_of_eq (by
    simp [logCard, ← pow_mul, prod_pow_eq_pow_sum, sum_filter, Fin.sum_univ_castSucc, mul_sum, mul_comm])) hK
  let host (x : X → F2) : X → F2 := fun c => if ∃ i : Fin h, c ∈ G i.castSucc then x c else 0
  have same {z z' : X → F2} (e : ∀ (i : Fin h) (c : G i.castSucc), z c = z' c) : host z = host z' := funext fun c => by
    by_cases hc : ∃ i : Fin h, c ∈ G i.castSucc
    · obtain ⟨i, hi⟩ := hc
      simp only [host, ite_eq_left (⟨i, hi⟩ : ∃ i : Fin h, c ∈ G i.castSucc)]
      exact e i ⟨c, hi⟩
    · simp only [host, ite_eq_right hc]
  refine ⟨host, fun x l => Node.columns (G (Fin.last h)) col (cols (fun _ c => x c) l), fun x l l' hl =>
    disjoint_filter.2 fun _ _ hc => disjoint_left.1 (disj _ hl) hc,
    fun x i d hd => ite_eq_left (⟨i, hd⟩ : ∃ i : Fin h, d ∈ G i.castSucc), fun _ _ => filter_subset _ _,
    fun c c' e => by
      have : (fun (i : Fin h) (d : G i.castSucc) => c d) = fun (i : Fin h) (d : G i.castSucc) => c' d :=
        funext₂ fun i d => e i d d.2
      simp only [this], fun {ι La s} f hf => ?_⟩
  -- Take the factors for the windows at the point, and write the string b on Y.
  choose ψ mem circ eq using fun k c => hf c k
  refine ⟨fun y k n b l z => ψ k (host z) n l y (updateFinset z Y b), fun y k n b l z z' e => ?_,
    fun k n b l x => (IsProj.apply _).comp_circ (circ ..), fun y k x => ?_, fun b hb => ?_⟩
  · have h₁ : host z = host z' := same fun i c => e c (disjoint_right.1 (hY _) c.2)
    have low : updateFinset z Y b = updateFinset z' Y b := funext fun c => dite_congr rfl (fun _ => rfl) (e c)
    simp only [h₁, low]
  · have : updateFinset x Y (fun c => x c) = x := by funext c; simp [updateFinset]
    rw [eq k (host x) y, Finset.sum_apply]
    simp only [Finset.prod_apply, this]
  -- At distinct copies, the same t columns lie in the window of every factor.
  obtain ⟨T, hT, sub⟩ := common b hb
  refine ⟨T, hT, fun y k n b₀ l z z' hz e => ?_⟩
  have h₁ : host z = host z' := same fun i c =>
    e c fun hc => disjoint_left.1 (hG (Fin.castSucc_ne_last i)) c.2 (filter_subset _ _ hc)
  have h₂ : (fun (i : Fin h) (c : G i.castSucc) => host z' c) = fun i => b i (l i) := funext₂ fun i c => by
    rw [← h₁, ← hz i c]
    simp only [host, ite_eq_left (⟨i, c.2⟩ : ∃ i : Fin h, c.1 ∈ G i.castSucc)]
  simp only [h₁]
  refine mem k _ n _ y _ _ fun c hc => ?_
  beta_reduce at hc
  rw [h₂] at hc
  simp only [updateFinset, e c fun hc' => hc (monotone_filter_right _ (fun _ _ hcT => sub l hcT) hc')]

omit [Fintype X]

/-- The indicator that `c` holds and that the point agrees with `b` on `Y ∩ S`. These multipliers put the products at
the cut `S`, and the condition `c` selects a row or a column of the array. -/
def agree (c : Prop) [Decidable c] (S : Finset X) (b : Y → F2) : Table X :=
  fun x => if c ∧ ∀ d : Y, d.1 ∈ S → x d = b d then 1 else 0

/-- The comparison reads only `Y ∩ S`. -/
theorem agree_mem_Bl (c : Prop) [Decidable c] {S W : Finset X} (b : Y → F2) (hW : ∀ d ∈ W, d ∈ Y → d ∉ S) :
    agree c S b ∈ Bl W := fun x x' e =>
  if_congr (and_congr_right fun _ => forall₂_congr fun d hd => by rw [e d fun hd' => hW d hd' d.2 hd]) rfl rfl

/-- Agreement on `Y` factors at every cut: one factor checks it inside the cut, and the other outside. -/
theorem agree_mul_agree (c c' : Prop) [Decidable c] [Decidable c'] (S : Finset X) (b : Y → F2) :
    agree c S b * agree c' (Y \ S) b = agree (c ∧ c') Y b := by
  funext x
  simp only [agree, Pi.mul_apply, ite_zero_mul_ite_zero, mul_one, @and_and_and_comm c, ← forall_and]
  exact if_congr (and_congr_right fun _ => forall_congr' fun d => by by_cases hd : d.1 ∈ S <;> simp [hd]) rfl rfl

end

/-- A form of Theorem 18.17, with bounds on circuits and with the coordinates in `D` set to zero. The array is given by
a sum of products `F c` for each position `Zf c` of the windows. Split each product by the value of the point on `Y`,
expand through all `h` levels, and note that the last stage is a leftover. -/
theorem exists_splitting_with_circuits {X Key A B : Type} [Fintype X] [DecidableEq X] [Bits Key] [Fintype A] [Fintype B]
    {g h La a t s : ℕ} (Y : Finset X) (G : Fin (h + 1) → Finset X) (K : Fin (h + 1) → ℕ) (col : ∀ i, X → Fin (K i))
    (D : Finset X) (S : Index g h → Finset X) (hg : 0 < g) (hY : ∀ i, Disjoint Y (G i))
    (hG : Pairwise fun i i' => Disjoint (G i) (G i')) (hAB : Fintype.card A * Fintype.card B ≤ 2 ^ a)
    (hK : ∀ i, 4 * g ^ ((g + 1) * h + 2) * (La + a + #Y + g * ∑ i' ∈ Iio i, #(G i') + g + t + 1) ≤ K i) :
    ∃ (host : (X → F2) → X → F2) (Zf : (X → F2) → (Fin h → Fin g) → Finset X),
      (∀ c, Pairwise (onFun Disjoint (Zf c))) ∧
      (∀ x (i : Fin h), ∀ d ∈ G i.castSucc, host x d = x d) ∧ (∀ c l, Zf c l ⊆ G (Fin.last h)) ∧
      (∀ c c', (∀ i : Fin h, ∀ d ∈ G i.castSucc, c d = c' d) → Zf c = Zf c') ∧
      ∀ F : (X → F2) → A → B → Key → Table X, (∀ c al be, Forehead.HasForm (F c al be) (Zf c) (Fin La → F2) s) →
        ∃ (P : Index g h → A → Key → Table X) (Q : Index g h → B → Key → Table X),
          (∀ j al y, P j al y ∈ Bl (D ∪ (Y \ S j))) ∧ (∀ j be y, Q j be y ∈ Bl (D ∪ (Y ∩ S j))) ∧
          (∀ j al, HasCirc (P j al) (2 ^ (Fintype.card X + K (Fin.last h)) * (g ^ h * (s + 1) + 3))) ∧
          (∀ j be, HasCirc (Q j be) (2 ^ (Fintype.card X + K (Fin.last h)) * (g ^ h * (s + 1) + 3))) ∧
          ∀ al be y,
            (fun x => F (host (zeroOn D x)) al be y (zeroOn D x)) + ∑ j, P j al y * Q j be y ∈ thin D G col t := by
  classical
  have : NeZero g := ⟨hg.ne'⟩
  have size (i : Fin (h + 1)) : 4 * g ^ ((g + 1) * h + 2) * (logCard G g (La + a + #Y) i + g + t + 1) ≤ K i := by
    have : (univ.filter fun i' : Fin (h + 1) => i'.1 < i) = Iio i := by ext; simp
    rw [logCard, this]
    exact hK i
  have last : 2 * g ^ ((g + 1) * h) * (logCard G g (La + a + #Y) h + t + 1) ≤ K (Fin.last h) :=
    le_trans (by gcongr <;> first | omega | simp) (size (Fin.last h))
  -- Choose the windows, and make the factors blind to Y.
  obtain ⟨host, Zf, disj, e₁, e₂, e₃, fac⟩ := exists_factors (Key := Key) (t := t) (col (Fin.last h)) hY hG
    (le_trans (by unfold logCard; gcongr; omega) last)
  refine ⟨host, Zf, disj, e₁, e₂, e₃, fun F hf => ?_⟩
  obtain ⟨φ, mem, circ, eq, top⟩ :=
    fac (ι := A × B) (La := La) (s := s) (fun c k => F c k.1 k.2) fun c k => hf c k.1 k.2
  obtain ⟨f, hf'⟩ : ∃ f : A → B → Key → Table X, f = fun al be y x => F (host x) al be y x := ⟨_, rfl⟩
  replace eq (y : Key) (k : A × B) (x) : f k.1 k.2 y x = ∑ n, ∏ l, φ y k n (fun c => x c) l x := hf' ▸ eq y k x
  suffices H : ∃ (P : Index g h → A → Key → Table X) (Q : Index g h → B → Key → Table X),
      (∀ j al y, P j al y ∈ Bl (D ∪ (Y \ S j))) ∧ (∀ j be y, Q j be y ∈ Bl (D ∪ (Y ∩ S j))) ∧
      (∀ j al, HasCirc (P j al) (2 ^ (Fintype.card X + K (Fin.last h)) * (g ^ h * (s + 1) + 3))) ∧
      (∀ j be, HasCirc (Q j be) (2 ^ (Fintype.card X + K (Fin.last h)) * (g ^ h * (s + 1) + 3))) ∧
      ∀ al be y, (fun x => f al be y (zeroOn D x)) + ∑ j, P j al y * Q j be y ∈ thin D G col t by
    rw [hf'] at H; exact H
  -- There is a term for each entry of the array, each product in it, and each string on Y.
  have hI : Fintype.card ((A × B) × (Fin La → F2) × (Y → F2)) ≤ 2 ^ (La + a + #Y) := by
    simp only [Fintype.card_prod, Fintype.card_pi, prod_const, ZMod.card, card_univ, Fintype.card_fin,
      Fintype.card_coe, pow_add]
    calc _ ≤ 2 ^ a * (2 ^ La * 2 ^ #Y) := by gcongr
      _ = _ := by ring
  -- Expand through all levels. The multipliers select the entry and check the string on the two sides of the cut.
  obtain ⟨st, P, Q, hP, hQ, main⟩ := exists_stage (t := t) col hY hG hI
    (fun i => le_trans (by gcongr <;> first | omega | simp) (size i.castSucc))
    (φ := fun y i₀ => φ y i₀.1 i₀.2.1 i₀.2.2) (fun _ _ => mem _ _ _ _) (fun _ => circ _ _ _)
    (p := fun j al i₀ => agree (i₀.1.1 = al) (S j) i₀.2.2) (q := fun j be i₀ => agree (i₀.1.2 = be) (Y \ S j) i₀.2.2)
    (U := fun j => Y \ S j) (V := fun j => Y ∩ S j) (fun _ => sdiff_subset) (fun _ => inter_subset_left)
    (fun _ _ _ => ⟨agree_mem_Bl _ _ fun _ hd _ => (mem_sdiff.1 hd).2,
      fun i => agree_mem_Bl _ _ fun _ hd hd' => absurd hd (disjoint_left.1 (hY i) hd')⟩)
    (fun _ _ _ => ⟨agree_mem_Bl _ _ fun _ hd _ => notMem_sdiff_of_mem_right (mem_inter.1 hd).2,
      fun i => agree_mem_Bl _ _ fun _ hd hd' => absurd hd (disjoint_left.1 (hY i) hd')⟩)
    (fun _ _ _ _ => agree_mul_agree ..) le_rfl
  -- Set the coordinates in D to zero, and bound the circuits for whole tables.
  have le : Fintype.card (X → F2) * (2 ^ logCard G g (La + a + #Y) h * (g ^ h * (s + 1) + 3)) ≤
      2 ^ (Fintype.card X + K (Fin.last h)) * (g ^ h * (s + 1) + 3) := by
    have : 0 < 2 * g ^ ((g + 1) * h) := by positivity
    rw [Fintype.card_fun, ZMod.card, pow_add, mul_assoc]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos ?_))
    exact le_trans (by omega) ((Nat.le_mul_of_pos_left _ this).trans last)
  refine ⟨fun j al y x => P j al y (zeroOn D x), fun j be y x => Q j be y (zeroOn D x),
    fun j al y => Bl.comp_zeroOn (hP.1 j al y) D, fun j be y => Bl.comp_zeroOn (hQ.1 j be y) D,
    fun j al => (HasCirc.pi_const fun _ => hP.2 ..).mono le, fun j be => (HasCirc.pi_const fun _ => hQ.2 ..).mono le,
    fun al be y => ?_⟩
  -- The terms add up to the given table, and the last stage is a leftover.
  have zero : ∑ i₀ : (A × B) × (Fin La → F2) × (Y → F2),
      agree (i₀.1.1 = al ∧ i₀.1.2 = be) Y i₀.2.2 * ∏ l, φ y i₀.1 i₀.2.1 i₀.2.2 l = f al be y := by
    funext x
    have (b : Y → F2) : (∀ d : Y, x d = b d) ↔ b = fun d : Y => x d := by simp [funext_iff, eq_comm]
    refine .trans ?_ (eq y (al, be) x).symm
    simp only [agree, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, coe_mem, true_imp_iff, this]
    simp [Fintype.sum_prod_type, ite_and]
  have rest := st.value_last_mem (col := col) (r := fun i₀ => agree (i₀.1.1 = al ∧ i₀.1.2 = be) Y i₀.2.2)
    (fun _ => agree_mem_Bl _ _ fun _ hd hd' => absurd hd (disjoint_left.1 (hY _) hd'))
    (φ := fun i₀ => φ y i₀.1 i₀.2.1 i₀.2.2) fun b hb => (top b hb).imp fun T hT => ⟨hT.1, fun _ => hT.2 _ _ _ _⟩
  have := add_mem (main al be y) rest
  rw [Stage.value_zero, zero, add_right_comm, add_add_cancel_right, filter_true_of_mem fun i _ => i.2,
    ← Fintype.sum_prod_type'] at this
  convert comp_zeroOn_mem_thin this D using 1
  funext x
  simp

end Pke.LocalGenerators.Nd
