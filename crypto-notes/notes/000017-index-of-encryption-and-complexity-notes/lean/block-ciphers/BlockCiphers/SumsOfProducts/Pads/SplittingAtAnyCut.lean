import ThreeXors.Pads.Splitting.IteratedExpansion
import ThreeXors.Pads.Splitting.ProductsOfComputedFactors

/-! Suppose that each table of an array is, for any disjoint windows, a short sum of products of factors blind to
them (`Forehead.HasForm`). Then each is a thin remainder plus products P_j Q_j at prescribed cuts (`nodeStatement`).
The factors have small circuits, with P_j shared along the array's rows and Q_j along its columns. -/

open scoped Classical

section
noncomputable section

namespace Pke.Keys.Node

open Finset

variable {X : Type}

/-- Statement of the decomposition `f = W + ∑ P_j Q_j` for arrays of tables, with rows indexed by `A` and columns
by `B`. -/
def NodeStatement : Prop :=
  ∀ {X Key A B : Type} [Fintype X] [DecidableEq X] [Bits Key] [Fintype A] [Fintype B] {g h La a t s : ℕ}
    (Y : Finset X) (G : Fin (h + 1) → Finset X) (K : Fin (h + 1) → ℕ) (col : ∀ i, X → Fin (K i))
    (f : A → B → Key → Table X) (D : Finset X) (S : Index g h → Finset X),
    0 < g → (∀ i, Disjoint Y (G i)) → (Pairwise fun i i' => Disjoint (G i) (G i')) →
    Fintype.card A * Fintype.card B ≤ 2 ^ a →
    (∀ i, 4 * g ^ ((g + 1) * h + 2) * (La + a + #Y + g * ∑ i' ∈ Iio i, #(G i') + g + t + 1) ≤ K i) →
    (∀ al be (Z : (Fin h → Fin g) → Finset X), Pairwise (Function.onFun Disjoint Z) →
      Forehead.HasForm (f al be) Z (Fin La → F2) s) →
    ∃ (P : Index g h → A → Key → Table X) (Q : Index g h → B → Key → Table X),
      (∀ j al y, P j al y ∈ Bl (D ∪ (Y \ S j))) ∧ (∀ j be y, Q j be y ∈ Bl (D ∪ (Y ∩ S j))) ∧
      (∀ j al, HasCirc (P j al) (2 ^ (Fintype.card X + K (Fin.last h)) * (g ^ h * (s + 1) + 3))) ∧
      (∀ j be, HasCirc (Q j be) (2 ^ (Fintype.card X + K (Fin.last h)) * (g ^ h * (s + 1) + 3))) ∧
      ∀ al be y, (fun x => f al be y (zeroOn D x)) + ∑ j, P j al y * Q j be y ∈ thin D G col t

end Pke.Keys.Node
end
end

noncomputable section

namespace Pke.Keys.Node

open Finset Function

variable {X Key : Type} [Fintype X] [DecidableEq X] [Bits Key] {g h La t s : ℕ} [NeZero g] {Y : Finset X}
  {G : Fin (h + 1) → Finset X} {K : ℕ} (col : X → Fin K)

/-- The forehead form of `f`, where the coordinates in the other sets select the sets of columns of the last set. -/
theorem exists_factors (hY : ∀ i, Disjoint Y (G i)) (hG : Pairwise fun i i' => Disjoint (G i) (G i'))
    (hK : 2 * g ^ ((g + 1) * h) * (logCard G g 0 h + t + 1) ≤ K) {ι : Type} {f : ι → Key → Table X}
    (hf : ∀ k (Z : (Fin h → Fin g) → Finset X), Pairwise (onFun Disjoint Z) →
      Forehead.HasForm (f k) Z (Fin La → F2) s) :
    ∃ φ : Key → ι → (Fin La → F2) → (Y → F2) → (Fin h → Fin g) → Table X,
      (∀ y k n b l, φ y k n b l ∈ Bl Y) ∧ (∀ k n b l x, HasCirc (fun y => φ y k n b l x) s) ∧
      (∀ y k x, f k y x = ∑ n, ∏ l, φ y k n (fun c => x c) l x) ∧
      ∀ b : ∀ i : Fin h, Fin g → G i.castSucc → F2, (∀ i, Injective (b i)) → ∃ T, #T = t ∧ ∀ y k n b₀ l z z',
        (∀ (i : Fin h) (c : G i.castSucc), z c = b i (l i) c) →
        (∀ c ∉ columns (G (Fin.last h)) col T, z c = z' c) → φ y k n b₀ l z = φ y k n b₀ l z' := by
  obtain ⟨cols, disj, common⟩ := exists_systems (N := fun i : Fin h => G i.castSucc → F2) (le_of_eq (by
    simp [logCard, ← pow_mul, prod_pow_eq_pow_sum, sum_filter, Fin.sum_univ_castSucc, mul_sum, mul_comm])) hK
  choose ψ mem circ eq using fun k b => hf k (fun l => columns (G (Fin.last h)) col (cols b l))
    fun l l' hl => disjoint_filter.2 fun _ _ hc => disjoint_left.1 (disj b hl) hc
  refine ⟨fun y k n b l z => ψ k (fun _ c => z c) n l y (updateFinset z Y b),
    fun y k n b l z z' e => ?_,
    fun k n b l x => (IsProj.apply _).comp_circ (circ ..), fun y k x => ?_, fun b hb => ?_⟩
  · have host : (fun (i : Fin h) (c : G i.castSucc) => z c) = fun (i : Fin h) (c : G i.castSucc) => z' c :=
      funext₂ fun i c => e c (disjoint_right.1 (hY _) c.2)
    have low : updateFinset z Y b = updateFinset z' Y b := funext fun c => dite_congr rfl (fun _ => rfl) (e c)
    simp only [host, low]
  · have : updateFinset x Y (fun c => x c) = x := by funext c; simp [updateFinset]
    rw [eq k (fun _ c => x c) y, Finset.sum_apply]
    simp only [Finset.prod_apply, this]
  obtain ⟨T, hT, sub⟩ := common b hb
  refine ⟨T, hT, fun y k n b₀ l z z' hz e => ?_⟩
  have host : (fun (i : Fin h) (c : G i.castSucc) => z c) = fun i => b i (l i) := funext₂ hz
  have host' : (fun (i : Fin h) (c : G i.castSucc) => z' c) = fun i => b i (l i) := funext₂ fun i c =>
    (e c fun hc => disjoint_left.1 (hG (Fin.castSucc_ne_last i)) c.2 (filter_subset _ _ hc)).symm.trans (hz i c)
  simp only [host, host']
  refine mem k _ n _ y _ _ fun c hc => ?_
  simp only [updateFinset, e c fun hc' => hc (monotone_filter_right _ (fun _ _ hcT => sub l hcT) hc')]

omit [Fintype X]

/-- The indicator of the event that the condition `c` holds and `x` equals `b` on `Y ∩ S`. -/
def agree (c : Prop) [Decidable c] (S : Finset X) (b : Y → F2) : Table X :=
  fun x => if c ∧ ∀ d : Y, d.1 ∈ S → x d = b d then 1 else 0

theorem agree_mem_Bl (c : Prop) [Decidable c] {S W : Finset X} (b : Y → F2) (hW : ∀ d ∈ W, d ∈ Y → d ∉ S) :
    agree c S b ∈ Bl W := fun x x' e =>
  if_congr (and_congr_right fun _ => forall₂_congr fun d hd => by rw [e d fun hd' => hW d hd' d.2 hd]) rfl rfl

theorem agree_mul_agree (c c' : Prop) [Decidable c] [Decidable c'] (S : Finset X) (b : Y → F2) :
    agree c S b * agree c' (Y \ S) b = agree (c ∧ c') Y b := by
  funext x
  simp only [agree, Pi.mul_apply, ite_zero_mul_ite_zero, mul_one, @and_and_and_comm c, ← forall_and]
  exact if_congr (and_congr_right fun _ => forall_congr' fun d => by by_cases hd : d.1 ∈ S <;> simp [hd]) rfl rfl

theorem nodeStatement : NodeStatement := by
  intro X Key A B _ _ _ _ _ g h La a t s Y G K col f D S hg hY hG hAB hK hf
  classical
  have : NeZero g := ⟨hg.ne'⟩
  have size (i : Fin (h + 1)) : 4 * g ^ ((g + 1) * h + 2) * (logCard G g (La + a + #Y) i + g + t + 1) ≤ K i := by
    have : (univ.filter fun i' : Fin (h + 1) => i'.1 < i) = Iio i := by ext; simp
    rw [logCard, this]
    exact hK i
  have last : 2 * g ^ ((g + 1) * h) * (logCard G g (La + a + #Y) h + t + 1) ≤ K (Fin.last h) :=
    le_trans (by gcongr <;> first | omega | simp) (size (Fin.last h))
  obtain ⟨φ, mem, circ, eq, top⟩ := exists_factors (col (Fin.last h)) hY hG
    (le_trans (by unfold logCard; gcongr; omega) last) (f := uncurry f) fun k => hf k.1 k.2
  have hI : Fintype.card ((A × B) × (Fin La → F2) × (Y → F2)) ≤ 2 ^ (La + a + #Y) := by
    simp only [Fintype.card_prod, Fintype.card_pi, prod_const, ZMod.card, card_univ, Fintype.card_fin,
      Fintype.card_coe, pow_add]
    calc _ ≤ 2 ^ a * (2 ^ La * 2 ^ #Y) := by gcongr
      _ = _ := by ring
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
  have le : Fintype.card (X → F2) * (2 ^ logCard G g (La + a + #Y) h * (g ^ h * (s + 1) + 3)) ≤
      2 ^ (Fintype.card X + K (Fin.last h)) * (g ^ h * (s + 1) + 3) := by
    have : 0 < 2 * g ^ ((g + 1) * h) := by positivity
    rw [Fintype.card_fun, ZMod.card, pow_add, mul_assoc]
    gcongr
    · exact le_trans (by omega) ((Nat.le_mul_of_pos_left _ this).trans last)
  refine ⟨fun j al y x => P j al y (zeroOn D x), fun j be y x => Q j be y (zeroOn D x),
    fun j al y => Bl.comp_zeroOn (hP.1 j al y) D, fun j be y => Bl.comp_zeroOn (hQ.1 j be y) D,
    fun j al => (HasCirc.pi_const fun _ => hP.2 ..).mono le, fun j be => (HasCirc.pi_const fun _ => hQ.2 ..).mono le,
    fun al be y => ?_⟩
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

end Pke.Keys.Node
