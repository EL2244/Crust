import NearLinearGoldreich.Identity.Cylinders
import NearLinearGoldreich.Rounds.Splitting
import ThreeXors.Pads.Splitting.SplittingWithMovingWindows

/-! # Short sums of products split

This is Theorem 18.17 of Three XORs. Its formal version there, `nodeMv`, chooses the rule after the cuts. We need one rule
for all cuts, so we put the theorem together again from its two halves, `exists_factors` and `exists_stage`. -/
open scoped Classical

noncomputable section
namespace NearLinearGoldreich
open Finset Function Pke Pke.Keys Pke.BiasedNoise.Node
open Pke.Keys.Node (Index logCard card_index_le exists_stage)
open Pke.LocalGenerators.Nd (agree agree_mem_Bl agree_mul_agree exists_factors)

variable {X L : Type} [Fintype L]

/-- A product with one factor for each set of the rule D, and blind to that set. -/
def IsBlindProduct (D : L → (X → F2) → Finset X) (g : Table X) : Prop := ∃ φ : L → Table X, (∀ l, Free (D l) (φ l)) ∧ g = ∏ l, φ l

/-- On h + 1 partitioned sets there is a rule with g^h sets for which short sums of blind products split. -/
theorem exists_splitting_rule [Fintype X] [DecidableEq X] [Nonempty L] {g h Λ a : ℕ} (Y R : Finset X) (G : Fin (h + 1) → Partitioned X)
    (hg : 0 < g) (few : Fintype.card L ≤ g ^ h) (hY : ∀ i, Disjoint Y (G i).set) (hG : Pairwise fun i j => Disjoint (G i).set (G j).set)
    (hR : ∀ d, d ∈ R ↔ ∃ i : Fin h, d ∈ (G i.castSucc).set)
    (many : ∀ i, 4 * g ^ ((g + 1) * h + 2) * (Λ + a + #Y + g * ∑ j ∈ Iio i, #(G j).set + g + 2) ≤ (G i).columns) :
    ∃ D : L → (X → F2) → Finset X, IsRule R (G (Fin.last h)).set D ∧ ∀ (A B : Type) [Fintype A] [Fintype B] (F : A → B → Table X),
      Fintype.card A * Fintype.card B ≤ 2 ^ a → (∀ α β, SumOf (IsBlindProduct D) (2 ^ Λ) (F α β)) →
      Splits Y (⨆ i, Thin (G i)) (h * 2 ^ g) F := by
  classical
  have : NeZero g := ⟨hg.ne'⟩
  obtain ⟨e⟩ : Nonempty (L ↪ (Fin h → Fin g)) := Embedding.nonempty_of_card_le (by simpa using few)
  have size (i : Fin (h + 1)) :
      4 * g ^ ((g + 1) * h + 2) * (logCard (fun i => (G i).set) g (Λ + a + #Y) i + g + 1 + 1) ≤ (G i).columns := by
    have : (univ.filter fun j : Fin (h + 1) => j.1 < i) = Iio i := by ext; simp
    rw [logCard, this]
    exact many i
  have last : 2 * g ^ ((g + 1) * h) * (logCard (fun i => (G i).set) g (Λ + a + #Y) h + 1 + 1) ≤ (G (Fin.last h)).columns :=
    le_trans (by gcongr <;> first | omega | simp) (size (Fin.last h))
  -- The rule.
  obtain ⟨host, Z, disjoint, hosts, subset, reads, factors⟩ := exists_factors (Key := Unit) (t := 1) (g := g)
    (G := fun i => (G i).set) (G (Fin.last h)).column hY hG (le_trans (by unfold logCard; gcongr; omega) last)
  refine ⟨fun l x => Z x (e l), ⟨fun l x x' same => congrFun (reads x x' fun i d hd => same d ((hR d).2 ⟨i, hd⟩)) _,
    fun l x => subset _ _, fun x l l' ne => disjoint x (e.injective.ne ne)⟩, fun A B _ _ F entries sums => ?_⟩
  -- Its sets stand still once the coordinates in R are fixed.
  have form (c : X → F2) (k : A × B) : Forehead.HasForm (fun (_ : Unit) x => F k.1 k.2 (R.piecewise c x)) (Z c) (Fin Λ → F2)
      (Fintype.card Unit * (len Unit + 2 * len (Table X))) := by
    obtain ⟨J, _, t, short, blind, eq⟩ := sums k.1 k.2
    choose φ free prod using blind
    refine Forehead.HasForm.extend e (Forehead.HasForm.pad (I := J) ⟨fun j l _ x => φ j l (R.piecewise c x),
      fun j l _ x x' same => free j l _ _ fun d hd => ?_, fun j l => HasCirc.table _,
      fun _ => funext fun x => by simp only [eq, prod, Finset.sum_apply, Finset.prod_apply]⟩ (by simpa using short))
    by_cases inR : d ∈ R
    · simp only [piecewise_eq_of_mem _ _ _ inR]
    · simp only [piecewise_eq_of_notMem _ _ _ inR]
      have : Z (R.piecewise c x) = Z c := reads _ _ fun i d hd => piecewise_eq_of_mem _ _ _ ((hR d).2 ⟨i, hd⟩)
      exact same d fun hz => hd (by beta_reduce; rwa [this])
  obtain ⟨φ, mem, circ, eq, top⟩ := factors (ι := A × B) _ form
  have own (x : X → F2) : R.piecewise (host x) x = x := funext fun d => by
    by_cases inR : d ∈ R
    · obtain ⟨i, hi⟩ := (hR d).1 inR
      rw [piecewise_eq_of_mem _ _ _ inR, hosts _ i d hi]
    · rw [piecewise_eq_of_notMem _ _ _ inR]
  simp only [own] at eq
  -- The products at given cuts.
  refine (Splits.of_fintype (J := Index g h) fun S => ?_).mono (thin_le_iSup_thin G) (card_index_le g h)
  have count : Fintype.card ((A × B) × (Fin Λ → F2) × (Y → F2)) ≤ 2 ^ (Λ + a + #Y) := by
    simp only [Fintype.card_prod, Fintype.card_pi, prod_const, ZMod.card, card_univ, Fintype.card_fin, Fintype.card_coe, pow_add]
    calc _ ≤ 2 ^ a * (2 ^ Λ * 2 ^ #Y) := by gcongr
      _ = _ := by ring
  obtain ⟨st, P, Q, hP, hQ, main⟩ := exists_stage (t := 1) (G := fun i => (G i).set) (fun i => (G i).column) hY hG count
    (fun i => le_trans (by gcongr <;> first | omega | simp) (size i.castSucc))
    (φ := fun y i₀ => φ y i₀.1 i₀.2.1 i₀.2.2) (fun _ _ => mem _ _ _ _) (fun _ => circ _ _ _)
    (p := fun j α i₀ => agree (i₀.1.1 = α) (S j) i₀.2.2) (q := fun j β i₀ => agree (i₀.1.2 = β) (Y \ S j) i₀.2.2)
    (U := fun j => Y \ S j) (V := fun j => Y ∩ S j) (fun _ => sdiff_subset) (fun _ => inter_subset_left)
    (fun _ _ _ => ⟨agree_mem_Bl _ _ fun _ hd _ => (mem_sdiff.1 hd).2,
      fun i => agree_mem_Bl _ _ fun _ hd hd' => absurd hd (disjoint_left.1 (hY i) hd')⟩)
    (fun _ _ _ => ⟨agree_mem_Bl _ _ fun _ hd _ => notMem_sdiff_of_mem_right (mem_inter.1 hd).2,
      fun i => agree_mem_Bl _ _ fun _ hd hd' => absurd hd (disjoint_left.1 (hY i) hd')⟩)
    (fun _ _ _ _ => agree_mul_agree ..) le_rfl
  refine ⟨fun j α => P j α (), fun j β => Q j β (), fun j α => hP.1 j α (), fun j β => hQ.1 j β (), fun α β => ?_⟩
  have start : ∑ i₀ : (A × B) × (Fin Λ → F2) × (Y → F2),
      agree (i₀.1.1 = α ∧ i₀.1.2 = β) Y i₀.2.2 * ∏ l, φ () i₀.1 i₀.2.1 i₀.2.2 l = F α β := by
    funext x
    have (b : Y → F2) : (∀ d : Y, x d = b d) ↔ b = fun d : Y => x d := by simp [funext_iff, eq_comm]
    refine .trans ?_ (eq () (α, β) x).symm
    simp only [agree, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, coe_mem, true_imp_iff, this]
    simp [Fintype.sum_prod_type, ite_and]
  have rest := st.value_last_mem (col := fun i => (G i).column) (r := fun i₀ => agree (i₀.1.1 = α ∧ i₀.1.2 = β) Y i₀.2.2)
    (fun _ => agree_mem_Bl _ _ fun _ hd hd' => absurd hd (disjoint_left.1 (hY _) hd'))
    (φ := fun i₀ => φ () i₀.1 i₀.2.1 i₀.2.2) fun b hb => (top b hb).imp fun T hT => ⟨hT.1, fun _ => hT.2 _ _ _ _⟩
  have := add_mem (main α β ()) rest
  rwa [Keys.Node.Stage.value_zero, start, add_right_comm, LinearBits.add_add_cancel_right, filter_true_of_mem fun i _ => i.2,
    ← Fintype.sum_prod_type'] at this

end NearLinearGoldreich
