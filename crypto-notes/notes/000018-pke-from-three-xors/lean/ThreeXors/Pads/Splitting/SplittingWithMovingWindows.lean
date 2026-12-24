import ThreeXors.Pads.Splitting.CombiningMovingWindows
import ThreeXors.Pads.Splitting.ExtraSummandsAndPlayers
import ThreeXors.Pads.Splitting.SplittingWithExplicitWindows
import Foundations.Bits.DegreeSmul
import Foundations.Math.Growth
import Foundations.Notions.EveryLength
import Foundations.Prob.Independent
import Foundations.Prob.MapsIn
import Foundations.Program.Closure

/-! # Splitting in terms of rules

Theorem 18.17 for windows that move with the point, without circuits (`nodeMv`), and the closure properties of the space
of leftovers from the start of Section 18.4. -/

open scoped Classical

noncomputable section
namespace Pke.LocalGenerators
open Finset Function Pke.Keys Pke.BiasedNoise.Node

namespace Nd
variable {X : Type} [Fintype X] [DecidableEq X]

/-- A form of Theorem 18.17. There is a rule with any number of windows up to `g ^ h`, such that every array of sums of
at most `2 ^ La` products of tables blind to these windows splits over `Y` at the cuts `S`, modulo leftovers. The
coordinates in `D` are set to zero throughout. -/
theorem nodeMv {A B Pl : Type} [Fintype A] [Fintype B] [Fintype Pl] [Nonempty Pl] {g h La a t : ℕ}
    (Y R : Finset X) (G : Fin (h + 1) → Finset X) (K : Fin (h + 1) → ℕ) (col : ∀ i, X → Fin (K i))
    (D : Finset X) (S : Keys.Node.Index g h → Finset X) (hg : 0 < g) (hY : ∀ i, Disjoint Y (G i))
    (hG : Pairwise fun i i' => Disjoint (G i) (G i')) (hAB : Fintype.card A * Fintype.card B ≤ 2 ^ a)
    (hK : ∀ i, 4 * g ^ ((g + 1) * h + 2) * (La + a + #Y + g * ∑ i' ∈ Iio i, #(G i') + g + t + 1) ≤ K i)
    (hR : ∀ d, d ∈ R ↔ ∃ i : Fin h, d ∈ G i.castSucc) (hPl : Fintype.card Pl ≤ g ^ h) :
    ∃ Z : Pl → (X → F2) → Finset X, IsRule R (G (Fin.last h)) Z ∧
      ∀ (I : Type) [Fintype I], Fintype.card I ≤ 2 ^ La →
      ∀ φ : A → B → I → Pl → Table X, (∀ al be ι l, Free (Z l) (φ al be ι l)) →
        ∃ (P : Keys.Node.Index g h → A → Table X) (Q : Keys.Node.Index g h → B → Table X),
          (∀ j al, P j al ∈ Bl (D ∪ (Y \ S j))) ∧ (∀ j be, Q j be ∈ Bl (D ∪ (Y ∩ S j))) ∧
          ∀ al be,
            (fun x => (∑ ι, ∏ l, φ al be ι l) (zeroOn D x)) + ∑ j, P j al * Q j be ∈ Keys.Node.thin D G col t := by
  classical
  -- Keep as many of the g ^ h windows as there are factors.
  obtain ⟨e⟩ : Nonempty (Pl ↪ (Fin h → Fin g)) := Function.Embedding.nonempty_of_card_le (by simpa using hPl)
  obtain ⟨host, Zf, disj, e₁, e₂, e₃, fac⟩ := exists_splitting_with_circuits (Key := Unit) (La := La) (t := t)
    (s := Fintype.card Unit * (len Unit + 2 * len (Table X))) Y G K col D S hg hY hG hAB hK
  refine ⟨fun l x => Zf x (e l), ⟨fun l x x' ex => ?_, fun l x => e₂ _ _, fun x l l' ne => disj x (e.injective.ne ne)⟩,
    fun I _ hI φ hφ => ?_⟩
  · exact congrFun (e₃ x x' fun i d hd => ex d ((hR d).2 ⟨i, hd⟩)) _
  -- With the coordinates in R fixed to those of c, the moving windows stand still.
  obtain ⟨P, Q, hP, hQ, -, -, rest⟩ :=
      fac (fun c al be _ => ∑ ι, ∏ l, fun x => φ al be ι l (R.piecewise c x)) fun c al be => by
    refine Forehead.HasForm.extend e (Forehead.HasForm.pad (I := I) ?_ (by simpa using hI))
    refine ⟨fun ι l _ x => φ al be ι l (R.piecewise c x), fun ι l _ x x' ex => hφ al be ι l _ _ fun d hd => ?_,
      fun ι l => HasCirc.table _, fun _ => rfl⟩
    by_cases hd' : d ∈ R
    · simp only [piecewise_eq_of_mem _ _ _ hd']
    · simp only [piecewise_eq_of_notMem _ _ _ hd']
      refine ex d fun hz => hd ?_
      have : Zf (R.piecewise c x) = Zf c := e₃ _ _ fun i d hd => piecewise_eq_of_mem _ _ _ ((hR d).2 ⟨i, hd⟩)
      beta_reduce
      rwa [this]
  -- Fixing them to the point's own coordinates changes nothing.
  refine ⟨fun j al => P j al (), fun j be => Q j be (), fun j al => hP j al (), fun j be => hQ j be (), fun al be => ?_⟩
  convert rest al be () using 2
  funext x
  have : R.piecewise (host (zeroOn D x)) (zeroOn D x) = zeroOn D x := funext fun d => by
    by_cases hd : d ∈ R
    · obtain ⟨i, hi⟩ := (hR d).1 hd
      rw [piecewise_eq_of_mem _ _ _ hd, e₁ _ i d hi]
    · rw [piecewise_eq_of_notMem _ _ _ hd]
  simp only [Finset.sum_apply, Finset.prod_apply, this]

omit [Fintype X] in
/-- A leftover for some of the partitioned sets is a leftover for the whole family. -/
theorem thin_le {ι ι' : Type} {K : ι → ℕ} (D : Finset X) (G : ι → Finset X) (col : ∀ i, X → Fin (K i)) (t : ℕ)
    (e : ι' → ι) :
    Keys.Node.thin (K := fun i => K (e i)) D (fun i => G (e i)) (fun i => col (e i)) t ≤ Keys.Node.thin D G col t :=
  iSup_le fun i =>
    le_iSup (fun i => ⨆ (T : Finset (Fin (K i))) (_ : #T = t), Bl (D ∪ Keys.Node.columns (G i) (col i) T)) (e i)

omit [Fintype X] in
/-- Leftovers may be multiplied by a table that is blind to the whole partitioned set. -/
theorem mul_mem_thin {c t : ℕ} {P : Finset X} {col : X → Fin c} {f w : Table X} (hf : f ∈ Bl P)
    (hw : w ∈ Keys.Node.thin ∅ (fun _ : Unit => P) (fun _ => col) t) :
    f * w ∈ Keys.Node.thin ∅ (fun _ : Unit => P) (fun _ => col) t := by
  have : Keys.Node.thin ∅ (fun _ : Unit => P) (fun _ => col) t ≤
      (Keys.Node.thin ∅ (fun _ : Unit => P) (fun _ => col) t).comap (LinearMap.mulLeft F2 f) :=
    iSup_le fun i => iSup₂_le fun T hT w hw => Keys.Node.mem_thin i hT
      (Bl.mul (Bl.mono hf (filter_subset _ _)) (by rwa [empty_union] at hw))
  exact this hw

omit [Fintype X] in
/-- Leftovers, one for each string on a set `R` outside the partitioned set, glue to a leftover. -/
theorem glue_mem_thin {c t : ℕ} {R P : Finset X} {col : X → Fin c} (h : Disjoint R P) {W : (R → F2) → Table X}
    (hW : ∀ w, W w ∈ Keys.Node.thin ∅ (fun _ : Unit => P) (fun _ => col) t) :
    (fun x => W (R.restrict x) x) ∈ Keys.Node.thin ∅ (fun _ : Unit => P) (fun _ => col) t := by
  have : (fun x => W (R.restrict x) x) = ∑ w, (fun x => if R.restrict x = w then 1 else 0 : Table X) * W w := by
    funext x
    simp
  rw [this]
  exact sum_mem fun w _ => mul_mem_thin (fun x x' e => by rw [restrict_eq_of_disjoint h e]) (hW w)

/-- Passing to a subsequence of the segments does not increase the number of coordinates below a segment. -/
theorem sum_Iio_le {m m' : ℕ} (e : Fin m → Fin m') (he : StrictMono e) (f : Fin m' → ℕ) (i : Fin m) :
    ∑ i' ∈ Iio i, f (e i') ≤ ∑ i' ∈ Iio (e i), f i' := by
  rw [← sum_image (g := e) (f := f) fun _ _ _ _ h => he.injective h]
  refine sum_le_sum_of_subset fun j hj => ?_
  obtain ⟨i', hi, rfl⟩ := mem_image.1 hj
  exact mem_Iio.2 (he (mem_Iio.1 hi))

end Nd

end Pke.LocalGenerators
