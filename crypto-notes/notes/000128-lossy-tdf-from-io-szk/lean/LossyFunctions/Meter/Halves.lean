import LossyFunctions.Meter.Layers
import LossyFunctions.Sorting.Scrambled
import LossyFunctions.Counts.Close

/-!
# Telling the two extremes apart

The test shows the attacker the two halves of a table side by side, and then two copies of the first half, each repeated
in many rows. If the table is one-to-one, these are the two modes of the claw-free function under other names. If it has
few values, the second half can be sorted into the first, with a correction of the count for each value in each row.
-/

noncomputable section
namespace LossyFunctions.Meter
open Complexity Cryptography Filter Function Regime

/-- The circuits Disj and Same: the input, with or without the bit that says which half it is in. -/
def modeTable {n : ℕ} (N : ℕ) (disjoint : Bool) (x : Bool × Str n) : Str N :=
  fit N (Fin.cons (if disjoint && x.1 then 1 else 0) x.2 : Str (n + 1))

/-- The paper's P̂ and Q̂: both halves of `L`, or the first half twice, in every row. The map `write` turns a row and a
value into a string. -/
def sideBySide {n ℓ v N : ℕ} {Y : Type} (write : Str ℓ × Y → Str N) (both : Bool) (L : Bool × Str v → Y)
    (x : Bool × Str n) : Str N :=
  write ((cut ℓ v x.2).1, L (both && x.1, (cut ℓ v x.2).2))

variable [Regime] [Attackers] [HasGenerator] {u ℓ v s : Scale} {n N : Index → ℕ} {Y : Index → Type} [∀ i, Bits (Y i)]
  [∀ i, Data (Y i)] {F : ∀ i, (Bool × Str (n i) → Str (N i)) → ℝ}

/-- **The first layer** (Lemma 9.3). -/
theorem exists_test (hF : Observer s F) (swaps : BlindToSwapsInHalves s F) (names : BlindToNames s F)
    (uℓ : u ≪ ℓ) (ℓv : ℓ ≤ v)
    (vs : v ≤ s) (hN : Poly s N) (rows : ∀* i, n i = ℓ i + v i) (room : ∀* i, n i + 1 ≤ N i ∧ ℓ i + len (Y i) ≤ N i) :
    ∃ Φ : ∀ i, (Bool × Str (v i) → Y i) → ℝ,
      IsTest u ℓ v s (fun i => F i (modeTable (N i) true) - F i (modeTable (N i) false)) Φ := by
  classical
  have hn : Poly s n := .of_le (g := fun i => ℓ i + v i) (by small) (rows.mono fun _ h => h.le)
  have hY : Short s Y := ⟨hN.of_le (room.mono fun _ _ => by omega)⟩
  obtain ⟨write, hwrite, injective⟩ := Short.exists_string (X := fun i => Str (ℓ i) × Y i) (by small) hN
  replace injective := room.mono fun i h => injective i (by simpa using h.2)
  refine ⟨fun i L => F i (sideBySide (write i) true L) - F i (sideBySide (write i) false L),
    ?observer, ?names, ?one_to_one, ?few⟩
  case observer =>
    intro K _ _ L hL
    have each (both) := hF (fun i k => sideBySide (write i) both (L i k)) (by small)
    exact (each true).sub (each false)
  case names =>
    intro L L' hL hL' same
    have each (both) := names (fun i => sideBySide (write i) both (L i))
      (fun i => sideBySide (write i) both (L' i)) (by small) (by small)
      ((injective.and same).mono fun i h x x' => by simp only [sideBySide, h.1.eq_iff, Prod.mk.injEq, h.2 _ _])
    exact (each true).sub (each false)
  case one_to_one =>
    intro L hL one_to_one
    have each (both) := names (fun i => sideBySide (write i) both (L i)) (fun i => modeTable (N i) both)
      (by small) (by small) (by
      filter_upwards [injective, one_to_one, rows, room] with i injective one_to_one rows room x x'
      have bit : ∀ a b : Bool, (if a then 1 else 0 : F2) = (if b then 1 else 0) ↔ a = b := by decide
      rw [sideBySide, sideBySide, injective.eq_iff, Prod.mk.injEq, one_to_one.eq_iff, Prod.mk.injEq,
        modeTable, modeTable, (fit_injective room.1).eq_iff, Fin.cons_inj, bit,
        ← (cut_bijective rows).1.eq_iff (a := x.2), Prod.ext_iff]
      exact and_left_comm)
    exact ((each true).sub (each false)).mono (by small)
  case few =>
    rintro L t hL ⟨S, few, mem⟩ ℓt tv similar
    let half (b : Bool) (i) (x : Str (ℓ i) × Str (v i)) := write i (x.1, L i (b, x.2))
    have hhalf (b) : Small s (half b) := by dsimp only [half]; small
    have hcut : Small s fun i (x : Str (n i)) => cut (ℓ i) (v i) x := by small
    refine (near_of_close_rows
      (F := fun i g => F i fun x => if x.1 = true then g (cut _ _ x.2) else half false i (cut _ _ x.2))
      (fun g _ => hF _ (by dsimp only [half]; small))
      ((swaps.half true ((hhalf false).comp hcut)).recode hcut (.id (by small)) (rows.mono fun _ => cut_bijective))
      uℓ ℓt (tv.le.trans vs) (Scale.le_def.1 tv.le) (hhalf true) (hhalf false) few ?_).of_sub_eq
      (.of_forall fun i => ?_)
    · filter_upwards [injective, mem, similar] with i injective mem similar z
      have absent (b y) (h : ∀ x, write i (z, L i (b, x)) ≠ y) : (law fun x => half b i (z, x)).mass y = 0 :=
        Law.pr_eq_zero (unif _) h
      refine ⟨fun y => ?_, (S i).image fun y => write i (z, y), Finset.card_image_le, fun y out => ?_⟩
      · by_cases occurs : ∃ y', write i (z, y') = y
        · obtain ⟨y, rfl⟩ := occurs
          simpa [half, Law.mass_def, injective.eq_iff] using similar y
        · simp [absent _ y fun _ e => occurs ⟨_, e⟩]
      · simp only [absent _ y fun _ e => out (Finset.mem_image.2 ⟨_, mem _, e⟩)]
    · rw [sub_zero]
      congr 2 <;> funext ⟨b, x⟩ <;> cases b <;> rfl

end LossyFunctions.Meter
