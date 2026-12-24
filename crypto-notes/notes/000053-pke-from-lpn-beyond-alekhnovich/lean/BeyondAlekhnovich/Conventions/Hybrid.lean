import BeyondAlekhnovich.Conventions.Pseudorandom
import BeyondAlekhnovich.Conventions.HybridStep

/-!
# Many samples, with cross terms

One hybrid argument serves for the packing of errors, for the gates of a garbled circuit, and for plain repetition. Take
many independent samples, each pseudorandom, and give each a level. To each sample add *any* function of the coins of
samples of higher levels. The result is still pseudorandom, because the samples can be replaced by uniform ones from the
lowest level upward: when its turn comes, a sample's coins are no longer visible anywhere else.
-/

noncomputable section
namespace BeyondAlekhnovich
open Complexity Cryptography Filter Shared

variable {ι A : ℕ → Type} [∀ n, Fintype (ι n)] [PolyCard ι]
  {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module F2 (X n)] [∀ n, Bits (X n)] [hX : PolySpace X]
  {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Module F2 (Y n)] [∀ n, Bits (Y n)] [hY : PolySpace Y]
  {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module F2 (V n)] [∀ n, Bits (V n)] [∀ n, Finite (V n)] [hV : PolySpace V]

omit [∀ n, Module F2 (X n)] in
theorem LooksUniformGiven.map_public {μ : ∀ n, Law (X n × V n)} (h : LooksUniformGiven μ) (f : ∀ n, X n → Y n)
    (hf : ∀ n, IsAffine (f n)) : LooksUniformGiven fun n => (μ n).map fun x => (f n x.1, x.2) :=
  have := hY.linear
  (h.transform f (fun _ _ => 0) (fun _ => .id) (fun n => degLE_of_affine (hf n)) (fun _ => .const 0)
    (.of_forall fun _ => Function.surjective_id)).of_eq fun n => by simp

/-- The general form: the samples share the public string `π`, and each has a public string `own a` of its own. -/
theorem LooksUniformGiven.triangular {shared : ∀ n, Law (X n)} {coins : ∀ n, Law (A n)} {own : ∀ n, A n → Y n}
    {out : ∀ n, X n → A n → V n}
    (h : LooksUniformGiven fun n => (shared n).bind fun π => (coins n).map fun a => ((π, own n a), out n π a))
    {d : ℕ} (degree : ∀ n a, DegLE (fun π => out n π a) d) (level : ∀ n, ι n → ℕ) (cross : ∀ n, (ι n → A n) → ι n → V n)
    (higher : ∀ n a b i, (∀ j, level n i < level n j → a j = b j) → cross n a i = cross n b i) :
    LooksUniformGiven fun n => (shared n).bind fun π => ((coins n).iid (ι n)).map fun a =>
      ((π, fun i => own n (a i)), fun i => out n π (a i) + cross n a i) := by
  classical
  have := hX.linear; have := hY.linear; have := hV.linear
  have input : PolySpace fun n => (X n × Y n) × V n := inferInstance
  have output : PolySpace fun n => (X n × (ι n → Y n)) × (ι n → V n) := inferInstance
  refine .of_indist (ρ := fun n => (shared n).bind fun π => ((coins n).iid (ι n)).map fun a => (π, fun i => own n (a i)))
    (Indistinguishable.reduce h (output.bounded.mul (((input.bounded.add (.const 1)).pow (d + 1)).mul (.const (d + 1 + 2))))
      (PolyCard.card ι) (.of_forall fun n S ε h => ?_))
  -- The samples are made real one at a time, from the highest level down.
  have chain := Indist.chain_insert (s := S) (e := fun _ => ε) (fun i => Finset.univ.sup (level n) - level n i)
    (H := Hybrid.experiment (shared n) (coins n) (own n) (out n) (cross n)) (fun k U new lowest => by
      have unseen (i) (hi : i ∈ insert k U) (a b) : cross n (Function.update a k b) i = cross n a i := by
        refine higher _ _ _ _ fun j hj => Function.update_of_ne ?_ ..
        rintro rfl
        have top : level n j ≤ Finset.univ.sup (level n) := Finset.le_sup (Finset.mem_univ j)
        rcases Finset.mem_insert.1 hi with rfl | hi
        · omega
        · have := lowest i hi
          omega
      rw [← Hybrid.plug_real _ _ _ _ _ unseen, ← Hybrid.plug_ideal _ _ _ _ _ unseen new]
      exact .bind _ fun c => h.map (hasCirc_of_degLE (Hybrid.degLE_plug _ _ _ (degree n) c)) le_rfl) Finset.univ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at chain
  convert chain using 1 <;> exact Law.ext' fun φ => by
    simp only [Hybrid.experiment, Hybrid.view, Law.ex_bind, Law.ex_map, Law.ex_prod, Finset.mem_univ, ite_true,
      Finset.notMem_empty, ite_false, Law.ex_const]

/-- The form in which all the public information is shared. -/
theorem LooksUniformGiven.triangular_shared {shared : ∀ n, Law (X n)} {coins : ∀ n, Law (A n)}
    {out : ∀ n, X n → A n → V n}
    (h : LooksUniformGiven fun n => (shared n).bind fun π => (coins n).map fun a => (π, out n π a))
    {d : ℕ} (degree : ∀ n a, DegLE (fun π => out n π a) d) (level : ∀ n, ι n → ℕ) (cross : ∀ n, (ι n → A n) → ι n → V n)
    (higher : ∀ n a b i, (∀ j, level n i < level n j → a j = b j) → cross n a i = cross n b i) :
    LooksUniformGiven fun n => (shared n).bind fun π => ((coins n).iid (ι n)).map fun a =>
      (π, fun i => out n π (a i) + cross n a i) := by
  have := hX.linear
  have one : LooksUniformGiven fun n => (shared n).bind fun π => (coins n).map fun a => ((π, (0 : F2)), out n π a) :=
    h.map_public (fun _ π => (π, (0 : F2))) fun _ => by fun_prop
  exact (one.triangular (own := fun _ _ => (0 : F2)) degree level cross higher).map_public (fun _ => Prod.fst)
    fun _ => IsAffine.id.fst

/-- The form in which none of it is shared. -/
theorem LooksUniformGiven.triangular_own {coins : ∀ n, Law (A n)} {own : ∀ n, A n → Y n} {out : ∀ n, A n → V n}
    (h : LooksUniformGiven fun n => (coins n).map fun a => (own n a, out n a))
    (level : ∀ n, ι n → ℕ) (cross : ∀ n, (ι n → A n) → ι n → V n)
    (higher : ∀ n a b i, (∀ j, level n i < level n j → a j = b j) → cross n a i = cross n b i) :
    LooksUniformGiven fun n => ((coins n).iid (ι n)).map fun a =>
      (fun i => own n (a i), fun i => out n (a i) + cross n a i) := by
  have := hY.linear
  have one : LooksUniformGiven fun n => (Law.pure (0 : F2)).bind fun π => (coins n).map fun a => ((π, own n a), out n a) :=
    h.map_public (fun _ y => ((0 : F2), y)) fun _ => by fun_prop
  exact (one.triangular (out := fun n _ => out n) (d := 0) (fun _ _ => .const _) level cross higher).map_public
    (fun _ => Prod.snd) fun _ => IsAffine.id.snd

end BeyondAlekhnovich
