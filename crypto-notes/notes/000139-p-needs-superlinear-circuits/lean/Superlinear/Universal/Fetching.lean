import Superlinear.Universal.PermutationNetwork
import Superlinear.Sums.ArraySums

/-! # Sending an array through layers of switches (the construction after Lemma 8.5)

Each layer is a new array, which the sum guesses and checks with one multiplexer for each bit. -/

noncomputable section
namespace Superlinear.Universal
open Complexity Finset Translations
variable {G P Δ γ γ' : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Bits Δ] [Strings γ] [Fintype γ]
  [Strings γ'] [Fintype γ'] {A : Translations G Δ} {s t T : ℕ}

/-- The sites can compute the array `f δ` together: an array count of size `s` tests whether a given array equals it. -/
def IsArrayMap (A : Translations G Δ) (f : Δ → G → γ) (s : ℕ) : Prop :=
  IsArrayCount (A.withArray γ) (fun p => 𝟙[p.2 = f p.1]) s

/-- An array count may read such an array. -/
theorem IsArrayMap.use {f : Δ → G → γ} {Φ : Δ × (G → γ) → ℝ} (hf : IsArrayMap A f s)
    (h : IsArrayCount (A.withArray γ) Φ t) : IsArrayCount A (fun δ => Φ (δ, f δ)) (s + t + 2 + len γ) :=
  (IsArrayCount.mul hf h).sum.congr fun δ => by simp

/-- Every site computes a new entry from the data and the old array. -/
theorem IsArrayMap.step {f : Δ → G → γ} {g : Δ × (G → γ) → γ'} (hf : IsArrayMap A f s) (hg : HasCirc g t) :
    IsArrayMap A (fun δ a => g (A.act a δ, fun b => f δ (b + a))) (s + (t + 2 * len γ') + 2 + len γ) := by
  have old : IsArrayMap (A.withArray γ') (fun p => f p.1) s :=
    IsArrayCount.comp hf (g := fun p : (Δ × (G → γ')) × (G → γ) => (p.1.1, p.2)) (t := 0) (by gates) fun _ _ => rfl
  exact old.use ((IsArrayCount.check (A.withArray γ) hg).comp (B := (A.withArray γ').withArray γ) (t := 0)
    (g := fun p => ((p.1.1, p.2), p.1.2)) (by gates) fun _ _ => rfl)

variable [AddCommGroup P] [Fintype P] [DecidableEq P]

/-- Every site `a` has places `p`, each with control bits and an item. Each place fetches the item from the end of its
route. -/
def fetch (direction : Fin T → G × P) (control : G → P → Word T) (item : G → P → γ) (a : G) (p : P) : γ :=
  let q := route direction (fun q => control q.1 q.2) (a, p)
  item q.1 q.2

/-- If the control bits and the items are part of the data, fetching takes about six gates for each bit and each
layer. -/
theorem isArrayMap_fetch (A : Translations G Δ) (direction : Fin T → G × P) {control : Δ → P → Word T}
    {item : Δ → P → γ} (controls : HasCirc control 0) (items : HasCirc item 0) :
    IsArrayMap A (fun δ => fetch direction (fun a => control (A.act a δ)) fun a => item (A.act a δ))
      ((T + 1) * (6 * (Fintype.card P * len γ) + 2)) := by
  induction T with
  | zero => exact (IsArrayCount.check A items).mono (by lengths; omega)
  | succ T ih =>
    -- After the first layer, a route goes on like that of the place where it has arrived.
    have later := ih (fun i => direction i.succ) (control := fun δ p i => control δ p i.succ)
      (Circ.rewire controls fun j => ⟨⟨j.1, j.2.1.succ, ()⟩, fun _ => rfl⟩)
    have switch (p : P) : HasCirc (fun x : Δ × (G → P → γ) => control x.1 p 0 = 1) 0 :=
      Circ.eq_one (Circ.entry (Circ.entry (controls.comp (Circ.fst Circ.id)) p) _)
    have layer : HasCirc (fun (x : Δ × (G → P → γ)) p =>
        if control x.1 p 0 = 1 then x.2 (direction 0).1 (p + (direction 0).2) else x.2 0 p)
        (Fintype.card P * (3 * len γ)) :=
      HasCirc.pi_const fun p => (Circ.ite (switch p) (s := 0) (t := 0) (by gates) (by gates)).mono (by omega)
    refine (IsArrayCount.congr (later.step layer) fun x => ?_).mono (le_of_eq (by lengths; ring))
    refine congrArg (𝟙[x.2 = ·]) (funext fun a => funext fun p => ?_)
    simp only [fetch, route, zero_add, add_comm (direction 0).1]
    split_ifs <;> rfl

end Superlinear.Universal
