import BlockCiphers.SecretSBoxes.Tools.HittingAndSolving
import ThreeXors.Background.Translation.SumsAndAffineForms

/-! Linear layers and their entries. -/

open scoped Classical

set_option synthInstance.maxSize 4096
noncomputable section
namespace BlockCiphers.SecretSBoxes
open Pke
theorem li_a : ∀ a : F2, a + a = 0 := by decide
theorem li_b : ∀ a b : F2, a + b = 0 → a = b := by decide
open Finset ThreeXors.Bridge ThreeXors.Split Classical
variable {n u : ℕ}

theorem li_bit (M : LinearLayer n u) (x : Rw n u) (i : Fin n) (t : Fin u) : mx M x i t = ∑ j, blk M i j (x j) t :=
  (sum_eq n fun j => ThreeXors.sum u fun s => (show F2 from M i t j s) * x j s).trans
    (sum_congr rfl fun j _ => sum_eq u fun s => (show F2 from M i t j s) * x j s)
theorem li_sum (M : LinearLayer n u) (x : Rw n u) (i : Fin n) : mx M x i = ∑ j, blk M i j (x j) := funext fun t => by
  rw [Finset.sum_apply]; exact li_bit M x i t
theorem li_pair (M : LinearLayer n u) (x : Rw n u) (i : Fin n) (t : Fin u) :
    mx M x i t = ∑ q : Fin n × Fin u, x q.1 q.2 * (show F2 from M i t q.1 q.2) := by
  rw [li_bit, ← univ_product_univ, sum_product]
  exact sum_congr rfl fun j _ => sum_congr rfl fun s _ => mul_comm _ _
theorem li_blk (M : LinearLayer n u) (i j : Fin n) (v v' : V u) : blk M i j (v + v') = blk M i j v + blk M i j v' := funext fun t =>
  (sum_congr rfl fun s _ => mul_add (show F2 from M i t j s) (v s) (v' s)).trans sum_add_distrib
theorem li_zero (M : LinearLayer n u) (i j : Fin n) : blk M i j 0 = 0 := funext fun t => sum_eq_zero fun s _ => mul_zero (show F2 from M i t j s)
theorem li_add (M : LinearLayer n u) (x y : Rw n u) : mx M (x + y) = mx M x + mx M y := funext fun i => by
  rw [Pi.add_apply, li_sum, li_sum, li_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => li_blk M i j (x j) (y j)

theorem li_inj {M : LinearLayer n u} (h : EntrywiseInvertible M) (i j : Fin n) : Function.Injective (blk M i j) := fun v v' e => by
  by_contra ne
  have d0 : ¬v + v' = 0 := fun z => ne (funext fun t => li_b _ _ (congrFun z t))
  let x : Rw n u := fun k => if k = j then v + v' else 0
  have xj : x j = v + v' := ite_eq_left rfl
  have xk (k : Fin n) (hk : k ≠ j) : x k = 0 := ite_eq_right hk
  have one : OneNonzeroWord x := ⟨j, fun k => ⟨fun z hk => d0 (xj.symm.trans (hk ▸ z)), xk k⟩⟩
  have z : mx M x i = 0 := by
    rw [li_sum, sum_eq_single j (fun k _ hk => by rw [xk k hk, li_zero]) fun h => absurd (mem_univ _) h, xj, li_blk, e]
    exact funext fun t => li_a _
  exact h.2 x one i z

theorem li_inv {M : LinearLayer n u} (h : IsInvertible M) : ∃ M' : LinearLayer n u, (∀ x, mx M' (mx M x) = x) ∧ (∀ x, mx M (mx M' x) = x) ∧ (EntrywiseInvertibleBothWays M → EntrywiseInvertible M') := by
  have inj : Function.Injective (mx M) := fun x y e => h x y e
  choose g hg using Finite.injective_iff_surjective.1 inj
  have ga (x y : Rw n u) : g (x + y) = g x + g y := inj (by rw [li_add, hg, hg, hg])
  let f : (Fin n × Fin u → F2) → Fin n × Fin u → F2 := fun w q => g (fun j s => w (j, s)) q.1 q.2
  have fa (w w' : Fin n × Fin u → F2) : f (w + w') = f w + f w' := funext fun q =>
    congrFun (congrFun (ga (fun j s => w (j, s)) fun j s => w' (j, s)) q.1) q.2
  let M' : LinearLayer n u := fun i t j s => f (bsU (j, s)) (i, t)
  have e (x : Rw n u) : mx M' x = g x := funext fun i => funext fun t => by
    have l := congrFun (bs_lin fa fun q => x q.1 q.2) (i, t)
    rw [Finset.sum_apply] at l
    rw [li_pair]
    exact l.symm
  have r (x : Rw n u) : mx M (mx M' x) = x := by rw [e, hg]
  refine ⟨M', fun x => inj (r _), r, fun fu => ⟨fun x y z => ?_, fun x o => fu.2 _ ?_⟩⟩
  · exact (r x).symm.trans ((congrArg (mx M) z).trans (r y))
  · exact (congrArg OneNonzeroWord (r x)).mpr o

theorem li_circ (M : LinearLayer n u) : HasCirc (mx M) (2 * (n * u) ^ 2) := by
  have one (i : Fin n) (t : Fin u) : HasCirc (β := F2) (fun x : Rw n u => mx M x i t) (n * u * 2) := by
    have sm := HasCirc.sum (β := F2) (univ : Finset (Fin n × Fin u)) fun q _ =>
      IsProj.op (· * ·) (f := fun x : Rw n u => x q.1 q.2) (by fun_prop) (IsProj.const (show F2 from M i t q.1 q.2))
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, len_F2] at sm
    exact sm.congr fun x => li_pair M x i t
  have all := HasCirc.pi_const (δ := fun _ : Fin n => V u) (f := mx M) fun i => HasCirc.pi_const (δ := fun _ : Fin u => F2) (one i)
  rw [Fintype.card_fin, Fintype.card_fin] at all
  exact all.mono (le_of_eq (by ring))

theorem linearLayerStep : LinearLayerStep := ⟨li_sum, li_blk, li_add, li_inj, li_inv, li_circ, fun n u => by
  simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  exact congrArg (2 ^ ·) (by ring)⟩

end BlockCiphers.SecretSBoxes
