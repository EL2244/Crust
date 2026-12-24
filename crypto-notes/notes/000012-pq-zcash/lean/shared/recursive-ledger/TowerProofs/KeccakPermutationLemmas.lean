import TowerProofs.KeccakMachineWords
import TowerProofs.KeccakIdealPermutation
/-! Keccak-f[1600] is a permutation. -/
namespace TowerProofs.KeccakPerm
open TowerField
def Eqv (a b : List K) : Prop := ∀ j < 25, a.getD j 0 = b.getD j 0
theorem chi_inj {c a b} (h : Eqv (chi c a) (chi c b)) : Eqv a b := fun j l => BitVec.eq_of_getLsbD_eq fun z v => by
  have k : ∀ x < 5, let g := fun (a : List K) i => (a.getD (j / 5 * 5 + i % 5) 0).getLsbD z; (g a x ^^ (!g a (x + 1) && g a (x + 2))) = (g b x ^^ (!g b (x + 1) && g b (x + 2))) := fun x u => by
    have := h (j / 5 * 5 + x % 5) (by omega)
    rw [chi, chi, gm _ (by omega), gm _ (by omega), BitVec.xor_left_inj, nx, nx, show (j / 5 * 5 + x % 5) / 5 = j / 5 by omega, show (j / 5 * 5 + x % 5 + 1) % 5 = (x + 1) % 5 by omega, show (j / 5 * 5 + x % 5 + 2) % 5 = (x + 2) % 5 by omega] at this
    simpa only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, v, decide_true, Bool.true_and] using congrArg (·.getLsbD z) this
  have := (by decide : ∀ a b c d e p q r s t : Bool, (a ^^ (!b && c)) = (p ^^ (!q && r)) → (b ^^ (!c && d)) = (q ^^ (!r && s)) → (c ^^ (!d && e)) = (r ^^ (!s && t)) → (d ^^ (!e && a)) = (s ^^ (!t && p)) → (e ^^ (!a && b)) = (t ^^ (!p && q)) →
    a = p ∧ b = q ∧ c = r ∧ d = s ∧ e = t) _ _ _ _ _ _ _ _ _ _ (k 0 (by omega)) (k 1 (by omega)) (k 2 (by omega)) (k 3 (by omega)) (k 4 (by omega))
  rw [← Nat.div_add_mod' j 5]; have m := Nat.mod_lt j (show 0 < 5 by omega); generalize j % 5 = x at m ⊢
  interval_cases x; exacts [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2]
/-- squaring the parity map of theta -/
theorem dbl {P : ℕ → ℕ → Bool} (h : ∀ x z, (P x z ^^ P (x + 4) z) = P (x + 1) (z + 63)) : ∀ k x z, (P x z ^^ P (x + 4 * 2 ^ k) z) = P (x + 2 ^ k) (z + 63 * 2 ^ k)
  | 0, x, z => h x z
  | k + 1, x, z => by
    have a := dbl h k x z; have b := dbl h k (x + 4 * 2 ^ k) z; have c := dbl h k (x + 2 ^ k) (z + 63 * 2 ^ k)
    rw [Nat.add_right_comm x, ← a, ← b] at c
    rw [show x + 4 * 2 ^ (k + 1) = x + 4 * 2 ^ k + 4 * 2 ^ k by omega, show x + 2 ^ (k + 1) = x + 2 ^ k + 2 ^ k by omega, show z + 63 * 2 ^ (k + 1) = z + 63 * 2 ^ k + 63 * 2 ^ k by omega, ← c]
    cases P x z <;> cases P (x + 4 * 2 ^ k) z <;> simp
theorem lin_inj {a b} (h : Eqv (lin a) (lin b)) : Eqv a b := by
  have t : ∀ i < 25, ∀ z < 64, let g := fun a : List K => ((a.getD i 0).getLsbD z ^^ (col a ((i + 4) % 5)).getLsbD z) ^^ (col a ((i + 1) % 5)).getLsbD ((z + 63) % 64); g a = g b := fun i l z v => by
    obtain ⟨j, u, rfl, r⟩ := (by decide : ∀ i < 25, ∃ j < 25, src j = i ∧ rho (src j) < 64) i l
    have := congrArg (·.getLsbD ((z + rho (src j)) % 64)) (h j u)
    simpa only [lin, gm _ u, rol _ _ _ r (Nat.mod_lt _ (by omega)), show ((z + rho (src j)) % 64 + 64 - rho (src j)) % 64 = z by omega, BitVec.getLsbD_xor, rol _ 1 z (by omega) v, show z + 64 - 1 = z + 63 from rfl] using this
  have p := dbl (P := fun x z => (col a (x % 5)).getLsbD (z % 64) ^^ (col b (x % 5)).getLsbD (z % 64)) (fun x z => by
    have s := fun y (l : y < 5) => t (x % 5 + 5 * y) (by omega) (z % 64) (by omega)
    simp only [show ∀ y d, (x % 5 + 5 * y + d) % 5 = (x + d) % 5 from fun _ _ => by omega, show (z % 64 + 63) % 64 = (z + 63) % 64 by omega] at s
    rw [col.eq_1 a (x % 5), col.eq_1 b (x % 5)]; simp only [BitVec.getLsbD_xor]
    exact (by decide : ∀ u v u' v' a b c d e : Bool, ∀ p q r s t, ((a ^^ u) ^^ v) = ((p ^^ u') ^^ v') → ((b ^^ u) ^^ v) = ((q ^^ u') ^^ v') → ((c ^^ u) ^^ v) = ((r ^^ u') ^^ v') → ((d ^^ u) ^^ v) = ((s ^^ u') ^^ v') → ((e ^^ u) ^^ v) = ((t ^^ u') ^^ v') →
      ((((((a ^^ b) ^^ c) ^^ d) ^^ e) ^^ ((((p ^^ q) ^^ r) ^^ s) ^^ t)) ^^ (u ^^ u')) = (v ^^ v')) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (s 0 (by omega)) (s 1 (by omega)) (s 2 (by omega)) (s 3 (by omega)) (s 4 (by omega))) 6
  have q : ∀ x < 5, col a x = col b x := fun x l => BitVec.eq_of_getLsbD_eq fun z v => by
    simp only [show ∀ z, (z + 63 * 2 ^ 6) % 64 = z % 64 from fun _ => by omega] at p
    have := (by decide : ∀ a b c d e : Bool, (a ^^ b) = e → (b ^^ c) = a → (c ^^ d) = b → (d ^^ e) = c → (e ^^ a) = d → a = false ∧ b = false ∧ c = false ∧ d = false ∧ e = false) _ _ _ _ _ (p 0 z) (p 1 z) (p 2 z) (p 3 z) (p 4 z)
    simp only [Nat.mod_eq_of_lt v, Bool.xor, bne_eq_false_iff_eq] at this
    interval_cases x; exacts [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2]
  exact fun i l => BitVec.eq_of_getLsbD_eq fun z v => by simpa only [q _ (Nat.mod_lt _ (by omega)), Bool.xor_left_inj] using t i l z v
theorem f_inj : Function.Injective f := fun x y e => by
  have : ∀ (r : List ℕ) a b, Eqv (r.foldl (fun a c => chi c (lin a)) a) (r.foldl (fun a c => chi c (lin a)) b) → Eqv a b := fun r => by induction r with | nil => exact fun _ _ => id | cons c r ih => exact fun _ _ h => lin_inj (chi_inj (ih _ _ h))
  replace e : Eqv (Fast.fL (.ofFn x)) (Fast.fL (.ofFn y)) := by rw [← fL_eq_fast]; exact fun j l => congrFun e ⟨j, l⟩
  exact funext fun i => by simpa only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.2, dif_pos, Option.getD_some] using this RC _ _ e i i.2
theorem f_perm : ∃ P : Equiv.Perm FamilyFormats.St, ⇑P = f := ⟨.ofBijective f (Finite.injective_iff_bijective.mp f_inj), rfl⟩
theorem kL_eq (x : List K) : kL x = List.ofFn (f fun i => x.getD i 0) := by
  have e : (kL x).length = 25 := by rw [kL_fast]; rfl
  rw [← kL_f]; generalize kL x = y at e; exact List.ext_getElem (by simp [e]) fun i a b => by rw [List.getElem_ofFn, List.getD_eq_getElem _ _ a]
#print axioms f_perm
#print axioms kL_eq
end TowerProofs.KeccakPerm
