import BlockCiphers.SumsOfProducts.NumberOnTheForehead.ForeheadFormOfFormulas
import BlockCiphers.SumsOfProducts.Pads.PadsFromSplitting
import ThreeXors.Pads.Tree.MonotonicityOfPads
import Foundations.Machines

/-! If arrays in number-on-the-forehead form split, then a pseudorandom function in NC¹ with keys of `n ^ e` bits
gives pads for the tree cut off at any depth (`holds_of_splitsAll`). The function is evaluated at arguments that
encode two indices and a point. -/

open scoped Classical

noncomputable section

namespace Pke.Keys

open Filter Notions

/-- Take a family in NC¹ with key length `n ^ e`. If arrays in number-on-the-forehead form split, then the pad
lemma holds for the tree cut at any depth. -/
theorem holds_of_splitsAll {F : Notions.Family} (hF : InNC1 F) {e : ℕ} (he : 2 ≤ e) :
    ∃ a c, 0 < c ∧ ∀ᶠ n in atTop, ∀ {Nd J Pl : Type} [Fintype Nd] [Fintype J] [Fintype Pl] {C : Codes}
      {σ : System Nd C (Fin n)} {k u : ℕ}, 0 < k → n ^ (c - 1) ≤ u ^ c → 10 * (k * u) ≤ n → Fintype.card Nd ≤ 2 ^ u →
      Fintype.card J ≤ 2 ^ u → Nat.clog 2 n ^ a ≤ Fintype.card Pl →
      σ.SplitsAll J Pl u (8 * (k * u)) (fun s => 4 ^ n * (n * (s + 1) + 3)) →
      ∀ d ≤ σ.last, ∀ s ε, Pseudorandom s ε (curryFamily F (n ^ e)) →
        (σ.padTree J d (n ^ e)).Holds (4 * (k * u)) (2 ^ (7 * n)) s (2 ^ u * ε) := by
  obtain ⟨_, _, φ, ⟨c, size⟩, eq⟩ := hF
  obtain ⟨a, c', -, hc', form⟩ := Forehead.hasForm_of_formula (e * (c + 1))
  have factor : ∀ᶠ n : ℕ in atTop, n * (2 ^ (3 * n) + 1) + 3 ≤ 2 ^ (4 * n) :=
    (eventually_ge_atTop 2).mono fun n hn => by
      have : n + 2 ≤ 2 ^ n := by
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ n _ ih => omega
      have : n < 2 ^ (3 * n) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
      rw [show 4 * n = n + 3 * n by omega, pow_add]
      nlinarith
  have poly : ∀ᶠ n : ℕ in atTop, Crypto.poly c (n ^ e) ≤ n ^ (e * (c + 1)) :=
    (eventually_ge_atTop 2).mono fun n hn => by
      have two : 2 ≤ n ^ e := hn.trans (Nat.le_self_pow (by omega) n)
      rw [pow_mul]
      exact add_le_pow_succ two le_rfl (Nat.lt_pow_self two).le le_rfl
  refine ⟨a, c', hc', ?_⟩
  filter_upwards [form, factor, poly, eventually_ge_atTop 2]
    with n form factor poly hn Nd J Pl _ _ _ C σ k u hk long short hNd hJ hPl splits d hd s ε hF
  have chunk : u ≤ k * u := Nat.le_mul_of_pos_left _ hk
  have room : 2 * n ≤ n ^ e := (Nat.mul_le_mul_right n hn).trans ((sq n).ge.trans (Nat.pow_le_pow_right (by omega) he))
  obtain ⟨ι⟩ : Nonempty ((Fin (4 * (k * u)) ⊕ Fin (4 * (k * u))) ⊕ Fin n ↪ Fin (n ^ e)) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  let addr (al be : V (4 * (k * u))) (x : V n) : V (n ^ e) := Function.extend ι (Sum.elim (Sum.elim al be) x) 0
  have inj : Function.Injective fun p : (V _ × V _) × V n => addr p.1.1 p.1.2 p.2 := fun p p' h => by
    have := Function.extend_injective ι.injective _ h
    exact Prod.ext (Prod.ext (funext fun i => congrFun this (.inl (.inl i))) (funext fun i =>
      congrFun this (.inl (.inr i)))) (funext fun i => congrFun this (.inr i))
  have split := splits (fun al be y x => curryFamily F (n ^ e) y (addr al be x)) (2 ^ (3 * n))
    (by simp [← pow_add, show 4 * (k * u) + 4 * (k * u) = 8 * (k * u) by omega])
    fun al be Z hZ => by
      simpa only [curryFamily, eq] using form _ (Fintype.card_fin n) Pl hPl Z hZ _ long (Fin (n ^ e))
        (by simpa using Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right e c.succ_pos)) _ _ _ (φ (n ^ e))
        ((size _).trans poly) (fun p => Fin.append p.2 (addr al be p.1)) (IsProj.isAffine (by fun_prop))
  have inner : Fintype.card (σ.Inner d) ≤ 2 ^ u := (Fintype.card_subtype_le _).trans hNd
  refine (split.holds hd (by simp) (by simp) (hF.restrict inj).curry).mono ?_ le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast inner) (Indist.nonneg hF))
  calc _ ≤ 2 ^ u * 2 ^ u * (2 ^ (4 * (k * u)) * (4 ^ n * 2 ^ (4 * n))) := by
        rw [Fintype.card_prod]
        exact Nat.mul_le_mul (Nat.mul_le_mul inner hJ) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ factor))
    _ = 2 ^ (2 * u + 4 * (k * u) + 6 * n) := by
        rw [show (4 : ℕ) ^ n = 2 ^ (2 * n) from (pow_mul 2 2 n).symm, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1
        omega
    _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)

theorem eventually_pow_pred_le {u : ℕ → ℕ} (hu : LowExp u 1) {c : ℕ} (hc : 0 < c) :
    ∀ᶠ n in atTop, n ^ (c - 1) ≤ u n ^ c :=
  (UpExp.id.pow _).eventually_le (hu.pow _) (by simpa using Nat.sub_one_lt hc.ne')

end Pke.Keys
