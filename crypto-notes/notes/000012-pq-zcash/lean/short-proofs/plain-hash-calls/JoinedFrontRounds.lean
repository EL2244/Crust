import FrontRounds
/-! The front rounds as one game for one table; m = b + 8 eq rounds; riders and the pads' bookkeeping are not modelled. -/
open Finset Polynomial
namespace HashRowRounds
variable {F : Type} [Field F] [CharP F 2]
/-- A round: a message of type M, then the coin. -/
abbrev Rm (F : Type) := ∀ M : Type, ℕ → (M → F → Prop) → Prop
def cheat' : Rm F := fun _ d p => ∀ a, Off d (p a)
def honest' : Rm F := fun _ _ p => ∃ a, ∀ y, p a y
/-- the value after an eq round at r -/
def upd (r c : F) (h : F × F × F) (y : F) : F := c + (r + y) * h.1 + (r + y ^ 2) * h.2.1 + (r + y ^ 3) * h.2.2
def eqs (G : Rm F) : ℕ → (ℕ → F) → F → (F → (ℕ → F) → Prop) → Prop
  | 0, _, c, K => K c fun _ => 0
  | m + 1, r, c, K => G _ 3 fun h y => eqs G m (fun e => r (e + 1)) (upd (r 0) c h y) fun c' ys => K c' (cons y ys)
/-- multilinear extension -/
def ext (ys : ℕ → F) (m : ℕ) (f : ℕ → F) : F := ∑ k ∈ range (2 ^ m), eqw ys m k * f k

def Cubic (g : F → F) : Prop := ∃ g0 g1 g2 g3, ∀ y, g y = g0 + g1 * y + g2 * y ^ 2 + g3 * y ^ 3
omit [CharP F 2] in
lemma cubic_line (η κ L L' : F) (v d : Fin 8 → F) : Cubic fun y => prods η κ (fun i => v i + y * d i) + (L + y * L') :=
  ⟨prods η κ v + L, v 0 * d 1 + d 0 * v 1 + η * (v 2 * d 3 + d 2 * v 3) + η ^ 2 * (v 4 * d 5 + d 4 * v 5) +
    d 1 * v 6 * v 7 + (v 1 + κ) * (v 6 * d 7 + d 6 * v 7) + L', d 0 * d 1 + η * (d 2 * d 3) + η ^ 2 * (d 4 * d 5) +
    d 1 * (v 6 * d 7 + d 6 * v 7) + (v 1 + κ) * d 6 * d 7, d 1 * d 6 * d 7, fun y => by simp only [prods]; ring⟩
omit [CharP F 2] in
lemma cubic_sum (n : ℕ) (e : ℕ → F) (g : ℕ → F → F) (h : ∀ j, Cubic (g j)) : Cubic fun y => ∑ j ∈ range n, e j * g j y := by
  choose g0 g1 g2 g3 h using h
  refine ⟨∑ j ∈ range n, e j * g0 j, ∑ j ∈ range n, e j * g1 j, ∑ j ∈ range n, e j * g2 j, ∑ j ∈ range n, e j * g3 j,
    fun y => ?_⟩
  simp only [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [h]; ring

structure Keeps' (G : Rm F) (R : F → F → Prop) : Prop where
  mono : ∀ {M d p q}, G M d p → (∀ a y, p a y → q a y) → G M d q
  eq : ∀ {r c : F} {g}, Cubic g → R c ((1 + r) * g 0 + r * g 1) → G _ 3 fun h y => R (upd r c h y) (g y)
  prodRound : ∀ {η κ c L : F} {v}, R c (prods η κ v + L) → G _ 10 fun v' α => R (c + prods η κ v' + lin α v') (L + lin α v)

lemma keeps_cheat' : Keeps' (F := F) cheat' (· ≠ ·) where
  mono h g a := (h a).imp fun _ hB => ⟨hB.1, fun y hy => g _ _ (hB.2 y hy)⟩
  eq := fun {r c g} ⟨g0, g1, g2, g3, e⟩ hc h => by
    simpa only [upd, e, add_zero] using cubic_sound r c 0 g0 g1 g2 g3 (by simpa [e] using hc) h.1 h.2.1 h.2.2
  prodRound := fun {η κ c L v} hc v' => by simpa using prods_sound η κ c L 0 0 0 v v' fun h => hc h.1

lemma keeps_honest' : Keeps' (F := F) honest' (· = ·) where
  mono := fun ⟨a, h⟩ g => ⟨a, fun y => g _ _ (h y)⟩
  eq := fun {r c g} ⟨g0, g1, g2, g3, e⟩ hc => ⟨(g1, g2, g3), fun y => by
    simpa [upd, hc, e] using cubic_complete r 0 g0 g1 g2 g3 y⟩
  prodRound := fun {η κ c L v} hc => ⟨v, fun α => by simpa [hc] using prods_complete η κ L 0 α v⟩

variable {G : Rm F} {R : F → F → Prop}
lemma eqs_chain (H : Keeps' G R) (η κ : F) (m : ℕ) : ∀ (r : ℕ → F) (v : Fin 8 → ℕ → F) (L : ℕ → F) (c : F)
    (K : F → (ℕ → F) → Prop), R c (ext r m fun k => prods η κ (fun i => v i k) + L k) →
    (∀ c' ys, R c' (prods η κ (fun i => ext ys m (v i)) + ext ys m L) → K c' ys) → eqs G m r c K := by
  induction m with
  | zero => intro r v L c K hc hK; exact hK _ _ (by simpa [ext, eqw] using hc)
  | succ m ih =>
    intro r v L c K hc hK
    have hr : r = cons (r 0) fun e => r (e + 1) := by ext e; cases e <;> rfl
    have f1 : ∀ (f : ℕ → F) j, fold 1 f j = f (2 * j + 1) := fun f j => by
      rw [fold, one_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have f0 : ∀ (f : ℕ → F) j, fold 0 f j = f (2 * j) := fun f j => by rw [fold, zero_mul, add_zero]
    refine H.mono (H.eq (g := fun y => ext (fun e => r (e + 1)) m fun j => prods η κ (fun i => fold y (v i) j) + fold y L j)
      (cubic_sum _ _ _ fun j => cubic_line η κ _ _ _ _) ?_) fun h y g =>
      ih _ (fun i => fold y (v i)) (fold y L) _ _ g fun c' ys g' => hK _ _ (by simpa only [ext, fold_eq] using g')
    convert hc using 1
    conv_rhs => rw [hr, ext, fold_eq]
    simp only [ext, f0, f1, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [fold]; ring

variable (D : Finset F) (η κ : F) (m : ℕ) (r : ℕ → F) (v : Fin 8 → ℕ → F[X]) (L : ℕ → F[X]) (π : Fin 8 → F)
/-- 𝗁*(z): v the eight factor tables, L = Σ η^l c_l, entries polynomials in the skip variable -/
def hstar (z : F) : F := ext r m fun k => prods η κ (fun i => (v i k).eval z) + (L k).eval z
/-- the front rounds in order, the pads π of the products round included, then the products round -/
def front (G : Rm F) (R : F → F → Prop) : Prop :=
  G _ 189 fun ρ z => eqs G m r (skip D ρ z) fun c ys => G _ 3 fun h l => G _ 10 fun v' α =>
    R (upd 0 c h l + prods η κ v' + lin α v')
      (ext ys m (fun k => (L k).eval z) + lin α fun i => ext ys m (fun k => (v i k).eval z) + l * π i)
/-- the same without the eq round at r = 0 -/
def front0 (G : Rm F) (R : F → F → Prop) : Prop :=
  G _ 189 fun ρ z => eqs G m r (skip D ρ z) fun c ys => G _ 10 fun v' α =>
    R (c + prods η κ v' + lin α v') (ext ys m (fun k => (L k).eval z) + lin α fun i => ext ys m fun k => (v i k).eval z)

lemma front_of (H : Keeps' G R) (h : G _ 189 fun ρ z => R (skip D ρ z) (hstar η κ m r v L z)) :
    front D η κ m r v L π G R ∧ front0 D η κ m r v L G R := by
  refine ⟨H.mono h fun ρ z g => eqs_chain H η κ m r _ _ _ _ g fun c ys g => ?_,
    H.mono h fun ρ z g => eqs_chain H η κ m r _ _ _ _ g fun c ys g => H.prodRound g⟩
  exact H.mono (H.eq (r := 0) (cubic_line η κ _ 0 _ π) (by simpa using g)) fun h l g => H.prodRound (by simpa using g)

omit [CharP F 2] in
lemma hstar_poly (hv : ∀ i k, (v i k).natDegree ≤ 63) (hL : ∀ k, (L k).natDegree ≤ 63) :
    ∃ h : F[X], h.natDegree ≤ 189 ∧ ∀ z, h.eval z = hstar η κ m r v L z := by
  refine ⟨∑ k ∈ range (2 ^ m), C (eqw r m k) * (v 0 k * v 1 k + L k + (v 1 k + C κ) * v 6 k * v 7 k +
    (C η * (v 2 k * v 3 k) + C (η ^ 2) * (v 4 k * v 5 k))), natDegree_sum_le_of_forall_le _ _ fun k _ => ?_, fun z => ?_⟩
  · have p : ∀ (u : F) i j, (C u * (v i k * v j k)).natDegree ≤ 189 := fun u i j => by
      have := hv i k
      have := hv j k
      exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (by omega))
    exact (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le
      (skip_degree κ (hv _ _) (hv _ _) (hL _) (hv _ _) (hv _ _)) (natDegree_add_le_of_degree_le (p _ _ _) (p _ _ _)))
  · simp only [hstar, ext, prods, eval_finset_sum, eval_mul, eval_add, eval_C]
    exact sum_congr rfl fun k _ => by ring

theorem front_sound (hD : D.card = 64) (hv : ∀ i k, (v i k).natDegree ≤ 63) (hL : ∀ k, (L k).natDegree ≤ 63)
    (hu : ∃ u ∈ D, hstar η κ m r v L u ≠ 0) :
    front D η κ m r v L π cheat' (· ≠ ·) ∧ front0 D η κ m r v L cheat' (· ≠ ·) := by
  obtain ⟨h, hh, e⟩ := hstar_poly η κ m r v L hv hL
  exact front_of D η κ m r v L π keeps_cheat' fun ρ => by simpa only [e] using skip_sound hD hh (by simpa only [e]) ρ

theorem front_complete (hD : D.card = 64) (hv : ∀ i k, (v i k).natDegree ≤ 63) (hL : ∀ k, (L k).natDegree ≤ 63)
    (hu : ∀ u ∈ D, hstar η κ m r v L u = 0) :
    front D η κ m r v L π honest' (· = ·) ∧ front0 D η κ m r v L honest' (· = ·) := by
  obtain ⟨h, hh, e⟩ := hstar_poly η κ m r v L hv hL
  exact front_of D η κ m r v L π keeps_honest' (by simpa only [e, honest'] using skip_complete hD hh (by simpa only [e]))

/-- The fixed coins r_e = x^(2^e) / (1 + x^(2^e)) weigh row n by a nonzero constant times x^n. -/
theorem fixed_coins {x : F} (hx : x ≠ 1) (m : ℕ) : ∃ k ≠ 0, ∀ n < 2 ^ m,
    eqw (fun e => x ^ 2 ^ e / (1 + x ^ 2 ^ e)) m n = k * x ^ n := by
  have h1 : ∀ e : ℕ, 1 + x ^ 2 ^ e ≠ 0 := fun e h => by
    rw [← one_pow (2 ^ e), ← add_pow_char_pow] at h
    exact hx (CharTwo.add_eq_zero.mp (pow_eq_zero_iff (by positivity) |>.mp h)).symm
  refine ⟨∏ e ∈ range m, (1 + x ^ 2 ^ e)⁻¹, prod_ne_zero_iff.mpr fun e _ => inv_ne_zero (h1 e), fun n hn => ?_⟩
  have p : ∀ m, ∏ e ∈ range m, (if n.testBit e then x ^ 2 ^ e else 1) = x ^ (n % 2 ^ m) := fun m => by
    induction m with
    | zero => simp [Nat.mod_one]
    | succ m ih => rw [prod_range_succ, ih, Nat.mod_pow_succ, ← Nat.toNat_testBit, pow_add]; cases n.testBit m <;> simp
  have q := p m
  rw [Nat.mod_eq_of_lt hn] at q
  rw [← q, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  have := h1 e
  split_ifs
  · exact div_eq_inv_mul _ _
  · field_simp
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
end HashRowRounds
