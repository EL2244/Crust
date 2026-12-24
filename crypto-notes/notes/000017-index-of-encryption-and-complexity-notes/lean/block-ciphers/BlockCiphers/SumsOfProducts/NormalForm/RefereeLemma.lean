import Mathlib
import BlockCiphers.SumsOfProducts.BilinearMasks.MonomialMasksAndReferee

/-! Given bilinear masks for monomials and enough players, every function of `(t, u)` is a function of the referee's
view plus functions of the players' views (`isReferee_of_isMonomialMask`). Retiring a player lowers the degree in
`(t, w)`; once that is small, the referee's mask lowers the degree in `u`. -/

open scoped Classical

section
noncomputable section

namespace Pke.NormalForm

/-- After `h n` multiplications by `1 - 1/(h+1)`, each rounded down, a number below `2 ^ n` becomes zero. -/
theorem shrink_iterate_eq_zero {h : ℕ} (hh : 0 < h) (n : ℕ) {x : ℕ} (hx : x < 2 ^ n) :
    (shrink (h + 1))^[h * n] x = 0 := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply]
    refine ih ?_
    have := shrink_iterate_le h h x
    have h2 : 2 * (shrink (h + 1))^[h] x ≤ x := Nat.le_of_mul_le_mul_left (by linarith) hh
    omega

/-- Descent principle: every step shrinks the measure and spends `c` units out of a budget `M`. -/
theorem shrink_descent {h n c M : ℕ} (hh : 0 < h) {P : ℕ → ℕ → Prop} (base : ∀ r ≤ M, P r 0)
    (step : ∀ r x, r + c ≤ M → P (r + c) (shrink (h + 1) x) → P r x) {r x : ℕ} (hx : x < 2 ^ n)
    (hr : r + c * (h * n) ≤ M) : P r x := by
  have key : ∀ m r x, (shrink (h + 1))^[m] x = 0 → r + c * m ≤ M → P r x := by
    intro m
    induction m with
    | zero => rintro r x (rfl : x = 0) hr; exact base r (by simpa using hr)
    | succ m ih =>
      intro r x hx hr
      rw [Nat.mul_succ] at hr
      exact step r x (by omega) (ih _ _ hx (by omega))
  exact key _ r x (shrink_iterate_eq_zero hh n hx) hr

end Pke.NormalForm
end
end

noncomputable section

namespace Pke.NormalForm

namespace Referee

variable {I J K L L' : Type}

/-- A point with components `(t, u, w, w')`. -/
private structure Pt (I J K L L' : Type) where
  t : I → F2
  u : K × J → F2
  w : L → F2
  w' : K → L' → F2

/-- The joint string `(t, w)`. -/
private def Pt.v (x : Pt I J K L L') : I ⊕ L → F2 := Sum.elim x.t x.w

/-- The string belonging to player `k`. -/
private def Pt.uk (k : K) (x : Pt I J K L L') : J → F2 := fun j => x.u (k, j)

variable [DecidableEq K] (B : (I → F2) →ₗ[F2] (K × J → F2) →ₗ[F2] (L → F2))
  (B' : (J → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2))

/-- The referee's masked string `ζ`. -/
private def Pt.z (x : Pt I J K L L') : L → F2 := x.w + B x.t x.u

/-- The masked string `ζ k` belonging to player `k`. -/
private def Pt.zk (k : K) (x : Pt I J K L L') : L' → F2 := x.w' k + B' (x.uk k) x.v

/-- The functions determined by the referee's view. -/
private def RefereeView : Submodule F2 (Pt I J K L L' → F2) := Via fun x => (x.u, x.z B, fun k => x.zk B' k)

/-- The functions determined by the view of player `k`. -/
private def PlayerView (k : K) : Submodule F2 (Pt I J K L L' → F2) :=
  Via fun x => (x.t, x.w, x.w', fun p : K × J => if p.1 = k then 0 else x.u p)

/-- The sums made of one term for the referee and terms for the players. -/
private def Views : Submodule F2 (Pt I J K L L' → F2) := RefereeView B B' ⊔ ⨆ k, PlayerView k

/-- The functions determined by the strings and masked strings of the players in `R`. -/
private def Known (R : Finset K) : Submodule F2 (Pt I J K L L' → F2) :=
  Via fun x (k : R) => (x.uk k.1, x.zk B' k.1)

/-- Terms with retired set `R` whose degree is at most `T` in `u` and at most `d` in `(t, w)`. -/
private def Term (R : Finset K) (T d : ℕ) : Submodule F2 (Pt I J K L L' → F2) :=
  Known B' R * Poly T (bitsOf Pt.u) * Poly d (bitsOf Pt.v)

/-- Every term with at most `r` retired players is distributed, that is, lies in `Views`. -/
private def Distributed (r T d : ℕ) : Prop := ∀ R : Finset K, R.card ≤ r → Term B' R T d ≤ Views B B'

variable {B B'}

private theorem playerView_le_views (k : K) : PlayerView k ≤ Views B B' :=
  le_sup_of_le_right (le_iSup (PlayerView (L' := L')) k)

private theorem playerView_iff {k : K} {x x' : Pt I J K L L'} :
    (x.t, x.w, x.w', fun p : K × J => if p.1 = k then 0 else x.u p) =
      (x'.t, x'.w, x'.w', fun p : K × J => if p.1 = k then 0 else x'.u p) ↔
    x.t = x'.t ∧ x.w = x'.w ∧ x.w' = x'.w' ∧ ∀ p : K × J, p.1 ≠ k → x.u p = x'.u p := by
  simp only [Prod.mk.injEq, funext_iff (f := fun p : K × J => if p.1 = k then 0 else x.u p)]
  refine and_congr_right' (and_congr_right' (and_congr_right' (forall_congr' fun p => ?_)))
  by_cases h : p.1 = k <;> simp [h]

omit [DecidableEq K] in
private theorem known_le_refereeView (R : Finset K) : Known B' R ≤ RefereeView B B' := by
  refine Via.le_via fun x x' h => funext fun k => ?_
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨by unfold Pt.uk; rw [h.1], congrFun h.2.2 k⟩

private theorem known_le_playerView {R : Finset K} {k : K} (hk : k ∉ R) : Known B' R ≤ PlayerView k := by
  refine Via.le_via fun x x' h => funext fun k' => ?_
  obtain ⟨ht, hw, hw', hu⟩ := playerView_iff.1 h
  have : x.uk k'.1 = x'.uk k'.1 := funext fun j => hu _ fun e => hk (e ▸ k'.2)
  simp only [Pt.zk, Pt.v, ht, hw, hw', this]

omit [DecidableEq K] in
private theorem known_mono {R R' : Finset K} (h : R ⊆ R') : Known B' R ≤ Known B' R' :=
  Via.le_via fun _ _ e => funext fun k => congrFun e ⟨k.1, h k.2⟩

omit [DecidableEq K] in
private theorem term_mono {R R' : Finset K} {T T' d d' : ℕ} (hR : R ⊆ R') (hT : T ≤ T') (hd : d ≤ d') :
    Term B' R T d ≤ Term B' R' T' d' :=
  mul_le_mul' (mul_le_mul' (known_mono hR) (Poly.mono hT le_rfl)) (Poly.mono hd le_rfl)

/-- A monomial in the strings of players other than `k` is a function of the view of player `k`. -/
private theorem monom_mem_playerView {k : K} {S : Finset (K × J)} (hS : ∀ p ∈ S, p.1 ≠ k) :
    (fun x : Pt I J K L L' => monom S x.u) ∈ PlayerView k :=
  fun _ _ h => Finset.prod_congr rfl fun p hp => (playerView_iff.1 h).2.2.2 p (hS p hp)

private theorem via_le_playerView (k : K) : Via (fun x : Pt I J K L L' => (x.v, x.w' k)) ≤ PlayerView k := by
  refine Via.le_via fun x x' h => ?_
  obtain ⟨ht, hw, hw', -⟩ := playerView_iff.1 h
  simp only [Pt.v, ht, hw, hw']

private theorem monom_v_mem_playerView (k : K) (D : Finset (I ⊕ L)) :
    (fun x : Pt I J K L L' => monom D x.v) ∈ PlayerView k :=
  via_le_playerView k fun _ _ h => by rw [(Prod.mk.inj h).1]

/-- A term of degree zero in `u` can be given to any active player. -/
private theorem distributed_zero [Fintype K] {r : ℕ} (hr : r < Fintype.card K) (d : ℕ) : Distributed B B' r 0 d := by
  intro R hR
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := Finset.univ) (hR.trans_lt hr)
  refine mul_poly_mul_poly_le fun a ha S hS D _ => playerView_le_views k ?_
  obtain rfl : S = ∅ := by simpa using hS
  exact Via.mul_mem (Via.mul_mem (known_le_playerView hk ha) (monom_mem_playerView (by simp)))
    (monom_v_mem_playerView k D)

/-- A monomial is the product of the factor of player `k` and the factor of the remaining players. -/
private theorem monom_split [DecidableEq J] (k : K) (S : Finset (K × J)) (x : Pt I J K L L') :
    monom S x.u = monom {p ∈ S | p.1 ≠ k} x.u * monom (Finset.image Prod.snd {p ∈ S | p.1 = k}) (x.uk k) := by
  unfold monom
  rw [Finset.prod_image, mul_comm, ← Finset.prod_filter_mul_prod_filter_not S (fun p => p.1 = k)]
  · congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Pt.uk, ← (Finset.mem_filter.1 hp).2]
  · intro p hp q hq e
    exact Prod.ext ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm) e

/-- Retiring the active player of smallest degree lowers the degree in `(t, w)`. -/
private theorem distributed_retire [Fintype I] [Fintype K] [Fintype L] {g a r T d : ℕ} (hB' : IsMonomialMask g B')
    (ha : 0 < a) (hr : r + a ≤ Fintype.card K) (h : Distributed B B' (r + 1) T (max (g * (T / a)) (shrink g d))) :
    Distributed B B' r T (max (g * (T / a)) d) := by
  classical
  intro R hR
  refine mul_poly_mul_poly_le fun ψ hψ S hS D hD => ?_
  by_cases hD' : D.card ≤ g * (T / a)
  · exact h R (by omega) (Submodule.mul_mem_mul (Submodule.mul_mem_mul hψ (monom_mem_poly _ hS))
      (monom_mem_poly _ (hD'.trans (le_max_left _ _))))
  obtain ⟨k, hk, hdeg⟩ : ∃ k ∈ Rᶜ, Finset.card {p ∈ S | p.1 = k} < T / a + 1 := by
    refine Finset.exists_card_fiber_lt_of_card_lt_mul (hS.trans_lt ?_)
    refine (Nat.lt_mul_div_succ T ha).trans_le (Nat.mul_le_mul_right _ ?_)
    rw [Finset.card_compl]
    omega
  rw [Finset.mem_compl] at hk
  set S₀ : Finset (K × J) := {p ∈ S | p.1 ≠ k}
  set S₁ : Finset J := Finset.image Prod.snd {p ∈ S | p.1 = k}
  have hS₁ : S₁.card ≤ T / a := Finset.card_image_le.trans (Nat.le_of_lt_succ hdeg)
  have hS₀ : S₀.card ≤ T := (Finset.card_filter_le _ _).trans hS
  have hplay : (ψ * fun x => monom S₀ x.u) ∈ PlayerView k :=
    Via.mul_mem (known_le_playerView hk hψ) (monom_mem_playerView fun p hp => (Finset.mem_filter.1 hp).2)
  have hsplit : ((ψ * fun x => monom S x.u) * fun x => monom D x.v) =
      (ψ * fun x => monom S₀ x.u) * ((fun x => monom S₁ (x.uk k)) * fun x => monom D x.v) := by
    ext x
    simp only [Pi.mul_apply, monom_split k S x, mul_assoc, S₀, S₁]
  rw [hsplit]
  rcases S₁.eq_empty_or_nonempty with h0 | h0
  · refine playerView_le_views k (Via.mul_mem hplay (Via.mul_mem ?_ (monom_v_mem_playerView k D)))
    exact fun _ _ _ => by simp [h0, monom]
  have hmask := hB'.monom_mem (Pt.uk k) Pt.v (Pt.zk B' k) (S := D) h0.card_pos
    ((Nat.mul_le_mul_left g hS₁).trans (not_le.1 hD').le)
  obtain ⟨f₁, hf₁, f₂, hf₂, e⟩ := Submodule.mem_sup.1 hmask
  rw [← e, mul_add]
  refine add_mem (playerView_le_views k (Via.mul_mem hplay (via_le_playerView k ?_))) (h (insert k R) ?_ ?_)
  · simpa only [Pt.zk, add_add_cancel_right] using hf₁
  · exact (Finset.card_insert_le _ _).trans (by omega)
  have hd : shrink g D.card ≤ max (g * (T / a)) (shrink g d) :=
    (shrink_mono g (by omega : D.card ≤ d)).trans (le_max_right _ _)
  have hkn : Via (fun x => (x.uk k, x.zk B' k)) ≤ Known B' (insert k R) :=
    Via.le_via fun _ _ e => congrFun e ⟨k, Finset.mem_insert_self _ _⟩
  have hle : Known B' R * Poly T (bitsOf Pt.u) * (Via (fun x => (x.uk k, x.zk B' k)) *
      Poly (shrink g D.card) (bitsOf Pt.v)) ≤ Term B' (insert k R) T (max (g * (T / a)) (shrink g d)) := by
    rw [← mul_assoc, mul_right_comm (Known B' R)]
    exact mul_le_mul' (mul_le_mul' (Via.mul_le (known_mono (Finset.subset_insert _ _)) hkn) le_rfl)
      (Poly.mono hd le_rfl)
  exact hle (Submodule.mul_mem_mul (Submodule.mul_mem_mul hψ (monom_mem_poly _ hS₀)) hf₂)

omit [DecidableEq K] in
private theorem bitsOf_t_le : bitsOf Pt.t ≤ bitsOf (Pt.v : Pt I J K L L' → _) :=
  bitsOf_le fun i => bit_mem_bitsOf Pt.v (Sum.inl i)

omit [DecidableEq K] in
/-- The substitution `w = ζ + B t u`. -/
private theorem poly_v_le [Fintype I] [Fintype J] [Fintype K] (d : ℕ) :
    Poly d (bitsOf (Pt.v : Pt I J K L L' → _)) ≤
      Poly d (bitsOf (Pt.z B)) * (Poly d (bitsOf Pt.t) * Poly d (bitsOf Pt.u)) := by
  refine (Poly.le_mul (V := bitsOf (Pt.z B)) (W := bitsOf Pt.t ⊔ bitsOf Pt.t * bitsOf Pt.u)
    (le_sup_of_le_left (bitsOf_le ?_)) d).trans
    (mul_le_mul' le_rfl (Poly.le_mul (sup_le_sup le_sup_left le_rfl) d))
  rintro (i | l)
  · exact Submodule.mem_sup_right (Submodule.mem_sup_left (bit_mem_bitsOf Pt.t i))
  · have : (fun x : Pt I J K L L' => x.v (Sum.inr l)) = (fun x => x.z B l) + fun x => B x.t x.u l :=
      funext fun x => (congrFun (add_add_cancel_right x.w (B x.t x.u)) l).symm
    rw [this]
    exact Submodule.add_mem_sup (bit_mem_bitsOf _ l) (Submodule.mem_sup_right (bilin_mem_mul B Pt.t Pt.u l))

omit [DecidableEq K] in
/-- The substitution `ζ = w + B t u`. -/
private theorem poly_z_le [Fintype I] [Fintype J] [Fintype K] (d : ℕ) :
    Poly d (bitsOf (Pt.z B : Pt I J K L L' → _)) ≤ Via Pt.v * Poly d (bitsOf Pt.u) := by
  refine (Poly.le_mul (V := bitsOf Pt.v) (W := bitsOf Pt.u) (bitsOf_le fun l => ?_) d).trans
    (mul_le_mul' (Via.poly_le (bitsOf_le_via _) d) le_rfl)
  exact Submodule.add_mem_sup (Submodule.mem_sup_left (bit_mem_bitsOf Pt.v (Sum.inr l)))
    (mul_le_mul' bitsOf_t_le le_rfl (bilin_mem_mul B Pt.t Pt.u l))

/-- When the degree in `(t, w)` is small, the referee's mask reduces the degree in `u`. -/
private theorem distributed_mask [Fintype I] [Fintype J] [Fintype K] [Fintype L] {g r T T' D N : ℕ}
    (hB : IsMonomialMask g B) (hN : Fintype.card (I ⊕ L) ≤ N) (h₁ : shrink g (T + D) ≤ T') (h₂ : g * D ≤ T')
    (h : Distributed B B' r (D + T') N) : Distributed B B' r T D := by
  intro R hR
  have hsub : Term B' R T D ≤
      Known B' R * Poly D (bitsOf (Pt.z B)) * Poly D (bitsOf Pt.t) * Poly (T + D) (bitsOf Pt.u) :=
    calc Term B' R T D ≤ Known B' R * Poly T (bitsOf Pt.u) *
          (Poly D (bitsOf (Pt.z B)) * (Poly D (bitsOf Pt.t) * Poly D (bitsOf Pt.u))) :=
          mul_le_mul' le_rfl (poly_v_le D)
      _ = Known B' R * Poly D (bitsOf (Pt.z B)) * Poly D (bitsOf Pt.t) *
          (Poly T (bitsOf Pt.u) * Poly D (bitsOf Pt.u)) := by ring
      _ ≤ _ := mul_le_mul' le_rfl (Poly.mul_le _)
  have hvis : Via (fun x : Pt I J K L L' => (x.u, x.z B)) ≤ RefereeView B B' :=
    Via.le_via fun _ _ e => by
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩
  have href : Known B' R * Poly D (bitsOf (Pt.z B)) ≤ RefereeView B B' :=
    Via.mul_le (known_le_refereeView R) (Via.poly_le ((bitsOf_le_via _).trans
      ((Via.le_via fun _ _ e => (Prod.mk.inj e).2).trans hvis)) D)
  have hrest : Known B' R * Poly D (bitsOf (Pt.z B)) *
      (Via (fun x => (x.t, x.w)) * Poly T' (bitsOf Pt.u)) ≤ Views B B' :=
    calc _ ≤ Known B' R * (Via Pt.v * Poly D (bitsOf Pt.u)) * (Via Pt.v * Poly T' (bitsOf Pt.u)) :=
          mul_le_mul' (mul_le_mul' le_rfl (poly_z_le D)) (mul_le_mul' (Via.le_via fun _ _ e =>
            Prod.ext (funext fun i => congrFun e (Sum.inl i)) (funext fun l => congrFun e (Sum.inr l))) le_rfl)
      _ = Known B' R * (Poly D (bitsOf Pt.u) * Poly T' (bitsOf Pt.u)) * (Via Pt.v * Via Pt.v) := by ring
      _ ≤ Term B' R (D + T') N :=
          mul_le_mul' (mul_le_mul' le_rfl (Poly.mul_le _)) ((Via.mul_le le_rfl le_rfl).trans (via_le_poly _ hN))
      _ ≤ _ := h R hR
  refine hsub.trans (mul_poly_mul_poly_le fun ψ hψ S hS E hE => ?_)
  rw [mul_assoc]
  rcases S.eq_empty_or_nonempty with rfl | h0
  · refine Submodule.mem_sup_left (Via.mul_mem (href hψ) (hvis fun _ _ e => ?_))
    simp only [Pi.mul_apply, monom, Finset.prod_empty, (Prod.mk.inj e).1]
  by_cases hE' : g * S.card ≤ E.card
  · obtain ⟨f₁, hf₁, f₂, hf₂, e⟩ := Submodule.mem_sup.1 (hB.monom_mem Pt.t Pt.u Pt.w h0.card_pos hE')
    rw [← e, mul_add]
    exact add_mem (Submodule.mem_sup_left (Via.mul_mem (href hψ) (hvis hf₁))) (hrest (Submodule.mul_mem_mul hψ
      (mul_le_mul' le_rfl (Poly.mono ((shrink_mono g hE).trans h₁) le_rfl) hf₂)))
  · refine hrest (Submodule.mul_mem_mul hψ (Submodule.mul_mem_mul (fun _ _ e => ?_) (monom_mem_poly _ ?_)))
    · simp only [(Prod.mk.inj e).1]
    · exact (not_le.1 hE').le.trans ((Nat.mul_le_mul_left g hS).trans h₂)

private theorem Distributed.mono {r r' T T' d d' : ℕ} (h : Distributed B B' r T d) (hr : r' ≤ r)
    (hT : T' ≤ T) (hd : d' ≤ d) : Distributed B B' r' T' d' :=
  fun R hR => (term_mono subset_rfl hT hd).trans (h R (hR.trans hr))

/-- Bound on the degree in `u` after one phase, where `g = h + 1`, `D = g q` and `8 g ^ 3 q ≤ T`. -/
private theorem phase_bound {h T q : ℕ} (hq : 8 * (h + 1) ^ 3 * q ≤ T) :
    (h + 1) * q + max (shrink (h + 1) (T + (h + 1) * q)) ((h + 1) * ((h + 1) * q)) ≤ shrink (2 * h + 1 + 1) T := by
  refine (Nat.le_div_iff_mul_le (by omega)).2 ?_
  rw [Nat.add_sub_cancel]
  have h1 : (h + 1) * shrink (h + 1) (T + (h + 1) * q) ≤ h * (T + (h + 1) * q) := Nat.mul_div_le _ _
  generalize shrink (h + 1) (T + (h + 1) * q) = y at h1 ⊢
  have h2 : T ≤ (2 * h + 1) * T := Nat.le_mul_of_pos_left _ (by omega)
  have := Nat.zero_le q
  have := Nat.zero_le (h * q)
  have := Nat.zero_le (h ^ 2 * q)
  have := Nat.zero_le (h ^ 3 * q)
  rcases max_choice y ((h + 1) * ((h + 1) * q)) with e | e <;> rw [e] <;> linarith

/-- One phase, in which the degree in `u` decreases while at most `h n` players retire. -/
private theorem distributed_phase [Fintype I] [Fintype J] [Fintype K] [Fintype L] {h n r T N : ℕ} (hh : 0 < h)
    (hB : IsMonomialMask (h + 1) B) (hB' : IsMonomialMask (h + 1) B') (hN : Fintype.card (I ⊕ L) ≤ N) (hn : N < 2 ^ n)
    (hr : r + h * n + 8 * (h + 1) ^ 3 ≤ Fintype.card K)
    (H : Distributed B B' (r + h * n) (shrink (2 * h + 1 + 1) T) N) : Distributed B B' r T N := by
  set a := 8 * (h + 1) ^ 3
  have ha : 0 < a := by positivity
  refine Distributed.mono (shrink_descent (c := 1) (M := r + h * n) hh
    (P := fun r d => Distributed B B' r T (max ((h + 1) * (T / a)) d)) (fun r' hr' => ?_)
    (fun r' d hr' => distributed_retire hB' ha (by omega)) hn (by omega)) le_rfl le_rfl (le_max_right _ _)
  rw [Nat.max_zero]
  exact distributed_mask hB hN (le_max_left _ _) (le_max_right _ _)
    (H.mono hr' (phase_bound (Nat.mul_div_le T a)) le_rfl)

end Referee

open Referee in
/-- The referee lemma, where every string has at most `2 ^ n` bits. -/
theorem isReferee_of_isMonomialMask {I J K L L' : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    [Fintype L] {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n)
    {B : (I → F2) →ₗ[F2] (K × J → F2) →ₗ[F2] (L → F2)} {B' : (J → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2)}
    (hB : IsMonomialMask g B) (hB' : IsMonomialMask g B')
    (hJ : Fintype.card K * Fintype.card J ≤ 2 ^ n) (hI : Fintype.card I + Fintype.card L ≤ 2 ^ n)
    (hK : 8 * g ^ 3 + 8 * (g * n) ^ 2 ≤ Fintype.card K) : IsReferee B B' := by
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  have hlt : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hN : Fintype.card (I ⊕ L) ≤ 2 ^ n := by simpa using hI
  have hpos : 0 < 8 * (h + 1) ^ 3 := by positivity
  have hM : h * (n + 1) * ((2 * h + 1) * (n + 1)) ≤ 8 * ((h + 1) * n) ^ 2 :=
    calc _ ≤ (h + 1) * (2 * n) * ((2 * (h + 1)) * (2 * n)) := by gcongr <;> omega
      _ = _ := by ring
  have hdone : Distributed B B' 0 (2 ^ n) (2 ^ n) :=
    shrink_descent (h := 2 * h + 1) (c := h * (n + 1)) (M := 8 * ((h + 1) * n) ^ 2) (by omega)
      (P := fun r T => Distributed B B' r T (2 ^ n)) (fun r hr => distributed_zero (by omega) _)
      (fun r T hr => distributed_phase (by omega) hB hB' hN hlt (by omega)) hlt (by omega)
  intro Φ
  have hΦ : (fun x : Pt I J K L L' => Φ x.t x.u) ∈ Views B B' := by
    have hdeg : ∀ t, DegLE (Φ t) (2 ^ n) := fun t => .of_card_le (by simpa using hJ) _
    have ht : Via Pt.t ≤ Poly (2 ^ n) (bitsOf (Pt.v : Pt I J K L L' → _)) :=
      le_trans (Via.le_via fun _ _ e => funext fun i => congrFun e (Sum.inl i)) (via_le_poly Pt.v hN)
    have hone : (1 : Pt I J K L L' → F2) ∈ Known B' ∅ := fun _ _ _ => rfl
    have := Submodule.mul_mem_mul hone (mul_le_mul' ht le_rfl (family_mem_mul hdeg Pt.t Pt.u))
    rw [one_mul, mul_comm (Poly _ _), ← mul_assoc] at this
    exact hdone ∅ le_rfl this
  obtain ⟨f₀, hf₀, f₁, hf₁, e⟩ := Submodule.mem_sup.1 hΦ
  obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := Finset.univ) PlayerView f₁).1 (by simpa using hf₁)
  obtain ⟨Φ₀, h₀⟩ := Via.exists_eq hf₀
  choose Φ₁ h₁ using fun k => Via.exists_eq (μ k).2
  refine ⟨fun u z z' => Φ₀ (u, z, z'), fun k t w w' u => Φ₁ k (t, w, w', u), fun t u w w' => ?_⟩
  have := congrFun e ⟨t, u, w, w'⟩
  simp only [Pi.add_apply, Finset.sum_apply, h₀, h₁] at this
  exact this.symm

end Pke.NormalForm
