import ThreeXors.Compression.RunningTime.CircuitForOneEntry
import ThreeXors.IndependentFactors.Shifts.NoiseFactors.CountingTermsAndPosts
import ThreeXors.Pads.TwoPartDecomposition.FunctionsOfView
import ThreeXors.Pads.TwoPartDecomposition.MasksAndLookupMatrices
import ThreeXors.PublicKeys.PathHiding.PuncturingNodeKey

/-! # A referee and players

A form of Lemma 17.11 (`refereeSt`). Every function of a pointer `t` and its team `u` is shared out between the referee
and the players, up to coefficients of low degree.

A term of low degree in `u` goes to a player. Any other term passes through phases. In a phase, players lower its degree
in `(t, w)` with their exposing maps, and each is used up in doing so. Then the referee's map lowers its degree in `u`
by a constant fraction. -/

open scoped Classical

noncomputable section
namespace Pke.LookupMatrices
open Pke.NormalForm

/-- A member of this product of spaces is a polynomial of degree at most `ρ` in `t`, with coefficients that are
functions of `v`. -/
theorem exists_monomial_expansion {Ω X ι : Type} [Fintype ι] {v : Ω → X} {t : Ω → ι → F2} {ρ : ℕ} {f : Ω → F2}
    (hf : f ∈ Via v * NormalForm.Poly ρ (bitsOf t)) :
    ∃ Φ : Finset ι → X → F2, (∀ E, ρ < E.card → Φ E = 0) ∧ ∀ x, f x = ∑ E, monom E (t x) * Φ E (v x) := by
  classical
  -- The functions with such an expansion form a space, so it suffices to test monomials.
  let G : Submodule F2 (Ω → F2) :=
    { carrier := {f | ∃ Φ : Finset ι → X → F2, (∀ E, ρ < E.card → Φ E = 0) ∧ ∀ x, f x = ∑ E, monom E (t x) * Φ E (v x)}
      add_mem' := by
        rintro a b ⟨Φ, z, e⟩ ⟨Ψ, z', e'⟩
        refine ⟨fun E => Φ E + Ψ E, fun E h => by simp only [z E h, z' E h, add_zero], fun x => ?_⟩
        simp only [Pi.add_apply, e, e', mul_add, Finset.sum_add_distrib]
      zero_mem' := ⟨fun _ => 0, fun _ _ => rfl, fun x => by simp⟩
      smul_mem' := by
        rintro c a ⟨Φ, z, e⟩
        refine ⟨fun E y => c * Φ E y, fun E h => funext fun y => by simp [z E h], fun x => ?_⟩
        rw [Pi.smul_apply, smul_eq_mul, e, Finset.mul_sum]
        exact Finset.sum_congr rfl fun E _ => by ring }
  refine mul_poly_le (G := G) (fun a ha S hS => ?_) hf
  obtain ⟨Φ, hΦ⟩ := Via.exists_eq ha
  refine ⟨fun E => if E = S then Φ else 0, fun E h => ite_eq_right (by rintro rfl; omega), fun x => ?_⟩
  beta_reduce
  rw [Finset.sum_eq_single S (fun E _ h => by rw [ite_eq_right h]; exact mul_zero _) (fun h => absurd (Finset.mem_univ _) h),
    ite_eq_left rfl, Pi.mul_apply, hΦ, mul_comm]

/-- A known factor can be taken into the known coefficients. -/
theorem mul_mem_via_mul {Ω X : Type} {v : Ω → X} {a f : Ω → F2} {W P : Submodule F2 (Ω → F2)} (ha : a ∈ Via v)
    (hW : W ≤ Via v) (hf : f ∈ W * P) : a * f ∈ Via v * P := by
  have : Via v * (W * P) ≤ Via v * P := by
    rw [← mul_assoc]; exact mul_le_mul' (Via.mul_le le_rfl hW) le_rfl
  exact this (Submodule.mul_mem_mul ha hf)

/-- Definition 17.6(b) as membership in a sum of spaces, with any functions substituted for the three strings
(Lemma 17.5). -/
theorem FMask.monom_mem {Ω I J L : Type} [Fintype I] [Fintype J] {g l M ρ : ℕ}
    {B : (I → F2) →ₗ[F2] (J → F2) →ₗ[F2] (L → F2)} (hB : FMask g l M ρ B) (t : Ω → I → F2) (u : Ω → J → F2)
    (w : Ω → L → F2) {T : Finset I} {S : Finset J} (hT : 0 < T.card) (hS : g * T.card ≤ S.card)
    (hM : M ≤ 2 ^ l * S.card) :
    ((fun x => monom T (t x)) * fun x => monom S (u x)) ∈
      Via (fun x => (u x, w x + B (t x) (u x))) * NormalForm.Poly ρ (bitsOf t) ⊔
      Via (fun x => (t x, w x)) * NormalForm.Poly (shrink g S.card) (bitsOf u) := by
  obtain ⟨V, hz, hV⟩ := hB T S hT hS hM
  -- The error term of the exposing map lies in the second space, and the visible terms in the first.
  have hrest := family_mem_mul (fun p : (I → F2) × (L → F2) => hV p.1 p.2) (fun x => (t x, w x)) u
  refine Submodule.mem_sup.2 ⟨∑ E, (fun x => V E (u x) (w x + B (t x) (u x))) * fun x => monom E (t x),
    Submodule.sum_mem _ fun E _ => ?_, _, hrest, ?_⟩
  · by_cases hE : E.card ≤ ρ
    · exact Submodule.mul_mem_mul (fun x x' h => congrArg (fun p => V E p.1 p.2) h) (monom_mem_poly t hE)
    · rw [show (fun x => V E (u x) (w x + B (t x) (u x))) = 0 from funext fun x => by
        rw [hz E (not_le.1 hE)]; rfl, zero_mul]
      exact zero_mem _
  · ext x
    have : (∑ E, (fun x => V E (u x) (w x + B (t x) (u x))) * fun x => monom E (t x)) x =
        ∑ E, monom E (t x) * V E (u x) (w x + B (t x) (u x)) := by
      rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun E _ => mul_comm _ _
    rw [Pi.add_apply, this]
    simp only [Pi.mul_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- Since `h` steps halve a number, `h n` steps divide it by `2 ^ n`. -/
theorem shrink_iterate_le_threshold {h : ℕ} (hh : 0 < h) (θ n : ℕ) {x : ℕ} (hx : x ≤ 2 ^ n * θ) :
    (shrink (h + 1))^[h * n] x ≤ θ := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply]
    refine ih ?_
    have := shrink_iterate_le h h x
    have h2 : 2 * (shrink (h + 1))^[h] x ≤ x := Nat.le_of_mul_le_mul_left (by linarith) hh
    rw [pow_succ, mul_right_comm] at hx
    omega

/-- Induction along a geometric descent to the threshold `θ`. Each step spends `c` from a budget `M`, of which `r` has
been spent, and at most `h n` steps are needed. The budget will count used players. -/
theorem geometric_induction {h n c M θ : ℕ} (hh : 0 < h) {P : ℕ → ℕ → Prop} (base : ∀ r ≤ M, ∀ x ≤ θ, P r x)
    (step : ∀ r x, θ < x → r + c ≤ M → P (r + c) (shrink (h + 1) x) → P r x) {r x : ℕ} (hx : x ≤ 2 ^ n * θ)
    (hr : r + c * (h * n) ≤ M) : P r x := by
  have key : ∀ m r x, (shrink (h + 1))^[m] x ≤ θ → r + c * m ≤ M → P r x := by
    intro m
    induction m with
    | zero => intro r x hx hr; exact base r (by simpa using hr) x hx
    | succ m ih =>
      intro r x hx hr
      rw [Nat.mul_succ] at hr
      by_cases s : x ≤ θ
      · exact base r (by omega) x s
      · exact step r x (by omega) (by omega) (ih _ _ hx (by omega))
  exact key _ r x (shrink_iterate_le_threshold hh θ n hx) hr

end Pke.LookupMatrices
namespace Pke.LookupMatrices
open Pke.NormalForm
namespace RefereeStep
variable {I J K L L' : Type}

/-- The variables of the game: the pointer `t`, the blocks `u` of its team, and the masking strings `w` and `w'` for the
two bilinear maps. -/
structure Pt (I J K L L' : Type) where
  t : I → F2
  u : K × J → F2
  w : L → F2
  w' : K → L' → F2

/-- The joint string `(t, w)`. -/
def Pt.v (x : Pt I J K L L') : I ⊕ L → F2 := Sum.elim x.t x.w

/-- The block of the player `k`. -/
def Pt.block (k : K) (x : Pt I J K L L') : J → F2 := fun j => x.u (k, j)

variable [DecidableEq K] (B : (I → F2) →ₗ[F2] (K × J → F2) →ₗ[F2] (L → F2))
  (B' : (J → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2))

/-- The masked output ζ of the referee's map. -/
def Pt.z (x : Pt I J K L L') : L → F2 := x.w + B x.t x.u

/-- The masked output ζₖ of the map of the player `k`, which the referee sees as well. -/
def Pt.zk (k : K) (x : Pt I J K L L') : L' → F2 := x.w' k + B' (x.block k) x.v

/-- What the referee knows: the functions of the blocks and of all the masked outputs. -/
def RefereeView : Submodule F2 (Pt I J K L L' → F2) := Via fun x => (x.u, x.z B, fun k => x.zk B' k)

/-- What the player `k` knows: the functions of everything but the block `k`. -/
def PlayerView (k : K) : Submodule F2 (Pt I J K L L' → F2) :=
  Via fun x => (x.t, x.w, x.w', fun p : K × J => if p.1 = k then 0 else x.u p)

/-- The right side of (17.5): the sums of functions that single parties know, with coefficients of degree at most `ρ` in
the pointer or in the player's own block. -/
def Views (ρ : ℕ) : Submodule F2 (Pt I J K L L' → F2) :=
  RefereeView B B' * NormalForm.Poly ρ (bitsOf Pt.t) ⊔ ⨆ k, PlayerView k * NormalForm.Poly ρ (bitsOf (Pt.block k))

/-- The functions of the blocks and masked outputs of the used players `R`. The referee knows them, and so does every
other player. -/
def Known (R : Finset K) : Submodule F2 (Pt I J K L L' → F2) :=
  Via fun x (k : R) => (x.block k.1, x.zk B' k.1)

/-- The span of the terms with the used players `R`, of degree at most `T` in `u` and at most `d` in `(t, w)`. A factor
from `Known` does not count toward the degrees. -/
def Term (R : Finset K) (T d : ℕ) : Submodule F2 (Pt I J K L L' → F2) :=
  Known B' R * NormalForm.Poly T (bitsOf Pt.u) * NormalForm.Poly d (bitsOf Pt.v)

/-- All terms of the degrees `T` and `d`, with at most `r` used players, can be shared out among the parties. -/
def Distributed (ρ r T d : ℕ) : Prop := ∀ R : Finset K, R.card ≤ r → Term B' R T d ≤ Views B B' ρ

variable {B B'} {ρ : ℕ}

theorem playerView_mul_poly_le_views (k : K) : PlayerView k * NormalForm.Poly ρ (bitsOf (Pt.block k)) ≤ Views B B' ρ :=
  le_sup_of_le_right
    (le_iSup (fun k => PlayerView (I := I) (L := L) (L' := L') k * NormalForm.Poly ρ (bitsOf (Pt.block k))) k)

theorem playerView_le_views (k : K) : PlayerView k ≤ Views B B' ρ := fun a ha =>
  playerView_mul_poly_le_views k (mul_one a ▸ Submodule.mul_mem_mul ha (Poly.one_mem _ _))

theorem refereeView_le_views : RefereeView B B' ≤ Views B B' ρ := fun a ha =>
  Submodule.mem_sup_left (mul_one a ▸ Submodule.mul_mem_mul ha (Poly.one_mem _ _))

/-- When two points look the same to the player `k`. -/
theorem playerView_iff {k : K} {x x' : Pt I J K L L'} :
    (x.t, x.w, x.w', fun p : K × J => if p.1 = k then 0 else x.u p) =
      (x'.t, x'.w, x'.w', fun p : K × J => if p.1 = k then 0 else x'.u p) ↔
    x.t = x'.t ∧ x.w = x'.w ∧ x.w' = x'.w' ∧ ∀ p : K × J, p.1 ≠ k → x.u p = x'.u p := by
  simp only [Prod.mk.injEq, funext_iff (f := fun p : K × J => if p.1 = k then 0 else x.u p)]
  refine and_congr_right' (and_congr_right' (and_congr_right' (forall_congr' fun p => ?_)))
  by_cases h : p.1 = k <;> simp [h]

omit [DecidableEq K] in
theorem known_le_refereeView (R : Finset K) : Known B' R ≤ RefereeView B B' := by
  refine Via.le_via fun x x' h => funext fun k => ?_
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨by unfold Pt.block; rw [h.1], congrFun h.2.2 k⟩

theorem known_le_playerView {R : Finset K} {k : K} (hk : k ∉ R) : Known B' R ≤ PlayerView k := by
  refine Via.le_via fun x x' h => funext fun k' => ?_
  obtain ⟨ht, hw, hw', hu⟩ := playerView_iff.1 h
  have : x.block k'.1 = x'.block k'.1 := funext fun j => hu _ fun e => hk (e ▸ k'.2)
  simp only [Pt.zk, Pt.v, ht, hw, hw', this]

omit [DecidableEq K] in
theorem known_mono {R R' : Finset K} (h : R ⊆ R') : Known B' R ≤ Known B' R' :=
  Via.le_via fun _ _ e => funext fun k => congrFun e ⟨k.1, h k.2⟩

omit [DecidableEq K] in
theorem term_mono {R R' : Finset K} {T T' d d' : ℕ} (hR : R ⊆ R') (hT : T ≤ T') (hd : d ≤ d') :
    Term B' R T d ≤ Term B' R' T' d' :=
  mul_le_mul' (mul_le_mul' (known_mono hR) (Poly.mono hT le_rfl)) (Poly.mono hd le_rfl)

/-- A monomial in the strings of players other than `k` is a function of the view of player `k`. -/
theorem monom_mem_playerView {k : K} {S : Finset (K × J)} (hS : ∀ p ∈ S, p.1 ≠ k) :
    (fun x : Pt I J K L L' => monom S x.u) ∈ PlayerView k :=
  fun _ _ h => Finset.prod_congr rfl fun p hp => (playerView_iff.1 h).2.2.2 p (hS p hp)

/-- A player sees the pointer and the masking strings. -/
theorem via_le_playerView (k : K) : Via (fun x : Pt I J K L L' => (x.v, x.w' k)) ≤ PlayerView k := by
  refine Via.le_via fun x x' h => ?_
  obtain ⟨ht, hw, hw', -⟩ := playerView_iff.1 h
  simp only [Pt.v, ht, hw, hw']

theorem monom_v_mem_playerView (k : K) (D : Finset (I ⊕ L)) :
    (fun x : Pt I J K L L' => monom D x.v) ∈ PlayerView k :=
  via_le_playerView k fun _ _ h => by rw [(Prod.mk.inj h).1]

/-- A monomial is the product of the factor of player `k` and the factor of the remaining players. -/
theorem monom_split [DecidableEq J] (k : K) (S : Finset (K × J)) (x : Pt I J K L L') :
    monom S x.u = monom {p ∈ S | p.1 ≠ k} x.u * monom (Finset.image Prod.snd {p ∈ S | p.1 = k}) (x.block k) := by
  unfold monom
  rw [Finset.prod_image, mul_comm, ← Finset.prod_filter_mul_prod_filter_not S (fun p => p.1 = k)]
  · congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Pt.block, ← (Finset.mem_filter.1 hp).2]
  · intro p hp q hq e
    exact Prod.ext ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm) e

/-- Case (1) of the paper's proof: a term of low degree in `u` goes to any unused player. -/
theorem distributed_low [Fintype K] {r T : ℕ} (hr : r < Fintype.card K) (hT : T ≤ ρ) (d : ℕ) :
    Distributed B B' ρ r T d := by
  classical
  intro R hR
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := Finset.univ) (hR.trans_lt hr)
  refine mul_poly_mul_poly_le fun a ha S hS D _ => playerView_mul_poly_le_views k ?_
  have e : ((a * fun x => monom S x.u) * fun x => monom D x.v) =
      ((a * fun x => monom {p ∈ S | p.1 ≠ k} x.u) * fun x => monom D x.v) *
        fun x : Pt I J K L L' => monom (Finset.image Prod.snd {p ∈ S | p.1 = k}) (x.block k) := by
    ext x
    simp only [Pi.mul_apply, monom_split k S x]
    ring
  rw [e]
  exact Submodule.mul_mem_mul (Via.mul_mem (Via.mul_mem (known_le_playerView hk ha)
    (monom_mem_playerView fun p hp => (Finset.mem_filter.1 hp).2)) (monom_v_mem_playerView k D))
    (monom_mem_poly _ ((Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (hS.trans hT)))

/-- Case (4) of the paper's proof. Among at least `a` unused players, one has at most `T / a` of the degree in `u`. That
player's map lowers the degree in `(t, w)`, and the player is used up. -/
theorem distributed_use_player [Fintype I] [Fintype J] [Fintype K] [Fintype L] {g a r T d l M' : ℕ}
    (hB' : FMask g l M' ρ B') (hM : M' ≤ 2 ^ l * (g * (T / a)))
    (ha : 0 < a) (hr : r + a ≤ Fintype.card K) (h : Distributed B B' ρ (r + 1) T (max (g * (T / a)) (shrink g d))) :
    Distributed B B' ρ r T (max (g * (T / a)) d) := by
  classical
  intro R hR
  refine mul_poly_mul_poly_le fun ψ hψ S hS D hD => ?_
  -- Nothing is needed if the degree in (t, w) is already small.
  by_cases hD' : D.card ≤ g * (T / a)
  · exact h R (by omega) (Submodule.mul_mem_mul (Submodule.mul_mem_mul hψ (monom_mem_poly _ hS))
      (monom_mem_poly _ (hD'.trans (le_max_left _ _))))
  -- Find an unused player k with a small share S₁ of the monomial in u. That player knows the rest of the term.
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
      (ψ * fun x => monom S₀ x.u) * ((fun x => monom S₁ (x.block k)) * fun x => monom D x.v) := by
    ext x
    simp only [Pi.mul_apply, monom_split k S x, mul_assoc, S₀, S₁]
  rw [hsplit]
  rcases S₁.eq_empty_or_nonempty with h0 | h0
  · refine playerView_le_views k (Via.mul_mem hplay (Via.mul_mem ?_ (monom_v_mem_playerView k D)))
    exact fun _ _ _ => by simp [h0, monom]
  -- The player's map splits the term. The visible part goes to the player.
  have hmask := hB'.monom_mem (Pt.block k) Pt.v (Pt.zk B' k) (S := D) h0.card_pos
    ((Nat.mul_le_mul_left g hS₁).trans (not_le.1 hD').le) (hM.trans (Nat.mul_le_mul_left _ (not_le.1 hD').le))
  obtain ⟨f₁, hf₁, f₂, hf₂, e⟩ := Submodule.mem_sup.1 hmask
  rw [← e, mul_add]
  refine add_mem (playerView_mul_poly_le_views k (mul_mem_via_mul hplay (via_le_playerView k) ?_))
    (h (insert k R) ?_ ?_)
  · simpa only [Pt.zk, add_add_cancel_right] using hf₁
  · exact (Finset.card_insert_le _ _).trans (by omega)
  -- The other part has a lower degree in (t, w), and a factor that only the others and the referee know.
  have hd : shrink g D.card ≤ max (g * (T / a)) (shrink g d) :=
    (shrink_mono g (by omega : D.card ≤ d)).trans (le_max_right _ _)
  have hkn : Via (fun x => (x.block k, x.zk B' k)) ≤ Known B' (insert k R) :=
    Via.le_via fun _ _ e => congrFun e ⟨k, Finset.mem_insert_self _ _⟩
  have hle : Known B' R * NormalForm.Poly T (bitsOf Pt.u) * (Via (fun x => (x.block k, x.zk B' k)) *
      NormalForm.Poly (shrink g D.card) (bitsOf Pt.v)) ≤ Term B' (insert k R) T (max (g * (T / a)) (shrink g d)) := by
    rw [← mul_assoc, mul_right_comm (Known B' R)]
    exact mul_le_mul' (mul_le_mul' (Via.mul_le (known_mono (Finset.subset_insert _ _)) hkn) le_rfl)
      (Poly.mono hd le_rfl)
  exact hle (Submodule.mul_mem_mul (Submodule.mul_mem_mul hψ (monom_mem_poly _ hS₀)) hf₂)

end RefereeStep

end Pke.LookupMatrices
namespace Pke.LookupMatrices
open Pke.NormalForm
namespace RefereeStep
variable {I J K L L' : Type} [DecidableEq K] {B : (I → F2) →ₗ[F2] (K × J → F2) →ₗ[F2] (L → F2)}
  {B' : (J → F2) →ₗ[F2] (I ⊕ L → F2) →ₗ[F2] (L' → F2)} {ρ : ℕ}

omit [DecidableEq K] in
theorem bitsOf_t_le : bitsOf Pt.t ≤ bitsOf (Pt.v : Pt I J K L L' → _) :=
  bitsOf_le fun i => bit_mem_bitsOf Pt.v (Sum.inl i)

omit [DecidableEq K] in
/-- The substitution `w = ζ + B t u`. -/
theorem poly_v_le [Fintype I] [Fintype J] [Fintype K] (d : ℕ) :
    NormalForm.Poly d (bitsOf (Pt.v : Pt I J K L L' → _)) ≤
      NormalForm.Poly d (bitsOf (Pt.z B)) * (NormalForm.Poly d (bitsOf Pt.t) * NormalForm.Poly d (bitsOf Pt.u)) := by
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
theorem poly_z_le [Fintype I] [Fintype J] [Fintype K] (d : ℕ) :
    NormalForm.Poly d (bitsOf (Pt.z B : Pt I J K L L' → _)) ≤ Via Pt.v * NormalForm.Poly d (bitsOf Pt.u) := by
  refine (Poly.le_mul (V := bitsOf Pt.v) (W := bitsOf Pt.u) (bitsOf_le fun l => ?_) d).trans
    (mul_le_mul' (Via.poly_le (bitsOf_le_via _) d) le_rfl)
  exact Submodule.add_mem_sup (Submodule.mem_sup_left (bit_mem_bitsOf Pt.v (Sum.inr l)))
    (mul_le_mul' bitsOf_t_le le_rfl (bilin_mem_mul B Pt.t Pt.u l))

/-- Case (3) of the paper's proof. If the degree in `(t, w)` is small, then the referee's map lowers the degree in `u`.
Afterward only the trivial bound `N` holds for the degree in `(t, w)`. -/
theorem distributed_use_referee [Fintype I] [Fintype J] [Fintype K] [Fintype L] {g r T T' D N l M : ℕ}
    (hB : FMask g l M ρ B) (h₃ : M ≤ 2 ^ l * T') (hN : Fintype.card (I ⊕ L) ≤ N) (h₁ : shrink g (T + D) ≤ T')
    (h₂ : g * D ≤ T') (h : Distributed B B' ρ r (D + T') N) : Distributed B B' ρ r T D := by
  intro R hR
  -- Substitute w = ζ + B t u, which leaves monomials in t and u times a factor that the referee knows.
  have hsub : Term B' R T D ≤
      Known B' R * NormalForm.Poly D (bitsOf (Pt.z B)) * NormalForm.Poly D (bitsOf Pt.t) *
      NormalForm.Poly (T + D) (bitsOf Pt.u) :=
    calc Term B' R T D ≤ Known B' R * NormalForm.Poly T (bitsOf Pt.u) *
          (NormalForm.Poly D (bitsOf (Pt.z B)) * (NormalForm.Poly D (bitsOf Pt.t) * NormalForm.Poly D (bitsOf Pt.u))) :=
          mul_le_mul' le_rfl (poly_v_le D)
      _ = Known B' R * NormalForm.Poly D (bitsOf (Pt.z B)) * NormalForm.Poly D (bitsOf Pt.t) *
          (NormalForm.Poly T (bitsOf Pt.u) * NormalForm.Poly D (bitsOf Pt.u)) := by ring
      _ ≤ _ := mul_le_mul' le_rfl (Poly.mul_le _)
  have hvis : Via (fun x : Pt I J K L L' => (x.u, x.z B)) ≤ RefereeView B B' :=
    Via.le_via fun _ _ e => by
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩
  have href : Known B' R * NormalForm.Poly D (bitsOf (Pt.z B)) ≤ RefereeView B B' :=
    Via.mul_le (known_le_refereeView R) (Via.poly_le ((bitsOf_le_via _).trans
      ((Via.le_via fun _ _ e => (Prod.mk.inj e).2).trans hvis)) D)
  -- If the degree in u is down to T', substitute back and use the hypothesis.
  have hrest : Known B' R * NormalForm.Poly D (bitsOf (Pt.z B)) *
      (Via (fun x => (x.t, x.w)) * NormalForm.Poly T' (bitsOf Pt.u)) ≤ Views B B' ρ :=
    calc _ ≤ Known B' R * (Via Pt.v * NormalForm.Poly D (bitsOf Pt.u)) *
           (Via Pt.v * NormalForm.Poly T' (bitsOf Pt.u)) :=
          mul_le_mul' (mul_le_mul' le_rfl (poly_z_le D)) (mul_le_mul' (Via.le_via fun _ _ e =>
            Prod.ext (funext fun i => congrFun e (Sum.inl i)) (funext fun l => congrFun e (Sum.inr l))) le_rfl)
      _ = Known B' R * (NormalForm.Poly D (bitsOf Pt.u) * NormalForm.Poly T' (bitsOf Pt.u)) *
          (Via Pt.v * Via Pt.v) := by ring
      _ ≤ Term B' R (D + T') N :=
          mul_le_mul' (mul_le_mul' le_rfl (Poly.mul_le _)) ((Via.mul_le le_rfl le_rfl).trans (via_le_poly _ hN))
      _ ≤ _ := h R hR
  -- Each pair of monomials is known to the referee, or is split by the exposing map, or already has low degree in u.
  refine hsub.trans (mul_poly_mul_poly_le fun ψ hψ S hS E hE => ?_)
  rw [mul_assoc]
  rcases S.eq_empty_or_nonempty with rfl | h0
  · refine refereeView_le_views (Via.mul_mem (href hψ) (hvis fun _ _ e => ?_))
    simp only [Pi.mul_apply, monom, Finset.prod_empty, (Prod.mk.inj e).1]
  by_cases hE' : g * S.card ≤ E.card ∧ M ≤ 2 ^ l * E.card
  · obtain ⟨f₁, hf₁, f₂, hf₂, e⟩ := Submodule.mem_sup.1 (hB.monom_mem Pt.t Pt.u Pt.w h0.card_pos hE'.1 hE'.2)
    rw [← e, mul_add]
    exact add_mem (Submodule.mem_sup_left (mul_mem_via_mul (href hψ) hvis hf₁)) (hrest (Submodule.mul_mem_mul hψ
      (mul_le_mul' le_rfl (Poly.mono ((shrink_mono g hE).trans h₁) le_rfl) hf₂)))
  · refine hrest (Submodule.mul_mem_mul hψ (Submodule.mul_mem_mul (fun _ _ e => ?_) (monom_mem_poly _ ?_)))
    · simp only [(Prod.mk.inj e).1]
    · by_contra c
      have c' : T' ≤ E.card := (not_le.1 c).le
      exact hE' ⟨((Nat.mul_le_mul_left g hS).trans h₂).trans c', h₃.trans (Nat.mul_le_mul_left _ c')⟩

theorem Distributed.mono {r r' T T' d d' : ℕ} (h : Distributed B B' ρ r T d) (hr : r' ≤ r)
    (hT : T' ≤ T) (hd : d' ≤ d) : Distributed B B' ρ r' T' d' :=
  fun R hR => (term_mono subset_rfl hT hd).trans (h R (hR.trans hr))

/-- A phase lowers the degree in `u` by a fraction `1 / (2 g)`, where `g = h + 1`, once the degree in `(t, w)` is down
to `g q`. -/
theorem phase_bound {h T q : ℕ} (hq : 8 * (h + 1) ^ 3 * q ≤ T) :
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

/-- One phase: at most `h l` players bring the degree in `(t, w)` far below that in `u`, and then the referee lowers the
degree in `u`. -/
theorem distributed_phase [Fintype I] [Fintype J] [Fintype K] [Fintype L] {h l r T M M' : ℕ} (hh : 0 < h)
    (hB : FMask (h + 1) l M ρ B) (hB' : FMask (h + 1) l M' ρ B') (hN : Fintype.card (I ⊕ L) ≤ M') (hMM : M ≤ M')
    (hT : M' ≤ 2 ^ l * ((h + 1) * (T / (8 * (h + 1) ^ 3)))) (hr : r + h * l + 8 * (h + 1) ^ 3 ≤ Fintype.card K)
    (H : Distributed B B' ρ (r + h * l) (shrink (2 * h + 1 + 1) T) M') : Distributed B B' ρ r T M' := by
  set a := 8 * (h + 1) ^ 3
  have ha : 0 < a := by positivity
  refine Distributed.mono (geometric_induction (c := 1) (M := r + h * l) (θ := (h + 1) * (T / a)) hh
    (P := fun r d => Distributed B B' ρ r T (max ((h + 1) * (T / a)) d)) (fun r' hr' x hx => ?_)
    (fun r' d _ hr' => distributed_use_player hB' hT ha (by omega)) hT (by omega)) le_rfl le_rfl (le_max_right _ _)
  rw [max_eq_left hx]
  exact distributed_use_referee hB ((hMM.trans hT).trans (Nat.mul_le_mul_left _
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos h)).trans (le_max_right _ _)))) hN (le_max_left _ _) (le_max_right _ _)
    (H.mono hr' (phase_bound (Nat.mul_div_le T a)) le_rfl)

end RefereeStep

open RefereeStep in
/-- After at most `2 g l` phases, each of which uses at most `g l` players, every term has low degree in `u`. -/
theorem refereeSt : ExposingMapsGiveReferee := by
  refine ⟨8, fun I J K L L' _ _ _ _ _ g l M M' ρ B B' hg hl hB hB' hJ hMM hI hK hρ => ?_⟩
  obtain ⟨h, rfl⟩ : ∃ h, g = h + 1 := ⟨g - 1, by omega⟩
  have hN : Fintype.card (I ⊕ L) ≤ M' := by simpa using hI
  have hpos : 0 < 8 * (h + 1) ^ 3 := by positivity
  have hM : h * l * ((2 * h + 1) * l) ≤ 8 * ((h + 1) * l) ^ 2 :=
    calc _ ≤ (h + 1) * l * ((8 * (h + 1)) * l) := by gcongr <;> omega
      _ = _ := by ring
  have cov : M' ≤ 2 ^ l * (M' / 2 ^ l + 1) := (Nat.lt_mul_div_succ _ (Nat.two_pow_pos l)).le
  -- Run phases until the degree in u is low.
  have hdone : Distributed B B' ρ 0 M M' :=
    geometric_induction (h := 2 * h + 1) (n := l) (c := h * l) (M := 8 * ((h + 1) * l) ^ 2)
      (θ := 8 * (h + 1) ^ 3 * (M' / 2 ^ l + 1)) (by omega) (P := fun r T => Distributed B B' ρ r T M')
      (fun r hr x hx => distributed_low (by omega) (hx.trans hρ) _)
      (fun r T hT hr => distributed_phase (by omega) hB hB' hN hMM (cov.trans (Nat.mul_le_mul_left _
        (((Nat.le_div_iff_mul_le hpos).2 (by rw [mul_comm]; exact hT.le)).trans
           (Nat.le_mul_of_pos_left _ (Nat.succ_pos h))))) (by omega))
      ((hMM.trans cov).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hpos))) (by omega)
  -- Every function of t and u is a sum of terms with no used players.
  intro Φ
  have hΦ : (fun x : Pt I J K L L' => Φ x.t x.u) ∈ Views B B' ρ := by
    have hdeg : ∀ t, DegLE (Φ t) M := fun t => .of_card_le (by simpa using hJ) _
    have ht : Via Pt.t ≤ NormalForm.Poly M' (bitsOf (Pt.v : Pt I J K L L' → _)) :=
      le_trans (Via.le_via fun _ _ e => funext fun i => congrFun e (Sum.inl i)) (via_le_poly Pt.v hN)
    have hone : (1 : Pt I J K L L' → F2) ∈ Known B' ∅ := fun _ _ _ => rfl
    have := Submodule.mul_mem_mul hone (mul_le_mul' ht le_rfl (family_mem_mul hdeg Pt.t Pt.u))
    rw [one_mul, mul_comm (NormalForm.Poly _ _), ← mul_assoc] at this
    exact hdone ∅ le_rfl this
  -- Read off the functions of the referee and the players.
  obtain ⟨f₀, hf₀, f₁, hf₁, e⟩ := Submodule.mem_sup.1 hΦ
  obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := Finset.univ)
    (fun k => PlayerView (I := I) (L := L) (L' := L') k * NormalForm.Poly ρ (bitsOf (Pt.block k))) f₁).1
    (by simpa using hf₁)
  obtain ⟨Φ₀, z₀, h₀⟩ := exists_monomial_expansion hf₀
  choose Φ₁ z₁ h₁ using fun k => exists_monomial_expansion (μ k).2
  refine ⟨fun E u z z' => Φ₀ E (u, z, z'), fun k E t w w' u => Φ₁ k E (t, w, w', u), fun E hE => ?_, fun k E hE => ?_,
    fun t u w w' => ?_⟩
  · funext u z z'; simp only [z₀ E hE]; rfl
  · funext t w w' u; simp only [z₁ k E hE]; rfl
  · have := congrFun e ⟨t, u, w, w'⟩
    simp only [Pi.add_apply, Finset.sum_apply, h₀, h₁] at this
    exact this.symm

end Pke.LookupMatrices
