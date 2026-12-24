import Mathlib
import TriangularMasking
open Finset Classical
namespace LeafProofGame
set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-- A public-coin verifier as a game tree. Each round: prover message in M, uniform challenge in C,
claimed round error eps. -/
inductive Game : Type 1
  | done (acc : Prop) : Game
  | round (M C : Type) (fc : Fintype C) (eps : ℝ) (k : M → C → Game) : Game

/-- Round-by-round doomed state: rejecting leaf, or, whatever is sent, at most an eps fraction of
challenges leaves the doomed set. -/
def Doomed : Game → Prop
  | .done acc => ¬ acc
  | .round _ C fc eps k => ∀ m, (#(@univ C fc |>.filter (fun c => ¬ Doomed (k m c))) : ℝ) ≤ eps * @Fintype.card C fc

/-- An accepted transcript in which no challenge is bad (bad = leaves the doomed set from a doomed state). -/
inductive AcceptNoBad : Game → Prop
  | done {acc : Prop} : acc → AcceptNoBad (.done acc)
  | round {M C fc eps k} (m : M) (c : C) : (Doomed (.round M C fc eps k) → Doomed (k m c)) →
      AcceptNoBad (k m c) → AcceptNoBad (.round M C fc eps k)

theorem not_doomed_of_accept {g : Game} (h : AcceptNoBad g) : ¬ Doomed g := by
  induction h with
  | done a => exact fun h => h a
  | round m c h _ ih => exact fun hd => ih (h hd)

theorem round_doomed {M C : Type} [fc : Fintype C] {eps : ℝ} {k : M → C → Game}
    (h : ∀ m, ∃ B : Finset C, (#B : ℝ) ≤ eps * Fintype.card C ∧ ∀ c, c ∉ B → Doomed (k m c)) :
    Doomed (.round M C fc eps k) := by
  intro m
  obtain ⟨B, hB, hk⟩ := h m
  refine le_trans ?_ hB
  norm_cast
  apply card_le_card
  intro c hc
  by_contra hn
  exact (mem_filter.mp hc).2 (hk c hn)

variable {F : Type} [Field F] [Fintype F]

/-- A round with a field challenge and error n/|F|. -/
noncomputable def rnd (M : Type) (n : ℝ) (k : M → F → Game) : Game :=
  .round M F inferInstance (n / Fintype.card F) k

theorem rnd_doomed {M : Type} {n : ℝ} {k : M → F → Game}
    (h : ∀ m, ∃ B : Finset F, (#B : ℝ) ≤ n ∧ ∀ c, c ∉ B → Doomed (k m c)) : Doomed (rnd M n k) := by
  have hq : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  apply round_doomed
  rwa [div_mul_cancel₀ _ hq.ne']

theorem union_le {Ω C : Type} [Fintype C] (Λ : Finset Ω) (Live : Ω → C → Prop) (d : ℕ)
    (h : ∀ ω ∈ Λ, #{c | Live ω c} ≤ d) : #{c | ∃ ω ∈ Λ, Live ω c} ≤ #Λ * d := by
  refine le_trans (card_le_card (t := Λ.biUnion (fun ω => ({c | Live ω c} : Finset C))) ?_)
    (card_biUnion_le_card_mul _ _ _ h)
  intro c hc
  simpa using hc

/-- Union bound over a fixed candidate list. -/
theorem rnd_list {M Ω : Type} {k : M → F → Game} (Λ : Finset Ω) (L d : ℕ) (hL : #Λ ≤ L)
    (Live : M → Ω → F → Prop) (h : ∀ m, ∀ ω ∈ Λ, ∀ Z : Finset F, (∀ c ∈ Z, Live m ω c) → #Z ≤ d)
    (hk : ∀ m c, (∀ ω ∈ Λ, ¬ Live m ω c) → Doomed (k m c)) : Doomed (rnd M ((d : ℝ) * L) k) := by
  apply rnd_doomed
  intro m
  refine ⟨univ.filter fun c => ∃ ω ∈ Λ, Live m ω c, ?_, fun c hc => hk m c (by simpa using hc)⟩
  have := le_trans (union_le Λ (Live m) d fun ω hω => h m ω hω _ (by simp)) (Nat.mul_le_mul_right d hL)
  rw [mul_comm] at this
  exact_mod_cast this

@[reducible] def Cube : ℕ → Type
  | 0 => Unit
  | k + 1 => Bool × Cube k

instance cubeFin : ∀ k, Fintype (Cube k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k + 1 => @instFintypeProd Bool (Cube k) _ (cubeFin k)

@[reducible] def Pt (F : Type) : ℕ → Type
  | 0 => Unit
  | k + 1 => F × Pt F k

theorem sum_cube0 (f : Cube 0 → F) : ∑ c, f c = f () := Fintype.sum_unique (ι := Unit) f
theorem sum_cubeS {k : ℕ} (f : Cube (k + 1) → F) :
    ∑ c, f c = ∑ c : Cube k, (f (false, c) + f (true, c)) := by
  have := Fintype.sum_prod_type_right (fun c : Bool × Cube k => f c)
  refine this.trans (sum_congr rfl fun c _ => ?_)
  rw [Fintype.sum_bool, add_comm]

/-- eq(r,x) = prod (1 + r_b + x_b) in characteristic 2. -/
def eqw : ∀ {k}, Pt F k → Cube k → F
  | 0, _, _ => 1
  | _ + 1, r, c => (if c.1 then r.1 else 1 + r.1) * eqw r.2 c.2

theorem eqwF {k} (r : Pt F (k + 1)) (c : Cube k) : eqw r (false, c) = (1 + r.1) * eqw r.2 c := rfl
theorem eqwT {k} (r : Pt F (k + 1)) (c : Cube k) : eqw r (true, c) = r.1 * eqw r.2 c := rfl

def mle {k} (r : Pt F k) (t : Cube k → F) : F := ∑ c, eqw r c * t c

def fold {k} (x : F) (t : Cube (k + 1) → F) : Cube k → F :=
  fun c => t (false, c) + x * (t (false, c) + t (true, c))

theorem mle0 (r : Pt F 0) (t : Cube 0 → F) : mle r t = t () := by
  rw [mle, sum_cube0]; exact one_mul _
theorem mleS {k} (x : F) (r : Pt F k) (t : Cube (k + 1) → F) :
    mle (k := k + 1) (x, r) t = mle r (fold x t) := by
  refine (sum_cubeS _).trans (sum_congr rfl fun c _ => ?_)
  rw [eqwF, eqwT, fold]; ring

/-- Cube (n + a) = first a variables, then n variables. -/
def lo {n} : ∀ {a}, Cube (n + a) → Cube a
  | 0, _ => ()
  | _ + 1, c => (c.1, lo c.2)
def hi {n} : ∀ {a}, Cube (n + a) → Cube n
  | 0, c => c
  | _ + 1, c => hi c.2
def plo {n} : ∀ {a}, Pt F (n + a) → Pt F a
  | 0, _ => ()
  | _ + 1, c => (c.1, plo c.2)
def phi {n} : ∀ {a}, Pt F (n + a) → Pt F n
  | 0, c => c
  | _ + 1, c => phi c.2
def papp {n} : ∀ {a}, Pt F a → Pt F n → Pt F (n + a)
  | 0, _, s => s
  | _ + 1, r, s => (r.1, papp r.2 s)

theorem plo_papp {n} : ∀ {a} (r : Pt F a) (s : Pt F n), plo (papp r s) = r
  | 0, _, _ => rfl
  | _ + 1, r, s => Prod.ext rfl (plo_papp r.2 s)
theorem phi_papp {n} : ∀ {a} (r : Pt F a) (s : Pt F n), phi (papp r s) = s
  | 0, _, _ => rfl
  | _ + 1, r, s => phi_papp r.2 s

theorem eqw_split {n} : ∀ {a} (r : Pt F (n + a)) (c : Cube (n + a)),
    eqw r c = eqw (plo r) (lo c) * eqw (phi r) (hi c)
  | 0, r, c => (one_mul _).symm
  | a + 1, r, c => by
      have := eqw_split (a := a) r.2 c.2
      show _ * eqw r.2 c.2 = (_ * eqw (plo r.2) (lo c.2)) * eqw (phi r.2) (hi c.2)
      rw [this, mul_assoc]; rfl

theorem sum_split {n} : ∀ {a} (f : Cube a → Cube n → F),
    ∑ c : Cube (n + a), f (lo c) (hi c) = ∑ x, ∑ y, f x y
  | 0, f => by rw [sum_cube0]; rfl
  | a + 1, f => by
      rw [sum_cubeS (k := a), sum_add_distrib, ← sum_split (fun x y => f (false, x) y),
        ← sum_split (fun x y => f (true, x) y), ← sum_add_distrib]
      exact sum_cubeS (k := n + a) _

theorem exists_split {n} : ∀ {a} (x : Cube a) (y : Cube n), ∃ c : Cube (n + a), lo c = x ∧ hi c = y
  | 0, _, y => ⟨y, rfl, rfl⟩
  | a + 1, x, y => by
      obtain ⟨c, h1, h2⟩ := exists_split (a := a) x.2 y
      exact ⟨(x.1, c), Prod.ext rfl h1, h2⟩

theorem mle_split {n a} (r : Pt F (n + a)) (f : Cube a → Cube n → F) :
    mle r (fun c => f (lo c) (hi c)) = ∑ x, ∑ y, eqw (plo r) x * eqw (phi r) y * f x y := by
  rw [← sum_split (fun x y => eqw (plo r) x * eqw (phi r) y * f x y)]
  exact sum_congr rfl fun c _ => by rw [eqw_split]

open Polynomial in
theorem poly_roots (p : F[X]) (hp : p ≠ 0) (d : ℕ) (hd : p.natDegree ≤ d) (Z : Finset F)
    (h : ∀ x ∈ Z, p.eval x = 0) : #Z ≤ d := by
  refine le_trans (card_le_degree_of_subset_roots (p := p) ?_) hd
  intro z hz
  rw [mem_roots hp]
  exact h z hz

open Polynomial in
/-- Batching with distinct powers. -/
theorem pow_roots {J : Type} [Fintype J] (e : J → ℕ) (he : Function.Injective e) (d : ℕ)
    (hd : ∀ j, e j ≤ d) (c : J → F) (j0 : J) (hc : c j0 ≠ 0) (Z : Finset F)
    (h : ∀ x ∈ Z, ∑ j, x ^ e j * c j = 0) : #Z ≤ d := by
  apply poly_roots (∑ j, monomial (e j) (c j)) _ d
  · exact natDegree_sum_le_of_forall_le _ _ fun j _ => le_trans (natDegree_monomial_le _) (hd j)
  · intro x hx
    rw [eval_finset_sum, ← h x hx]
    exact sum_congr rfl fun j _ => by rw [eval_monomial, mul_comm]
  · intro h0
    have := congrArg (fun q => coeff q (e j0)) h0
    simp only [finset_sum_coeff, coeff_monomial, he.eq_iff, sum_ite_eq', mem_univ, if_true,
      coeff_zero] at this
    exact hc this

variable [CharP F 2]

theorem two0 : (2 : F) = 0 := CharP.cast_eq_zero F 2

theorem sum_eqw : ∀ {k} (r : Pt F k), ∑ c, eqw r c = 1
  | 0, _ => by rw [sum_cube0]; rfl
  | k + 1, r => by
      rw [sum_cubeS, ← sum_eqw r.2]
      refine sum_congr rfl fun c _ => ?_
      rw [eqwF, eqwT]
      linear_combination (r.1 * eqw r.2 c) * (two0 (F := F))

/-- Plain sumcheck round over an arbitrary rest index: at most two challenges make a false claim true. -/
theorem plain_step {I : Type} [Fintype I] (f0 f1 a0 a1 : I → F) (c h0 h2 : F)
    (hc : ∑ i, (f0 i * a0 i + f1 i * a1 i) ≠ c) (Z : Finset F)
    (hZ : ∀ x ∈ Z, ∑ i, (f0 i + x * (f0 i + f1 i)) * (a0 i + x * (a0 i + a1 i))
        = h0 + x * (c + h2) + x ^ 2 * h2) : #Z ≤ 2 := by
  apply plain_round_sound (∑ i, (f0 i * a0 i + f1 i * a1 i) - c) (∑ i, f0 i * a0 i - h0)
    (∑ i, (f0 i + f1 i) * (a0 i + a1 i) - h2) (sub_ne_zero.mpr hc)
  intro x hx
  have hx' := hZ x hx
  have e : ∑ i, (f0 i + x * (f0 i + f1 i)) * (a0 i + x * (a0 i + a1 i))
      = ∑ i, f0 i * a0 i + x * (∑ i, (f0 i * a0 i + f1 i * a1 i) + ∑ i, (f0 i + f1 i) * (a0 i + a1 i))
        + x ^ 2 * ∑ i, (f0 i + f1 i) * (a0 i + a1 i) := by
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by linear_combination (-(x * f1 i * a1 i)) * (two0 (F := F))
  linear_combination hx' - e

variable {V : Type} [AddCommGroup V] [Module F V]

/-- k plain rounds. Claims live in a module V; 'msg n h' is sent value h plus the n-th pad. -/
noncomputable def plain (L : ℕ) (msg : ℕ → F → V) : ∀ k, V → (Pt F k → V → Game) → Game
  | 0, c, K => K () c
  | k + 1, c, K => rnd (F × F) (((2 : ℕ) : ℝ) * L) fun m x =>
      plain L msg k (msg (2 * k) m.1 + x • (c + msg (2 * k + 1) m.2) + x ^ 2 • msg (2 * k + 1) m.2)
        fun r c' => K (x, r) c'

theorem plain_doomed {Ω : Type} (Λ : Finset Ω) (L : ℕ) (hL : #Λ ≤ L) (ev : Ω → V →ₗ[F] F)
    (msg : ℕ → F → V) : ∀ k (z : Ω → Cube k → F) (M : Cube k → F) (c : V) (K : Pt F k → V → Game),
    (∀ ω ∈ Λ, ∑ y, z ω y * M y ≠ ev ω c) →
    (∀ r c', (∀ ω ∈ Λ, mle r (z ω) * mle r M ≠ ev ω c') → Doomed (K r c')) →
    Doomed (plain L msg k c K)
  | 0, z, M, c, K, h, hK => hK () c fun ω hω => by
      have := h ω hω; rw [sum_cube0] at this; rwa [mle0, mle0]
  | k + 1, z, M, c, K, h, hK => by
      apply rnd_list Λ L 2 hL (fun m ω x => ∑ y, fold x (z ω) y * fold x M y =
        ev ω (msg (2 * k) m.1 + x • (c + msg (2 * k + 1) m.2) + x ^ 2 • msg (2 * k + 1) m.2))
      · intro m ω hω Z hZ
        have := h ω hω
        rw [sum_cubeS] at this
        refine plain_step _ _ _ _ _ (ev ω (msg (2 * k) m.1)) (ev ω (msg (2 * k + 1) m.2)) this Z ?_
        intro x hx
        have := hZ x hx
        simp only [map_add, map_smul, smul_eq_mul] at this
        exact this
      · intro m x hx
        apply plain_doomed Λ L hL ev msg k (fun ω => fold x (z ω)) (fold x M) _ _ hx
        intro r c' h'
        apply hK
        simpa only [mleS] using h'

#print axioms plain_doomed
end LeafProofGame
