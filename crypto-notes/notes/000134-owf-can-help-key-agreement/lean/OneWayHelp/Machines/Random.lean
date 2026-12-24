import OneWayHelp.Machines.Oracles
import Shared.Complexity.PolyTime.Calculus.Strings

/-! # Adversaries that begin by guessing -/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

variable {α α' Q A : Type} [Coded Q] [Coded A] {e : α → Tree} {e' : α' → Tree} {O : α → Q → A} {X Ω Ω' : α → Type}
  [∀ a, Coded (X a)] [∀ a, Oracle (Ω a)] [∀ a, Oracle (Ω' a)]

/-- Compute first, and then offer. -/
theorem Offers.after {x : ∀ a, X a} (hx : OTime e x O) (g : ∀ a, X a → Ω a)
    (hg : Offers (ext e X) (fun p => g p.1 p.2) fun p => O p.1) : Offers e (fun a => g a (x a)) O :=
  (hx.pull Sigma.fst (ptree_ext (ι := fun a => Query (Ω a)))).bind (fun p y => ask (g p.1 y) p.2)
    (OTime.pull hg (fun q : Σ p : Σ a, Query (Ω a), X p.1 => ⟨⟨q.1.1, q.2⟩, q.1.2⟩) ptree_ext_swap)

/-- Draw first, and then offer. -/
theorem OPPT.offersRandom {ν : ∀ a, Law (X a)} (h : OPPT e ν O) (g : ∀ a, X a → Ω a)
    (hg : Offers (ext e X) (fun p => g p.1 p.2) fun p => O p.1) : OffersRandom e (fun a => (ν a).map (g a)) O :=
  let ⟨r, x, hr, hx, eq⟩ := h
  ⟨r, fun a ρ => g a (x a ρ), hr, Offers.after hx (fun p y => g p.1 y)
    (hg.pull (fun q : Σ p : Σ a, Str (r a), X p.1 => ⟨q.1.1, q.2⟩) (ptree_ext.ext_map X)),
    fun a => congrArg (·.map (g a)) (eq a)⟩

namespace OffersRandom
variable {S : ∀ a, Law (Ω a)}

theorem congr {S' : ∀ a, Law (Ω a)} (h : OffersRandom e S O) (eq : ∀ a, S' a = S a) : OffersRandom e S' O :=
  (funext eq : S' = S) ▸ h

theorem pull (h : OffersRandom e S O) (φ : α' → α) (hφ : PTree e' fun a => e (φ a)) :
    OffersRandom e' (fun a => S (φ a)) fun a => O (φ a) :=
  let ⟨r, g, hr, hg, eq⟩ := h
  ⟨fun a => r (φ a), fun a => g (φ a), hr.pull φ hφ,
    hg.pull (fun p : Σ a, Str (r (φ a)) => ⟨φ p.1, p.2⟩) (hφ.ext_map fun a => Str (r a)), fun a => eq (φ a)⟩

protected theorem pure {x : ∀ a, Ω a} (h : Offers e x O) : OffersRandom e (fun a => Law.pure (x a)) O :=
  ⟨fun _ => 0, fun a _ => x a, .const 0, h.weaken _, fun _ => (law_const _).symm⟩

theorem fst {S : ∀ a, Law (Ω a × Ω' a)} (h : OffersRandom e S O) : OffersRandom e (fun a => (S a).map Prod.fst) O :=
  let ⟨r, g, hr, hg, eq⟩ := h
  ⟨r, fun a ρ => (g a ρ).1, hr, hg.fst, fun a => congrArg (·.map Prod.fst) (eq a)⟩

theorem snd {S : ∀ a, Law (Ω a × Ω' a)} (h : OffersRandom e S O) : OffersRandom e (fun a => (S a).map Prod.snd) O :=
  let ⟨r, g, hr, hg, eq⟩ := h
  ⟨r, fun a ρ => (g a ρ).2, hr, hg.snd, fun a => congrArg (·.map Prod.snd) (eq a)⟩

theorem prod {S' : ∀ a, Law (Ω' a)} (h : OffersRandom e S O) (h' : OffersRandom e S' O) :
    OffersRandom e (fun a => (S a).prod (S' a)) O := by
  obtain ⟨r, g, hr, hg, eq⟩ := h
  obtain ⟨r', g', hr', hg', eq'⟩ := h'
  have coins : OPPT e (fun a => unif (Str (r a) × Str (r' a))) O := .unif (by ptime)
  refine (coins.offersRandom (fun a ρ => (g a ρ.1, g' a ρ.2)) (Offers.pair
    (hg.pull (fun p : Σ a, Str (r a) × Str (r' a) => ⟨p.1, p.2.1⟩) (ptree_ext.node PTime.var.fst))
    (hg'.pull (fun p : Σ a, Str (r a) × Str (r' a) => ⟨p.1, p.2.2⟩) (ptree_ext.node PTime.var.snd)))).congr fun a => ?_
  rw [eq, eq']
  exact (law_pair (g a) (g' a)).symm

end OffersRandom

/-- Draw some advice, and then act as the adversary for that advice. -/
theorem OPPT.bind_offersRandom {ν : ∀ a, Law (X a)} {S : ∀ p : Σ a, X a, Law (Ω p.1)} (h : OPPT e ν O)
    (hS : OffersRandom (ext e X) S fun p => O p.1) : OffersRandom e (fun a => (ν a).bind fun x => S ⟨a, x⟩) O := by
  obtain ⟨r, g, hr, hg, eq⟩ := hS
  have coins := h.bind (Y := fun a => Σ x, Str (r ⟨a, x⟩)) (f := fun a x => law fun ρ : Str (r ⟨a, x⟩) => ⟨x, ρ⟩)
    (OPPT.law (e := ext e X) (X := fun p => Str (r p)) (Y := fun p => Σ x, Str (r ⟨p.1, x⟩)) (f := fun p ρ => ⟨p.2, ρ⟩)
      (by ptime) (PTree.self.fst.snd.node PTree.self.snd).oTree)
  refine (coins.offersRandom (Ω := Ω) (fun a c => g ⟨a, c.1⟩ c.2)
    (hg.pull (fun p : Σ a, Σ x, Str (r ⟨a, x⟩) => ⟨⟨p.1, p.2.1⟩, p.2.2⟩)
      (ptree_ext_sigma (δ := fun a x => Str (r ⟨a, x⟩))))).congr fun a => ?_
  rw [Law.bind_map]
  exact Law.bind_congr _ fun x => eq ⟨a, x⟩

/-! ## Guessing a number -/

/-- A number below `r`, drawn with fair coins. It is not quite uniform. -/
def guessIndex (r : ℕ) [NeZero r] : Law (Fin r) :=
  law fun ρ : Str (r.log2 + 1) => ⟨num ρ % r, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne r))⟩

theorem two_pow_log2_succ_le (r : ℕ) [NeZero r] : 2 ^ (r.log2 + 1) ≤ 2 * r := by
  have := Nat.log2_self_le (NeZero.ne r)
  omega

/-- Guessing loses a factor `2r`. -/
theorem le_ex_guessIndex {r : ℕ} [NeZero r] {φ : Fin r → ℝ} (nonneg : ∀ i, 0 ≤ φ i) (i : Fin r) :
    φ i ≤ 2 * r * (guessIndex r).ex φ := by
  have mass : 1 / (2 * r : ℝ) ≤ (guessIndex r).mass i := by
    refine le_trans ?_ ((unif (Str (r.log2 + 1))).mass_le_pr (a := bin _ i) (Fin.ext ?_))
    · have card : (Fintype.card (Str (r.log2 + 1)) : ℝ) ≤ 2 * r := by
        exact_mod_cast (by simpa using two_pow_log2_succ_le r : Fintype.card (Str (r.log2 + 1)) ≤ 2 * r)
      rw [mass_unif]
      exact one_div_le_one_div_of_le (Nat.cast_pos.2 Fintype.card_pos) card
    · exact (congrArg (· % r) (num_bin (i.2.trans Nat.lt_log2_self))).trans (Nat.mod_eq_of_lt i.2)
  have pos : (0 : ℝ) < 2 * r := mul_pos two_pos (Nat.cast_pos.2 i.pos)
  calc φ i = 2 * r * (1 / (2 * r) * φ i) := by rw [← mul_assoc, mul_one_div_cancel pos.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right mass (nonneg i)).trans (Law.mass_mul_le_ex _ nonneg i)) pos.le

theorem oppt_guessIndex {r : α → ℕ} [∀ a, NeZero (r a)] (hr : PTime e r) : OPPT e (fun a => guessIndex (r a)) O := by
  have value : PTime (ext e fun a => Str ((r a).log2 + 1)) fun p => num p.2 :=
    PTime.num PTime.var ((by ptime : PBound (ext e fun a => Str ((r a).log2 + 1)) fun p => 2 * r p.1).of_le fun p =>
      two_pow_log2_succ_le (r p.1))
  exact OPPT.law (by ptime) (PTime.finMk (value.modNat hr.weaken)).oTime

end OneWayHelp
