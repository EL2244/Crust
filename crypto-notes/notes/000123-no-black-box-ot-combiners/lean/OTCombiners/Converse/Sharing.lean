import OTCombiners.Converse.Scheme
import Shared.Complexity.Circuit.Bool
/-!
# Share the bits among groups, and the choice within each group

This is the construction of Proposition 7.4, for runs on random inputs. After such a run one party holds a *slope* `a`
and an *offset* `α`, the other holds `b` and `β`, and `α + β = a b`. Each is ignorant of the other's slope. This
description is symmetric, so it does not matter who was the sender (Wolf and Wullschleger).

Bob's request turns his slopes in each group into shares of his choice. Alice's reply gives all the runs of a group one
slope, and turns these slopes into shares of `s₀ + s₁` and her offsets into shares of `s₀`.
-/
namespace OTCombiners.Converse
open Complexity.F2 (ofBool)

def slope : Party → Bool × Bool → ZMod 2
  | .alice, (s₀, s₁) => ofBool s₀ + ofBool s₁
  | .bob, (c, _) => ofBool c

def offset : Party → Bool × Bool → ZMod 2
  | .alice, (s₀, _) => ofBool s₀
  | .bob, (_, output) => ofBool output

theorem offset_add_offset (y : Transfer) (reversed : Bool) :
    let p := role reversed .alice
    let q := role reversed .bob
    offset p (y.knownTo p) + offset q (y.knownTo q) = slope p (y.knownTo p) * slope q (y.knownTo q) := by
  revert y reversed
  decide

/-- Flipping the bit that is hidden from one party flips the slope of the other. -/
theorem slope_flip (y : Transfer) (reversed : Bool) (p : Party) :
    let q := role reversed p.other
    slope q ((y.flip (role reversed p)).knownTo q) = slope q (y.knownTo q) + 1 := by
  cases p <;> revert y reversed <;> decide

variable {m g n : ℕ}

/-- A value for each run, when there are `g` groups of `n + 1` runs. -/
abbrev Grid (g n : ℕ) (α : Type) := Fin g → Fin (n + 1) → α

abbrev Request (g : ℕ) := Fin g → ZMod 2
abbrev Reply (g n : ℕ) := Grid g n (ZMod 2) × ZMod 2 × ZMod 2

def request (c : ZMod 2) (b : Grid g n (ZMod 2)) : Request g := fun G => c - ∑ j, b G j

def reply (s₀ Δ : ZMod 2) (a α : Grid g n (ZMod 2)) (e : Request g) : Reply g n :=
  (fun G j => a G 0 - a G j, Δ - ∑ G, a G 0, s₀ + ∑ G, (∑ j, α G j + a G 0 * e G))

def recover (c : ZMod 2) (b β : Grid g n (ZMod 2)) (d : Reply g n) : ZMod 2 :=
  d.2.2 + c * d.2.1 + ∑ G, ∑ j, (β G j + b G j * d.1 G j)

theorem recover_reply (s₀ Δ c : ZMod 2) {a α b β : Grid g n (ZMod 2)} (h : ∀ G j, α G j + β G j = a G j * b G j) :
    recover c b β (reply s₀ Δ a α (request c b)) = s₀ + c * Δ := by
  have run (G j) : β G j + b G j * (a G 0 - a G j) = a G 0 * b G j - α G j := by linear_combination h G j
  simp only [recover, reply, request, run]
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

variable (candidate : Grid g n (Fin m)) (reversed : Grid g n Bool)

/-- The slopes or the offsets of the party `p`. -/
def shares (f : Party → Bool × Bool → ZMod 2) (p : Party) (known : Fin (g * (n + 1)) → Bool × Bool) :
    Grid g n (ZMod 2) :=
  fun G j => f (role (reversed G j) p) (known (finProdFinEquiv (G, j)))

def sharing : Scheme m (g * (n + 1)) (Request g) (Reply g n) where
  candidate r := candidate (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
  reversed r := reversed (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
  request c known := request (ofBool c) (shares reversed slope .bob known)
  reply s known :=
    reply (offset .alice s) (slope .alice s) (shares reversed slope .alice known) (shares reversed offset .alice known)
  output c known d := recover (ofBool c) (shares reversed slope .bob known) (shares reversed offset .bob known) d = 1

theorem shares_knownTo (f : Party → Bool × Bool → ZMod 2) (p : Party) (y : Fin (g * (n + 1)) → Transfer) (G j) :
    shares reversed f p ((sharing candidate reversed).knownTo p y) G j =
      f (role (reversed G j) p) ((y (finProdFinEquiv (G, j))).knownTo (role (reversed G j) p)) := by
  simp only [shares, Scheme.knownTo, sharing, Equiv.symm_apply_apply]

theorem slopes_flip (p : Party) (T : Finset (Fin (g * (n + 1)))) (y : Fin (g * (n + 1)) → Transfer) (G j) :
    let S := sharing candidate reversed
    shares reversed slope p.other (S.knownTo p.other (S.flip p T y)) G j =
      shares reversed slope p.other (S.knownTo p.other y) G j + if finProdFinEquiv (G, j) ∈ T then 1 else 0 := by
  simp only [shares_knownTo, Scheme.flip]
  split_ifs
  · simp only [sharing, Equiv.symm_apply_apply]
    exact slope_flip _ _ _
  · exact (add_zero _).symm

theorem recover_messages (x : Transfer) (y : Fin (g * (n + 1)) → Transfer) :
    let S := sharing candidate reversed
    recover (ofBool x.2) (shares reversed slope .bob (S.knownTo .bob y))
      (shares reversed offset .bob (S.knownTo .bob y)) (S.messages x y).2 = ofBool (x.1 x.2) := by
  refine (recover_reply _ _ _ fun G j => ?_).trans (by revert x; decide)
  simp only [shares_knownTo]
  exact offset_add_offset _ _

theorem sharing_isCorrect : (sharing candidate reversed).IsCorrect := fun x y => by
  refine (congrArg (fun b => decide (b = 1)) (recover_messages candidate reversed x y)).trans ?_
  cases x.1 x.2 <;> rfl

/-- **One run in each group protects Bob's choice.** -/
theorem sharing_protects_choice (pick : Fin g → Fin (n + 1)) :
    (sharing candidate reversed).Protects .alice (Finset.univ.image fun G => finProdFinEquiv (G, pick G)) := by
  intro x y
  set S := sharing candidate reversed
  set T := Finset.univ.image fun G => finProdFinEquiv (G, pick G)
  have mem (G j) : finProdFinEquiv (G, j) ∈ T ↔ pick G = j := by simp [T]
  have same : S.request (x.flip .alice).2 (S.knownTo .bob (S.flip .alice T y)) = S.request x.2 (S.knownTo .bob y) := by
    funext G
    have flipped := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => slopes_flip candidate reversed .alice T y G j
    simp only [Finset.sum_add_distrib, mem, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at flipped
    have choice : ofBool (!x.2) = ofBool x.2 + 1 := by cases x.2 <;> rfl
    exact (congrArg₂ (· - ·) choice flipped).trans (add_sub_add_right_eq_sub _ _ _)
  simp only [Scheme.messages, same, Transfer.knownTo_flip, Scheme.knownTo_flip]

/-- **One whole group protects Alice's other bit.** -/
theorem sharing_protects_other_bit (G₀ : Fin g) :
    (sharing candidate reversed).Protects .bob (Finset.univ.image fun j => finProdFinEquiv (G₀, j)) := by
  intro x y
  set S := sharing candidate reversed
  set T := Finset.univ.image fun j : Fin (n + 1) => finProdFinEquiv (G₀, j)
  have mem (G j) : finProdFinEquiv (G, j) ∈ T ↔ G₀ = G := by simp [T]
  have flipped := slopes_flip candidate reversed .bob T y
  simp only [mem] at flipped
  have within : (S.messages (x.flip .bob) (S.flip .bob T y)).2.1 = (S.messages x y).2.1 :=
    funext₂ fun G j => (congrArg₂ (· - ·) (flipped G 0) (flipped G j)).trans (add_sub_add_right_eq_sub _ _ _)
  have across : (S.messages (x.flip .bob) (S.flip .bob T y)).2.2.1 = (S.messages x y).2.2.1 := by
    have total := Finset.sum_congr rfl fun G (_ : G ∈ Finset.univ) => flipped G 0
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at total
    exact (congrArg₂ (· - ·) (slope_flip x false .bob) total).trans (add_sub_add_right_eq_sub _ _ _)
  -- The last bit of the reply is determined by the rest and by Bob's output.
  have after := recover_messages candidate reversed (x.flip .bob) (S.flip .bob T y)
  have before := recover_messages candidate reversed x y
  obtain ⟨choice, output⟩ := Prod.mk.inj (x.knownTo_flip .bob)
  rw [output, choice] at after
  simp only [show sharing candidate reversed = S from rfl, recover, Scheme.knownTo_flip, within, across] at after before
  exact Prod.ext (by simp only [Scheme.messages, choice, Scheme.knownTo_flip])
    (Prod.ext within (Prod.ext across (by linear_combination after - before)))

end OTCombiners.Converse
