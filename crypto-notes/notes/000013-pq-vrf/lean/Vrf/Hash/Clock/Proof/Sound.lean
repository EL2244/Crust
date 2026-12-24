import Vrf.Hash.Clock.Proof.Honest
/-! With no second preimage at any address, an accepted signature holds the owner's own values. -/
noncomputable section
namespace Vrf.Hash.Clock
open Classical Common Function Shape
variable {s : Shape} {Msg : Type} {g : Point s Msg → Node} {y : Name s → Node}

/-- The value that the owner gets at the address of a point. -/
def addr : Point s Msg → Option (Name s)
  | .step k i j _ => some (.chain k i (.ofNat _ (j + 1))) | .tick k j _ => some (.clock k (.ofNat _ (j + 1)))
  | .leaf k _ _ => some (.leaf k) | .node a _ _ => some (.node a) | _ => none
def Avoids (g : Point s Msg → Node) (y : Name s → Node) : Prop :=
  ∀ p z, addr p = some z → cut 16 (g p) = cut 16 (y z) → pt y z = .inl p
theorem addr_pt {z z' : Name s} {p : Point s Msg} (e : pt y z = .inl p) (a : addr p = some z') : z = z' := by
  have back : ∀ {n : ℕ} [NeZero n] (j : Fin n), j.1 ≠ 0 → Fin.ofNat n (Fin.ofNat n (j - 1) + 1) = j := fun j h => Fin.ext (by
    have := j.2; rw [ofNat_val (k := j - 1) (by omega), ofNat_val (by omega)]; omega)
  cases z <;> simp only [pt] at e <;> (try split_ifs at e) <;> cases e <;> cases a <;> first | rfl | rw [back _ ‹_›]
namespace Avoids
variable (h : Avoids g y)
include h
theorem steps (k i) {a n : ℕ} {x} (l : a + n ≤ s.c.top) (e : steps (M := Id) g k i a n x = ch y k i (a + n)) : x = ch y k i a := by
  induction n generalizing a x with
  | zero => exact e
  | succ n ih =>
    have := s.c.top_lt
    have := h (.step k i (.ofNat _ a) x) _ rfl (by
      rw [ofNat_val (by omega)]; exact ih (a := a + 1) (by omega) (e.trans (by congr 1; omega)))
    simp only [pt, ofNat_val (show a < s.c.L by omega), ofNat_val (show a + 1 < s.c.L by omega)] at this
    cases this; rfl
theorem ticks (k) {a n : ℕ} {x} (l : a + n < s.w) (e : ticks (M := Id) g k a n x = ck y k (a + n)) : x = ck y k a := by
  induction n generalizing a x with
  | zero => exact e
  | succ n ih =>
    have := h (.tick k (.ofNat _ a) x) _ rfl (by
      rw [ofNat_val (by omega)]; exact ih (a := a + 1) (by omega) (e.trans (by congr 1; omega)))
    simp only [pt, ofNat_val (show a < s.w by omega), ofNat_val (show a + 1 < s.w by omega)] at this
    cases this; rfl
theorem climb (p : List Half) {l c : ℕ} {x} (hl : l + p.length ≤ s.h) (hc : c < 2 ^ (s.h - l))
    (e : climbI (par (M := Id) g) l c x p = tv y (2 ^ (s.h - (l + p.length)) + c / 2 ^ p.length)) : x = tv y (2 ^ (s.h - l) + c) := by
  induction p generalizing l c x with
  | nil => simpa [climbI_nil] using e
  | cons u p ih =>
    rw [List.length_cons] at hl
    have e2 : 2 ^ (s.h - l) = 2 * 2 ^ (s.h - (l + 1)) := by rw [← pow_succ']; congr 1; omega
    have b : 2 ^ (s.h - l) ≤ 2 ^ s.h := Nat.pow_le_pow_right two_pos (Nat.sub_le ..)
    have pos : 0 < 2 ^ (s.h - (l + 1)) := Nat.two_pow_pos _
    have lt : 2 ^ (s.h - (l + 1)) + c / 2 < 2 ^ s.h := by omega
    have k := ih (l := l + 1) (c := c / 2) (by omega) (by omega) (((climbI_cons ..).symm.trans e).trans (by
      rw [List.length_cons, pow_succ', Nat.div_div_eq_div_mul]; congr 3; omega))
    have key : ∀ a b, par (M := Id) g l (c / 2) a b = tv y (2 ^ (s.h - (l + 1)) + c / 2) →
        a = tv y (2 * (2 ^ (s.h - (l + 1)) + c / 2)) ∧ b = tv y (2 * (2 ^ (s.h - (l + 1)) + c / 2) + 1) := fun a b e => by
      have := h (.node (.ofNat _ (2 ^ (s.h - (l + 1)) + c / 2)) a b) _ rfl (by
        rw [tv, place, if_pos lt] at e; rw [← e, show s.h - (l + 1) = s.h - 1 - l by omega]; rfl)
      simp only [pt, ofNat_val lt, show 2 ^ (s.h - (l + 1)) + c / 2 ≠ 0 by omega, if_false] at this
      cases this; exact ⟨rfl, rfl⟩
    split_ifs at k with o
    · rw [(key _ _ k).1]; congr 1; omega
    · rw [(key _ _ k).2]; congr 1; omega
theorem root {t : ℕ} {m : Msg} {σ : Sig s} (e : root (M := Id) g t m σ = some (roots y (s.tree (σ.key t)))) :
    let d := s.c.read (g (.digest (σ.key t) σ.clock (.ofNat _ t) m σ.ctr))
    σ.clock = ck y (σ.key t) (t % s.w) ∧ s.c.Fits d ∧ ∀ i, σ.vals i = ch y (σ.key t) i (d i) := by
  intro d
  have w := Nat.mod_lt t s.hw.1
  rw [root_id, digits_id] at e
  split_ifs at e with l f
  · have l : σ.path.length = s.g := not_not.1 l
    have c := h.climb σ.path (l := 0) (by rw [l, zero_add]; exact s.hg.1) (σ.key t).2 ((Option.some.inj e).trans (by
      rw [l, zero_add, roots, Shape.tree, ofNat_val (Holds.tree_lt _)]))
    rw [tv, place, if_neg (by simp), show Fin.ofNat _ (2 ^ (s.h - 0) + σ.key t) = σ.key t from Fin.ext (by simp [Nat.mod_eq_of_lt])] at c
    have := h _ _ rfl c
    simp only [pt, Sum.inl.injEq, Point.leaf.injEq, true_and] at this
    refine ⟨h.ticks _ (by omega) (this.2.symm.trans (by congr 1; omega)), f, fun i => ?_⟩
    have := s.c.le_top (d i)
    exact h.steps _ _ (n := s.c.top - d i) (by omega)
      (by rw [show (d i : ℕ) + (s.c.top - d i) = s.c.top by omega]; exact (congrFun ‹_ ∧ _›.1 i).symm)
  · cases e
end Avoids
end Vrf.Hash.Clock
