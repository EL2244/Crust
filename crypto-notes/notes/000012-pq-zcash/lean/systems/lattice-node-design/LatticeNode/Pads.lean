import LatticeNode.Parts
/-! Pads: plus tags in the low column, minus tags in the high column, cancelled at pd = 0. -/
namespace LatticeNode
open Polynomial
variable {F : Type} [Field F] {E : Env F}

noncomputable def prodR (R : Multiset F) : F[X] := (R.map (fun x => X - C x)).prod

theorem prodR_ne (R : Multiset F) : prodR R ≠ 0 := (monic_multiset_prod_of_monic _ _
  (fun a _ => monic_X_sub_C a)).ne_zero
theorem prodR_add (R T : Multiset F) : prodR (R + T) = prodR R * prodR T := by simp [prodR]

open Classical in
/-- the pad named by a tag (no test g ≠ 0) -/
noncomputable def Env.rP (E : Env F) (g : F) : F :=
  if h : ∃ r s m, E.Hs .ed [s, r, m] g then h.choose else 0
theorem rP_eq {g s r m : F} (h : E.Hs .ed [s, r, m] g) : E.rP g = r := by
  have hx : ∃ r s m, E.Hs .ed [s, r, m] g := ⟨r, s, m, h⟩
  unfold Env.rP; split
  · next hy =>
    obtain ⟨_, _, e⟩ := hy.choose_spec
    have := (e.inj h).2
    simp only [List.cons.injEq] at this
    exact this.2.1
  · next hy => exact (hy hx).elim

theorem prodR_inj {A B : Multiset F} (h : prodR A = prodR B) : A = B := by
  have := congrArg roots h
  simpa only [prodR, roots_multiset_prod_X_sub_C] using this

/-- flagged ends (tag, pad) of one step; any number -/
def Env.Ends (E : Env F) (M : F) (e : Multiset (F × F)) : Prop :=
  ∀ x ∈ e, ∃ s, E.Hs .ed [s, x.2, M] x.1
noncomputable def tagP (e : Multiset (F × F)) : F[X] := prodR (e.map Prod.fst)
def padS (e : Multiset (F × F)) : F := (e.map Prod.snd).sum
/-- a parent reads a column only if pd = 1 -/
noncomputable def eff (pd : Bool) (p : F[X]) : F[X] := if pd then p else 1
/-- at pd = 0 the low column is left free here (the circuit writes 1) -/
def OutP (pd : Bool) (P Q lo hi : F[X]) : Prop := if pd then lo = P ∧ hi = Q else hi = P ∧ hi = Q

def Env.Good (E : Env F) (a b : F[X]) (d : F) : Prop :=
  ∃ A, a = prodR A ∧ (b = 0 ∨ ∃ B, b = prodR B ∧ d = (A.map E.rP).sum - (B.map E.rP).sum)

theorem padS_eq {M e} (h : E.Ends M e) : padS e = ((e.map Prod.fst).map E.rP).sum := by
  unfold padS; rw [Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl (fun x hx => by obtain ⟨s, hs⟩ := h x hx; exact (rP_eq hs).symm)
theorem good_ends {M p q} (hp : E.Ends M p) (hq : E.Ends M q) :
    E.Good (tagP p) (tagP q) (padS p - padS q) :=
  ⟨_, rfl, Or.inr ⟨_, rfl, by rw [padS_eq hp, padS_eq hq]⟩⟩
theorem good_mul {a b d a' b' d'} (h : E.Good a b d) (h' : E.Good a' b' d') :
    E.Good (a * a') (b * b') (d + d') := by
  obtain ⟨A, rfl, h⟩ := h; obtain ⟨A', rfl, h'⟩ := h'
  refine ⟨A + A', (prodR_add _ _).symm, ?_⟩
  rcases h with rfl | ⟨B, rfl, rfl⟩
  · exact Or.inl (zero_mul _)
  rcases h' with rfl | ⟨B', rfl, rfl⟩
  · exact Or.inl (mul_zero _)
  exact Or.inr ⟨B + B', (prodR_add _ _).symm, by simp only [Multiset.map_add, Multiset.sum_add]; ring⟩
theorem good_eq {a d} (h : E.Good a a d) : d = 0 := by
  obtain ⟨A, rfl, h | ⟨B, h, rfl⟩⟩ := h
  · exact (prodR_ne A h).elim
  · rw [prodR_inj h, sub_self]
theorem good_one : E.Good 1 1 0 := ⟨0, by simp [prodR], Or.inr ⟨0, by simp [prodR], by simp⟩⟩
theorem good_out {pd P Q lo hi d} (h : E.Good P Q d) (ho : OutP pd P Q lo hi) :
    E.Good (eff pd lo) (eff pd hi) d := by
  cases pd
  · simp only [OutP, eff, Bool.false_eq_true, ite_false] at ho ⊢
    obtain ⟨rfl, rfl⟩ := ho; rw [good_eq h]; exact good_one
  · simp only [OutP, eff, ite_true] at ho ⊢
    obtain ⟨rfl, rfl⟩ := ho; exact h
/-- an OPEN Part step has pd = 0, so its ends add nothing to val -/
theorem open_step {M p q lo hi} (hp : E.Ends M p) (hq : E.Ends M q)
    (ho : OutP false (tagP p) (tagP q) lo hi) : padS p - padS q = 0 :=
  good_eq (a := 1) (good_out (good_ends hp hq) ho)

/-- closed parts (cov, cnt, val, pd; lo, hi) under the scope word M -/
inductive Env.PP (E : Env F) (M nw D : F) : F → F → F → Bool → F[X] → F[X] → Prop
  | leaf {m com flo cov cnt val p q pd lo hi} : E.Hs (.x 2) [m, com, flo] M →
      E.PC m nw D cov cnt val → E.Ends M p → E.Ends M q → OutP pd (tagP p) (tagP q) lo hi →
      Env.PP E M nw D cov cnt (val + (padS p - padS q)) pd lo hi
  | one {cov cnt val k l h p q pd lo hi} : Env.PP E M nw D cov cnt val k l h →
      E.Ends M p → E.Ends M q → OutP pd (eff k l * tagP p) (eff k h * tagP q) lo hi →
      Env.PP E M nw D cov cnt (val + (padS p - padS q)) pd lo hi
  | two {c1 n1 v1 k1 l1 h1 c2 n2 v2 k2 l2 h2 p q pd lo hi} {c : Nat} :
      Env.PP E M nw D c1 n1 v1 k1 l1 h1 → Env.PP E M nw D c2 n2 v2 k2 l2 h2 → c < 256 → n1 + n2 = c →
      E.Ends M p → E.Ends M q →
      OutP pd (eff k1 l1 * eff k2 l2 * tagP p) (eff k1 h1 * eff k2 h2 * tagP q) lo hi →
      Env.PP E M nw D (c1 + c2) (n1 + n2) (v1 + v2 + (padS p - padS q)) pd lo hi
  | drop {cov cnt val k l h} : Env.PP E M nw D cov cnt val k l h → Env.PP E M nw D cov cnt val k 1 0

theorem PP_inv {M nw D m com flo : F} (hM : E.Hs (.x 2) [m, com, flo] M) {cov cnt val pd lo hi}
    (h : E.PP M nw D cov cnt val pd lo hi) :
    ∃ v d, E.PC m nw D cov cnt v ∧ val = v + d ∧ E.Good (eff pd lo) (eff pd hi) d := by
  induction h with
  | leaf hs hc hp hq ho =>
    have := (hs.inj hM).2
    simp only [List.cons.injEq] at this
    obtain ⟨rfl, _⟩ := this
    exact ⟨_, _, hc, rfl, good_out (good_ends hp hq) ho⟩
  | one _ hp hq ho ih =>
    obtain ⟨v, d, a, rfl, g⟩ := ih
    exact ⟨v, _, a, add_assoc _ _ _, good_out (good_mul g (good_ends hp hq)) ho⟩
  | two _ _ hc he hp hq ho ih1 ih2 =>
    obtain ⟨v, d, a, rfl, g⟩ := ih1
    obtain ⟨v', d', a', rfl, g'⟩ := ih2
    exact ⟨v + v', _, .merge a a' hc he, by ring,
      good_out (good_mul (good_mul g g') (good_ends hp hq)) ho⟩
  | @drop cov cnt val k l h _ ih =>
    obtain ⟨v, d, a, e, g⟩ := ih
    refine ⟨v, d, a, e, ?_⟩
    cases k
    · exact g
    · exact ⟨0, by simp [eff, prodR], Or.inl (by simp [eff])⟩

/-- PClose: pd = 0, the scope word opened, cnt = n, cov = 2^n - 1. -/
theorem pad_close_fact {M m com flo D val r : F} {n : Nat} {lo hi : F[X]} (hn : n ≤ 244)
    (h : E.PP M (n : F) D (2^n - 1) (n : F) val false lo hi) (hM : E.Hs (.x 2) [m, com, flo] M)
    (hr : E.Hs .bd [m, D, val, (n : F)] r) : E.BundleFact r := by
  obtain ⟨v, d, a, rfl, g⟩ := PP_inv hM h
  rw [good_eq g, add_zero] at hr
  exact close_fact hn a hr

/-- floor row of one part (fin = 1, ex = 0): a 64-bit range on a small integer makes it non-negative -/
theorem floor_row (E : Env F) {z : Int} {k : Nat} (hz : |z| < 2^70) (hk : k < 2^64)
    (h : (z : F) = (k : F)) : 0 ≤ z := by
  have h1 := abs_lt.1 hz
  have : z - k = 0 := int_zero E (abs_lt.2 ⟨by omega, by omega⟩) (by push_cast; rw [h, sub_self])
  omega

end LatticeNode
#print axioms LatticeNode.pad_close_fact
#print axioms LatticeNode.open_step
#print axioms LatticeNode.floor_row
