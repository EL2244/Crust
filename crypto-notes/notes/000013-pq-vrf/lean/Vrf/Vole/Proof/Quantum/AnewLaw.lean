import Vrf.Vole.Proof.Quantum.Anew
import Vrf.Vole.Proof.Quantum.DigestMiddle
/-! # On the points of a new salt the prover and the simulator have one law -/
noncomputable section
namespace Vrf.Vole
open Classical Common Common.Subgaussian Gadget Shape Qrom Late Function Nizk
open scoped ENNReal
variable {S : Shape} {R : Rel S.K S.Wit S.Pad} {X : Space (S := S)} {ζ : Ending X}
attribute [local implicit_reducible] hashed hashedFaker
/-- The salt that starts a point. -/
def Pt.owner : Pt R X → Option X.Salt | .node σ .. | .leaf σ .. | .label σ .. | .coins _ σ _ | .first _ σ .. => some σ | _ => none
def Pt.ownedBy (σ : X.Salt) (z : Pt R X) : Prop := z.owner = some σ
theorem coinsOv_ne {s σ w k} {z : Pt R X} (h : coinsOv s σ w k z ≠ none) : z = coinsAt s σ w := by
  cases z <;> first | exact (h rfl).elim | exact by_contra fun n => h (if_neg n)
theorem saltOv_ne {s r σ} {z : Pt R X} (h : saltOv s r σ z ≠ none) : Kit.Pt.isSalt z := by cases z <;> first | exact (h rfl).elim | trivial
theorem cover_patch {Z : Type} {V : Z → Type} (A : Z → Prop) (B g : Table V) : Late.cover A (patch A B g) = Late.cover A B := by
  funext T z; by_cases a : A z <;> simp [Late.cover, patch, a]
variable [Fintype (Pt R X)]
theorem law_coins (s σ w) (φ : Tab X R → ℝ≥0∞) :
    (mean (pi Pt.law) fun g => mean (unif _) fun k => φ (Late.fill (coinsOv s σ w k) g)) = mean (pi Pt.law) φ :=
  (mean_write (I := Unit) _ (fun _ => True) (fun _ _ => coinsAt s σ w) (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => trivial)
    (fun _ _ _ => rfl) (fun _ => (Equiv.funUnique Unit _).symm) _ (fun g y _ => by simp [Late.fill, coinsOv, coinsAt]; rfl)
    (fun g y z n => Kit.fill_none (by_contra fun c => n () (coinsOv_ne c).symm)) φ).symm
/-- Given the table off A. -/
theorem mean_given (A : Pt R X → Prop) (g : Tab X R) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ φ : Tab X R → ℝ≥0∞,
    mean (pi Pt.law) (fun T => ind (∀ z, ¬ A z → T z = g z) * φ T) = c * mean (pi Pt.law) fun B => φ (patch A B g) := by
  refine ⟨mean (pi Pt.law) fun T => ind (∀ z, ¬ A z → T z = g z), fun e => (mean_ind_eq_zero ..).1 e g ?_ fun _ _ => rfl,
    mean_ind_ne_top _ _, fun φ => ?_⟩
  · rw [PMF.mem_support_iff, pi_apply]
    exact Finset.prod_ne_zero_iff.2 fun z _ => by simp [Pt.law]
  · rw [← mean_patch _ A, ← mean_mul_const]
    refine congrArg _ (funext fun T => ?_)
    rw [← mean_mul]
    refine congrArg _ (funext fun B => ?_)
    by_cases e : ∀ z, ¬ A z → T z = g z
    · rw [show patch A B T = patch A B g from funext fun z => by by_cases a : A z <;> simp [patch, a, e], ind_pos e,
        ind_pos (p := ∀ z, ¬ A z → patch A B g z = g z) fun z a => if_neg a]
    · rw [ind_neg e, ind_neg fun c => e fun z a => (if_neg a).symm.trans (c z a), zero_mul, zero_mul]
namespace Kit
variable {κ : Kit R X ζ} {ε : ℝ} (ok : κ.H.Ok ε) (hS : S.Exact)
omit [Fintype (Pt R X)] in
theorem tree_owner {σ} {z : Pt R X} (h : z.isTree σ ∨ z.isLabel σ) : z.ownedBy σ := by
  rcases h with h | h <;> cases z <;> first | exact congrArg some h | exact h.elim
include ok hS
theorem law_all_on (g x w sent σ P i c) (sh : κ.H.short c) (φ : κ.Coin → Tab X R → ℝ≥0∞) : let A := Pt.ownedBy (R := R) σ
    (mean (κ.H.shown c) fun y => mean κ.H.rest fun u => mean (pi Pt.law) fun B => mean (unif S.Draws) fun d =>
      mean (unif S.Left) fun left => let m := κ.mk' (patch A B g) x sent σ P i c (κ.H.opens (w ∘ .inl) c y) d left
      φ (κ.H.shift (w ∘ .inl) c (κ.H.base c y u), (m.unseen w).2.1) (Late.fill (κ.H.hid σ c y u (m.unseen w).1) (Late.fill (lack m w) (patch A B g)))) =
    mean (unif κ.Coin) fun k => mean (pi Pt.law) fun B => φ k (patch A B g) := by
  intro A
  obtain ⟨a, a0, a1, ha⟩ := mean_given A g
  have := law_all ok hS x w sent σ P i c sh fun k T => ind (∀ z, ¬ A z → T z = g z) * φ k T
  have e (T : Tab X R) (y u t) (o d left) : (∀ z, ¬ A z → Late.fill (κ.H.hid σ c y u t) (Late.fill (lack (κ.mk' T x sent σ P i c o d left) w) T) z = g z) =
      ∀ z, ¬ A z → T z = g z := propext (forall₂_congr fun z n => by
    rw [fill_none (hid_none ok fun h => n (tree_owner (.inl h))), fill_none (lack_none fun h => n (tree_owner (.inr h)))])
  simp only [e, mean_mul, ha] at this
  exact (ENNReal.mul_right_inj a0 a1).1 this
variable (hR : R.Graded (S.dm + 1)) (wh : κ.Whole) {s : R.St} {r : Note R X} (hx : R.Holds (s, r.2.2) r.2.1)
  (hw : Nonempty S.E → S.cut r.2.1 ≠ 0)
include hR wh hx hw
theorem sim_law (g σ) {P i c} (hf : κ.F.found P = some (i, c)) (ψ : Option (Proof κ.O) → Ov X R → ℝ≥0∞) : let A := Pt.ownedBy (R := R) σ
    (mean (pi Pt.law) fun B => mean (κ.H.opening c) fun o => mean (unif S.Draws) fun d => mean (unif S.Left) fun left =>
      let m := κ.mk' (patch A B g) (s, r.2.2) r.1 σ P i c o d left; ψ (some m.proof) (Late.cover A B (writes m r.2.1))) =
    mean (unif κ.Coin) fun k => mean (pi Pt.law) fun B => let Q := planOv (κ.lastOf (patch A B g) s σ r k) P
      ψ (κ.reply (Late.fill Q (patch A B g)) s σ r k) ((coinsOv s σ r.2.1 (κ.e.symm k.1, k.2)).or (Late.cover A B Q)) := by
  intro A
  have := law_all_on ok hS g (s, r.2.2) r.2.1 r.1 σ P i c (found_ok hf).2 fun k T => ψ (κ.reply (Late.fill (planOv (κ.lastOf T s σ r k) P) T) s σ r k)
    ((coinsOv s σ r.2.1 (κ.e.symm k.1, k.2)).or (Late.cover A T (planOv (κ.lastOf T s σ r k) P)))
  refine Eq.trans ?_ (this.trans (by simp only [cover_patch, A]))
  rw [← ok.opening (r.2.1 ∘ .inl) c]
  simp only [mean_map]
  rw [mean_comm]
  refine mean_congr _ fun y hy => (mean_const κ.H.rest _).symm.trans (congrArg _ (funext fun u => congrArg _ (funext fun B =>
    congrArg _ (funext fun d => congrArg _ (funext fun left => ?_)))))
  rw [← cover_patch A B g]
  generalize patch A B g = T
  generalize hm : κ.mk' T (s, r.2.2) r.1 σ P i c (κ.H.opens (r.2.1 ∘ .inl) c y) d left = m
  have eσ : m.σ = σ := by rw [← hm]; rfl
  have a (z : Pt R X) (n : z.isLabel σ) : Late.fill (κ.H.hid σ c y u (m.unseen r.2.1).1) (Late.fill (lack m r.2.1) T) z = Late.fill (lack m r.2.1) T z :=
    fill_none (hid_none ok (by cases z <;> first | exact id | exact n.elim))
  have b (z : Pt R X) (n : z.isTree σ) : Late.fill (κ.H.hid σ c y u (m.unseen r.2.1).1) (Late.fill (lack m r.2.1) T) z =
      Late.fill (κ.H.hid σ c y u (m.unseen r.2.1).1) T z := fill_congr (fill_none (lack_none (by cases z <;> first | exact id | exact n.elim)))
  have e (z : Pt R X) (n : κ.J σ z) : Late.fill (κ.H.hid σ c y u (m.unseen r.2.1).1) (Late.fill (lack m r.2.1) T) z = T z := by
    have := κ.chain.sub _ _ n
    exact (fill_none (hid_none ok (by cases z <;> first | exact id | exact this.elim))).trans
      (fill_none (lack_none (by cases z <;> first | exact id | exact this.elim)))
  have l : κ.lastOf (Late.fill (κ.H.hid σ c y u (m.unseen r.2.1).1) (Late.fill (lack m r.2.1) T)) s σ r
      (κ.H.shift (r.2.1 ∘ .inl) c (κ.H.base c y u), (m.unseen r.2.1).2.1) = κ.d m.v.h :=
    congrArg κ.d (agree_front ok hS hR hx hw hf hy hm.symm b a e).1
  have p (z : Pt R X) (n : κ.Mine σ z) (T' : Tab X R) : Late.fill (planOv (κ.d m.v.h) P) T' z = T' z := fill_none (plan_none (mine_last ok n))
  rw [l, reply, agree ok hS hR hx hw hf hy hm.symm (fun z n => (p z (.inl n) _).trans (b z n)) (fun z n => (p z (.inr (.inl n)) _).trans (a z n))
    (fun z n => (p z (.inr (.inr n)) _).trans (e z n)) fun j => by simp [Late.fill, planOv]]
  refine congrArg _ (funext fun z => ?_)
  have t := wh.told m r.2.1 y (by rw [← hm]; exact hy) u (by rw [← hm]; rfl)
  rw [show m.c = c by rw [← hm]; rfl, eσ, show m.x.1 = s by rw [← hm]; rfl] at t
  simp only [writes, show m.plan = P by rw [← hm]; rfl, Late.cover, Ov.or]
  by_cases n1 : z.isTree σ
  · have : A z := tree_owner (.inl n1)
    rw [told_other _ _ fun _ => by cases z <;> first | exact id | exact n1.elim, t, b z n1, plan_none (mine_last ok (.inl n1)), if_pos this, if_pos this,
      Ov.or, Late.fill, show coinsOv s σ _ _ z = none by cases z <;> first | rfl | exact n1.elim]
    cases κ.H.hid σ c y u (m.unseen r.2.1).1 z <;> rfl
  rw [fill_none (hid_none ok n1)]
  cases z with
  | label σ' t' k l' =>
    rw [told_label, Late.fill]
    by_cases n2 : σ' = σ
    · have : A (.label σ' t' k l') := congrArg some n2
      rw [if_pos this, if_pos this]
      cases lack m r.2.1 (.label σ' t' k l') <;> rfl
    · rw [lack_none (eσ ▸ n2)]; rfl
  | coins => rw [told_other _ _ fun _ => id, t, Ov.or, hid_none ok n1]; rfl
  | _ => rw [told_other _ _ fun _ => id, t, Ov.or, hid_none ok n1]; exact congrArg (Option.or · _) Option.or_none
end Kit
end Vrf.Vole
