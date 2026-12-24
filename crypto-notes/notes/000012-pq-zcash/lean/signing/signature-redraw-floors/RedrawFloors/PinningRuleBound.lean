import RedrawFloors.BadSetInequality
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

section split
variable {Ω : Type}
/-- Sum over the ways to write the list as l2 ++ ρ :: l1. -/
def ssum : (List Ω → Ω → List Ω → ℝ) → List Ω → ℝ
  | _, [] => 0
  | ψ, ρ :: l => ψ [] ρ l + ssum (fun l2 => ψ (ρ :: l2)) l

lemma ssum_le (P : Ω → Prop) [DecidablePred P] (κ : ℝ) : ∀ (l : List Ω) (ψ : List Ω → Ω → List Ω → ℝ),
    (∀ l2 ρ l1, l = l2 ++ ρ :: l1 → ψ l2 ρ l1 ≤ ind (P ρ) * κ) →
    ssum ψ l ≤ (l.countP fun ρ => P ρ) * κ
  | [], _, _ => by simp [ssum]
  | ρ :: l, ψ, h => by
      have h1 := h [] ρ l rfl
      have h2 := ssum_le P κ l (fun l2 => ψ (ρ :: l2)) fun l2 ρ' l1 e => h _ _ _ (by simp [e])
      rw [ssum, List.countP_cons]
      by_cases hp : P ρ
      · rw [ind_pos hp] at h1; simp only [hp, decide_true, if_true]; push_cast; linarith
      · rw [ind_neg hp] at h1; simp only [hp, decide_false]; simp; linarith
lemma ssum_sum {ι : Type} (s : Finset ι) : ∀ (l : List Ω) (ψ : ι → List Ω → Ω → List Ω → ℝ),
    ssum (fun l2 ρ l1 => ∑ i ∈ s, ψ i l2 ρ l1) l = ∑ i ∈ s, ssum (ψ i) l
  | [], _ => by simp [ssum]
  | ρ :: l, ψ => by
      simp only [ssum, sum_add_distrib, ← ssum_sum s l fun i l2 => ψ i (ρ :: l2)]
lemma ssum_nonneg : ∀ (l : List Ω) (ψ : List Ω → Ω → List Ω → ℝ), (∀ a b c, 0 ≤ ψ a b c) → 0 ≤ ssum ψ l
  | [], _, _ => le_rfl
  | _ :: l, _, h => add_nonneg (h ..) (ssum_nonneg l _ fun _ _ _ => h ..)
lemma le_ssum (ρ : Ω) (l1 : List Ω) : ∀ (l2 : List Ω) (ψ : List Ω → Ω → List Ω → ℝ),
    (∀ a b c, 0 ≤ ψ a b c) → ψ l2 ρ l1 ≤ ssum ψ (l2 ++ ρ :: l1)
  | [], _, h => le_add_of_nonneg_right (ssum_nonneg _ _ fun _ _ _ => h ..)
  | a :: l2, ψ, h => (le_ssum ρ l1 l2 (fun l => ψ (a :: l)) fun _ _ _ => h ..).trans
      (le_add_of_nonneg_left (h ..))

variable [Fintype Ω] (L : Law Ω)
lemma Law.d_acc' (G : List Ω → ℝ) (acc : List Ω) : ∀ (n : ℕ) (a : List Ω),
    L.iid n (a ++ acc) G = L.iid n a fun l => G (l ++ acc)
  | 0, _ => rfl
  | n + 1, a => by simp only [Law.iid, ← Law.d_acc' G acc n]; rfl
lemma Law.d_acc (G : List Ω → ℝ) (acc : List Ω) (n : ℕ) :
    L.iid n acc G = L.iid n [] fun l => G (l ++ acc) := L.d_acc' G acc n []

/-- l1 = i earlier draws, ρ, l2 = j later draws. -/
def Law.tri (i j : ℕ) (ψ : List Ω → Ω → List Ω → ℝ) : ℝ :=
  L.iid i [] fun l1 => L.iid j [] fun l2 => L.E fun ρ => ψ l2 ρ l1

lemma Law.ssum_E : ∀ (n : ℕ) (ψ : List Ω → Ω → List Ω → ℝ),
    L.iid n [] (ssum ψ) = ∑ i ∈ range n, L.tri i (n - 1 - i) ψ
  | 0, _ => by simp [Law.iid, ssum]
  | n + 1, ψ => by
      rw [Law.iid_succ, sum_range_succ]
      simp only [ssum, Law.E_add, Law.iid_add]
      rw [add_comm]
      congr 1
      · rw [Law.iid_comm]
        simp only [Law.ssum_E n, Law.E_sum]
        refine sum_congr rfl fun i hi => ?_
        have := mem_range.1 hi
        rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega]
        simp only [Law.tri, Law.iid_succ]
        rw [← Law.iid_comm]
        congr 1; funext l1
        rw [← Law.iid_comm]
      · simp [Law.tri, Law.iid]
lemma Law.tri_app (i j : ℕ) (φ : Ω → List Ω → ℝ) :
    L.tri i j (fun l2 ρ l1 => φ ρ (l2 ++ l1)) = L.iid (i + j) [] fun l => L.E fun ρ => φ ρ l := by
  rw [Law.iid_add_len, Law.tri]
  congr 1; funext l1
  rw [L.d_acc _ l1]
lemma Law.tri_sym (i j : ℕ) (φ : Ω → List Ω → ℝ) :
    (i + 1 + j) * L.tri i j (fun l2 ρ l1 => φ ρ (l2 ++ l1))
      = L.iid (i + 1 + j) [] (ssum fun l2 ρ l1 => φ ρ (l2 ++ l1)) := by
  rw [Law.ssum_E, sum_congr rfl (g := fun _ => L.tri i j fun l2 ρ l1 => φ ρ (l2 ++ l1))]
  · simp
  · intro k hk
    have := mem_range.1 hk
    rw [Law.tri_app, Law.tri_app, show k + (i + 1 + j - 1 - k) = i + j by omega]
lemma Law.tri_eq (i j : ℕ) (G : List Ω → Ω → List Ω → ℝ) :
    (L.iid i [] fun l1 => L.E fun ρ => L.iid j (ρ :: l1) (G l1 ρ))
      = L.tri i j fun l2 ρ l1 => G l1 ρ (l2 ++ ρ :: l1) := by
  unfold Law.tri
  congr 1; funext l1
  rw [Law.iid_comm]
  congr 1; funext ρ
  exact L.d_acc _ _ _
end split

lemma pinset_congr (rule : List (X × Y) → X → Y → Prop) {Z Z' : Finset X} (f : X → Y) :
    ∀ (xs : List X) (p : List (X × Y)), (∀ x ∈ xs, x ∈ Z ↔ x ∈ Z') →
      pinset rule Z f xs p = pinset rule Z' f xs p
  | [], _, _ => rfl
  | x :: xs, p, h => by
      simp only [pinset, h x (by simp), pinset_congr rule f xs _ fun z hz => h z (by simp [hz])]

lemma pinset_moment {α : Type} (μ : X → Law Y) (rule : List (X × Y) → X → Y → Prop) (Z : Finset X)
    {a w : ℝ} (ha : 1 ≤ a) (hw : 0 ≤ w) (hr : ∀ p x, ((μ x).E fun y => ind (rule p x y)) ≤ w) :
    ∀ (t : Q X Y α) (d : ℕ) (c : X → Option Y) (p : List (X × Y)), t.Depth d →
    (∀ x, c x ≠ none → x ∈ Z ∨ x ∈ p.map Prod.fst) →
    (Law.pi μ).E (fun f' => a ^ (pinset rule Z (over c f') (t.calls (over c f')) p).card)
      ≤ (1 + a * w) ^ d
  | .ret _, d, c, p, _, _ => by
      simp only [Q.calls, pinset, card_empty, pow_zero, Law.E_const]
      exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  | .ask x k, d, c, p, hd, h => by
      have h1 : (1 : ℝ) ≤ 1 + a * w := le_add_of_nonneg_right (by positivity)
      obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := hd.1; omega⟩
      have hd2 : ∀ y, (k y).Depth d := hd.2
      cases hy : c x with
      | some y =>
        have e : ∀ f', over c f' x = y := fun f' => by simp [over, hy]
        have hn : ¬ (x ∉ Z ∧ x ∉ p.map Prod.fst ∧ rule p x y) := fun H =>
          (h x (by simp [hy])).elim H.1 H.2.1
        simp only [Q.calls, pinset, e, if_neg hn, empty_union]
        exact (pinset_moment μ rule Z ha hw hr _ d c _ (hd2 y) fun z hz =>
          (h z hz).imp id fun H => by simp only [List.map_cons, List.mem_cons]; exact Or.inr H).trans
          (pow_le_pow_right₀ h1 (by omega))
      | none =>
        rw [pi_update μ x]
        have e : ∀ y f', over c (Function.update f' x y) = over (Function.update c x (some y)) f' := by
          intro y f'; funext z
          by_cases hz : z = x
          · subst hz; simp [over, hy]
          · simp [over, Function.update_of_ne hz]
        have e2 : ∀ y f', over (Function.update c x (some y)) f' x = y := fun y f' => by simp [over]
        simp only [Q.calls, pinset, e, e2]
        have K0 : 0 ≤ (1 + a * w) ^ d := by positivity
        calc _ ≤ (μ x).E fun y => (1 + a * ind (rule p x y)) * (1 + a * w) ^ d := by
              refine Law.E_mono _ fun y => ?_
              have ih := pinset_moment μ rule Z ha hw hr _ d (Function.update c x (some y))
                ((x, y) :: p) (hd2 y) fun z hz => by
                  simp only [List.map_cons, List.mem_cons]
                  by_cases hzx : z = x
                  · exact Or.inr (Or.inl hzx)
                  · rw [Function.update_of_ne hzx] at hz; exact (h z hz).imp id Or.inr
              have i0 := ind_nonneg (rule p x y)
              refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
              rw [← Law.E_mul]
              refine Law.E_mono _ fun f' => ?_
              refine (pow_le_pow_right₀ ha (card_union_le _ _)).trans ?_
              rw [pow_add]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              split_ifs with H
              · rw [ind_pos H.2.2]; simp
              · simp; positivity
          _ ≤ _ := by
              rw [Law.E_mul', Law.E_add, Law.E_const, Law.E_mul, pow_succ, mul_comm]
              exact mul_le_mul_of_nonneg_left
                (add_le_add_right (mul_le_mul_of_nonneg_left (hr p x) (by linarith)) _) K0

lemma d_pow_le_e {z : ℝ} {n : ℕ} (hz : 0 ≤ z) (h : n * z ≤ 1) : (1 + z) ^ n ≤ Real.exp 1 := by
  refine (pow_le_pow_left₀ (by linarith) (show 1 + z ≤ Real.exp z by linarith [Real.add_one_le_exp z]) n).trans ?_
  rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 h

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

lemma d_try_calls (r0 f ρ g) : (sc.tryT (sc.sk r0 f) (sc.pk r0 f) ρ).calls g = sc.Qc r0 f ρ g := by
  simp [tryT, Q.calls_bind, Q.calls_traceK, Qc, verT]
lemma Qc_hist (r0 l) : sc.OfHist r0 l (sc.Qc r0) := fun f g H => by
  have h0 := congrArg Prod.fst (sc.gen_hist r0 _ f g H)
  simp only at h0
  funext ρ u
  simp only [Qc, sc.verT_hist r0 l f g H, sk, h0]
lemma Qc_self {r0 f g l} (H : ∀ x ∈ sc.D r0 f l, g x = f x) {ρ} (hρ : ρ ∈ l) :
    sc.Qc r0 g ρ g = sc.Qc r0 f ρ f := by
  rw [sc.Qc_hist r0 l f g H, ← d_try_calls, ← d_try_calls]
  refine (Q.congr _ fun x hx => H x (d_D.2 (Or.inr ?_))).2
  rw [d_try_calls] at hx
  exact List.countP_pos_iff.2 ⟨ρ, hρ, by simpa using hx⟩
lemma Core_hist (r0 l) : sc.OfHist r0 l fun f => sc.Core r0 f l := fun f g H => by
  have h0 : sc.D r0 g [] = sc.D r0 f [] := by
    have := (sc.D_hist r0 []).append sc l f g (by simpa using H)
    exact this
  ext x
  rw [d_Core, d_Core, h0, List.countP_congr fun ρ hρ => by rw [sc.Qc_self H hρ]]

def Xi (r0 : R0) (f : X → Y) (ρ : M × R) (l : List (M × R)) : Finset X :=
  (sc.D r0 f l).filter fun x => x ∈ sc.Qc r0 f ρ f ∧ x ∉ sc.Core r0 f l
def Yi (r0 : R0) (f : X → Y) (ρ : M × R) (l : List (M × R)) : Finset X :=
  (sc.D r0 f l).filter fun x => x ∈ sc.V r0 f ρ f ∧ x ∉ sc.Seen r0 f l
def Kp (r0 : R0) (f : X → Y) (l : List (M × R)) (A B : Finset X) : (X → Option Y) × Finset X :=
  (fun x => if x ∈ sc.Core r0 f l ∪ A then some (f x) else none,
    (sc.Core r0 f l ∪ A) ∩ sc.Seen r0 f l ∪ B)

lemma Kn_eq (r0 f l2 ρ l1) : sc.Kn r0 f (l2 ++ ρ :: l1) =
    sc.Kp r0 f (l2 ++ l1) (sc.Xi r0 f ρ (l2 ++ l1)) (sc.Yi r0 f ρ (l2 ++ l1)) := by
  have h : sc.Core r0 f (l2 ++ ρ :: l1) = sc.Core r0 f (l2 ++ l1) ∪ sc.Xi r0 f ρ (l2 ++ l1) := by
    ext x; simp only [d_Core_mid, mem_union, Xi, mem_filter]; tauto
  simp only [Kn, Kp, ← h, Prod.mk.injEq, true_and]
  ext x
  have a := @d_Core_D _ _ _ _ _ _ _ _ _ _ _ _ _ _ sc r0 f x (l2 ++ l1)
  have b := @d_V_Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ sc r0 f x ρ f
  simp only [d_Core_mid, d_Seen_mid, mem_union, mem_inter, Yi, mem_filter]; tauto

lemma XY_sum (r0 f) (l : List (M × R)) :
    ssum (fun l2 ρ l1 => (((sc.Xi r0 f ρ (l2 ++ l1)).card : ℝ) + (sc.Yi r0 f ρ (l2 ++ l1)).card)) l
      ≤ 3 * (sc.Core r0 f l).card := by
  have c : ∀ A : Finset X, (A.card : ℝ) = ∑ x, ind (x ∈ A) := fun A => by
    simpa using (d_sum_ind A fun _ => 1).symm
  have e : (fun l2 ρ l1 => (((sc.Xi r0 f ρ (l2 ++ l1)).card : ℝ) + (sc.Yi r0 f ρ (l2 ++ l1)).card))
      = fun l2 ρ l1 => ∑ x, ∑ b : Bool, if b then ind (x ∈ sc.Xi r0 f ρ (l2 ++ l1))
          else ind (x ∈ sc.Yi r0 f ρ (l2 ++ l1)) := by
    funext l2 ρ l1; simp [c, sum_add_distrib]
  rw [e, ssum_sum, c, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [ssum_sum, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  have h1 := ssum_le (fun ρ => x ∈ sc.Qc r0 f ρ f)
    (ind ((l.countP fun ρ => x ∈ sc.Qc r0 f ρ f) = 2)) l
    (fun l2 ρ l1 => ind (x ∈ sc.Xi r0 f ρ (l2 ++ l1))) fun l2 ρ l1 e => by
      rw [← d_ind_and]
      refine ind_mono fun H => ?_
      obtain ⟨a, b, c⟩ := mem_filter.1 H
      rw [d_D] at a
      rw [d_Core, not_or] at c
      have a := a.resolve_left c.1
      have c := c.2
      simp only [e, List.countP_append, List.countP_cons, b, decide_true, if_true, true_and] at a c ⊢
      omega
  have h2 := ssum_le (fun ρ => x ∈ sc.V r0 f ρ f)
    (ind ((l.countP fun ρ => x ∈ sc.V r0 f ρ f) = 1 ∧ x ∈ sc.Core r0 f l)) l
    (fun l2 ρ l1 => ind (x ∈ sc.Yi r0 f ρ (l2 ++ l1))) fun l2 ρ l1 e => by
      rw [← d_ind_and]
      refine ind_mono fun H => ?_
      obtain ⟨a, b, c⟩ := mem_filter.1 H
      refine ⟨b, ?_, e ▸ d_Core_mid.2 (Or.inr ⟨d_V_Q b, a⟩)⟩
      rw [d_Seen] at c
      simp only [e, List.countP_append, List.countP_cons, b, decide_true, if_true] at c ⊢
      omega
  have i0 := ind_nonneg (x ∈ sc.Core r0 f l)
  have h3 : ((l.countP fun ρ => x ∈ sc.Qc r0 f ρ f : ℕ) : ℝ) *
      ind ((l.countP fun ρ => x ∈ sc.Qc r0 f ρ f) = 2) ≤ 2 * ind (x ∈ sc.Core r0 f l) := by
    by_cases H : (l.countP fun ρ => x ∈ sc.Qc r0 f ρ f) = 2
    · rw [ind_pos H, ind_pos (d_Core.2 (Or.inr H.ge)), H]; norm_num
    · rw [ind_neg H]; linarith
  have h4 : ((l.countP fun ρ => x ∈ sc.V r0 f ρ f : ℕ) : ℝ) *
      ind ((l.countP fun ρ => x ∈ sc.V r0 f ρ f) = 1 ∧ x ∈ sc.Core r0 f l)
      ≤ ind (x ∈ sc.Core r0 f l) := by
    by_cases H : (l.countP fun ρ => x ∈ sc.V r0 f ρ f) = 1 ∧ x ∈ sc.Core r0 f l
    · rw [ind_pos H, ind_pos H.2, H.1]; norm_num
    · rw [ind_neg H]; linarith
  linarith

lemma mixPinning {Q0 qS v q : ℕ} (hb : sc.Bounds Q0 qS v) (hq : qS + v ≤ q) {a w z : ℝ} (ha : 1 ≤ a)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (haw : q * (a * w) ≤ 1) (r0 : R0) (l : List (M × R))
    (hl : ((Q0 + q * l.length : ℕ) : ℝ) * z ≤ 1)
    (rule : (X → Option Y) × Finset X → (X → Y) → M × R → List (X × Y) → X → Y → Prop)
    (h1 : ∀ K, sc.OfHist r0 l (rule K))
    (h2 : ∀ K f ρ p x, ((sc.μ x).E fun y => ind (rule K f ρ p x y)) ≤ w) :
    ((Law.pi sc.μ).E fun f => sc.rho.E fun ρ => z ^ (sc.Xi r0 f ρ l).card * (z ^ (sc.Yi r0 f ρ l).card *
      a ^ (pinset (rule (sc.Kp r0 f l (sc.Xi r0 f ρ l) (sc.Yi r0 f ρ l)) f ρ) (sc.D r0 f l) f
        (sc.Qc r0 f ρ f) []).card)) ≤ Real.exp 3 := by
  let Φ : (X → Y) → M × R → (X → Y) → ℝ := fun f ρ g =>
    ∑ A ∈ (sc.D r0 f l).powerset, z ^ A.card * ∑ B ∈ (sc.D r0 f l).powerset, z ^ B.card *
      a ^ (pinset (rule (sc.Kp r0 f l A B) f ρ) (sc.D r0 f l) g (sc.Qc r0 f ρ g) []).card
  refine le_trans (b := (Law.pi sc.μ).E fun f => sc.rho.E fun ρ => Φ f ρ f)
    (Law.E_mono _ fun f => Law.E_mono _ fun ρ => ?_) ?_
  · refine le_trans ?_ (single_le_sum (a := sc.Xi r0 f ρ l)
      (fun A _ => mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity))
      (mem_powerset.2 (filter_subset _ _)))
    exact mul_le_mul_of_nonneg_left (single_le_sum (a := sc.Yi r0 f ρ l)
      (f := fun B => z ^ B.card * a ^ (pinset (rule (sc.Kp r0 f l (sc.Xi r0 f ρ l) B) f ρ)
        (sc.D r0 f l) f (sc.Qc r0 f ρ f) []).card) (fun _ _ => by positivity)
      (mem_powerset.2 (filter_subset _ _))) (by positivity)
  rw [sc.stopped_law r0 l Φ fun f g H => by
    have a1 : sc.D r0 g l = sc.D r0 f l := sc.D_hist r0 l f g H
    have a2 : sc.Core r0 g l = sc.Core r0 f l := sc.Core_hist r0 l f g H
    have a3 : sc.Seen r0 g l = sc.Seen r0 f l := congrArg Prod.snd (sc.LS_hist r0 l f g H)
    funext ρ u
    simp only [Φ, a1, sc.Qc_hist r0 l f g H, fun K => h1 K f g H]
    refine sum_congr rfl fun A hA => ?_
    have : sc.Kp r0 g l A = sc.Kp r0 f l A := by
      funext B
      simp only [Kp, a2, a3, Prod.mk.injEq, and_true]
      funext x
      split_ifs with hx
      · rw [H x ((mem_union.1 hx).elim d_Core_D fun h => mem_powerset.1 hA h)]
      · rfl
    rw [this]]
  refine Law.E_le _ fun f => Law.E_le _ fun ρ => ?_
  have hs : ∑ A ∈ (sc.D r0 f l).powerset, z ^ A.card ≤ Real.exp 1 := by
    have := prod_one_add (f := fun _ : X => z) (sc.D r0 f l)
    simp only [prod_const] at this
    rw [← this]
    exact d_pow_le_e hz (le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (sc.d_D_card hb hq r0 f l)) hz) hl)
  simp only [Φ, Law.E_sum, Law.E_mul]
  have e0 := (Real.exp_pos 1).le
  calc _ ≤ ∑ A ∈ (sc.D r0 f l).powerset, z ^ A.card *
        ∑ B ∈ (sc.D r0 f l).powerset, z ^ B.card * Real.exp 1 := by
        refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (sum_le_sum fun B _ =>
          mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
        have e : ∀ f', sc.fresh r0 f l f' = over (fun x => if x ∈ sc.D r0 f l then some (f x) else none) f' := by
          intro f'; funext x; simp only [over, fresh]; split_ifs <;> rfl
        simp only [e, ← d_try_calls]
        refine (pinset_moment sc.μ _ _ ha hw (h2 _ f ρ) _ q _ []
          ((Q.Depth.bind (fun s => Q.Depth.traceK _ (hb.ver _ _ _)) (hb.sign _ _ _)).mono hq)
          fun x hx => Or.inl (by by_contra h; simp [h] at hx)).trans (d_pow_le_e (by positivity) haw)
    _ ≤ Real.exp 1 * (Real.exp 1 * Real.exp 1) := by
        rw [← sum_mul, ← sum_mul]
        exact mul_le_mul hs (mul_le_mul_of_nonneg_right hs e0)
          (mul_nonneg (sum_nonneg fun _ _ => by positivity) e0) e0
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; norm_num

theorem rule_step_bound : sc.PinningRuleBound := by
  intro Q0 qS v q i j d γ rule hb hq hq1 hd hγ h1 h2
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hn : (1 : ℝ) ≤ i + 1 + j := by have : (0 : ℝ) ≤ i + j := by positivity
                                      linarith
  have hd1 : 1 ≤ d := by have : (0 : ℝ) ≤ Q0 := by positivity
                         nlinarith
  have hld := Real.log_nonneg hd1
  set g := γ * Real.log 2 - Real.log q with hg
  have haw : q * (Real.exp g * (2 : ℝ) ^ (-γ)) ≤ 1 := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add, show g + Real.log 2 * -γ = -Real.log q by
      rw [hg]; ring, Real.exp_neg, Real.exp_log (by linarith), mul_inv_cancel₀ (by linarith)]
  have hXY : (sc.EW fun r0 f => sc.rho.tri i j fun l2 ρ l1 =>
      (((sc.Xi r0 f ρ (l2 ++ l1)).card : ℝ) + (sc.Yi r0 f ρ (l2 ++ l1)).card))
      ≤ 3 * (sc.coreE (i + 1 + j) / (i + 1 + j)) := by
    rw [← mul_div_assoc, le_div_iff₀' (by linarith), coreE, En_eq, ← EE_mul]
    simp only [EW, ← Law.E_mul]
    refine sc.EW_mono fun r f => ?_
    rw [sc.rho.tri_sym i j fun ρ l => (((sc.Xi r f ρ l).card : ℝ) + (sc.Yi r f ρ l).card)]
    exact Law.iid_mono _ _ _ fun l => sc.XY_sum r f l
  rw [le_div_iff₀' hγ]
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_right hXY hld) 3)
  simp only [En, Law.tri_eq]
  simp only [EW, Law.tri]
  rw [mul_comm _ (Real.log d), ← sc.coin0.E_const 3, ← Law.E_mul, ← Law.E_mul, ← Law.E_add]
  refine Law.E_mono _ fun r => ?_
  rw [← Law.iid_comm, ← Law.iid_comm, ← sc.rho.iid_const 3 i [], ← Law.iid_mul, ← Law.iid_mul,
    ← Law.iid_add]
  refine Law.iid_mono' _ _ _ fun l1 e1 => ?_
  rw [← Law.iid_comm, ← Law.iid_comm, ← sc.rho.iid_const 3 j [], ← Law.iid_mul, ← Law.iid_mul,
    ← Law.iid_add]
  refine Law.iid_mono' _ _ _ fun l2 e2 => ?_
  simp only [List.append_nil]
  have m := sc.mixPinning hb hq (a := Real.exp g) (w := (2 : ℝ) ^ (-γ)) (z := Real.exp (-Real.log d))
    (Real.one_le_exp hγ.le) (by positivity) (Real.exp_pos _).le haw r (l2 ++ l1)
    (by rw [Real.exp_neg, Real.exp_log (by linarith), ← div_eq_mul_inv, div_le_one (by linarith),
          List.length_append, e1, e2]; push_cast; nlinarith)
    (fun K => rule r K l1) (fun K => (h1 r K l1).append sc l2) fun K => h2 r K l1
  have m2 := mul_le_mul_of_nonneg_left m (Real.exp_pos (-3)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at m2
  refine le_trans ?_ (add_le_add_right ((add_le_add_left m2 2).trans_eq (by norm_num)) _)
  rw [← (Law.pi sc.μ).E_const 2, ← Law.E_mul, ← Law.E_mul, ← Law.E_mul, ← Law.E_add, ← Law.E_add]
  refine Law.E_mono _ fun f => ?_
  rw [← sc.rho.E_const 2, ← Law.E_mul, ← Law.E_mul, ← Law.E_mul, ← Law.E_add, ← Law.E_add]
  refine Law.E_mono _ fun ρ => ?_
  rw [Kn_eq, pinset_congr _ f _ _ (Z' := sc.D r f (l2 ++ l1)) fun x hx => by
    rw [d_Core_mid]; exact ⟨fun H => H.elim d_Core_D And.right, fun H => Or.inr ⟨hx, H⟩⟩]
  simp only [← Real.exp_nat_mul, ← Real.exp_add]
  refine le_trans ?_ (add_le_add_right (add_le_add_left (Real.add_one_le_exp _) _) _)
  linarith
end Scheme
end PlainSigFloors
