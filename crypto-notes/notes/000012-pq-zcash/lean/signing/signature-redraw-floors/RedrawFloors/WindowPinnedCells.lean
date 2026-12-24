import RedrawFloors.VirtualSignerPotential
/-! Pinned cells of the window. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

section Fixed
variable {α : Type} (μ : X → Law Y) (G : ℝ) (goal : (X → Option Y) → Finset X → Prop)
lemma sub_pin (f : X → Y) : ∀ (t : Q X Y α) c B, B ⊆ pin μ G goal t c B f
  | .ret _, _, _ => Subset.refl _
  | .ask x k, c, B => by
      unfold pin
      split
      · exact sub_pin f _ _ _
      · refine Subset.trans ?_ (sub_pin f _ _ _)
        split_ifs
        · exact subset_insert _ _
        · exact Subset.refl _
lemma pin_congr {f g : X → Y} : ∀ (t : Q X Y α) c B, (∀ x y, c x = some y → f x = y) →
    (∀ x ∈ t.calls f, g x = f x) → pin μ G goal t c B g = pin μ G goal t c B f
  | .ret _, _, _, _, _ => rfl
  | .ask x k, c, B, h1, h2 => by
      have h3 : ∀ z ∈ (k (f x)).calls f, g z = f z := fun z hz => h2 z (by simp [Q.calls, hz])
      cases hy : c x with
      | some y =>
        simp only [pin, hy]
        exact pin_congr _ _ _ h1 (h1 x y hy ▸ h3)
      | none =>
        simp only [pin, hy, h2 x (by simp [Q.calls])]
        refine pin_congr _ _ _ (fun z y hz => ?_) h3
        by_cases e : z = x
        · subst e; simpa using hz
        · rw [Function.update_of_ne e] at hz; exact h1 z y hz

lemma pin_moment' {a : ℝ} (ha : 1 ≤ a) (hG : 0 < G) (Bl B0 : Finset X) (f0 : X → Y) :
    ∀ (t : Q X Y α) (d : ℕ) (c : X → Option Y) (B : Finset X), t.Depth d → ¬ Win μ G goal t c B →
    (∀ x ∈ B0, c x ≠ none) →
    (Law.pi μ).E (fun f' => ind (Disjoint (pin μ G goal t c B (over c (patch Bl f0 f')) \ B0) Bl) *
      a ^ (pin μ G goal t c B (over c (patch Bl f0 f'))).card) ≤ a ^ B.card * (1 + a / G) ^ d
  | .ret _, d, c, B, _, _, _ => by
      simp only [pin, Law.E_const]
      exact (mul_le_of_le_one_left (by positivity) (ind_le_one _)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
  | .ask x k, d, c, B, hd, h, h0 => by
      have h1 : (1 : ℝ) ≤ 1 + a / G := le_add_of_nonneg_right (by positivity)
      obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by have := hd.1; omega⟩
      have hd2 : ∀ y, (k y).Depth d := hd.2
      have hup : a ^ B.card * (1 + a / G) ^ d ≤ a ^ B.card * (1 + a / G) ^ (d + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) (by positivity)
      have h0' : ∀ y, ∀ z ∈ B0, Function.update c x (some y) z ≠ none := fun y z hz => by
        by_cases e : z = x
        · subst e; simp
        · rw [Function.update_of_ne e]; exact h0 z hz
      unfold Win at h
      cases hy : c x with
      | some y =>
        simp only [hy] at h
        simp only [pin, hy]
        exact (pin_moment' ha hG Bl B0 f0 _ d c B (hd2 y) h h0).trans hup
      | none =>
        simp only [hy, not_or, not_exists, not_le] at h
        have e2 : ∀ y f', over (Function.update c x (some y)) f' x = y := fun y f' => by simp [over]
        by_cases hx : x ∈ Bl
        · have e3 : ∀ f', over c (patch Bl f0 f')
              = over (Function.update c x (some (f0 x))) (patch Bl f0 f') := fun f' => by
            rw [← over_update c hy, Function.update_eq_self_iff.2 (by simp [patch, hx])]
          simp only [pin, hy, e3, e2]
          split_ifs with hw
          · refine le_trans (Law.E_le _ (c := 0) fun f' => ?_) (by positivity)
            rw [ind_neg fun H => disjoint_left.1 H (mem_sdiff.2
              ⟨sub_pin μ G goal _ _ _ _ (mem_insert_self _ _), fun e => h0 x e hy⟩) hx, zero_mul]
          · exact (pin_moment' ha hG Bl B0 f0 _ d _ B (hd2 _) hw (h0' _)).trans hup
        rw [pi_update μ x]
        have e3 : ∀ y f', patch Bl f0 (Function.update f' x y) = Function.update (patch Bl f0 f') x y :=
          fun y f' => by
            funext z
            by_cases e : z = x
            · subst e; simp [patch, hx]
            · simp [patch, Function.update_of_ne e]
        simp only [pin, hy, e3, over_update c hy, e2]
        set K := a ^ B.card * (1 + a / G) ^ d with hK
        have K0 : 0 ≤ K := by positivity
        calc _ ≤ (μ x).E fun y =>
              K + K * a * ind (Win μ G goal (k y) (Function.update c x (some y)) B) := by
              refine Law.E_mono _ fun y => ?_
              split_ifs with hw
              · refine (pin_moment' ha hG Bl B0 f0 _ d _ _ (hd2 y) (h.1 y) (h0' _)).trans ?_
                have := pow_le_pow_right₀ ha (card_insert_le x B)
                have := mul_le_mul_of_nonneg_right this (show 0 ≤ (1 + a / G) ^ d by positivity)
                rw [ind_pos hw, hK]; rw [pow_succ] at this; rw [hK] at K0; linarith
              · refine (pin_moment' ha hG Bl B0 f0 _ d _ _ (hd2 y) hw (h0' _)).trans ?_
                rw [ind_neg hw]; linarith
          _ ≤ _ := by
              rw [Law.E_add, Law.E_const, Law.E_mul, pow_succ, ← mul_assoc, ← hK]
              have : ((μ x).E fun y => ind (Win μ G goal (k y) (Function.update c x (some y)) B))
                  ≤ 1 / G := by rw [le_div_iff₀ hG]; linarith [h.2]
              have := mul_le_mul_of_nonneg_left this (show 0 ≤ K * a by positivity)
              have e : K * (1 + a / G) = K + K * a * (1 / G) := by ring
              linarith
end Fixed

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)
def runsT (sk : SK) (pk : PK) : List (M × R) → Q X Y Unit
  | [] => .ret ()
  | ρ :: w => (sc.tryV sk pk ρ).bind fun _ => runsT sk pk w
def runCells (r : R0) (f : X → Y) (ρ : M × R) : List X := (sc.tryV (sc.sk r f) (sc.pk r f) ρ).calls f
lemma mem_D_cons (r f ρ l x) : x ∈ sc.D r f (ρ :: l) ↔ x ∈ sc.runCells r f ρ ∨ x ∈ sc.D r f l := by
  simp only [D, Lst, Seen, V, verT, runCells, tryV, Q.calls_bind, Q.calls_traceV, mem_union,
    List.mem_toFinset, List.mem_append]; tauto
lemma mem_D (r f x) : ∀ l, x ∈ sc.D r f l ↔
    x ∈ (sc.runsT (sc.sk r f) (sc.pk r f) l).calls f ∨ x ∈ sc.D r f []
  | [] => by simp [runsT, Q.calls]
  | ρ :: l => by rw [mem_D_cons, mem_D r f x l, runsT, Q.calls_bind, List.mem_append, or_assoc]; rfl
lemma runsT_depth {Q0 qS v q} (hb : sc.Bounds Q0 qS v) (hq : qS + v ≤ q) (sk pk) :
    ∀ l : List (M × R), (sc.runsT sk pk l).Depth (q * l.length)
  | [] => trivial
  | _ :: l => (Q.Depth.bind (fun _ => runsT_depth hb hq sk pk l) (Q.Depth.bind
      (fun _ => Q.Depth.traceV _ (hb.ver _ _ _)) (hb.sign _ _ _))).mono (by
        simp only [List.length_cons, mul_add]; omega)
lemma D_card {Q0 qS v q} (hb : sc.Bounds Q0 qS v) (hq : qS + v ≤ q) (r f l) :
    (sc.D r f l).card ≤ Q0 + q * l.length := by
  have : sc.D r f l ⊆ ((sc.Gen r).calls f ++ (sc.runsT (sc.sk r f) (sc.pk r f) l).calls f).toFinset :=
    fun x hx => by
      have := (sc.mem_D r f x l).1 hx
      simpa [D, Lst, Seen, or_comm] using this
  refine (card_le_card this).trans ((List.toFinset_card_le _).trans ?_)
  rw [List.length_append]
  exact add_le_add ((hb.gen r).len f) ((sc.runsT_depth hb hq _ _ l).len f)
def goalE (nr : Prop) (T : ℕ) (W ε : ℝ) (k : PK) (c : X → Option Y) (B : Finset X) : Prop :=
  ∃ sk' c2 B2, (∀ f, RealT c B f → RealT c2 B2 f) ∧ ε ≤ sc.tryQ nr T W k sk' c2 B2
end Scheme

variable [Fintype S]
namespace MS
open Scheme
variable (sc : MS X Y M R0 R SK PK S) (goal : PK → (X → Option Y) → Finset X → Prop) (G : ℝ) (g' : ℕ)
def cE : Wt X Y M R0 R S (X → Option Y) := fun r gl t f =>
  restr (sc.D r f (suf g' gl) ∪ sc.SeenT r f t) f
def B0 : Wt X Y M R0 R S (Finset X) := fun r gl t f => sc.D r f (suf g' gl) \ sc.SeenT r f t
def WinE : Wt X Y M R0 R S Prop := fun r gl t f => Win sc.μ G (goal (sc.pk r f))
  (sc.runsT (sc.sk r f) (sc.pk r f) gl) (sc.cE g' r gl t f) (sc.B0 g' r gl t f)
def pinE (r : R0) (gl : List (M × R)) (t : List (M × Option S)) (f g : X → Y) : Finset X := pin sc.μ G (goal (sc.pk r f))
  (sc.runsT (sc.sk r f) (sc.pk r f) gl) (sc.cE g' r gl t f) (sc.B0 g' r gl t f) g
def Bx : Wt X Y M R0 R S (Finset X) := fun r gl t f =>
  if sc.WinE goal G g' r gl t f then ∅ else sc.pinE goal G g' r gl t f f \ sc.B0 g' r gl t f

lemma Bx_eq (r gl t) {f g : X → Y} (H : ∀ x ∈ sc.D r f (suf g' gl) ∪ sc.SeenT r f t, g x = f x) :
    sc.Bx goal G g' r gl t g =
      if sc.WinE goal G g' r gl t f then ∅ else sc.pinE goal G g' r gl t f g \ sc.B0 g' r gl t f := by
  have H' := fun x hx => H x (mem_union_left _ hx)
  obtain ⟨a1, a2, -⟩ := sc.key_hist r _ H'
  have a3 : sc.D r g (suf g' gl) = sc.D r f (suf g' gl) := sc.D_hist r _ f g H'
  have a4 := sc.SeenT_congr r _ t H
  have a5 : sc.cE g' r gl t g = sc.cE g' r gl t f := by
    funext x; simp only [cE, a3, a4, restr]; split_ifs with hx
    · rw [H x hx]
    · rfl
  have a6 : sc.B0 g' r gl t g = sc.B0 g' r gl t f := by simp only [B0, a3, a4]
  have a7 : sc.WinE goal G g' r gl t g = sc.WinE goal G g' r gl t f := by simp only [WinE, a1, a2, a5, a6]
  simp only [Bx, a7, pinE, a1, a2, a5, a6]

lemma Bx_off (r gl t f) : Disjoint (sc.D r f (suf g' gl) ∪ sc.SeenT r f t) (sc.Bx goal G g' r gl t f) := by
  refine disjoint_left.2 fun x h1 h2 => ?_
  unfold Bx at h2
  split_ifs at h2
  · simp at h2
  · have := (pin_sub _ _ _ _ _ _ _ x (mem_sdiff.1 h2).1).resolve_left (mem_sdiff.1 h2).2
    rw [cE, restr, if_pos h1] at this
    cases this

variable {sc} in
lemma Pot.pin {Q0 qS v q} (hb : sc.toScheme.Bounds Q0 qS v) (hq : qS + v ≤ q) (hv : 1 ≤ v) {g n c}
    (hg : g' ≤ g) (h : sc.Pot g' n c) {a : ℝ} (ha : 1 ≤ a) (hG : 0 < G) :
    sc.Pot g n (c - Real.log (a / (2 * v)) * (sc.E2 g n fun r f gl l =>
      (sc.Bx goal G g' r gl (l.map (sc.rec1 r f)) f).card) + n + (q * g : ℕ) * (a / G)) := by
  refine h.step hb hv hg _ (fun r gl t f g H => ?_)
    (fun r gl t f => (sc.Bx_off goal G g' r gl t f).mono_left subset_union_right) (by linarith)
    fun r gl t f Bl hl hs => ?_
  · rw [sc.Bx_eq goal G g' r gl t fun x hx => H x (union_subset_union_left (sc.D_suf r f g' gl) hx), Bx,
      pinE, pinE, pin_congr _ _ _ _ (sc.cE g' r gl t f) _ (fun x y h => (restr_real h).2) fun x hx =>
        H x (mem_union_left _ ((sc.mem_D r f x gl).2 (Or.inl hx)))]
  · have e : ∀ f' : X → Y, (fun x => if x ∈ sc.D r f (suf g' gl) ∪ Bl then f x else f' x)
        = over (sc.cE g' r gl t f) (patch Bl f f') := fun f' => by
      rw [cE, over_restr]; funext x
      have := @hs x
      simp only [patch, mem_union]
      split_ifs <;> first | rfl | tauto
    have e2 : ∀ f' : X → Y, ∀ x ∈ sc.D r f (suf g' gl) ∪ sc.SeenT r f t,
        over (sc.cE g' r gl t f) (patch Bl f f') x = f x := fun f' x hx => by
      rw [cE, over_restr]; exact if_pos hx
    simp only [e, fun f' => sc.Bx_eq goal G g' r gl t (e2 f')]
    split_ifs with hw
    · simp only [card_empty, pow_zero, mul_one, Law.E_const]
      exact (ind_le_one _).trans (Real.one_le_exp (by positivity))
    · have m := pin_moment' sc.μ G _ ha hG Bl (sc.B0 g' r gl t f) f _ _ _ _
        (sc.runsT_depth hb hq _ _ gl) hw fun x hx => by
          simp [cE, restr, (mem_sdiff.1 hx).1]
      have b : (1 + a / G) ^ (q * gl.length) ≤ Real.exp ((q * g : ℕ) * (a / G)) := by
        rw [Real.exp_nat_mul, hl]
        exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (a / G)]) _
      refine le_trans (le_of_mul_le_mul_left (le_trans (le_of_eq ?_) m) (by positivity)) b
      rw [← Law.E_mul]
      congr 1; funext f'
      rw [← card_sdiff_add_card_eq_card (sub_pin sc.μ G (goal (sc.pk r f)) _ _ _ _), pow_add, pinE]
      ring

lemma lose {nr T W ε} (hf : sc.Fins nr T W) {r gl t f}
    (h : ¬ sc.WinE (sc.goalE nr T W ε) G g' r gl t f) (l : List (M × R)) {Bl : Finset X}
    (hB : Disjoint (sc.B0 g' r gl t f ∪ sc.Bx (sc.goalE nr T W ε) G g' r gl t f) Bl) :
    (sc.EFresh r f l fun ρ g => ind (sc.Acc r f ρ g ∧
      Disjoint (sc.V r f ρ g) (sc.D r f l \ (sc.D r f gl ∩ Bl)))) ≤ ε := by
  obtain ⟨c', h1, h2, h3⟩ := pin_lose sc.μ G _ f _ _ _ h fun x y h => (restr_real h).2
  refine (sc.tryQ_ge hf r f l _).trans (le_of_not_ge fun h4 => h3 ⟨_, _, _, fun f2 H x y hx hb => ?_, h4⟩)
  obtain ⟨a, rfl⟩ := restr_real hx
  simp only [mem_sdiff, a, true_and, not_not, mem_inter] at hb
  refine H x _ ?_ fun hp => disjoint_left.1 hB ?_ hb.2
  · rcases (sc.mem_D r f x gl).1 hb.1 with b | b
    · exact h2 x b
    · exact h1 x _ (if_pos (mem_union_left _ ((sc.mem_D r f x _).2 (Or.inr b))))
  · rw [Bx, if_neg h, union_sdiff_self_eq_union]; exact mem_union_right _ hp

lemma SeenT_rec (r f) : ∀ l : List (M × R), sc.SeenT r f (l.map (sc.rec1 r f)) ⊆ sc.Seen r f l
  | [] => by simp [SeenT]
  | ρ :: l => by
      have := SeenT_rec r f l
      simp only [SeenT, List.map_cons, List.toFinset_cons, biUnion_insert, Seen] at this ⊢
      refine union_subset (Subset.trans ?_ subset_union_right) (this.trans subset_union_left)
      unfold rec1; split_ifs
      · exact Subset.refl _
      · exact empty_subset _

lemma win_can {Q0 qS v q} (hb : sc.toScheme.Bounds Q0 qS v) (hq : qS + v ≤ q) {nr T W ε} (W0 : 0 ≤ W)
    (hG : 1 ≤ G) {r gl f} {l : List (M × R)} (hM : (l.length : ℝ) / Fintype.card M ≤ ε / 2) (K N : ℕ)
    (hε : 0 ≤ ε) (h : sc.WinE (sc.goalE nr T W ε) G g' r gl (l.map (sc.rec1 r f)) f) :
    sc.CanS nr (N + (K * (qS + v) + T)) (W * (1 - Real.exp (-(K * ε / 2))) *
      (1 - (q * gl.length : ℕ) * G / (N + 1))) r f l := by
  refine (sc.can_plant (mul_nonneg W0 (sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))))
    hG (fun c B ⟨sk', c2, B2, h1, h2⟩ => (sc.can_tries hb W0 (by simpa using hM) h2 K).mono le_rfl le_rfl h1)
    (sc.runsT_depth hb hq _ _ gl) h N).mono le_rfl le_rfl fun g hg x y hx hB => ?_
  obtain ⟨a, rfl⟩ := restr_real hx
  refine hg x (sc.SeenT_rec r f l ?_)
  simp only [B0, mem_sdiff, mem_union] at a hB; tauto
end MS
end PlainSigFloors
