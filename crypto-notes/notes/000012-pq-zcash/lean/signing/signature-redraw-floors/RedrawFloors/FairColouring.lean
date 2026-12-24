import RedrawFloors.RewindForgerParts
import RedrawFloors.BlockMartingale
/-! Counting core, fair colouring, forger. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}

def restr (V : Finset X) (f : X → Y) : X → Option Y := fun x => if x ∈ V then some (f x) else none
def tabOf (tr : List (X × Y)) : X → Option Y :=
  fun x => if h : ∃ y, (x, y) ∈ tr then some h.choose else none

lemma tabOf_map (l : List X) (f : X → Y) : tabOf (l.map fun x => (x, f x)) = restr l.toFinset f := by
  funext x
  unfold tabOf restr
  by_cases hx : x ∈ l
  · have h : ∃ y, (x, y) ∈ l.map fun x => (x, f x) := ⟨f x, List.mem_map.2 ⟨x, hx, rfl⟩⟩
    rw [dif_pos h, if_pos (List.mem_toFinset.2 hx)]
    obtain ⟨z, -, hz⟩ := List.mem_map.1 h.choose_spec
    rw [← (Prod.mk.inj hz).2, (Prod.mk.inj hz).1]
  · rw [dif_neg, if_neg (by simpa using hx)]
    rintro ⟨y, hy⟩
    obtain ⟨z, h, hz⟩ := List.mem_map.1 hy
    exact hx ((Prod.mk.inj hz).1 ▸ h)

lemma restr_real {V : Finset X} {f : X → Y} {x y} (h : restr V f x = some y) : x ∈ V ∧ f x = y := by
  unfold restr at h; split_ifs at h with hx; exact ⟨hx, Option.some.inj h⟩
lemma over_restr (V : Finset X) (f f' : X → Y) :
    over (restr V f) f' = fun x => if x ∈ V then f x else f' x := by
  funext x; unfold over restr; split_ifs <;> rfl

variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]

lemma colour {I B : Finset X} (h : Disjoint I B) : (1 / 2 : ℝ) ^ (I.card + B.card) ≤
    (Law.pi fun _ : X => Law.unif Bool).E fun col =>
      ind ((∀ x ∈ I, col x = false) ∧ ∀ x ∈ B, col x = true) := by
  have := E_cyl (fun _ : X => Law.unif Bool) (I ∪ B) fun x => decide (x ∈ B)
  rw [cyl] at this
  simp only [Law.unif, Fintype.card_bool, prod_const, card_union_of_disjoint h, Nat.cast_ofNat]
    at this
  rw [← this]
  refine Law.E_mono _ fun col => ind_mono fun H => ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [H x (mem_union_left _ hx)]; simpa using disjoint_left.1 h hx
  · rw [H x (mem_union_right _ hx)]; simpa using hx

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) (Vc : PK → M → S → Finset X)
  (A : PK → M → S → (X → Y) → Prop) (I : PK → M → S → (X → Y) → Finset X)

def tryV (sk' : SK) (pk : PK) (ρ : M × R) : Q X Y (S × List (X × Y)) :=
  (sc.Sign sk' ρ.1 ρ.2).bind fun s => (sc.Ver pk ρ.1 s).traceV fun tr => (s, tr)

def GoodF (pk : PK) (B : Finset X) (m : M) (r : S × List (X × Y)) : Prop :=
  ∃ g', (∀ p ∈ r.2, g' p.1 = p.2) ∧ A pk m r.1 g' ∧ Disjoint (I pk m r.1 g') B

/-- beta*: a fresh run on the table is accepting and its I misses B. -/
def tryP (pk : PK) (sk' : SK) (c : X → Option Y) (B : Finset X) : ℝ :=
  sc.rho.E fun ρ => (Law.pi sc.μ).E fun f' =>
    ind (GoodF A I pk B ρ.1 ((sc.tryV sk' pk ρ).run (over c f')))

def goal (ε : ℝ) (pk : PK) (c : X → Option Y) (B : Finset X) : Prop :=
  ∃ w : SK × (X → Option Y), (∀ x y, w.2 x = some y → c x = some y) ∧ ε ≤ sc.tryP A I pk w.1 w.2 B

def triesF (n : ℕ) (pk : PK) (m0 : M) (sk' : SK) (c : X → Option Y) (B : Finset X) :
    ℕ → LateR X Y M S
  | 0 => .giveup
  | K + 1 => .coin (M × R) sc.rho fun ρ => simR (sc.tryV sk' pk ρ) c fun r =>
      if h : GoodF A I pk B ρ.1 r ∧ ρ.1 ∉ [m0] then
        finish sc.μ (Vc pk ρ.1 r.1) (I pk ρ.1 r.1 h.1.choose) h.1.choose
          (fun f => (sc.Ver pk ρ.1 r.1).run f = true) n ρ.1 r.1
      else triesF n pk m0 sk' c B K

def kontF (ε : ℝ) (n K : ℕ) (pk : PK) (m0 : M) (c : X → Option Y) (B : Finset X) : LateR X Y M S :=
  if h : sc.goal A I ε pk c B then sc.triesF Vc A I n pk m0 h.choose.1 h.choose.2 B K else .giveup

def lateF (G ε : ℝ) (N n K : ℕ) (pk : PK) (m0 : M) (c : X → Option Y) : LateR X Y M S :=
  if h : ∃ r0, Win sc.μ G (sc.goal A I ε pk) (sc.Gen r0) c ∅ then
    plant sc.μ G (sc.goal A I ε pk) (sc.kontF Vc A I ε n K pk m0) (sc.Gen h.choose) c ∅ N
  else .giveup

/-- The forger. -/
def forgerF (G ε : ℝ) (N n K : ℕ) (pk : PK) : EarlyR X Y M S :=
  .coin M (Law.unif M) fun m => .sign m fun s => .late <|
    qR ((sc.Ver pk m s).traceV tabOf) (sc.lateF Vc A I G ε N n K pk m)

variable {Vc A I} {Q0 qS v : ℕ} {γ : ℝ} (hb : sc.Bounds Q0 qS v)
  (hV : ∀ k m s f, ((sc.Ver k m s).calls f).toFinset = Vc k m s)
  (hI : ∀ k m s, Imp sc.μ γ (Vc k m s) (fun f => (sc.Ver k m s).run f = true) (A k m s) (I k m s))

include hb hV in
lemma Vc_card (k m s) : (Vc k m s).card ≤ v := by
  obtain ⟨f⟩ := (Law.pi sc.μ).nonempty
  rw [← hV k m s f]
  exact (List.toFinset_card_le _).trans ((hb.ver _ _ _).len f)

include hb hV in
lemma triesF_calls (n : ℕ) (pk m0 sk' c B) : ∀ K,
    (sc.triesF Vc A I n pk m0 sk' c B K).Calls (K * (qS + v) + (v * n + v))
  | 0 => trivial
  | K + 1 => fun ρ => by
      rw [show (K + 1) * (qS + v) + (v * n + v) = (qS + v) + (K * (qS + v) + (v * n + v)) by ring]
      refine simR_calls (fun r => ?_) c
        (Q.Depth.bind (fun s => Q.Depth.traceV _ (hb.ver _ _ _)) (hb.sign _ _ _))
      split_ifs
      · exact (finish_calls _ _ _ _ _ _ _ _ (sc.Vc_card hb hV _ _ _)).mono (by omega)
      · exact triesF_calls n pk m0 sk' c B K

include hb hV in
lemma forgerF_calls (G ε : ℝ) (N n K : ℕ) (pk : PK) :
    (sc.forgerF Vc A I G ε N n K pk).Calls 1 (v + (N + (K * (qS + v) + (v * n + v)))) := by
  refine fun m => ⟨le_rfl, fun s => qR_calls (fun c => ?_) (Q.Depth.traceV _ (hb.ver _ _ _))⟩
  unfold lateF
  split_ifs
  · refine plant_calls _ _ _ (fun c B => ?_) _ _ _ _
    unfold kontF
    split_ifs
    · exact sc.triesF_calls hb hV ..
    · trivial
  · trivial

include hb hV hI in
lemma win_triesF {n : ℕ} (hn : 1 ≤ n) {W : ℝ} (W0 : 0 ≤ W) (hW : W ≤ 1 - v * (2 : ℝ) ^ γ / n)
    (pk m0 sk' c B) (p : ℝ) (hp1 : p ≤ 1)
    (hp : p ≤ sc.rho.E fun ρ => (Law.pi sc.μ).E fun f' =>
      ind (GoodF A I pk B ρ.1 ((sc.tryV sk' pk ρ).run (over c f')) ∧ ρ.1 ∉ [m0])) :
    ∀ (K : ℕ) (f : X → Y) (tab), (∀ x y, c x = some y → x ∉ B → f x = y) →
      W * (1 - (1 - p) ^ K) ≤
        sc.winLateR (sc.verPay pk) [m0] (sc.triesF Vc A I n pk m0 sk' c B K) f tab
  | 0, _, _, _ => by simp [triesF, winLateR]
  | K + 1, f, tab, hf => by
      have hK : 0 ≤ W * (1 - p) ^ K := mul_nonneg W0 (pow_nonneg (by linarith) _)
      calc W * (1 - (1 - p) ^ (K + 1)) = W * (1 - (1 - p) ^ K) + p * (W * (1 - p) ^ K) := by ring
        _ ≤ sc.rho.E fun ρ => (Law.pi sc.μ).E fun f' => W * (1 - (1 - p) ^ K) +
              ind (GoodF A I pk B ρ.1 ((sc.tryV sk' pk ρ).run (over c f')) ∧ ρ.1 ∉ [m0])
                * (W * (1 - p) ^ K) := by
            simp only [Law.E_add, Law.E_const, Law.E_mul']
            have := mul_le_mul_of_nonneg_right hp hK
            linarith
        _ ≤ _ := by
            refine Law.E_mono _ fun ρ => ?_
            refine sc.win_simR [m0] _
              (fun r => W * (1 - (1 - p) ^ K)
                + ind (GoodF A I pk B ρ.1 r ∧ ρ.1 ∉ [m0]) * (W * (1 - p) ^ K)) _ c f tab
              fun g f2 tab2 h1 h2 h3 => ?_
            split_ifs with h
            · rw [ind_pos h]
              obtain ⟨a1, a2, a3⟩ := h.1.choose_spec
              refine le_trans ?_ (sc.win_finish [m0] (hI _ _ _) a2 hn h.2
                (fun f hf => (ind_pos hf).ge) f2 tab2 fun x hx => ?_)
              · have : ((Vc pk ρ.1 ((sc.tryV sk' pk ρ).run g).1).card : ℝ) ≤ v := by
                  exact_mod_cast sc.Vc_card hb hV _ _ _
                have : ((Vc pk ρ.1 ((sc.tryV sk' pk ρ).run g).1).card : ℝ) * (2 : ℝ) ^ γ / n
                  ≤ v * (2 : ℝ) ^ γ / n := by gcongr
                linarith
              · have hxV := (hI _ _ _).sub _ hx
                have hB := disjoint_left.1 a3 hx
                rw [← hV _ _ _ g, List.mem_toFinset] at hxV
                have e : (sc.tryV sk' pk ρ).run g = ((sc.Sign sk' ρ.1 ρ.2).run g,
                    ((sc.Ver pk ρ.1 ((sc.Sign sk' ρ.1 ρ.2).run g)).calls g).map
                      fun x => (x, g x)) := by simp only [tryV, Q.run_bind, Q.run_traceV]
                have hxV' : x ∈ (sc.Ver pk ρ.1 ((sc.Sign sk' ρ.1 ρ.2).run g)).calls g := by
                  rw [e] at hxV; exact hxV
                rw [a1 (x, g x) (by rw [e]; exact List.mem_map.2 ⟨x, hxV', rfl⟩)]
                cases hcx : c x with
                | none =>
                  exact h3 x (by simp [tryV, Q.calls_bind, Q.calls_traceV, hxV']) hcx
                | some y => rw [h2 x y hcx, hf x y hcx hB]; exact (h1 x y hcx).symm
            · rw [ind_neg h]
              have := win_triesF hn W0 hW pk m0 sk' c B p hp1 hp K f2 tab2 fun x y hx hm => by
                rw [h2 x y hx, hf x y hx hm]
              linarith

include hb hV hI in
lemma win_kontF {n K : ℕ} (hn : 1 ≤ n) {δ ε : ℝ} (hδ : δ ≤ 1) (hW : v * (2 : ℝ) ^ γ / n ≤ δ)
    (hM : 1 / (Fintype.card M : ℝ) ≤ ε / 2) (hK : Real.exp (-(K * ε / 2)) ≤ δ)
    (pk m0 c B f tab) (hg : sc.goal A I ε pk c B) (hf : ∀ x y, c x = some y → x ∉ B → f x = y) :
    (1 - δ) * (1 - δ) ≤ sc.winLateR (sc.verPay pk) [m0] (sc.kontF Vc A I ε n K pk m0 c B) f tab := by
  rw [kontF, dif_pos hg]
  obtain ⟨g1, g2⟩ := hg.choose_spec
  have hε : ε ≤ 1 := g2.trans (Law.E_le _ fun _ => Law.E_le _ fun _ => ind_le_one _)
  refine le_trans ?_ (sc.win_triesF hb hV hI hn (W := 1 - δ) (by linarith) (by linarith) pk m0 _ _ B
    (ε / 2) (by linarith) ?_ K f tab fun x y h => hf x y (g1 x y h))
  · have h1 : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
      have := Real.add_one_le_exp (-(ε / 2)); linarith
    have h2 := pow_le_pow_left₀ (by linarith) h1 K
    rw [← Real.exp_nat_mul, show K * -(ε / 2) = -(K * ε / 2) by ring] at h2
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  · have hs := sc.pr_signed [m0]
    simp only [List.length_singleton, Nat.cast_one] at hs
    refine le_trans (b := sc.rho.E fun ρ => ((Law.pi sc.μ).E fun f' =>
      ind (GoodF A I pk B ρ.1 ((sc.tryV hg.choose.1 pk ρ).run (over hg.choose.2 f'))))
          - ind (ρ.1 ∈ [m0])) ?_ (Law.E_mono _ fun ρ => ?_)
    · rw [Law.E_sub]
      exact le_trans (by linarith : ε / 2 ≤ ε - ε / 2) (sub_le_sub g2 (hs.trans hM))
    · by_cases hm : ρ.1 ∈ [m0]
      · rw [ind_pos hm]
        exact le_trans (sub_nonpos.2 (Law.E_le _ fun _ => ind_le_one _))
          (Law.E_nonneg _ fun _ => ind_nonneg _)
      · rw [ind_neg hm, sub_zero]
        exact Law.E_mono _ fun _ => ind_mono fun H => ⟨H, hm⟩

variable (Vc A I) in
/-- Accepting, and the goal cannot be reached from the leaf that Ver shows. -/
def Lose (G ε : ℝ) (r0 : R0) (k : PK) (m : M) (s : S) (f : X → Y) : Prop :=
  A k m s f ∧ ¬ Win sc.μ G (sc.goal A I ε k) (sc.Gen r0) (restr (Vc k m s) f) ∅

variable (Vc A I) in
def pinF (G ε : ℝ) (r0 : R0) (k : PK) (m : M) (s : S) (f : X → Y) : Finset X :=
  pin sc.μ G (sc.goal A I ε k) (sc.Gen r0) (restr (Vc k m s) f) ∅ f

def sg (r0 : R0) (f : X → Y) (ρ : M × R) (g : X → Y) : S := (sc.Sign (sc.sk r0 f) ρ.1 ρ.2).run g

include hb hI in
/-- The counting core for one pair (pk, s). -/
lemma count_one {G ε a : ℝ} (ha : 1 ≤ a) (hG : 0 < G) (ha2 : a ≤ (2 : ℝ) ^ (γ - 1))
    (r0 k m s) : (Law.pi sc.μ).E (fun f => ind (sc.Lose Vc A I G ε r0 k m s f) *
      a ^ ((I k m s f).card + (sc.pinF Vc A I G ε r0 k m s f).card)) ≤ 2 * (1 + a / G) ^ Q0 := by
  rw [pi_stop sc.μ (fun _ => Vc k m s) fun _ _ _ => rfl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((hI k m s).mom a (by linarith) ha2)
    (by positivity))
  rw [← Law.E_mul']
  refine Law.E_mono _ fun f => ?_
  have e1 : ∀ f' : X → Y, A k m s (over (restr (Vc k m s) f) f') = A k m s f ∧
      I k m s (over (restr (Vc k m s) f) f') = I k m s f :=
    fun f' => (hI k m s).dep _ _ fun x hx => by simp [over_restr, hx]
  have e2 : ∀ f' : X → Y, restr (Vc k m s) (over (restr (Vc k m s) f) f') = restr (Vc k m s) f :=
    fun f' => by
      funext x; rw [over_restr]; unfold restr; split_ifs with hx <;> simp [hx]
  simp only [← over_restr, Lose, pinF, e1, e2, pow_add, ← mul_assoc, Law.E_mul]
  by_cases hw : Win sc.μ G (sc.goal A I ε k) (sc.Gen r0) (restr (Vc k m s) f) ∅
  · rw [ind_neg fun h => h.2 hw, zero_mul, zero_mul]
    have := ind_nonneg (A k m s f)
    positivity
  · have h1 := pin_moment sc.μ G _ ha hG _ Q0 _ ∅ (hb.gen r0) hw
    rw [card_empty, pow_zero, one_mul] at h1
    have := ind_nonneg (A k m s f)
    simp only [hw, not_false_iff, and_true]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

include hb hI in
/-- The counting core: E[A a^(|I|+b)] on the losing event. -/
lemma count [Fintype PK] [Fintype S] {G ε a : ℝ} (ha : 1 ≤ a) (hG : 0 < G)
    (ha2 : a ≤ (2 : ℝ) ^ (γ - 1)) (r0 : R0) (m : M) (k : (X → Y) → PK) (s : (X → Y) → S) :
    (Law.pi sc.μ).E (fun f => ind (sc.Lose Vc A I G ε r0 (k f) m (s f) f) *
      a ^ ((I (k f) m (s f) f).card + (sc.pinF Vc A I G ε r0 (k f) m (s f) f).card))
      ≤ Fintype.card PK * Fintype.card S * (2 * (1 + a / G) ^ Q0) := by
  refine le_trans (Law.E_mono _ fun f => single_le_sum (s := univ)
    (f := fun p : PK × S => ind (sc.Lose Vc A I G ε r0 p.1 m p.2 f) *
      a ^ ((I p.1 m p.2 f).card + (sc.pinF Vc A I G ε r0 p.1 m p.2 f).card))
    (fun p _ => mul_nonneg (ind_nonneg _) (by positivity)) (mem_univ (k f, s f))) ?_
  rw [Law.E_sum]
  refine (sum_le_card_nsmul _ _ _ fun p _ => sc.count_one hb hI ha hG ha2 r0 p.1 m p.2).trans ?_
  simp

include hI in
/-- The fair colouring. -/
lemma fair {G ε : ℝ} (hε : 0 ≤ ε) (r0 : R0) :
    (Law.pi sc.μ).E (fun f => sc.rho.E fun ρ =>
      ind (sc.Lose Vc A I G ε r0 (sc.pk r0 f) ρ.1 (sc.sg r0 f ρ f) f) *
      (1 / 2) ^ ((I (sc.pk r0 f) ρ.1 (sc.sg r0 f ρ f) f).card +
        (sc.pinF Vc A I G ε r0 (sc.pk r0 f) ρ.1 (sc.sg r0 f ρ f) f).card)) ≤ ε := by
  let Bl : (X → Bool) → (X → Y) → M × R → (X → Y) → ℝ := fun col f ρ g =>
    ind (A (sc.pk r0 f) ρ.1 (sc.sg r0 f ρ g) g ∧
      ∀ x ∈ I (sc.pk r0 f) ρ.1 (sc.sg r0 f ρ g) g, col x = false)
  let β : (X → Bool) → (X → Y) → ℝ := fun col f => sc.EFresh r0 f [] (Bl col f)
  refine le_trans (b := (Law.pi sc.μ).E fun f => sc.rho.E fun ρ =>
    (Law.pi fun _ : X => Law.unif Bool).E fun col => ind (β col f < ε) * Bl col f ρ f)
    (Law.E_mono _ fun f => Law.E_mono _ fun ρ => ?_) ?_
  · by_cases hl : sc.Lose Vc A I G ε r0 (sc.pk r0 f) ρ.1 (sc.sg r0 f ρ f) f
    swap
    · rw [ind_neg hl, zero_mul]
      exact Law.E_nonneg _ fun _ => mul_nonneg (ind_nonneg _) (ind_nonneg _)
    rw [ind_pos hl, one_mul]
    refine (colour (disjoint_left.2 fun x h1 h2 => ?_)).trans (Law.E_mono _ fun col => ?_)
    · have := pin_sub _ _ _ _ _ _ _ x h2
      simp [restr, (hI _ _ _).sub _ h1] at this
    · rw [← ind_and]
      refine ind_mono fun H => ⟨?_, hl.1, H.1⟩
      obtain ⟨c', -, h2, h3⟩ := pin_lose sc.μ G _ f _ _ _ hl.2 fun x y h => (restr_real h).2
      refine lt_of_not_ge fun h4 => h3 ⟨(sc.sk r0 f, restr (sc.D r0 f []) f), fun x y h => ?_,
        h4.trans ?_⟩
      · obtain ⟨h5, rfl⟩ := restr_real h
        exact h2 x (by simpa [D, Lst, Seen] using h5)
      · refine Law.E_mono _ fun ρ' => Law.E_mono _ fun f' => ind_mono fun H' => ?_
        have e : over (restr (sc.D r0 f []) f) f' = sc.fresh r0 f [] f' := over_restr _ _ _
        simp only [e, tryV, Q.run_bind, Q.run_traceV]
        refine ⟨sc.fresh r0 f [] f', fun p hp => ?_, H'.1, disjoint_left.2 fun x h5 h6 => ?_⟩
        · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hp; rfl
        · have := (H'.2 x h5).symm.trans (H.2 x h6)
          simp at this
  · simp only [sc.rho.E_comm (Law.pi fun _ : X => Law.unif Bool)]
    rw [Law.E_comm]
    refine Law.E_le _ fun col => ?_
    rw [sc.stopped_law r0 [] (fun f ρ g => ind (β col f < ε) * Bl col f ρ g) fun f g H => by
      have h0 := congrArg Prod.fst (sc.gen_hist r0 _ f g H)
      simp only at h0
      have : Bl col g = Bl col f := by simp only [Bl, sg, sk, pk, h0]
      simp only [β, this, (sc.all_hist r0 _ H).2.2.2.2]]
    refine Law.E_le _ fun f => ?_
    have : sc.EFresh r0 f [] (fun ρ g => ind (β col f < ε) * Bl col f ρ g)
        = ind (β col f < ε) * β col f := by simp only [β, EFresh, Law.E_mul]
    rw [this]
    by_cases h : β col f < ε
    · rw [ind_pos h]; linarith
    · rw [ind_neg h]; linarith
end Scheme
end PlainSigFloors
