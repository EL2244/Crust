-- Part of the proof for an arbitrary distribution of worlds (definitions in WorldExperimentDefs).
import SignatureFloors.WorldRepeatedTryTree
/-! The lower bound's generic forger, making K tries in the plain game. -/
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
open CellLearner
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable [Tilt R0 X Y]
namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S) {pa : Par}
variable {C α : Type} [Fintype C] (LC : Law C)

abbrev DK (ω : (Om X Y M R0 R pa)) : Finset X := sc.dom ω fun _ => True

lemma realK {B : (Om X Y M R0 R pa) → Finset X} (hB : Stop Om.f sc.infoR B) {e : ℝ} (he : 0 ≤ e) {n : ℕ}
    (w : Info X Y M PK S pa × (X → Option Y) → C → Q X Y α) (hn : ∀ b c, (w b c).Depth n)
    (ct : Info X Y M PK S pa × (X → Option Y) → X → Option Y) (hct : ∀ b x, ct b x = none → b.2 x = none)
    (Ok : Info X Y M PK S pa × (X → Option Y) → α → Prop) (G : (Om X Y M R0 R pa) → Prop)
    (hG : ∀ (ω : (Om X Y M R0 R pa)) g, (∀ x ∈ sc.DK ω ∪ B ω, g x = ω.f x) → G (ω.setf g) = G ω)
    (F : (Om X Y M R0 R pa) → Info X Y M PK S pa × (X → Option Y)) (hF : F = fun ω => (sc.infoR ω, tabf ω.f (B ω))) :
    ((sc.PU pa).E fun ω => ind (G ω) *
        (1 - LC.E fun c => ind (Ok (F ω) ((w (F ω) c).run (over (ct (F ω)) ω.f)))))
      ≤ ((sc.PU pa).E fun ω => ind (G ω) * (1 - LC.E fun c => (Law.pi sc.μ).E fun f' =>
          ind (Ok (F ω) ((w (F ω) c).run (over (ct (F ω)) f'))))) + n * e
        + (sc.PU pa).E fun ω => ind (¬ Closed Om.f sc.infoR (sc.PU pa) sc.DK e (F ω).1 (F ω).2) := by
  let cl := fun b : Info X Y M PK S pa × (X → Option Y) =>
    ind (Closed Om.f sc.infoR (sc.PU pa) sc.DK e b.1 b.2)
  let Ys := fun (c : C) (f' : X → Y) (b : Info X Y M PK S pa × (X → Option Y)) =>
    ((w b c).calls (over (ct b) f')).toFinset.filter fun y => ct b y = none
  have h1 : (1 - n * e) * ((sc.PU pa).E fun ω => cl (F ω)) ≤ (sc.PU pa).E fun ω =>
      LC.E fun c => (Law.pi sc.μ).E fun f' => cl (F ω) * ind (∀ y ∈ Ys c f' (F ω), y ∉ sc.DK ω) := by
    rw [Law.E_comm]
    refine Law.le_E _ fun c => ?_
    rw [Law.E_comm]
    refine Law.le_E _ fun f' => avoid (sc.PU pa) sc.DK F cl (Ys c f') n he (fun b => ind_nonneg _)
      (fun b => (card_filter_le _ _).trans ((List.toFinset_card_le _).trans ((hn _ _).len _))) ?_
    rintro b hb y hy ⟨ω0, rfl⟩
    have hc : Closed Om.f sc.infoR (sc.PU pa) sc.DK e (F ω0).1 (F ω0).2 := by
      by_contra hn; exact hb (ind_neg hn)
    have := (hc y (hct _ _ (mem_filter.1 hy).2)).le
    simpa only [hF, hB.cls] using this
  have h2 : ((sc.PU pa).E fun ω => ind (G ω) *
        (1 - LC.E fun c => ind (Ok (F ω) ((w (F ω) c).run (over (ct (F ω)) ω.f)))))
      ≤ (sc.PU pa).E fun ω => LC.E fun c => (Law.pi sc.μ).E fun f' =>
        ind (G ω) * (1 - ind (Ok (F ω) ((w (F ω) c).run (over (ct (F ω)) f'))))
          + (1 - cl (F ω) * ind (∀ y ∈ Ys c f' (F ω), y ∉ sc.DK ω)) := by
    rw [sc.PU_stop (fun ω => sc.DK ω ∪ B ω) fun ω g hg => by
      obtain ⟨-, a2, a3, -⟩ := sc.stop_setfR hB ω g hg
      simp only [DK, a2, a3]]
    refine Law.E_mono _ fun ω => ?_
    rw [Law.E_comm LC]
    refine Law.E_mono _ fun f' => ?_
    have hg : ∀ x ∈ sc.DK ω ∪ B ω, (fun x => if x ∈ sc.DK ω ∪ B ω then ω.f x else f' x) x = ω.f x :=
      fun x hx => if_pos hx
    obtain ⟨a1, -, a3, a4⟩ := sc.stop_setfR hB ω _ hg
    have eF : F (ω.setf fun x => if x ∈ sc.DK ω ∪ B ω then ω.f x else f' x) = F ω := by
      simp only [hF, Om.setf_f, a1, a3, a4]
    rw [eF, hG ω _ hg, Om.setf_f, ← LC.E_const 1, ← Law.E_sub, ← Law.E_mul]
    simp only [Law.E_const]
    refine Law.E_mono _ fun c => ?_
    have g0 := ind_nonneg (G ω)
    have g1 := ind_le_one (G ω)
    by_cases ha : ∀ y ∈ Ys c f' (F ω), y ∉ sc.DK ω
    · rw [(Q.congr _ (f := over (ct (F ω)) f') fun x hx => ?_).1, ind_pos ha, mul_one]
      · exact le_add_of_nonneg_right (sub_nonneg.2 (ind_le_one _))
      · cases hc : ct (F ω) x with
        | some y => simp [over, hc]
        | none =>
          have n1 := ha x (mem_filter.2 ⟨List.mem_toFinset.2 hx, hc⟩)
          have n2 : x ∉ B ω := tabf_none.1 (by have := hct _ _ hc; rwa [hF] at this)
          simp [over, hc, n1, n2]
    · rw [ind_neg ha, mul_zero, sub_zero]
      refine le_trans (mul_le_one₀ g1 (sub_nonneg.2 (ind_le_one _)) (sub_le_self _ (ind_nonneg _)))
        (le_add_of_nonneg_left (mul_nonneg g0 (sub_nonneg.2 (ind_le_one _))))
  have h3 : ((sc.PU pa).E fun ω => cl (F ω)) ≤ 1 := Law.E_le _ fun _ => ind_le_one _
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (n : ℝ) * e by positivity)
  simp only [Law.E_add, Law.E_sub, Law.E_const, Law.E_mul] at h1 h2
  simp only [ind_not, Law.E_sub, Law.E_const]
  simp only [cl] at h1 h2 h4
  nlinarith

lemma idealK {B O : (Om X Y M R0 R pa) → Finset X} (hB : Stop Om.f sc.infoR B) (hO : ∀ ω, O ω ⊆ B ω)
    (Φ : (Om X Y M R0 R pa) → (X → Y) → ℝ)
    (hm : ∀ (ω : (Om X Y M R0 R pa)) g, (∀ x ∈ sc.DK ω ∪ O ω, g x = ω.f x) → O (ω.setf g) = O ω ∧ Φ (ω.setf g) = Φ ω)
    (hi : ∀ ω u u', (∀ x, x ∉ O ω → u' x = u x) → Φ ω u' = Φ ω u) :
    ((sc.PU pa).E fun ω => (Law.pi sc.μ).E fun g => (Law.pi sc.μ).E fun f' =>
        Φ ω (over (fun x => (tabf g (sc.DK ω) x).or (tabf ω.f (B ω) x)) f'))
      = (sc.PU pa).E fun ω => (Law.pi sc.μ).E (Φ ω) := by
  let Ψ : (Om X Y M R0 R pa) → ℝ := fun ω => (Law.pi sc.μ).E fun g => Φ ω fun x => if x ∈ sc.DK ω then g x else ω.f x
  have hD : ∀ (ω : (Om X Y M R0 R pa)) g (A : Finset X), (∀ x ∈ sc.DK ω ∪ A, g x = ω.f x) → sc.DK (ω.setf g) = sc.DK ω :=
    fun ω g A hg => (sc.infoR_setf ω g fun x hx => hg x (mem_union_left _ hx)).2
  refine Eq.trans (b := (sc.PU pa).E Ψ) ?_ ?_
  · rw [sc.PU_stop (fun ω => sc.DK ω ∪ B ω) (fun ω g hg => by
      rw [hD ω g _ hg, (sc.stop_setfR hB ω g hg).2.2.1]) Ψ]
    congr 1; funext ω
    rw [Law.E_comm]
    congr 1; funext f'
    have hg : ∀ x ∈ sc.DK ω ∪ B ω, (fun x => if x ∈ sc.DK ω ∪ B ω then ω.f x else f' x) x = ω.f x :=
      fun x hx => if_pos hx
    simp only [Ψ, hD ω _ _ hg, (hm ω _ fun x hx => hg x (union_subset_union_right (hO ω) hx)).2,
      Om.setf_f]
    congr 1; funext g; congr 1; funext x
    by_cases h1 : x ∈ sc.DK ω <;> by_cases h2 : x ∈ B ω <;> simp [over, tabf, h1, h2]
  · rw [sc.PU_stop (fun ω => sc.DK ω ∪ O ω) (fun ω g hg => by rw [hD ω g _ hg, (hm ω g hg).1]) Ψ]
    congr 1; funext ω
    rw [pi_stop sc.μ (fun _ => sc.DK ω) (fun _ _ _ => rfl) (Φ ω), Law.E_comm _ _ fun f f' => Φ ω _]
    congr 1; funext f'
    have hg : ∀ x ∈ sc.DK ω ∪ O ω, (fun x => if x ∈ sc.DK ω ∪ O ω then ω.f x else f' x) x = ω.f x :=
      fun x hx => if_pos hx
    simp only [Ψ, hD ω _ _ hg, (hm ω _ hg).2, Om.setf_f]
    congr 1; funext g
    refine hi ω _ _ fun x hx => ?_
    by_cases h1 : x ∈ sc.DK ω <;> simp [h1, hx]

def missK (tb : X → Option Y) (D : Finset X) (o : Option (M × S × List X)) : Prop :=
  ∃ r, o = some r ∧ ∀ x ∈ r.2.2, tb x = none → x ∉ D

lemma gdS {st : State X (Om X Y M R0 R pa)} {s : Fin pa.S} (hi : sc.Inv st s) {n : ℕ} {ω : (Om X Y M R0 R pa)}
    (hG : sc.GdK st s pa.ee n ω) (Z : Finset X) (hZ : Z.card ≤ 2 * pa.v * pa.d) :
    ∃ k c, pa.ee ≤ sc.bet (sc.pkO ω) (sc.sig st s ω).2.2 Z k c := by
  by_contra hn
  push Not at hn
  have e : ∃ Z, sc.BadP st s (sc.sig st s ω) Z := ⟨Z, hZ, ω, rfl, hn⟩
  obtain ⟨-, ω', e1, e2⟩ := e.choose_spec
  obtain ⟨k, c, h⟩ := hG ∅ (Nat.zero_le _)
  rw [hi.pk _ _ (congrArg (fun b => b.1.1) e1)] at e2
  refine absurd (h.trans (Law.E_mono _ fun ρ => Law.E_mono _ fun f' => ind_mono fun H =>
    ⟨H.1, fun x hx hc ht => H.2 x hx (hc.imp id fun hz => ?_) ht⟩)) (not_le.2 (e2 k c))
  exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ht, e, hz⟩)

def outK : Option (M × S × List X) → Late X Y M S
  | none => .giveup
  | some r => .out r.1 r.2.1

theorem lRK (h : sc.Hyp pa) : sc.LRK pa := by
  have hb0 := h.bd
  intro s ε e1 K Cap T0 hee hKd hε hε1 he hCap hT
  have hi := sc.inv h s s.2.le
  obtain ⟨r1, r2⟩ := sc.LLR_read h s.2.le hT
  have hO := sc.O_LLR h s
  have hsf := sc.sig_setf h s
  generalize sc.St pa s = st at *
  obtain ⟨ω0⟩ := law_nonempty (sc.PU pa)
  have : Nonempty (Om X Y M R0 R pa) := ⟨ω0⟩
  have : Nonempty (SK × (X → Option Y)) := ⟨sc.sk ω0.1 ω0.f, fun _ => none⟩
  have := law_nonempty ((sc.PU pa).prod (Law.pi sc.μ))
  obtain ⟨Kp, hK⟩ : ∃ Kp : View X Y M R0 R pa → PK, ∀ ω, Kp (sc.sig st s ω) = sc.pkO ω :=
    ⟨fun b => sc.pkO (Function.invFun (sc.sig st s) b), fun ω =>
      hi.pk _ _ (congrArg (fun b => b.1.1) (Function.invFun_eq (f := sc.sig st s) ⟨ω, rfl⟩))⟩
  obtain ⟨H, hH⟩ : ∃ H : View X Y M R0 R pa → Finset X → SK × (X → Option Y), ∀ b Z,
      (∃ k c, ε ≤ sc.bet (Kp b) b.2.2 Z k c) → ε ≤ sc.bet (Kp b) b.2.2 Z (H b Z).1 (H b Z).2 :=
    ⟨fun b Z => Classical.epsilon fun w => ε ≤ sc.bet (Kp b) b.2.2 Z w.1 w.2,
      fun b Z ⟨k, c, hG⟩ => Classical.epsilon_spec (p := fun w : SK × (X → Option Y) =>
        ε ≤ sc.bet (Kp b) b.2.2 Z w.1 w.2) ⟨(k, c), hG⟩⟩
  obtain ⟨C, _, LC, el, hlen, hE⟩ := (sc.rho.prod (Law.pi sc.μ)).iid_lawK K
  obtain ⟨B, hB, ⟨t, ht1, ht2⟩, hLB, hcap⟩ := learn (sc.PU pa) sc.DK r1 r2
    (fun ω => sc.dom_card h ω _) he.le Cap
  have hOB : ∀ ω, st.O ω (sc.Cl st s ω) ⊆ B ω := fun ω => (hO ω).trans (hLB ω)
  let T := fun (b : View X Y M R0 R pa) (D : Finset X) (c : C) =>
    sc.KT (fun Ys => H b (D ∪ Ys)) (Kp b) b.2.2 D (el c) ∅
  have hTd : ∀ b D c, (T b D c).Depth (K * pa.q) := fun b D c => hlen c ▸ sc.KT_depth _ _ _ _ h _ _
  let ct := fun (tb : X → Option Y) (p : (Om X Y M R0 R pa) × (X → Y)) x => (tabf p.2 (sc.DK p.1) x).or (tb x)
  let Ok := fun (b : Info X Y M PK S pa × (X → Option Y)) (ω : (Om X Y M R0 R pa)) (o : Option (M × S × List X)) =>
    (sc.pkO ω = b.1.1 ∧ ∀ x y, (sc.sig st s ω).2.2 x = some y → b.2 x = some y) ∧
      missK (sc.sig st s ω).2.2 (sc.DK ω) o
  choose bst hbst using fun b : Info X Y M PK S pa × (X → Option Y) =>
    Finite.exists_max fun p : (Om X Y M R0 R pa) × (X → Y) => LC.E fun c => (Law.pi sc.μ).E fun f' =>
      ind (Ok b p.1 ((T (sc.sig st s p.1) (sc.DK p.1) c).run (over (ct b.2 p) f')))
  obtain ⟨F, hF⟩ : ∃ F : (Om X Y M R0 R pa) → Info X Y M PK S pa × (X → Option Y),
    F = fun ω => (sc.infoR ω, tabf ω.f (B ω)) := ⟨_, rfl⟩
  let fn : Info X Y M PK S pa → Late X Y M S := fun i => qL (t i) fun tb => .coin C LC fun c =>
    qL (cache (ct tb (bst (i, tb))) (T (sc.sig st s (bst (i, tb)).1) (sc.DK (bst (i, tb)).1) c)) outK
  have hfn : ∀ i, (fn i).Plain ∧ (fn i).Calls (T0 + Cap + K * pa.q) := fun i => by
    refine ⟨qL_plain (fun tb => ?_) _, qL_calls (fun tb => ?_) (ht1 i)⟩
    · intro c
      refine qL_plain (fun r => ?_) _
      cases r <;> trivial
    · intro c
      refine qL_calls (b := 0) (fun r => ?_) (cache_depth _ (hTd _ _ _))
      cases r <;> trivial
  have hGs : ∀ (ω : (Om X Y M R0 R pa)) g, (∀ x ∈ sc.DK ω ∪ st.O ω (sc.Cl st s ω), g x = ω.f x) →
      sc.GdK st s ε (K * pa.q) (ω.setf g) = sc.GdK st s ε (K * pa.q) ω := fun ω g hg => by
    simp only [GdK, ← hK, hsf ω g hg]
  refine ⟨fun k => sc.phR k (fun b => fn (k, b)) univ.toList fun _ => none,
    fun ω => LC.E fun c => ind (Ok (F ω) (bst (F ω)).1
      ((T (sc.sig st s (bst (F ω)).1) (sc.DK (bst (F ω)).1) c).run (over (ct (F ω).2 (bst (F ω))) ω.f))), fun k => ?_,
    fun ω => ⟨Law.E_nonneg _ fun _ => ind_nonneg _, Law.E_le _ fun _ => ind_le_one _⟩,
    fun r f ms => ?_, ?_⟩
  · have := sc.phR_ok h k (fun b => fn (k, b)) _ (fun b => hfn _) univ.toList fun _ => none
    rw [length_toList, card_univ, card_Idx] at this
    simpa only [add_assoc] using this
  · rw [sc.win_phR r f _ _ _ _ (nodup_toList _)]
    simp only [mem_toList, mem_univ, if_true]
    rw [← Law.E_const (Law.pi fun _ : pa.Idx => sc.cellLaw pa.k) (_ / _), ← Law.E_sub]
    refine Law.E_mono _ fun cs => ?_
    have key : ∀ ω : (Om X Y M R0 R pa), (LC.E fun c => ind (Ok (F ω) (bst (F ω)).1
        ((T (sc.sig st s (bst (F ω)).1) (sc.DK (bst (F ω)).1) c).run (over (ct (F ω).2 (bst (F ω))) ω.f))))
        - (ms.length + (pa.t + pa.nw)) * K / Fintype.card M
        ≤ sc.winLate (sc.pkO ω) (msgsR ω ++ ms) (fn (sc.infoR ω)) ω.f := by
      intro ω
      have hs := sc.signedK (msgsR ω ++ ms) K
      rw [← hE, List.length_append, msgsR_len] at hs
      refine le_trans (sub_le_sub_left (hs.trans_eq (by push_cast; ring)) _) ?_
      have eF : (sc.infoR ω, tabf ω.f (B ω)) = F ω := by rw [hF]
      have eF2 : tabf ω.f (B ω) = (F ω).2 := by rw [hF]
      have eF1 : (F ω).1.1 = sc.pkO ω := by rw [hF]; rfl
      simp only [fn]
      rw [← Law.E_sub, win_qL, ht2]
      refine Law.E_mono _ fun c => ?_
      rw [win_qL, cache_run, eF, eF2]
      by_cases hm : ∃ p ∈ el c, p.1.1 ∈ msgsR ω ++ ms
      · rw [ind_pos hm]
        exact (sub_nonpos.2 (ind_le_one _)).trans (sc.winLate_nonneg ..)
      rw [ind_neg hm, sub_zero]
      by_cases hk : Ok (F ω) (bst (F ω)).1
        ((T (sc.sig st s (bst (F ω)).1) (sc.DK (bst (F ω)).1) c).run (over (ct (F ω).2 (bst (F ω))) ω.f))
      swap
      · rw [ind_neg hk]; exact sc.winLate_nonneg ..
      rw [ind_pos hk]
      obtain ⟨⟨k1, k2⟩, o, k3, k4⟩ := hk
      obtain ⟨a1, -, -, a4⟩ := sc.KT_some _ _ _ _ hb0 _ _ k3
      rw [k3]
      refine (ind_pos ⟨fun hin => ?_, ?_⟩).ge
      · obtain ⟨p, hp, e⟩ := List.mem_map.1 a1
        exact hm ⟨p, hp, e ▸ hin⟩
      · rw [hK, k1, eF1] at a4
        refine a4 _ (fun x y hy => (tabf_some.1 (eF2 ▸ k2 x y hy)).2) fun x hx hn => ?_
        simp only [over, ct, tabf_none.2 (k4 x hx hn), ← eF2, Option.none_or]
        by_cases hxB : x ∈ B ω <;> simp [tabf, hxB]
    exact key (r, f, cs)
  · have h1 := sc.realK LC hB he.le (fun b c => T (sc.sig st s (bst b).1) (sc.DK (bst b).1) c) (fun _ _ => hTd _ _ _)
      (fun b => ct b.2 (bst b)) (fun b x hx => (Option.or_eq_none_iff.1 hx).2)
      (fun b => Ok b (bst b).1) (sc.GdK st s ε (K * pa.q))
      (fun ω g hg => hGs ω g fun x hx => hg x (union_subset_union_right (hOB ω) hx)) F hF
    have h2 := sc.idealK hB hOB (fun ω u => LC.E fun c => ind (sc.GdK st s ε (K * pa.q) ω) *
        (1 - ind (missK (sc.sig st s ω).2.2 (sc.DK ω) ((T (sc.sig st s ω) (sc.DK ω) c).run u))))
      (fun ω g hg => ⟨(Om.tab_eq.1 (congrArg (fun b => b.2.2) (hsf ω g hg))).1, by
        have : sc.DK (ω.setf g) = sc.DK ω :=
          (sc.infoR_setf ω g fun x hx => hg x (mem_union_left _ hx)).2
        simp only [hGs ω g hg, hsf ω g hg, this]⟩)
      fun ω u u' hu => by
        have : ∀ c, (T (sc.sig st s ω) (sc.DK ω) c).run u' = (T (sc.sig st s ω) (sc.DK ω) c).run u := fun c =>
          sc.KT_indep _ _ _ _ _ _ fun x hx _ => hu x (tabf_none.1 hx)
        simp only [this]
    have h3 : ((sc.PU pa).E fun ω => ind (sc.GdK st s ε (K * pa.q) ω) * (1 - LC.E fun c =>
        (Law.pi sc.μ).E fun f' => ind (Ok (F ω) (bst (F ω)).1
          ((T (sc.sig st s (bst (F ω)).1) (sc.DK (bst (F ω)).1) c).run (over (ct (F ω).2 (bst (F ω))) f'))))) ≤ _ :=
      le_trans (Law.E_mono _ fun ω => Law.le_E _ fun g => by
        refine (mul_le_mul_of_nonneg_left (sub_le_sub_left (hbst (F ω) (ω, g)) 1)
          (ind_nonneg _)).trans_eq ?_
        have ok : sc.pkO ω = (F ω).1.1 ∧ ∀ x y, (sc.sig st s ω).2.2 x = some y → (F ω).2 x = some y := by
          rw [hF]
          exact ⟨rfl, fun x y hy => tabf_some.2 ⟨hOB ω (tabf_some.1 hy).1, (tabf_some.1 hy).2⟩⟩
        simp only [Ok, eq_true ok, true_and, Law.E_mul, Law.E_sub, Law.E_const]
        rw [Law.E_comm LC, hF]) h2.le
    have h4 : ((sc.PU pa).E fun ω => (Law.pi sc.μ).E fun u => LC.E fun c =>
        ind (sc.GdK st s ε (K * pa.q) ω) *
        (1 - ind (missK (sc.sig st s ω).2.2 (sc.DK ω) ((T (sc.sig st s ω) (sc.DK ω) c).run u))))
        ≤ (1 - ε) ^ K := by
      refine Law.E_le _ fun ω => ?_
      by_cases hG : sc.GdK st s ε (K * pa.q) ω
      · simp only [ind_pos hG, one_mul]
        rw [Law.E_comm]
        have := sc.KT_fail (fun Ys => H (sc.sig st s ω) (sc.DK ω ∪ Ys)) (Kp (sc.sig st s ω))
          (sc.sig st s ω).2.2 (sc.DK ω) h hε1 (N := K * pa.q)
          (fun Ys hY => hH _ _ (by
            rw [hK, hee]
            refine sc.gdS hi (hee ▸ hG) _ ((card_union_le _ _).trans ?_)
            have a := sc.dom_card h ω fun _ => True
            have b := Nat.mul_le_mul_right pa.d (Nat.mul_le_mul_left 2 h.hv)
            simp only [DK]; omega)) K ∅ (by simp)
        rw [← hE] at this
        refine le_trans (Law.E_mono _ fun c => Law.E_mono _ fun u => ?_) this
        rw [← ind_not]
        refine ind_mono fun hn => ?_
        by_contra hs
        obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hs
        exact hn ⟨r, hr, (sc.KT_some _ _ _ _ hb0 _ _ hr).2.2.1⟩
      · simp only [ind_neg hG, zero_mul, Law.E_const]
        exact pow_nonneg (by linarith) _
    have h5 : ((sc.PU pa).E fun ω => ind (¬ Closed Om.f sc.infoR (sc.PU pa) sc.DK e1 (F ω).1 (F ω).2))
        ≤ pa.d / (e1 * Cap) := by
      have hC : (0 : ℝ) < Cap := by exact_mod_cast hCap
      rw [le_div_iff₀ (by positivity), hF]
      exact le_trans (le_of_eq (by ring)) hcap
    have h6 := h3.trans h4
    push_cast at h1
    linarith
end Scheme
end PlainSigFloors
