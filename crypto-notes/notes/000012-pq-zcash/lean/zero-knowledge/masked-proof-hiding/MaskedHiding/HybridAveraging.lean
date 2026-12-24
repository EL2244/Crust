import MaskedHiding.InverseLoopEntropy
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law

theorem cnt_mean {Pt Val : Type} [Fintype Pt] [Finite Val] [Nonempty Val] (ps : Val → Prop) :
    ((unif (Pt → Val)).E fun H => ((univ.filter fun p => ps (H p)).card : ℝ)) * (Nat.card {y // ps y} : ℝ)⁻¹
      ≤ Fintype.card Pt * (Nat.card Val : ℝ)⁻¹ := by
  have := Fintype.ofFinite Val
  have a : ∀ p, ((unif (Pt → Val)).E fun H => if ps (H p) then (1 : ℝ) else 0)
      = Nat.card {y // ps y} * (Nat.card Val : ℝ)⁻¹ := fun p => by
    rw [E_at p fun y => if ps y then (1 : ℝ) else 0, E_unif]
    simp [Fintype.card_subtype, div_eq_mul_inv]
  simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, E_sum, a, sum_const,
    card_univ, nsmul_eq_mul]
  have b : (Nat.card {y // ps y} : ℝ) * (Nat.card {y // ps y} : ℝ)⁻¹ ≤ 1 := mul_inv_le_one
  have := mul_le_mul_of_nonneg_left b (show 0 ≤ Fintype.card Pt * (Nat.card Val : ℝ)⁻¹ by positivity)
  linarith

theorem zabs_E_le {α : Type} (μ : Law α) {f g b : α → ℝ} (h : ∀ a, |f a - g a| ≤ b a) :
    |μ.E f - μ.E g| ≤ μ.E b := by
  have a := μ.E_mono fun a => (abs_sub_le_iff.mp (h a)).1
  have c := μ.E_mono fun a => (abs_sub_le_iff.mp (h a)).2
  rw [E_sub] at a c
  exact abs_sub_le_iff.mpr ⟨a, c⟩

theorem chain6 {r a b c d i s t u : ℝ} (h1 : |r - a| ≤ s) (h2 : |a - b| ≤ t) (h3 : |b - c| ≤ u)
    (h4 : |d - c| ≤ t) (h5 : |i - d| ≤ s) : |r - i| ≤ s + s + 2 * t + u := by
  rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

variable {B Val Nn Sn St Wd Rc : Type} [LinearOrder Nn] [Fintype B]
  {X P0 : Type} {W Ω Msg J A V Z : X → Type} [∀ x, AddCommGroup (A x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)] [∀ x, Fintype (A x)] [∀ x, Finite (Z x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Fintype Nn] [Finite Val] [Nonempty Val]
  [LinearOrder (Pts P0 St Wd Sn Nn)] [Fintype (St × Wd × Sn)] [Fintype (Pts P0 St Wd Sn Nn)]
  {m : X → ℝ} {e δ : ℝ} {d T C T' C' N : ℕ}
  (𝒜 : QAdv B (Pts P0 St Wd Sn Nn ⊕ Val) (Val ⊕ Option (Pts P0 St Wd Sn Nn)) (Rq I) Rc Bool) {ψ : Vec B}

theorem zki_mid (hH : ∀ x, (I x).Hyp (m x)) (ps : Val → Prop) (hps : ∀ x, (I x).ps = ps)
    (hN : 𝒜.Total d T' C' N) (hψ : ‖ψ‖ = 1) (H0 O) :
    |𝒜.win (fun s => ext (tabH H0 s.1)) (fun s q => KR1 (I q.1) (K H0 q.1) (fun j => j = (I q.1).s) q.2.1 s) (O, ()) ψ
      - 𝒜.win (rdG H0) (fun s q => KS1 (I q.1) (K H0 q.1) (fun j => j = (I q.1).s) s) (O, fun _ => none) ψ|
      ≤ 2 * √(d * (T' * (N * (Nat.card {y // ps y} : ℝ)⁻¹))) + (C' * (N * (Nat.card {y // ps y} : ℝ)⁻¹)
        + N * ((((univ.filter fun p => ps (tabH H0 O p)).card : ℕ) + 2 * N * Fintype.card Nn)
          * (Nat.card {y // ps y} : ℝ)⁻¹)) := by
  have a := win_map (rd := fun s => ext (tabH H0 (mg s).1)) (rd' := fun s => ext (tabH H0 s.1))
    (O := fun s (q : Rq I) => KL (I q.1) (K H0 q.1) q.2.1 s)
    (O' := fun s q => KR1 (I q.1) (K H0 q.1) (fun j => j = (I q.1).s) q.2.1 s) mg (fun _ => rfl)
    (fun s q => KL_mg _ _ (hH _) _ s) 𝒜 (O, fun _ => none, []) ψ
  have b := win_map (rd := fun s => rdG H0 (um s)) (rd' := rdG H0)
    (O := Kmask (fun s (q : Rq I) => KL (I q.1) (K H0 q.1) q.2.1 s) (fun q => (I q.1).star.map Subtype.val) mv)
    (O' := fun s q => KS1 (I q.1) (K H0 q.1) (fun j => j = (I q.1).s) s) um (fun _ => rfl)
    (fun s q => (KL_um _ _ (hH _) q.2.2 s.1 s.2).trans (ext_E fun f => by simp only [Kmask, E_bind, E_map]))
    𝒜 ((O, fun _ => none, []), fun _ => none) ψ
  rw [show 𝒜.win _ _ (O, ()) ψ = _ from a, show 𝒜.win (rdG H0) _ (O, fun _ => none) ψ = _ from b]
  refine hidSets_abs _ _ _ _ _ (GoodI H0 ps (univ.filter fun p => ps (tabH H0 O p)).card) hitB (by positivity)
    (by positivity) (fun s r q hr hg => ?_) (fun s r h p => rd_good H0 ps _ s r h p) (fun q s h p hh => ?_)
    𝒜 hN (O, fun _ => none, []) (fun _ => none) ⟨(univ.filter fun p => ps (tabH H0 O p)).image (tabH H0 O), ∅, by simpa using card_image_le, le_rfl,
      fun _ _ e => (by cases e), fun p hp => mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩, rfl⟩⟩
    (fun p ⟨_, _, _, e⟩ => by cases e) hψ
  · generalize (univ.filter fun p => ps (tabH H0 O p)).card = c0 at hg ⊢
    rw [← hps q.1] at hg ⊢
    exact KL_good _ _ (hH _) H0 c0 _ s hr hg
  · rw [← hps q.1]
    haveI : Nonempty {y // (I q.1).ps y} := ⟨(I q.1).y0⟩
    refine le_trans ?_ (star_pt (I q.1).ps (p.elim (fun _ => Classical.arbitrary _) id))
    rw [Pr, E_map]
    refine Pr_mono _ (p := fun y : {y // (I q.1).ps y} => hitB (mv s h y) p) fun y _ ⟨x, v, e1, e2⟩ => ?_
    unfold mv at e2
    split_ifs at e2
    · rw [e1]; exact Option.some.inj e2
    · exact absurd ⟨x, v, e1, e2⟩ hh

theorem zki_fix (hH : ∀ x, (I x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ δ) (H0 : P0 → Val)
    (hM : ∀ x, Mass (I x) (K H0 x) (I x).s δ) (ps : Val → Prop) (hps : ∀ x, (I x).ps = ps) (hd : 0 < d)
    (hN : 𝒜.Total d T' C' N) (hE : 𝒜.Early T C 0 0) (hψ : ‖ψ‖ = 1) {ξ μ : ℝ} (Ws : Wd → Prop)
    (hW : ∀ x T d ms o, ms.length = (I x).s + 1 → Ws ((K H0 x).ab T d ms o))
    (hξ : Nat.card {x : St × Wd × Sn // Ws x.2.1} * (Fintype.card Nn * (Nat.card Val : ℝ)⁻¹) ≤ ξ)
    (hμ : μ = (Nat.card {y // ps y} : ℝ)⁻¹) :
    |((unif _).E fun O => 𝒜.win (fun _ => ext (tabH H0 O)) (realO I K (tabH H0 O)) () ψ) - (unif _).E fun O =>
      𝒜.win (rdI (tabH H0 O)) (fun L q => simO I K (tabH H0 O) L q.1) (fun _ => none) ψ|
      ≤ √(2 * (N * e)) + 2 * (√(N * δ * (8 * d * (1 + ξ) * T + 4 * ξ * C)) + N * ((C + N) * δ))
        + (unif _).E fun O : St × Wd × Sn → Nn → Val => 2 * √(d * (T' * (N * μ))) + (C' * (N * μ)
        + N * ((((univ.filter fun p => ps (tabH H0 O p)).card : ℕ) + 2 * N * Fintype.card Nn) * μ)) := by
  have := Fintype.ofFinite (Nn → Val)
  subst hμ
  replace hξ : (univ.filter fun x : St × Wd × Sn => Ws x.2.1).card * (Fintype.card Nn * (Nat.card Val : ℝ)⁻¹) ≤ ξ := by
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hξ
  have p3 : |((unif _).E fun O => 𝒜.win (fun _ => ext (tabH H0 O)) (realO I K (tabH H0 O)) () ψ) - (unif _).E fun O =>
      𝒜.win (fun s => ext (tabH H0 s.1)) (fun s q => KR0 (I q.1) (K H0 q.1) q.2.1 s) (O, ()) ψ| ≤ √(N * e / 2) := by
    refine abs_E_sub _ fun O => ?_
    rw [win_map (rd := fun _ => ext (tabH H0 O)) (O := fun t q => iatt (I q.1) (K H0 q.1) ((I q.1).P q.2.1)
      (fun t as x => (t, (I q.1).search as (O x))) t) (fun t : Unit => (O, t)) (fun s => rfl)
      (fun s q => iatt_map _ _ _ (fun t : Unit => (O, t)) (fun _ _ _ _ _ => rfl) s)]
    exact QAdv.val_dv _ _ e0
      (fun s q => (att_dv _ _ (hH _).key (hH _).salt ((hH _).cols _ q.2.2) _ _).mono (hn _))
      (fun o _ => by split_ifs <;> norm_num) 𝒜 hN () hψ
  have p7 : |((unif _).E fun O =>
      𝒜.win (rdI (tabH H0 O)) (fun L q => simO I K (tabH H0 O) L q.1) (fun _ => none) ψ) - (unif _).E fun O =>
      𝒜.win (rdG H0) (fun s q => KS0 (I q.1) (K H0 q.1) s) (O, fun _ => none) ψ| ≤ √(N * e / 2) := by
    refine abs_E_sub _ fun O => ?_
    rw [win_map (rd := rdI (tabH H0 O)) (O := fun t q => (I q.1).star.bind fun y =>
      iatt (I q.1) (K H0 q.1) ((I q.1).Ps y) (fun L as x => (I q.1).simG y L as x (O x)) t) (fun t => (O, t))
      (fun s => by funext p; rcases p with (p | ⟨x, ν⟩) | v <;> rfl)
      (fun s q => ext_E fun g => by
        simp only [KS0, E_bind, E_map]
        refine E_congr _ fun y => ?_
        rw [iatt_map _ _ _ (fun t => (O, t))
          (G := fun L as x => (I q.1).simG y L as x (O x)) (fun _ _ _ _ _ => rfl) s, E_map])]
    refine QAdv.val_dv _ _ e0 (fun s q => ?_) (fun o _ => by split_ifs <;> norm_num) 𝒜 hN _ hψ
    exact (DV.bindR _ (e := fun _ => e) fun y _ =>
      (att_dv _ _ (hH _).key (hH _).salt ((hH _).cols' _ y.2) _ _).mono (hn _)).mono (by simp)
  have p4 := iouter_abs (cls := fun x => x.2.2) (K0 := fun s (q : Rq I) => KR0 (I q.1) (K H0 q.1) q.2.1 s)
    (K1 := fun s (q : Rq I) => KR1 (I q.1) (K H0 q.1) (fun j => j = (I q.1).s) q.2.1 s) hξ h0 (by positivity)
    (fun q => icR _ _ (hH _) h0 (hM _) (hW _) q.2.2) (fun s => ext (tabH H0 s.1)) dep
    (fun L p => by simpa only [rdG_none] using sens_G H0 (fun _ => none) p) hd 𝒜 hN hE () hψ
    (η := Fintype.card Nn * (Nat.card Val : ℝ)⁻¹)
  have p6 := iouter_abs (cls := fun x => x.2.2) (K0 := fun s (q : Rq I) => KS0 (I q.1) (K H0 q.1) s)
    (K1 := fun s (q : Rq I) => KS1 (I q.1) (K H0 q.1) (fun j => j = (I q.1).s) s) hξ h0 (by positivity)
    (fun q => icS _ _ (hH _) h0 (hM _) (hW _) q.2.2) (rdG H0) dep (sens_G H0) hd 𝒜 hN hE (fun _ => none) hψ
  rw [← two_sqrt]
  exact chain6 p3 p4 (zabs_E_le _ (zki_mid I K 𝒜 hH ps hps hN hψ H0)) p6 p7

omit [Fintype (St × Wd × Sn)] [LinearOrder (Pts P0 St Wd Sn Nn)] in
theorem zki_avg (Φ Ψ : (Pts P0 St Wd Sn Nn → Val) → ℝ) (ps : Val → Prop) {a b c k μ : ℝ}
    (hμ : μ = (Nat.card {y // ps y} : ℝ)⁻¹)
    (h : ∀ H0, |((unif _).E fun O => Φ (tabH H0 O)) - (unif _).E fun O => Ψ (tabH H0 O)| ≤ a
      + (unif _).E fun O : St × Wd × Sn → Nn → Val => b + (c
        + N * ((((univ.filter fun p => ps (tabH H0 O p)).card : ℕ) + k) * μ))) :
    |(unif _).E Φ - (unif _).E Ψ|
      ≤ a + (b + c + N * (Fintype.card (Pts P0 St Wd Sn Nn) * (Nat.card Val : ℝ)⁻¹ + k * μ)) := by
  have k0 : ∀ H : Pts P0 St Wd Sn Nn → Val, tabH (fun p => H (.inl p)) (fun x ν => H (.inr (x, ν))) = H :=
    fun H => by funext p; rcases p with p | ⟨x, ν⟩ <;> rfl
  have sp : ∀ F : (Pts P0 St Wd Sn Nn → Val) → ℝ, (unif _).E F
      = (unif _).E fun H0 => (unif _).E fun O => F (tabH H0 O) := fun F => by
    have := zE_split fun H0 O => F (tabH H0 O)
    simpa only [k0] using this
  rw [sp Φ, sp Ψ]
  refine (zabs_E_le _ h).trans ?_
  have c1 := cnt_mean (Pt := Pts P0 St Wd Sn Nn) ps
  rw [sp, ← hμ] at c1
  simp only [E_add, E_const, E_mul, E_mul']
  have := mul_le_mul_of_nonneg_left c1 (show (0 : ℝ) ≤ N by positivity)
  linarith
end MaskedHiding
