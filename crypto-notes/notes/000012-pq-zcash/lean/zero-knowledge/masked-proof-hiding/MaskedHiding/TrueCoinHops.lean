import MaskedHiding.FineLeafTop
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {Val Nn Sn St Wd Rc : Type} [LinearOrder Nn]
  {X P0 Out : Type} {W Ω Msg J A V Z : X → Type} [∀ x, AddCommGroup (A x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Fintype (J x)] [∀ x, Fintype (A x)] [∀ x, Finite (Z x)]
  (I : ∀ x, Iop (W x) (Ω x) (Msg x) Val Nn Sn St (J x) (A x) (V x))
  (K : (P0 → Val) → ∀ x, Hsh (Msg x) Val Nn St Wd (J x) (A x) (V x) (Z x) Rc)
  [Finite P0] [Finite St] [Finite Wd] [Finite Sn] [Finite Nn] [Finite Val] [Nonempty Val]

theorem zE_split {Y : Type} [Finite Y] (Φ : (P0 → Val) → (Y → Nn → Val) → ℝ) :
    ((unif (P0 ⊕ Y × Nn → Val)).E fun H => Φ (fun p => H (.inl p)) fun x ν => H (.inr (x, ν)))
      = (unif (P0 → Val)).E fun H0 => (unif (Y → Nn → Val)).E fun O => Φ H0 O := by
  have := E_unif_equiv ((Equiv.sumArrowEquivProdArrow P0 (Y × Nn) Val).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.curry Y Nn Val))) fun p => Φ p.1 p.2
  rw [E_unif_prod] at this
  exact this

theorem abs_E_sub {α : Type} (μ : Law α) {f g : α → ℝ} {b : ℝ} (h : ∀ a, |f a - g a| ≤ b) :
    |μ.E f - μ.E g| ≤ b := by
  have a := E_sub_le μ fun a => (abs_le.mp (h a)).2
  have c := E_sub_le μ (f := g) (g := f) (b := b) fun a => by linarith [(abs_le.mp (h a)).1]
  rw [abs_le]; constructor <;> linarith

def vR {X : Type} : Unit → X → (Nn → Val) → Nn → Val := fun _ _ l => l
def vS {X : Type} : (X → Option (Nn × Val)) → X → (Nn → Val) → Nn → Val := fun L x => vw (L x)
theorem JS_ins {X B : Type} (L : X → Option B) (Q x) (h : JS L Q) : JS L (insert x Q) :=
  fun z hz => h z fun m => hz (mem_insert_of_mem m)

theorem hop_real {m : X → ℝ} {e : ℝ} {N : ℕ} (hH : ∀ x, (I x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e)
    (𝒜 : Adv (Pts P0 St Wd Sn Nn) Val (Rq I) Rc Out) (hN : 𝒜.Reqs N) :
    DV (Real I K 𝒜) ((unif (Pts P0 St Wd Sn Nn → Val)).bind fun H =>
      𝒜.play (rdO (fun p => H (.inl p)) vR) (fun s q => KR0 (I q.1) (K (fun p => H (.inl p)) q.1) q.2.1 s)
        (fun x ν => H (.inr (x, ν)), ())) (N * e) := by
    refine (DV.bindR _ (e := fun _ => N * e) fun H _ => ?_).mono (by simp)
    rw [Adv.play_map (rd := fun _ => H) (O := fun t q => iatt (I q.1) (K (fun p => H (.inl p)) q.1) ((I q.1).P q.2.1)
      (fun t as x => (t, (I q.1).search as fun ν => H (.inr (x, ν)))) t)
      (fun t : Unit => (fun x ν => H (.inr (x, ν)), t))
      (fun s => by funext p; rcases p with p | ⟨x, ν⟩ <;> rfl)
      (fun s q => iatt_map _ _ _ (fun t : Unit => (fun x ν => H (.inr (x, ν)), t)) (fun _ _ _ _ _ => rfl) s)]
    exact Adv.play_dv _ e0 (fun s q => (att_dv _ _ (hH _).key (hH _).salt ((hH _).cols _ q.2.2) _ _).mono (hn _))
      𝒜 N () hN

theorem hop_sim {m : X → ℝ} {e : ℝ} {N : ℕ} (hH : ∀ x, (I x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e)
    (𝒜 : Adv (Pts P0 St Wd Sn Nn) Val (Rq I) Rc Out) (hN : 𝒜.Reqs N) :
    DV (Ideal I K 𝒜) ((unif (Pts P0 St Wd Sn Nn → Val)).bind fun H =>
      𝒜.play (rdO (fun p => H (.inl p)) vS) (fun s q => KS0 (I q.1) (K (fun p => H (.inl p)) q.1) s)
        (fun x ν => H (.inr (x, ν)), fun _ => none)) (N * e) := by
    refine (DV.bindR _ (e := fun _ => N * e) fun H _ => ?_).mono (by simp)
    rw [Adv.play_map (rd := rdH H) (O := fun t q => (I q.1).star.bind fun y =>
      iatt (I q.1) (K (fun p => H (.inl p)) q.1) ((I q.1).Ps y)
      (fun L as x => (I q.1).simG y L as x fun ν => H (.inr (x, ν))) t)
      (fun t => (fun x ν => H (.inr (x, ν)), t))
      (fun s => by funext p; rcases p with p | ⟨x, ν⟩ <;> rfl)
      (fun s q => ext_E fun g => by
        simp only [KS0, E_bind, E_map]
        refine E_congr _ fun y => ?_
        rw [iatt_map _ _ _ (fun t => (fun x ν => H (.inr (x, ν)), t))
          (G := fun L as x => (I q.1).simG y L as x fun ν => H (.inr (x, ν))) (fun _ _ _ _ _ => rfl) s, E_map])]
    refine Adv.play_dv _ e0 (fun s q => ?_) 𝒜 N _ hN
    exact (DV.bindR _ (e := fun _ => e) fun y _ =>
      (att_dv _ _ (hH _).key (hH _).salt ((hH _).cols' _ y.2) _ _).mono (hn _)).mono (by simp)

theorem chain4 {r a b c i s t : ℝ} (h1 : |r - a| ≤ s) (h2 : |a - c| ≤ t) (h3 : |b - c| ≤ t)
    (h4 : |i - b| ≤ s) : i - r ≤ s + s + 2 * t := by
  rw [abs_le] at *; linarith [h1.1, h2.1, h3.2, h4.2]

theorem zk_true {m : X → ℝ} {e ε : ℝ} {N C : ℕ} (hH : ∀ x, (I x).Hyp (m x)) (e0 : 0 ≤ e)
    (hn : ∀ x, Fintype.card (J x) * (Nat.card (Z x) * m x) ≤ e) (h0 : 0 ≤ ε)
    (hF : ∀ H0 x, Fine (I x) (K H0 x) ε) (𝒜 : Adv (Pts P0 St Wd Sn Nn) Val (Rq I) Rc Out)
    (hN : 𝒜.Reqs N) (hC : 𝒜.Early C 0) :
    SD (Real I K 𝒜) (Ideal I K 𝒜) ≤ √(2 * (N * e)) + 2 * (N * ((C + N) * ε)) := by
  choose fr hfr hB using hF
  refine SD_le fun f f0 f1 => ?_
  have p3 := (hop_real I K hH e0 hn 𝒜 hN).pinsker f f0 f1
  have p7 := (hop_sim I K hH e0 hn 𝒜 hN).pinsker f f0 f1
  rw [E_bind] at p3 p7
  rw [zE_split fun H0 O => (𝒜.play (rdO H0 vR) (fun s q => KR0 (I q.1) (K H0 q.1) q.2.1 s) (O, ())).E f] at p3
  rw [zE_split fun H0 O => (𝒜.play (rdO H0 vS) (fun s q => KS0 (I q.1) (K H0 q.1) s) (O, fun _ => none)).E f] at p7
  have p4 := fun H0 => outer_SD (cls := fun x => x.2.2) (Jv := fun _ _ => True) (fun _ _ _ _ => trivial)
    (K0 := fun s q => KR0 (I q.1) (K H0 q.1) q.2.1 s)
    (K1 := fun s (q : Rq I) => KR1 (I q.1) (K H0 q.1) (fr H0 q.1) q.2.1 s) h0
    (fun q => closeR _ _ (hH _) (hB H0 q.1 _ q.2.2).1) H0 vR f f0 f1 𝒜 hN hC () trivial
  have p6 := fun H0 => outer_SD (cls := fun x => x.2.2) (Jv := JS)
    JS_ins
    (K0 := fun s q => KS0 (I q.1) (K H0 q.1) s)
    (K1 := fun s (q : Rq I) => KS1 (I q.1) (K H0 q.1) (fr H0 q.1) s) h0
    (fun q => closeS _ _ (hH _) (hB H0 q.1 _ q.2.2).2) H0 vS f f0 f1 𝒜 hN hC (fun _ => none) fun _ _ => rfl
  have p5 : ∀ H0 O, 𝒜.play (rdO H0 vR) (fun s (q : Rq I) => KR1 (I q.1) (K H0 q.1) (fr H0 q.1) q.2.1 s) (O, ())
      = 𝒜.play (rdO H0 vS) (fun s (q : Rq I) => KS1 (I q.1) (K H0 q.1) (fr H0 q.1) s) (O, fun _ => none) :=
    fun H0 O => Adv.play_map merge (fun s => by funext p; rcases p with p | ⟨x, ν⟩ <;> rfl)
      (fun s q => hop_merge _ _ (hH _) _ (hfr H0 q.1) q.2.2 s) 𝒜 (O, fun _ => none)
  simp only [p5] at p4
  rw [← two_sqrt]
  exact chain4 p3 (abs_E_sub _ (g := fun H0 => (unif _).E fun O => (𝒜.play (rdO H0 vS)
    (fun s (q : Rq I) => KS1 (I q.1) (K H0 q.1) (fr H0 q.1) s) (O, fun _ => none)).E f) p4) (abs_E_sub _ p6) p7
end MaskedHiding
