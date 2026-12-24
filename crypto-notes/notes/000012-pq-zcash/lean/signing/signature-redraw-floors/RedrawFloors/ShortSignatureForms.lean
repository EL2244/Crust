import RedrawFloors.DualChainRule
import RedrawFloors.ShortSignatureFloor
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
variable {X Y M R0 R SK PK S : Type}
variable [Fintype X] [Fintype Y] [Fintype M] [Nonempty M] [Fintype R0] [Fintype R]
variable [Fintype S]
namespace MS
open Scheme
variable (sc : MS X Y M R0 R SK PK S)

lemma pot_base (g : ℕ) (w : R0 → M → S → (X → Y) → ℝ) (w0 : ∀ r m s f, 0 ≤ w r m s f)
    (wp : ∀ r m s f, sc.Am r f m s f → 0 < w r m s f)
    (wm : ∀ r m s f g, (∀ x ∈ sc.D r f [], g x = f x) →
      (∀ x ∈ (sc.Ver (sc.pk r f) m s).calls f, g x = f x) → w r m s g = w r m s f)
    (wZ : ∀ r m, ∑ s, ((Law.pi sc.μ).E fun f => w r m s f) ≤ 1 / 2) {a b : ℝ}
    (wl : ∀ r f ρ, sc.Acc r f ρ f → -Real.log (w r ρ.1 (sc.sg r f ρ f) f)
      ≤ Real.log 2 + a - b * (sc.V r f ρ f \ sc.D r f []).card) :
    sc.Pot g 1 (Real.log 2 + a * sc.alpha - b * sc.s1) := by
  let w1 : R0 → (X → Y) → M × Option S → ℝ := fun r f p => p.2.elim (1 / 2) fun s => w r p.1 s f
  have ad : sc.Adm fun r _ t f => (t.map (w1 r f)).prod := by
    refine ⟨fun r _ t f => List.prod_nonneg fun z hz => ?_, fun r _ l f => List.prod_pos fun z hz => ?_,
      fun r gl t f g H => congrArg List.prod (List.map_congr_left fun p hp => ?_)⟩
    · obtain ⟨⟨m, _ | s⟩, -, rfl⟩ := List.mem_map.1 hz
      · simp [w1]
      · exact w0 ..
    · simp only [List.map_map, List.mem_map, Function.comp] at hz
      obtain ⟨ρ, -, rfl⟩ := hz
      simp only [w1, rec1]; split_ifs with h
      · exact wp _ _ _ _ h
      · simp
    · obtain ⟨m, _ | s⟩ := p
      · rfl
      · exact wm r m s f g (fun x hx => H x (mem_union_left _ ((sc.mem_D r f x gl).2 (Or.inr hx))))
          fun x hx => H x (mem_union_right _ (mem_biUnion.2
            ⟨(m, some s), List.mem_toFinset.2 hp, List.mem_toFinset.2 hx⟩))
  refine ⟨_, ad, le_trans (sc.EE_mono (H := fun r f _ => sc.rho.E fun ρ =>
    (∑ s, w r ρ.1 s f) + (Real.log 2 - 1 / 2 + a * ind (sc.Acc r f ρ f)
      - b * (ind (sc.Acc r f ρ f) * (sc.V r f ρ f \ sc.D r f []).card)))
    fun r f gl _ => Law.E_mono _ fun ρ => ?_) ?_⟩
  · have := Real.log_le_sub_one_of_pos (ad.Z_pos r gl [ρ] f)
    simp only [Law.iid, lw, List.map_cons, List.map_nil, sumS, List.prod_cons, List.prod_nil, mul_one,
      Fintype.sum_option, w1, Option.elim, rec1] at this ⊢
    by_cases h : sc.Acc r f ρ f
    · simp only [if_pos h, ind_pos h]; linarith [wl r f ρ h]
    · simp only [if_neg h, ind_neg h]; rw [one_div, Real.log_inv] ; rw [one_div] at this; linarith
  · have : (sc.EW fun r f => sc.rho.E fun ρ => ∑ s, w r ρ.1 s f) ≤ 1 / 2 := Law.E_le _ fun r => by
      rw [Law.E_comm]; exact Law.E_le _ fun ρ => by rw [Law.E_sum]; exact wZ r ρ.1
    rw [EE_world]
    simp only [EW, alpha, s1, Law.E_add, Law.E_sub, Law.E_mul, Law.E_const] at this ⊢
    linarith

lemma E2_ghost (g n : ℕ) (Ψ : R0 → (X → Y) → List (M × R) → ℝ) :
    sc.E2 g n (fun r f _ l => Ψ r f l) = sc.EE n Ψ :=
  sc.EE_world g fun r f => sc.rho.iid n [] (Ψ r f)

variable {sc} in
lemma Pot.ghost {g' g n c} (hg : g' ≤ g) (h : sc.Pot g' n c) : sc.Pot g n c := by
  obtain ⟨u, h1, h2⟩ := h
  refine ⟨fun r gl t f => u r (suf g' gl) t f, ⟨fun _ _ _ _ => h1.nonneg .., fun _ _ _ _ => h1.pos ..,
    fun r gl t f g H => h1.meas r (suf g' gl) t f g fun x hx =>
      H x (union_subset_union_left (sc.D_suf r f g' gl) hx)⟩, le_trans (le_of_eq ?_) h2⟩
  exact sc.EE_suf hg fun r f gl => sc.rho.iid n [] (sc.lw u r f gl)

/-- Ψ(n, g) of the page -/
def Psi (g n : ℕ) : ℝ := sInf {c | sc.Pot g n c}

variable {sc} in
lemma Pot.psi_le {g n c} (h : sc.Pot g n c) : sc.Psi g n ≤ c := csInf_le ⟨0, fun _ h => Pot.nonneg h⟩ h

variable {sc} in
lemma Pot.le_psi {g n c} (h : sc.Pot g n c) {b : ℝ} (hb : ∀ c, sc.Pot g n c → b ≤ c) : b ≤ sc.Psi g n :=
  le_csInf ⟨c, h⟩ hb

lemma phi_mono {g' g : ℕ} (hg : g' ≤ g) : sc.phi g' ≤ sc.phi g := by
  rw [phi, ← sc.EE_suf hg]
  exact sc.EE_mono fun r f l _ => Law.E_mono _ fun ρ => mul_le_mul_of_nonneg_left
    (by exact_mod_cast card_le_card (inter_subset_inter_left (sc.D_suf r f g' l))) (ind_nonneg _)

/-- The drops: nonnegative, of bounded sum, and each pays for the pinned cells of its window. -/
lemma drops {q t0 Rr : ℕ} {l0 : ℝ} (q1 : 1 ≤ q) (ht : 1 ≤ t0) (hR : 1 ≤ Rr) (hP : sc.Pot t0 1 l0) :
    ∃ ζ : ℕ → ℝ, (∀ j, 0 ≤ ζ j) ∧ (∀ J, ∑ j ∈ range J, ζ j ≤ l0) ∧
      ∀ (j : ℕ) (b : ℝ), (∀ c, sc.Pot (t0 * Rr ^ j) (2 * q * (t0 * Rr ^ j)) c →
        sc.Pot (t0 * Rr ^ (j + 1)) (2 * q * (t0 * Rr ^ j)) (c - b)) →
        b ≤ (2 * q * (t0 * Rr ^ j) : ℕ) * ζ j := by
  let g : ℕ → ℕ := fun j => t0 * Rr ^ j
  let n : ℕ → ℕ := fun j => 2 * q * g j
  have gs : ∀ j, g (j + 1) = Rr * g j := fun j => by simp only [g]; ring
  have gm : ∀ j, g j ≤ g (j + 1) := fun j => gs j ▸ Nat.le_mul_of_pos_left _ hR
  have n1 : ∀ j, 0 < n j := fun j => by simp only [n, g]; positivity
  have n0 : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast n1 j
  have R0' : (0 : ℝ) < Rr := by exact_mod_cast hR
  have base : ∀ j, sc.Pot (g j) (n j) (n j * l0) := fun j => by
    have := (hP.ghost (g := g j) (Nat.le_mul_of_pos_right _ (by positivity))).mul (n j - 1)
    rwa [show n j - 1 + 1 = n j by have := n1 j; omega, mul_one] at this
  let ψ : ℕ → ℝ := fun j => sc.Psi (g j) (n j) / n j
  have key : ∀ (j : ℕ) (b : ℝ), (∀ c, sc.Pot (g j) (n j) c → sc.Pot (g (j + 1)) (n j) (c - b)) →
      b ≤ n j * (ψ j - ψ (j + 1)) := fun j b hb => by
    have e1 : (n (j + 1) : ℝ) = Rr * n j := by simp only [n, gs]; push_cast; ring
    have : sc.Psi (g (j + 1)) (n (j + 1)) / Rr + b ≤ sc.Psi (g j) (n j) := (base j).le_psi fun c hc => by
      have := (hb c hc).mul (Rr - 1)
      rw [show Rr - 1 + 1 = Rr by omega, show Rr * n j = n (j + 1) by simp only [n, gs]; ring] at this
      have := this.psi_le
      rw [← le_sub_iff_add_le, div_le_iff₀' R0']; exact this
    have e2 : n j * (ψ j - ψ (j + 1)) = sc.Psi (g j) (n j) - sc.Psi (g (j + 1)) (n (j + 1)) / Rr := by
      have := n0 j
      simp only [ψ, e1]; field_simp
    linarith
  refine ⟨fun j => ψ j - ψ (j + 1), fun j => ?_, fun J => ?_, key⟩
  · exact nonneg_of_mul_nonneg_right (key j 0 fun c hc => by simpa using hc.ghost (gm j)) (n0 j)
  · rw [sum_range_sub']
    have a : ψ 0 ≤ l0 := by simp only [ψ]; rw [div_le_iff₀' (n0 0)]; exact (base 0).psi_le
    have b : 0 ≤ ψ J := div_nonneg ((base J).le_psi fun _ h => h.nonneg) (n0 J).le
    linarith

set_option maxHeartbeats 600000 in
lemma coreS {Q0 qS v q t0 Rr : ℕ} {δ l0 W w : ℝ} {nr T}
    (hb : sc.toScheme.Bounds Q0 qS v) (hv : 1 ≤ v) (hq : qS + v ≤ q) (hf : sc.Fins nr T W) (W0 : 0 ≤ W)
    (ht : 1 ≤ t0) (hQ : Q0 ≤ q * t0) (hR : 1 ≤ Rr) (hRs : 2 * q * sc.s1 ≤ δ * Rr)
    (hP : sc.Pot t0 1 l0) (hw : w ≤ 0.47 * W) :
    ∃ ζ : ℕ → ℝ, (∀ j, 0 ≤ ζ j) ∧ (∀ J, ∑ j ∈ range J, ζ j ≤ l0) ∧
      ∀ (j N : ℕ) (γ γ' x c H p : ℝ), N = 2 * q * (t0 * Rr ^ j) →
      γ' = γ * Real.log 2 - Real.log (v * Rr) → 0 < γ' → 0 < x →
      (ζ j + 2) / γ' * Real.log (1 + 1 / x)
        + (sc.phi (t0 * Rr ^ (j + 1)) - sc.phi (t0 * Rr ^ j)) * Real.log (1 + x) ≤ c →
      0 < H → 0 < p → p ≤ 1 → p * H ≤ H * (sc.alpha - δ) - c - 2 * Real.log 2 →
      2 * N * Real.exp H ≤ Fintype.card M →
      sc.Forges sc.verPay N (N * v + 4 * (N * Rr / 2) * 2 ^ γ / p + (⌈2 * Real.exp H⌉₊ : ℕ) * q + T)
        (w * p) nr := by
  have q1 : 1 ≤ q := by omega
  obtain ⟨ζ, z0, z1, z2⟩ := sc.drops q1 ht hR hP
  refine ⟨ζ, z0, z1, fun j N γ γ' x c H p hN hγ γ0 hx hc hH p0 p1 hp hM => ?_⟩
  rw [show 4 * ((N : ℝ) * Rr / 2) = 2 * N * Rr by ring]
  set G := (2 : ℝ) ^ γ with hG
  set goal := sc.goalE nr T W (Real.exp (-H))
  have v1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have R1 : (1 : ℝ) ≤ Rr := by exact_mod_cast hR
  have G0 : 0 < G := by positivity
  have lG : Real.log (2 * G / Rr / (2 * v)) = γ' := by
    rw [show 2 * G / Rr / (2 * v) = G / (v * Rr) by field_simp, Real.log_div G0.ne' (by positivity),
      hG, Real.log_rpow (by norm_num), hγ]
  have a1 : 1 < 2 * G / Rr / (2 * v) := (Real.log_pos_iff (by positivity)).1 (lG ▸ γ0)
  rw [one_lt_div (by positivity)] at a1
  have G1 : 1 ≤ G := by rw [lt_div_iff₀ (by positivity)] at a1; nlinarith
  let g : ℕ → ℕ := fun j => t0 * Rr ^ j
  let n : ℕ → ℕ := fun j => 2 * q * g j
  have g1 : ∀ j, t0 ≤ g j := fun j => Nat.le_mul_of_pos_right _ (by positivity)
  have gs : ∀ j, g (j + 1) = Rr * g j := fun j => by simp only [g]; ring
  have gm : ∀ j, g j ≤ g (j + 1) := fun j => gs j ▸ Nat.le_mul_of_pos_left _ hR
  have n0 : ∀ j, (0 : ℝ) < n j := fun j => by
    have := g1 j
    have : 0 < g j := by omega
    simp only [n]; positivity
  let k : ℕ → ℝ := fun j => (sc.E2 (g (j + 1)) (n j) fun r f gl l =>
    (sc.Bx goal G (g j) r gl (l.map (sc.rec1 r f)) f).card) / n j
  have hk : k j ≤ (ζ j + 2) / γ' := by
    have := z2 j (n j * (γ' * k j - 2)) fun c hc => by
      have := Pot.pin goal G (g j) hb hq hv (gm j) hc (a := 2 * G / Rr) (by linarith) G0
      rw [lG] at this
      convert this using 1
      have e2 : ((q * g (j + 1) : ℕ) : ℝ) * (2 * G / Rr / G) = n j := by
        simp only [n, gs]; push_cast; field_simp
      have := n0 j
      rw [e2]; simp only [k]; field_simp; ring
    have := le_of_mul_le_mul_left this (n0 j)
    rw [le_div_iff₀ γ0]; linarith
  have c1 : 0 ≤ Real.log (1 + 1 / x) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hjc : k j * Real.log (1 + 1 / x) + (sc.phi (g (j + 1)) - sc.phi (g j)) * Real.log (1 + x) ≤ c :=
    le_trans (add_le_add_left (mul_le_mul_of_nonneg_right hk c1) _) hc
  have sE := sc.scaleE hb hq hf G hH.le hx (gm j) (n := n j) (by
    have := Nat.mul_le_mul_left q (g1 j)
    simp only [n, mul_assoc]; omega)
  set PW := sc.E2 (g (j + 1)) (n j) fun r f gl l =>
    ind (sc.WinE goal G (g j) r gl (l.map (sc.rec1 r f)) f)
  have s0 : 0 ≤ sc.s1 := (sc.phi_bd 0).1.trans (sc.phi_bd 0).2
  have hδ : (n j : ℝ) / (g (j + 1) + 1) * sc.s1 ≤ δ := by
    have d0 : 0 ≤ δ := nonneg_of_mul_nonneg_left (le_trans (by positivity) hRs) (by positivity)
    have := mul_le_mul_of_nonneg_right hRs (Nat.cast_nonneg (α := ℝ) (g j))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), gs]; simp only [n]; push_cast; linarith
  have hPW : p ≤ PW := by
    have e : (sc.E2 (g (j + 1)) (n j) fun r f gl l =>
      (sc.Bx goal G (g j) r gl (l.map (sc.rec1 r f)) f).card) = n j * k j := by
      have := n0 j
      simp only [k]; field_simp
    rw [e] at sE
    have e1 := mul_le_mul_of_nonneg_left hδ hH.le
    have e2 : p * H + Real.log (1 + 1 / x) * k j + 2 * Real.log 2 ≤ H * (sc.alpha - n j / (g (j + 1) + 1) * sc.s1)
      - Real.log (1 + x) * (sc.phi (g (j + 1)) - sc.phi (g j)) := by linarith
    have e3 := (mul_le_mul_of_nonneg_left e2 (n0 j).le).trans sE
    exact le_of_mul_le_mul_left (by linarith) (mul_pos (n0 j) hH)
  have nN : n j ≤ N := hN.ge
  have nN' : (n j : ℝ) ≤ N := by exact_mod_cast nN
  set K := ⌈2 * Real.exp H⌉₊
  set Nb := ⌊2 * N * Rr * G / p⌋₊
  have k2 : Real.exp (-(K * Real.exp (-H) / 2)) ≤ 0.37 := by
    have h1 : 2 * Real.exp H ≤ K := Nat.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-H)).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    exact (Real.exp_le_exp.2 (by linarith)).trans (Real.exp_neg_one_lt_d9.le.trans (by norm_num))
  have k3 : ((q * g (j + 1) : ℕ) : ℝ) * G / (Nb + 1) ≤ 1 / 4 := by
    have h1 := Nat.lt_floor_add_one (2 * N * Rr * G / p)
    have h2 : 2 * N * Rr * G ≤ 2 * N * Rr * G / p := le_div_self (by positivity) p0 p1
    have h3 := mul_le_mul_of_nonneg_right nN' (show 0 ≤ Rr * G by positivity)
    rw [div_le_iff₀ (by positivity), gs]; simp only [n] at h3; push_cast at h3 ⊢; linarith
  refine sc.forges_of_can hb nr (Nb + (K * (qS + v) + T)) (0.47 * W) nN ?_ ?_
  · have h1 : (Nb : ℝ) ≤ 2 * N * Rr * G / p := Nat.floor_le (by positivity)
    have h2 : ((K * (qS + v) : ℕ) : ℝ) ≤ (K * q : ℕ) := by exact_mod_cast Nat.mul_le_mul_left _ hq
    push_cast at h2 ⊢; linarith
  · refine mul_le_mul hw (hPW.trans ?_) p0.le (by positivity)
    rw [← sc.E2_ghost (g (j + 1))]
    refine sc.E2_mono fun r f gl l h1 h2 => ind_mono fun h => ?_
    refine Can.mono (sc.win_can G (g j) hb hq W0 G1 ?_ K Nb (Real.exp_pos _).le h) le_rfl ?_ fun _ h => h
    · have hc : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
      have h3 := mul_le_mul_of_nonneg_right hM (Real.exp_pos (-H)).le
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
      rw [h2, div_le_iff₀ hc]; linarith
    · rw [h1, mul_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) (mul_le_mul (sub_le_sub_left k2 1)
        (sub_le_sub_left k3 1) (by norm_num) (le_trans (by norm_num) (sub_le_sub_left k2 1)))) W0
end MS

lemma hp_forms {a c h H p : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (hc : 0 ≤ c)
    (e : c + 2 * Real.log 2 ≤ a * h)
    (hH : H = h + 1 ∧ p = a / (h + 1) ∨ H = 2 * h ∧ p = a / 2) :
    0 < H ∧ 0 < p ∧ p ≤ 1 ∧ p * H ≤ H * a - c - 2 * Real.log 2 := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : 0 < h := pos_of_mul_pos_left (b := a) (by rw [mul_comm]; linarith) a0.le
  rcases hH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨by linarith, by positivity, div_le_one_of_le₀ (by linarith) (by linarith), ?_⟩
    rw [div_mul_cancel₀ _ (by linarith)]; linarith
  · exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma card_half {l : ℝ} (hS : (Fintype.card S : ℝ) ≤ 2 ^ (l + 1)) :
    ∑ _s : S, (2 : ℝ) ^ (-(l + 2)) ≤ 1 / 2 := by
  rw [sum_const, card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans (le_of_eq ?_)
  rw [← Real.rpow_add (by norm_num), show l + 1 + -(l + 2) = -1 by ring, Real.rpow_neg_one]; norm_num

namespace Scheme
variable (sc : Scheme X Y M R0 R SK PK S)

theorem redraw_floor : sc.ScaleFloor sc.verPay 1 := by
  intro Q0 qS v q t0 Rr l δ hb hv hq hS ht hQ d0 d1 hR
  let ms : MS X Y M R0 R SK PK S := ⟨sc, fun r f m s g => (sc.Ver (sc.pk r f) m s).run g = true,
    fun r f m s g => ((sc.Ver (sc.pk r f) m s).calls g).toFinset,
    fun r f g H => by
      have : sc.pk r g = sc.pk r f := congrArg Prod.snd (congrArg Prod.fst (sc.gen_hist r _ f g H))
      simp only [this],
    fun r f m s g g' h => by simp only [(sc.Ver _ m s).congr h, and_self], fun _ _ _ _ _ => Subset.refl _⟩
  have ea : ms.alpha = sc.alpha := rfl
  have a1 := sc.alpha_le_one
  have a0 : 0 < sc.alpha := by linarith
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have v0 : (0 : ℝ) < v := by exact_mod_cast hv
  have q0 : (0 : ℝ) < q := by exact_mod_cast (by omega)
  have e1 : ms.s1 ≤ sc.alpha * v := by
    simp only [alpha, EW, ← Law.E_mul']
    exact Law.E_mono _ fun r => Law.E_mono _ fun f => Law.E_mono _ fun ρ => mul_le_mul_of_nonneg_left
      (by exact_mod_cast (card_le_card sdiff_subset).trans (sc.V_card hb r f ρ f)) (ind_nonneg _)
  have P := ms.pot_base t0 (fun _ _ _ _ => (2 : ℝ) ^ (-(l + 2))) (fun _ _ _ _ => by positivity)
    (fun _ _ _ _ _ => by positivity) (fun _ _ _ _ _ _ _ => rfl)
    (fun _ _ => by simpa only [Law.E_const] using card_half hS) (a := (l + 1) * Real.log 2) (b := 0)
    fun _ _ _ _ => by rw [Real.log_rpow (by norm_num)]; linarith
  have R1 : 2 * q * v / δ ≤ Rr := hR ▸ Nat.le_ceil _
  have hR1 : 1 ≤ Rr := hR ▸ Nat.ceil_pos.2 (by positivity)
  obtain ⟨ζ, z0, z1, z2⟩ := ms.coreS (T := 0) (W := 1) (nr := True) (w := 0.38 * 1) (δ := δ) hb hv hq
    (fun r f m s g l _ h2 hm => ⟨.out m s, trivial, fun _ => trivial, fun f2 tab h3 => by
      simp only [winLateR, if_neg hm]
      exact (ind_pos (((sc.Ver _ m s).congr fun x hx => h3 x (List.mem_toFinset.2 hx)).1.trans h2)).ge⟩)
    zero_le_one ht hQ hR1 (by
      rw [div_le_iff₀ d0] at R1
      have := mul_le_mul_of_nonneg_left (e1.trans (mul_le_of_le_one_left v0.le a1)) q0.le
      linarith) P (by norm_num)
  have w0 : ∀ j, 0 ≤ ms.phi (t0 * Rr ^ (j + 1)) - ms.phi (t0 * Rr ^ j) := fun j =>
    sub_nonneg.2 (ms.phi_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR1 (by omega))))
  refine ⟨ζ, fun j => ms.phi (t0 * Rr ^ (j + 1)) - ms.phi (t0 * Rr ^ j), fun j => ⟨z0 j, w0 j⟩,
    fun J => ⟨(z1 J).trans (le_of_eq (by rw [ea]; ring)), ?_⟩, fun j n γ γ2 θ h hn hγ γ0 θ0 hh H p hH hM => ?_⟩
  · rw [sum_range_sub fun j => ms.phi (t0 * Rr ^ j)]
    linarith [(ms.phi_bd (t0 * Rr ^ J)).2, (ms.phi_bd (t0 * Rr ^ 0)).1]
  have c1 : 0 ≤ Real.log (1 + 1 / θ) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have := z0 j
  have := w0 j
  obtain ⟨b1, b2, b3, b4⟩ := hp_forms (sub_pos.2 d1) (by linarith) (by positivity) hh hH
  have := z2 j n γ γ2 θ _ H p hn hγ γ0 θ0 (add_le_add_right (by
    rw [mul_comm θ]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + θ by linarith)])
      (w0 j)) _) b1 b2 b3 b4 hM
  rwa [Nat.cast_zero] at this

lemma best_of_scale {pay : PK → M → S → (X → Y) → ℝ} {av : ℝ}
    (F : sc.ScaleFloor pay av) : sc.BestScaleFloor pay av := by
  intro Q0 qS v q t0 r J l δ γ γ2 s h hb hv hq hl hS ht hQ d0 d1 hr hJ hγ γ0 hs hh
  obtain ⟨ζ, w, z0, z1, z2⟩ := F Q0 qS v q t0 r l δ hb hv hq hS ht hQ d0 d1 hr
  have a0 : 0 < sc.alpha := by linarith
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have v0 : (0 : ℝ) < v := by exact_mod_cast hv
  have J0 : (0 : ℝ) < J := by exact_mod_cast hJ
  have s0 : 0 < s := by rw [hs]; positivity
  set θ := s / (sc.alpha * v) with hθ
  have θ0 : 0 < θ := by positivity
  have el : Real.log (Real.exp 1 + Real.exp 1 * sc.alpha * v / s) = 1 + Real.log (1 + 1 / θ) := by
    rw [show Real.exp 1 + Real.exp 1 * sc.alpha * v / s = Real.exp 1 * (1 + 1 / θ) by
      rw [hθ]; field_simp, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have c1 : 0 ≤ Real.log (1 + 1 / θ) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  obtain ⟨j, hj, hjc⟩ := exists_le_of_sum_le (s := range J) (nonempty_range_iff.2 (by omega))
    (f := fun j => (ζ j + 2) / γ2 * Real.log (1 + 1 / θ) + θ * w j)
    (g := fun _ => s / J * (1 + Real.log (1 + 1 / θ))) (by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← sum_div, sum_add_distrib, sum_const, sum_const,
        card_range, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ J0.ne']
      have e1 : (∑ i ∈ range J, ζ i + J * 2) / γ2 ≤ s := by
        rw [hs]; exact div_le_div_of_nonneg_right (by linarith [(z1 J).1]) γ0.le
      have e2 := mul_le_mul_of_nonneg_right e1 c1
      have e3 := mul_le_mul_of_nonneg_left (z1 J).2 θ0.le
      rw [hθ, div_mul_cancel₀ _ (by positivity)] at e3
      linarith)
  exact ⟨j, mem_range.1 hj, fun n hn => z2 j n γ γ2 θ h hn hγ γ0 θ0 (by rw [el] at hh; linarith)⟩

theorem redraw_floor_best : sc.BestScaleFloor sc.verPay 1 := sc.best_of_scale sc.redraw_floor

theorem redraw_floor_form : sc.FixedScaleFloor sc.verPay 1 := by
  intro Q0 qS v q t0 Rr l δ γ l' hb hdq hv hq hS ht hQ d0 d1 g2 hl' hR
  obtain ⟨ms, rfl, f1, -, f3, -, f5, f6⟩ := sc.det_mark hb hdq (show 0 < γ by linarith) v
  have ea : ms.alpha = ms.toScheme.alpha := le_antisymm f3 (f5 le_rfl)
  have a1 := ms.alpha_le_one
  have a0 : 0 < ms.toScheme.alpha := by linarith
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have v1 : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega)
  have P := ms.pot_base t0 (fun r m s f => (2 : ℝ) ^ (-(l + 2)) / 2 * (ind (ms.Am r f m s f) *
      ((2 : ℝ) ^ (γ - 1)) ^ (ms.Vm r f m s f \ ms.D r f []).card))
    (fun _ _ _ _ => mul_nonneg (by positivity) (mul_nonneg (ind_nonneg _) (by positivity)))
    (fun _ _ _ _ h => by rw [ind_pos h]; positivity) (fun r m s f g h1 h2 => by
      obtain ⟨-, -, c3, c4⟩ := ms.key_hist r [] h1
      have c5 : ms.D r g [] = ms.D r f [] := ms.D_hist r [] f g h1
      simp only [c3, c4, c5, ms.loc r f m s f g h2])
    (fun r m => le_trans (sum_le_sum fun s _ => by
      rw [Law.E_mul]
      exact (mul_le_mul_of_nonneg_left (f6 r m s) (by positivity)).trans (le_of_eq (by ring)))
      (card_half hS)) (a := (l + 2) * Real.log 2) (b := (γ - 1) * Real.log 2)
    fun r f ρ h => by
      rw [ind_pos (show ms.Am r f ρ.1 _ f from h), one_mul, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_rpow (by norm_num),
        Real.log_rpow (by norm_num), MS.V]
      linarith
  rw [show Real.log 2 + (l + 2) * Real.log 2 * ms.alpha = l' by rw [hl', ea]; ring] at P
  have gl : 0 < (γ - 1) * Real.log 2 := mul_pos (by linarith) l2
  have e1 : ms.s1 ≤ l' / ((γ - 1) * Real.log 2) := by rw [le_div_iff₀ gl]; linarith [P.nonneg]
  have s10 : 0 ≤ ms.s1 := (ms.phi_bd 0).1.trans (ms.phi_bd 0).2
  have R1 : 2 * q * max 1 (l' / ((γ - 1) * Real.log 2)) / δ ≤ Rr := hR ▸ Nat.le_ceil _
  rw [div_le_iff₀ d0] at R1
  have m1 := le_max_left 1 (l' / ((γ - 1) * Real.log 2))
  have R2 : (2 : ℝ) ≤ Rr := by
    have : (Rr : ℝ) * δ ≤ Rr := mul_le_of_le_one_right (by positivity) (by linarith)
    nlinarith
  set G := (2 : ℝ) ^ γ
  have G0 : 0 < G := by positivity
  set n := ⌊8 * v * G⌋₊ + 1 with hn
  have n1 : (n : ℝ) ≤ 8 * v * G + 1 := by
    rw [hn]; push_cast; linarith [Nat.floor_le (show 0 ≤ 8 * v * G by positivity)]
  have n2 : v * G / n ≤ 1 / 8 := by
    have := Nat.lt_floor_add_one (8 * v * G)
    rw [div_le_iff₀ (by positivity), hn]; push_cast; linarith
  have hR1 : 1 ≤ Rr := by exact_mod_cast (show (1 : ℝ) ≤ Rr by linarith)
  obtain ⟨ζ, z0, z1, z2⟩ := ms.coreS (w := 0.3 * 1) (δ := δ) hb hv hq (f1 n (by omega))
    (by linarith) ht hQ hR1 (by
      have := mul_le_mul_of_nonneg_left (e1.trans (le_max_right 1 _)) (show (0 : ℝ) ≤ 2 * q by positivity)
      linarith) P (by linarith)
  have w0 : ∀ j, 0 ≤ ms.phi (t0 * Rr ^ (j + 1)) - ms.phi (t0 * Rr ^ j) := fun j =>
    sub_nonneg.2 (ms.phi_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hR1 (by omega))))
  refine ⟨ζ, fun j => ms.phi (t0 * Rr ^ (j + 1)) - ms.phi (t0 * Rr ^ j), fun j => ⟨z0 j, w0 j⟩,
    fun J => ?_, fun j N γ1 γ2 h hn hγ γ0 hh H p hH hM => ?_⟩
  · rw [sum_add_distrib, ← mul_sum, sum_range_sub fun j => ms.phi (t0 * Rr ^ j)]
    have := mul_le_mul_of_nonneg_left (show ms.phi (t0 * Rr ^ J) - ms.phi (t0 * Rr ^ 0) ≤ ms.s1 by
      linarith [(ms.phi_bd (t0 * Rr ^ J)).2, (ms.phi_bd (t0 * Rr ^ 0)).1]) gl.le
    linarith [z1 J]
  have := z0 j
  have := w0 j
  obtain ⟨b1, b2, b3, b4⟩ := hp_forms (c := ((ζ j + 2) / γ2 + (ms.phi (t0 * Rr ^ (j + 1))
    - ms.phi (t0 * Rr ^ j))) * Real.log 2) (sub_pos.2 d1) (by linarith) (by positivity) (le_trans (le_of_eq (by ring)) hh) hH
  obtain ⟨A, T', c1, c2⟩ := z2 j N γ1 γ2 1 _ H p hn hγ γ0 one_pos (le_of_eq (by
    rw [div_one, one_add_one_eq_two]; ring)) b1 b2 b3 (ea ▸ b4) hM
  refine ⟨A, T', c1.trans ?_, c2⟩
  have := mul_le_mul_of_nonneg_left n1 (show (0 : ℝ) ≤ v by positivity)
  push_cast; linarith

omit [Fintype X] [Fintype Y] in
lemma map_spec {α β : Type} (g : α → β) : ∀ t : Q X Y α, (∀ f, (t.map g).run f = g (t.run f)) ∧
    (∀ f, (t.map g).calls f = t.calls f) ∧ ∀ n, (t.map g).Depth n ↔ t.Depth n
  | .ret _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩
  | .ask x k => ⟨fun f => (map_spec g (k (f x))).1 f,
      fun f => congrArg (List.cons x) ((map_spec g (k (f x))).2.1 f),
      fun n => and_congr_right fun _ => forall_congr' fun y => (map_spec g (k y)).2.2 _⟩

omit [Fintype S] in
lemma late_ver (V : PK → M → S → Q X Y Bool) (pay ms) : ∀ (t : LateR X Y M S) f tab,
    ({ sc with Ver := V } : Scheme X Y M R0 R SK PK S).winLateR pay ms t f tab = sc.winLateR pay ms t f tab
  | .giveup, _, _ => rfl
  | .out _ _, _, _ => rfl
  | .query x k, f, tab => late_ver V pay ms (k (f x)) f tab
  | .sample _ k, _, _ => by simp only [winLateR, late_ver V pay ms (k _)]
  | .rewind _ _ k, _, _ => by simp only [winLateR, late_ver V pay ms (k _)]
  | @LateR.coin _ _ _ _ _ _ _ k, _, _ => by simp only [winLateR, late_ver V pay ms (k _)]

omit [Fintype S] in
lemma early_ver (V : PK → M → S → Q X Y Bool) (pay sk f) : ∀ (t : EarlyR X Y M S) ms,
    ({ sc with Ver := V } : Scheme X Y M R0 R SK PK S).winEarlyR pay sk f t ms = sc.winEarlyR pay sk f t ms
  | .late a, ms => sc.late_ver V pay ms a f []
  | .query x k, ms => early_ver V pay sk f (k (f x)) ms
  | .sign _ k, _ => by simp only [winEarlyR, early_ver V pay sk f (k _)]
  | @EarlyR.coin _ _ _ _ _ _ _ k, _ => by simp only [winEarlyR, early_ver V pay sk f (k _)]

theorem redraw_floor_coins : sc.CoinScaleFloors := by
  intro C _ lawC VerC av a0 sc' pay
  obtain ⟨t1, t2⟩ := sc'.coinTransfer pay av a0 (fun _ _ _ _ => Law.E_nonneg _ fun _ => ind_nonneg _)
    (fun _ _ _ _ => Law.E_le _ fun _ => ind_le_one _) fun k m s f => by
      simp only [sc', thresh, (map_spec _ _).1, decide_eq_true_eq]; rfl
  have tr : ∀ {n v q d γ a h e w nr}, sc'.Assembled sc'.verPay n v q d γ a h e (w * 1) nr →
      sc'.Assembled pay n v q d γ a h e (w * av) nr := fun H H' p h1 h2 => by
    have := t2 _ _ _ _ (H H' p h1 h2)
    convert this using 1; ring
  have F : sc'.ScaleFloor pay av := fun Q0 qS v q g0 r l δ h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
    obtain ⟨ζ, w, z0, z1, z2⟩ := sc'.redraw_floor Q0 qS v q g0 r l δ h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨ζ, w, z0, z1, fun j n γ γ2 θ h b1 b2 b3 b4 b5 => tr (z2 j n γ γ2 θ h b1 b2 b3 b4 b5)⟩
  refine ⟨fun k m s => (map_spec _ _).2, fun A => by
      simp only [sc', thresh, advR, early_ver]; rfl, t1, F, sc'.best_of_scale F,
    fun Q0 qS v q g0 r l δ γ0 l' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => ?_⟩
  obtain ⟨ζ, w, z0, z1, z2⟩ :=
    sc'.redraw_floor_form Q0 qS v q g0 r l δ γ0 l' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact ⟨ζ, w, z0, z1, fun j n γ γ2 h b1 b2 b3 b4 => tr (z2 j n γ γ2 h b1 b2 b3 b4)⟩
end Scheme
end PlainSigFloors
#print axioms PlainSigFloors.Scheme.redraw_floor
#print axioms PlainSigFloors.Scheme.redraw_floor_form
#print axioms PlainSigFloors.Scheme.redraw_floor_best
#print axioms PlainSigFloors.Scheme.redraw_floor_coins
