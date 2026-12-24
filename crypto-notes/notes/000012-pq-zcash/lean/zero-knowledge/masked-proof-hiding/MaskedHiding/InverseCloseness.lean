import MaskedHiding.InverseFreshValue
import MaskedHiding.KeyGraphEvents
open Finset Classical
noncomputable section
namespace MaskedHiding
open Reproofs Law
variable {B X Y Sn Λ An Rc Δ Pt Ans Rq Out : Type} [Fintype B] [Fintype X] [Fintype Y] [Nonempty Y]

def IClose (B : Type) [Fintype B] (cls : X → Sn) (Cd : X → Prop) (K0 K1 : (X → Y) × Λ → Law (Rc × (X → Y) × Λ)) (δ : ℝ) : Prop :=
  ∀ L (Q : Finset X) (T : ℕ) (F0 F1 : Rc × (X → Y) × Λ → Vec B → ℝ) (α β κ : ℝ) (Φ Ψ : (X → Y) → Vec B),
    Sm cls (Q.filter Cd) T → 0 ≤ α → 0 ≤ β → 0 ≤ κ → (∀ a, F0 a 0 = 0) → (∀ a, F1 a 0 = 0) →
    (∀ a u v, F0 a u - F1 a v ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2) →
    (∀ r L' Q' Φ Ψ, Q ⊆ Q' → Sm cls (Q'.filter Cd) (T + 1) →
      ((unif (X → Y)).E fun O => F0 (r, O, L') (Φ O)) - ((unif (X → Y)).E fun O => F1 (r, O, L') (Ψ O))
      ≤ Pot α β κ Q' Φ Ψ) →
    ((unif (X → Y)).E fun O => (K0 (O, L)).E fun a => F0 a (Φ O))
      - ((unif (X → Y)).E fun O => (K1 (O, L)).E fun a => F1 a (Ψ O))
      ≤ Pot α (β + T * δ) (κ + α * δ / 2) Q Φ Ψ

theorem IClose.bind {cls : X → Sn} {Cd : X → Prop} (ν : Law Δ) {K0 K1 : Δ → (X → Y) × Λ → Law (Rc × (X → Y) × Λ)} {ε : ℝ}
    (h : ∀ u, IClose B cls Cd (K0 u) (K1 u) ε) :
    IClose B cls Cd (fun s => ν.bind fun u => K0 u s) (fun s => ν.bind fun u => K1 u s) ε := by
  intro L Q T F0 F1 α β γ Φ Ψ hL hα hβ hκ z0 z1 hF hb
  simp only [E_bind]
  rw [E_comm _ ν, E_comm _ ν]
  exact E_sub_le _ fun u => h u L Q T F0 F1 α β γ Φ Ψ hL hα hβ hκ z0 z1 hF hb

theorem iA [Finite Sn] {cls : X → Sn} {num : ℕ → Sn} {n : ℕ} (D : Law Δ)
    (Wf : Λ → List An → X → Y → Λ × Option An) (ok : List An → Prop) (p : Δ → List An → X)
    (post : Δ → List An × Option An → Rc) (hnum : ∀ i < n, ∀ j < n, num i = num j → i = j)
    (hp : ∀ u as, cls (p u as) = num as.length) {i : ℕ} (hi : i < n) {δ : ℝ} {Cd : X → Prop}
    (hCd : ∀ u as, as.length = i → Cd (p u as))
    (h0 : 0 ≤ δ) (hm : ∀ O L x, (D.E fun u => if xi Wf ok (p u) n L i O = some x then 1 else 0) ≤ δ) :
    IClose B cls Cd (KG D Wf ok p post cls n fun _ => False) (KG D Wf ok p post cls n fun j => j = i) δ := by
  intro L Q T F0 F1 α β κ Φ Ψ hQ hα hβ hκ z0 z1 hF hb
  simp only [KG_one D Wf ok p post hnum hp]
  simp only [KG, E_bind, E_map, G1_none Wf ok _ (fr := fun _ => False) (fun _ => id), E_const]
  rw [E_comm _ D, E_comm _ D]
  have a := D.E_mono fun u => istep (res := fun O => (loop (FO Wf (p u) O) ok n L [], xi Wf ok (p u) n L i O,
      univ.filter fun z => ∃ j < n, xi Wf ok (p u) n L j O = some z)) (S := fun r => r.2.2)
    (fun O z hz => by
      refine E_le _ fun y => ?_
      have := loc Wf ok (p u) O (Function.update O z y) n n L [] fun j hj x hx =>
        Function.update_of_ne (fun k : x = z => hz (mem_filter.mpr ⟨mem_univ _, j, hj, k ▸ hx⟩)) _ _
      rw [if_neg]
      refine not_not.mpr (Prod.ext (this.2 (by simp)) (Prod.ext (this.1 i hi.le) (filter_congr fun x _ => ?_)))
      exact exists_congr fun j => and_congr_right fun hj => by simp only [xi, this.1 j hj.le])
    (fun r => r.2.1) (xi_up Wf ok (p u) hnum (hp u) L le_rfl)
    (fun O x e => mem_filter.mpr ⟨mem_univ _, i, hi, e⟩) Q
    (fun r O => F0 (post u r.1.2, O, r.1.1)) (fun r O => F1 (post u r.1.2, O, r.1.1))
    (fun _ _ => z0 _) (fun _ _ => z1 _) (fun _ _ => hF _) hα hβ hκ
    (fun O' Φ Ψ => hb (post u (loop (FO Wf (p u) O') ok n L []).2) (loop (FO Wf (p u) O') ok n L []).1 _ Φ Ψ
      subset_union_left fun c => by
        rw [filter_union, filter_union]
        refine (card_union_le _ _).trans (add_le_add (hQ c) (card_le_one.mpr fun x hx x' hx' => ?_))
        simp only [mem_filter, mem_univ, true_and] at hx hx'
        obtain ⟨⟨⟨j, hj, e⟩, -⟩, k⟩ := hx
        obtain ⟨⟨⟨j', hj', e'⟩, -⟩, k'⟩ := hx'
        obtain rfl := hnum j hj j' hj' (by rw [← rch_cls ok _ (hp u) e, ← rch_cls ok _ (hp u) e', k, k'])
        exact Option.some.inj (e.symm.trans e')) Φ Ψ
  rw [E_sub, E_add, E_const] at a
  refine a.trans ?_
  rw [E_comm]
  have b := (unif (X → Y)).E_mono (f := fun O => D.E fun u => (xi Wf ok (p u) n L i O).elim 0 fun z =>
        if z ∈ Q then ‖Φ O‖ ^ 2 + ‖Ψ O‖ ^ 2 else α * ((wt Φ O z + wt Ψ O z) / 2))
      (g := fun O => δ * (T * (‖Φ O‖ ^ 2 + ‖Ψ O‖ ^ 2) + α / 2 * (Wq Q Φ O + Wq Q Ψ O))) fun O => by
    have w1 := wt0 Φ O; have w2 := wt0 Ψ O
    have := mass_infl D (fun u => xi Wf ok (p u) n L i O) (m := δ)
      (fun x => by have := hm O L x; simp only [Pr]; convert this)
      (fun z => (if z ∈ (Q.filter Cd).filter fun x => cls x = num i then ‖Φ O‖ ^ 2 + ‖Ψ O‖ ^ 2 else 0)
        + α / 2 * ((if z ∈ Q then 0 else wt Φ O z) + if z ∈ Q then 0 else wt Ψ O z))
      fun x => by have := w1 x; have := w2 x; split_ifs <;> positivity
    refine le_trans (le_of_eq (E_congr _ fun u => ?_)) (this.trans (mul_le_mul_of_nonneg_left ?_ h0))
    · rcases e : xi Wf ok (p u) n L i O with _ | x
      · rfl
      · have cd : Cd x := by obtain ⟨-, -, l, a, rfl⟩ := rch_some _ _ _ e; exact hCd u l a
        by_cases c : x ∈ Q <;> simp [c, cd, rch_cls ok _ (hp u) e]; ring
    · rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity)) le_rfl
      exact_mod_cast hQ (num i)
  simp only [E_mul, E_add] at b
  unfold Pot Iq nn
  linarith

theorem Pot_mono {α β β' κ κ' : ℝ} (h1 : β ≤ β') (h2 : κ ≤ κ') (Q : Finset X) (Φ Ψ : (X → Y) → Vec B) :
    Pot α β κ Q Φ Ψ ≤ Pot α β' κ' Q Φ Ψ :=
  add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right h1 (add_nonneg (nn_nonneg _) (nn_nonneg _))))
    (mul_le_mul_of_nonneg_right h2 (add_nonneg (Iq0 _ _) (Iq0 _ _)))

theorem sq_split {a b c e : ℝ} (he : 0 < e) (hc : 0 ≤ c) (h : c ≤ a + b) :
    c ^ 2 / (e + 1) ≤ a ^ 2 / e + b ^ 2 := by
  have : c ^ 2 ≤ (a + b) ^ 2 := by gcongr
  rw [div_add' _ _ _ he.ne', div_le_div_iff₀ (by linarith) he]
  nlinarith [sq_nonneg (a - e * b)]

theorem wt_union {Ω : Type} (μ : Law Ω) (Qr : Qry B Pt Ans) (h : Pt → Ans) (h' : Ω → Pt → Ans) (ψ : Vec B) :
    (μ.E fun ω => Qr.wt h (h' ω) ψ)
      ≤ ∑ b, (∑ p ∈ (Qr.pts b).toFinset, μ.Pr fun ω => h' ω p ≠ h p) * ‖ψ b‖ ^ 2 := by
  simp only [Qry.wt, E_sum]
  refine sum_le_sum fun b _ => ?_
  simp only [Pr]
  rw [← E_sum, ← E_mul']
  refine E_mono _ fun ω => ?_
  have nn : ∀ p ∈ (Qr.pts b).toFinset, (0 : ℝ) ≤ @ite _ (h' ω p ≠ h p) (propDecidable _) 1 0 :=
    fun p _ => by split_ifs <;> norm_num
  split_ifs with c
  · obtain ⟨p, hp, e⟩ : ∃ p ∈ Qr.pts b, h' ω p ≠ h p := by
      by_contra z; exact c (Qr.loc _ _ _ fun x mx => by by_contra k; exact z ⟨x, mx, k⟩)
    have := single_le_sum nn (List.mem_toFinset.mpr hp)
    rw [if_pos e] at this
    exact le_mul_of_one_le_left (sq_nonneg _) this
  · exact mul_nonneg (sum_nonneg nn) (sq_nonneg _)

theorem Iq_query (rd : (X → Y) → Pt → Ans) (dep : Pt → Ans → Option X) {η e : ℝ} (η0 : 0 ≤ η) (he : 0 < e)
    (hrd : ∀ p, Sens (fun O => rd O p) (fun a => (dep p a).toFinset) η) (Qr : Qry B Pt Ans) (Q : Finset X) {ξ : ℝ}
    (ξ0 : 0 ≤ ξ) (hk : (univ.filter (· ∉ Q)).card * η ≤ ξ) (Φ : (X → Y) → Vec B) : Iq Q (fun O => Qr.U (rd O) (Φ O)) / (e + 1)
      ≤ Iq Q Φ / e + 4 * (Qr.s * (1 + ξ)) * nn Φ := by
  unfold Iq nn
  rw [← E_div, ← E_div, ← E_mul, ← E_add]
  refine E_mono _ fun O => ?_
  have k : ∑ z ∈ univ.filter (· ∉ Q), ((unif Y).E fun y => Qr.wt (rd O) (rd (Function.update O z y)) (Φ O))
      ≤ Qr.s * (1 + ξ) * ‖Φ O‖ ^ 2 := by
    refine (sum_le_sum fun z _ => wt_union _ Qr _ _ _).trans ?_
    rw [sum_comm, EuclideanSpace.norm_sq_eq, mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [← sum_mul, sum_comm]
    refine mul_le_mul_of_nonneg_right ((sum_le_card_nsmul _ _ (1 + ξ) fun p _ => ?_).trans ?_)
      (sq_nonneg _)
    · refine (sum_le_sum (g := fun z => (if z ∈ (dep p (rd O p)).toFinset then 1 else 0) + η) fun z _ => ?_).trans ?_
      · split_ifs with c
        · linarith [Pr_le_one (unif Y) fun y => rd (Function.update O z y) p ≠ rd O p]
        · rw [zero_add]; exact hrd p O z c
      · rw [sum_add_distrib]
        refine add_le_add ?_ (by simpa using hk)
        cases dep p (rd O p) <;> simp
        split_ifs <;> norm_num
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (List.toFinset_card_le _).trans (Qr.len b)
  unfold Wq
  rw [sum_div, sum_div]
  refine le_trans ?_ (add_le_add le_rfl (by linarith : 4 * ∑ z ∈ univ.filter (· ∉ Q), ((unif Y).E fun y =>
    Qr.wt (rd O) (rd (Function.update O z y)) (Φ O)) ≤ _))
  rw [mul_sum, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases zq : z ∈ Q
  · simp [zq]
  · simp only [zq, if_false, not_false_iff, if_true]
    unfold wt
    rw [← E_div, ← E_div, ← E_mul, ← E_add]
    refine E_mono _ fun y => ?_
    obtain ⟨w, -, e2, e3⟩ := Qr.diff (rd O) (rd (Function.update O z y)) (Φ O) (Φ (Function.update O z y))
    rw [← e2]; exact sq_split he (norm_nonneg _) e3

omit [Fintype X] [Fintype Y] [Nonempty Y] in
theorem late0 (T C : ℕ) (A : QAdv B Pt Ans Rq Rc Out) : ∀ d T' C' N t c, T < t ∨ C < c →
    A.Total d T' C' N → A.Early T C t c → A.Total d T' C' 0 := by
  induction A with
  | done o => intros; trivial
  | call x k ih => exact fun d T' C' N t c h ⟨C2, a1, a⟩ b => ⟨C2, a1, fun y => ih y d T' C2 N t (c + 1) (by omega) (a y) (b y)⟩
  | req q k ih => intro d T' C' N t c h _ b; have := b.1; have := b.2.1; omega
  | query Q k ih =>
    exact fun d T' C' N t c h ⟨d2, T2, a1, a2, a⟩ b => ⟨d2, T2, a1, a2, ih d2 T2 C' N (t + Q.s) c (by omega) a b⟩
  | meas n M hM k ih => exact fun d T' C' N t c h a b i => ih i d T' C' N t c h (a i) (b i)
end MaskedHiding
