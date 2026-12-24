import Vrf.Transparency.Quantum.Proof.Modes.Generation
import Vrf.Transparency.Quantum.Proof.Modes.Sealing
/-! # The values for Ascon's mode on an ideal permutation -/
noncomputable section
namespace Vrf.Transparency.Post
open Classical Common Vrf.Core Vrf.Qrom Fintype Function Seal
open Vrf.Symmetric (Via)
open scoped ENNReal
set_option exponentiation.threshold 600

theorem figure_of {r n μ : ℕ} {a b W W' x : ℝ} (h1 : |x| ≤ 1) (hr : 1 ≤ r) (hn : r * n ≤ 2 ^ 56) (w : 0 ≤ W) (w' : 0 ≤ W')
    (s : a = 2 ^ 128 ∧ μ = 2 ∧ (b = 2 ^ 128 ∨ b = 2 ^ 136) ∨ a = 2 ^ 136 ∧ μ = 3 ∧ b = 2 ^ 128) (hr' : r ≤ 4)
    (h : |x| ≤ keyedBound r μ n a b (2 ^ 320) W W') : |x| ≤ modeFigure r (max W W') := by
  have m := le_max_left W W'; have m' := le_max_right W W'
  generalize max W W' = T at m m' ⊢
  have T0 : 0 ≤ T := w.trans m
  unfold modeFigure
  by_cases big : 2 ^ 124 ≤ T
  · have : 1 ≤ √(16 * T / 2 ^ 128) := Real.one_le_sqrt.2 (by rw [le_div_iff₀ (by positivity)]; linarith)
    have : 0 ≤ (r ^ 2 * T / 2 ^ 128) ^ 3 + r ^ 2 * T / 2 ^ 184 + 1 / 2 ^ 60 := by positivity
    linarith
  have big := (not_le.1 big).le
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have r4 : (r : ℝ) ≤ 4 := by exact_mod_cast hr'
  have n' : (r * n : ℝ) ≤ 2 ^ 56 := by exact_mod_cast hn
  have e : max (μ / a) (2 / b) = 2 / 2 ^ 128 := by rcases s with ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  have hb : b ≤ 2 ^ 136 := by rcases s with ⟨-, -, rfl | rfl⟩ | ⟨-, -, rfl⟩ <;> norm_num
  have b0 : 0 ≤ b := by rcases s with ⟨-, -, rfl | rfl⟩ | ⟨-, -, rfl⟩ <;> norm_num
  have y1 : r * W' ≤ 2 ^ 126 := by nlinarith
  have y0 : 0 ≤ r * W' := by positivity
  simp only [keyedBound, e] at h
  have t1 : √(8 * W * (2 / 2 ^ 128)) ≤ √(16 * T / 2 ^ 128) := Real.sqrt_le_sqrt (by linarith)
  have t2 : 3 * (r * n + 1 : ℝ) * (2 / 2 ^ 128) ≤ 1 / 2 ^ 62 := by linarith
  have t3 : (r * n : ℝ) ^ 2 * (b / 2 ^ 320) ≤ 1 / 2 ^ 62 := le_trans (b := (2 ^ 56) ^ 2 * (2 ^ 136 / 2 ^ 320)) (by gcongr) (by norm_num)
  have t6 : (r * W') ^ 2 / 2 ^ 320 + r * W' / 2 ^ 320 ≤ 1 / 2 ^ 62 :=
    le_trans (b := (2 ^ 126) ^ 2 / 2 ^ 320 + 2 ^ 126 / 2 ^ 320) (by gcongr) (by norm_num)
  have z : W' ≤ r ^ 2 * T := by nlinarith
  have z' : r ^ 2 * W' ≤ r ^ 2 * T := by gcongr
  have z2 : r ^ 2 * T ≤ 2 ^ 128 := by nlinarith
  have u1 : 0 ≤ r ^ 2 * W' := by positivity
  generalize r ^ 2 * W' = u at *
  generalize r ^ 2 * T = v at *
  generalize r * W' = y at *
  have u0 : 0 ≤ v := w'.trans z
  rcases s with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
  · have t4 : W' * (u * (2 ^ 128 / 2 ^ 320)) ^ 2 ≤ (v / 2 ^ 128) ^ 3 := by
      exact le_trans (b := v * (v * (2 ^ 128 / 2 ^ 320)) ^ 2) (by gcongr) (le_of_eq (by ring))
    have t5 : (y * (2 ^ 128 / 2 ^ 320)) ^ 2 ≤ 1 / 2 ^ 62 := le_trans (b := (2 ^ 126 * (2 ^ 128 / 2 ^ 320)) ^ 2) (by gcongr) (by norm_num)
    linarith
  · have t4 : W' * (u * (2 ^ 136 / 2 ^ 320)) ^ 3 ≤ (v / 2 ^ 128) ^ 3 := by
      exact le_trans (b := 2 ^ 128 * (v * (2 ^ 136 / 2 ^ 320)) ^ 3) (by gcongr; linarith) (by
          rw [mul_pow, div_pow, div_pow]; nlinarith [pow_nonneg ‹0 ≤ v› 3])
    have t5 : (y * (2 ^ 136 / 2 ^ 320)) ^ 3 ≤ 1 / 2 ^ 62 := le_trans (b := (2 ^ 126 * (2 ^ 136 / 2 ^ 320)) ^ 3) (by gcongr) (by norm_num)
    linarith
theorem ideally_one {F : Type} [Fintype F] {f : Equiv.Perm F → ℝ} (h : ∀ P, |f P| ≤ 1) : |Ideal.ideally f| ≤ 1 := by
  have N : (0 : ℝ) < card (Equiv.Perm F) := by exact_mod_cast card_pos
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (1 / card (Equiv.Perm F) : ℝ) fun w _ => ?_).trans (le_of_eq ?_))
  · rw [abs_div, abs_of_pos N]; gcongr; exact h w
  · simp
theorem pr_sub {Q : Type} {A : Q → Type} (E : Env Q A) (p p') : |E.Pr p - E.Pr p'| ≤ 1 :=
  abs_le.2 ⟨by linarith [E.pr_nonneg p, E.pr_le_one p'], by linarith [E.pr_nonneg p', E.pr_le_one p]⟩
theorem valued {K F : Type} [AddCommGroup K] [AddCommGroup F] [Fintype K] [Fintype F] {inn out f g : K →+ F} {r q d h q' d' h' n : ℕ} {x}
    (fg : f = inn ∧ g = out ∨ f = out ∧ g = inn) (hr : 1 ≤ r) (hr' : r ≤ 4) (h1 : |x| ≤ 1)
    (H : ∀ μ, |x| ≤ keyedBound r μ n (Nat.card f.range) (Nat.card g.range) (card F) (work q (max d (n + 1 : ℕ)) h) (work q' d' (h' + 1 : ℕ))) :
    Valued inn out f g r q d h q' d' h' n x := by
  refine ⟨fun μ _ => H μ, fun s hn => ?_⟩
  have c {κ} (s : Ideal.Sized κ inn out) : (Nat.card inn.range : ℝ) = 2 ^ κ ∧ (Nat.card out.range : ℝ) = 2 ^ 128 ∧ (card F : ℝ) = 2 ^ 320 := by
    rw [← Nat.card_congr (AddMonoidHom.ofInjective s.inj).toEquiv, Nat.card_eq_fintype_card, s.key, s.image, s.block]
    exact ⟨by push_cast; rfl, by norm_num, by norm_num⟩
  rcases s with s | s <;> obtain ⟨a, b, e⟩ := c s <;> rcases fg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [a, b, e] at H
  iterate 2 exact figure_of h1 hr hn (sq_nonneg _) (sq_nonneg _) (.inl ⟨rfl, rfl, .inl rfl⟩) hr' (H 2)
  · exact figure_of h1 hr hn (sq_nonneg _) (sq_nonneg _) (.inr ⟨rfl, rfl, rfl⟩) hr' (H 3)
  · exact figure_of h1 hr hn (sq_nonneg _) (sq_nonneg _) (.inl ⟨rfl, rfl, .inr rfl⟩) hr' (H 2)

section
variable {K F : Type} [Field F] [AddCommGroup K] [Fintype F] [Fintype K]
theorem affine (a : Fˣ × F) : (unif F).map (fun u => a.1 * u + a.2) = unif F := ext_mean fun φ => by
  rw [mean_map]; exact mean_unif_equiv ((Units.mulLeft a.1).trans (.addRight a.2)) φ
variable {X S : Type} [Fintype S] [Nonempty S] (inn out : K →+ F)
theorem alt_laws (E : K → Equiv.Perm F) {j : ℕ} {b} (hj : j.bodd = b) (g) : let L := Alternating.labelling (S := S) E
    (∀ φ, mean (fixed g (L.keygen j)) φ = mean (unif K) fun k => mean (unif S) fun s => let h : F := g (.inl (b, s))
      φ (k, ⟨b, s, E k h, h, (g (.inr ((b, s), E k h))).1, (g (.inr ((b, s), E k h))).2⟩)) ∧
    ∀ φ, mean (fixed g (L.fake j)) φ = mean (unif S) fun s => mean (unif F) fun c =>
      φ ⟨b, s, c, g (.inl (b, s)), (g (.inr ((b, s), c))).1, (g (.inr ((b, s), c))).2⟩ := by
  subst hj
  constructor <;> exact fun φ => (mean_bind ..).trans (mean_congr _ fun k _ => (mean_bind ..).trans (mean_congr _ fun s _ => mean_pure ..))
def evenShape {G U : Type} {R : G → Type} {L : Equiv.Perm F → Labelling R U F K (Alternating.Pub S F)} {j νX g} (h : S → F) (a : S → F → Fˣ × F)
    (ρ : Fˣ × F → U → F) (key : ∀ P φ, mean (fixed g ((L P).keygen j)) φ = mean (unif K) fun k => mean (unif S) fun s =>
      let c := Ideal.keyed inn out P k (h s); φ (k, ⟨false, s, c, h s, (a s c).1, (a s c).2⟩))
    (fake : ∀ P φ, mean (fixed g ((L P).fake j)) φ = mean (unif S) fun s => mean (unif F) fun c => φ ⟨false, s, c, h s, (a s c).1, (a s c).2⟩)
    (label : ∀ P k p u, p.odd = false → (L P).label k p u = Ideal.keyed inn out P k (ρ (p.α, p.β) u)) (next : ∀ P p l, (L P).next p l = unif F)
    (even : ∀ a (x : X), (νX x).map (ρ a) = unif F) : Shaped L j νX inn out S g where
  τ := .refl _
  flip := id
  pub s c := ⟨false, s, c, h s, (a s c).1, (a s c).2⟩
  ρ s c := ρ (a s c)
  v s _ := h s
  w _ c := c
  fit k s Q := Q (h s + inn k) + out k
  y k s Q := .subLeft (Q (h s + inn k) + out k)
  turns _ _ := rfl
  key P φ := by rw [key, mean_unif_prod]; rfl
  fake P φ := by rw [fake, mean_unif_prod]
  label P k s c u := label P k _ u rfl
  next := next
  even _ _ := even _
  shifts _ _ _ _ := rfl
  fits k s Q c := by simp only [shift, Equiv.trans_apply, Equiv.subRight_apply, Equiv.subLeft_apply]; abel
def oddShape {j : ℕ} (hj : j.bodd = true) (g) :
    Shaped (fun P => Alternating.labelling (S := S) (Ideal.keyed inn out P)) j (fun _ : X => unif F) (-out) (-inn) S g where
  τ := .inv _
  flip x := (!x.1, x.2)
  pub s c := ⟨true, s, c, g (.inl (true, s)), (g (.inr ((true, s), c))).1, (g (.inr ((true, s), c))).2⟩
  ρ s c u := (g (.inr ((true, s), c))).1 * u + (g (.inr ((true, s), c))).2
  v _ c := c
  w s _ := g (.inl (true, s))
  fit k s Q := Q.symm (g (.inl (true, s)) + inn k) + out k
  y k s Q := ((Equiv.addRight ((-out) k)).trans Q).trans ((Equiv.addRight ((-inn) k)).trans (.subRight (g (.inl (true, s)))))
  turns P x := by rcases x with ⟨_ | _, x⟩ <;> rfl
  key P φ := by rw [mean_unif_prod]; exact (alt_laws _ hj g).1 φ
  fake P φ := by rw [mean_unif_prod]; exact (alt_laws _ hj g).2 φ
  label P k s c u := by simp [Alternating.labelling, label, Ideal.keyed]
  next _ _ _ := rfl
  even _ _ _ := affine _
  shifts _ _ _ _ := rfl
  fits k s Q c := by
    simp only [shift, Equiv.symm_trans_apply, Equiv.subRight_symm_apply, Equiv.trans_apply, Equiv.coe_addRight, Equiv.subRight_apply,
      AddMonoidHom.neg_apply]
    rw [show ∀ a b y : F, a + b + (y + -b - a) = y from fun _ _ _ => by ring, Equiv.symm_apply_apply]; ring
omit [Fintype F] [Fintype K] in
theorem range_neg (f : K →+ F) : (-f).range = f.range := by
  ext x; exact ⟨fun ⟨k, e⟩ => ⟨-k, by simpa using e⟩, fun ⟨k, e⟩ => ⟨-k, by simpa using e⟩⟩
end

theorem modeAlternating : ModeAlternating := by
  intro X K S F Z V _ _ _ _ _ _ inn out E₀ j q d h q' d' h' n D hE b
  refine valued (by cases j.bodd <;> simp) le_rfl (by norm_num) (ideally_one fun _ => pr_sub ..) fun μ => ?_
  cases hj : j.bodd
  · exact generation D (Proof.whole_random _) hE (fun g => evenShape inn out (fun s => g (.inl (false, s)))
      (fun s c => g (.inr ((false, s), c))) (fun a u => a.1 * u + a.2) (fun P => (alt_laws _ hj g).1) (fun P => (alt_laws _ hj g).2)
      (fun P k p u e => if_neg (by simp [e])) (fun _ _ _ => rfl) fun a _ => affine a) b μ
  · simpa only [range_neg, if_true] using generation D (Proof.whole_random _) hE (oddShape inn out hj) b μ
theorem modeAnchored : ModeAnchored := by
  intro X K S F C Sd Pf Z V _ _ _ _ _ _ _ _ inn out E₀ j q d h q' d' h' n D hE b
  refine valued (.inl ⟨rfl, rfl⟩) le_rfl (by norm_num) (ideally_one fun _ => pr_sub ..) fun μ => ?_
  refine generation D (Proof.whole_random _) hE (fun g => evenShape inn out (fun s => g (.inl (.inl (false, s))))
    (fun s c => g (.inl (.inr ((false, s), c)))) (fun a => Sum.elim (fun u => a.1 * u + a.2) id) (fun P φ => ?_) (fun P φ => ?_)
    (fun P k p u _ => by cases u <;> rfl) (fun _ _ _ => rfl) fun a x => ?_) b μ
  iterate 2 exact (mean_bind ..).trans (mean_congr _ fun k _ => (mean_bind ..).trans (mean_congr _ fun s _ => mean_pure ..))
  cases x <;> simp only [PMF.map_comp]
  exacts [affine a, PMF.map_id _, PMF.map_id _]
theorem modeSealing : ModeSealing := by
  intro X K S F C Sd Pf Z V _ _ _ _ _ _ _ _ inn out E₀ q d h q' d' h' n D hE b
  have : Fintype (Anchored.Pk S F) := .ofEquiv (Bool × S × F) ⟨fun x => ⟨x.1, x.2.1, x.2.2⟩, fun x => (x.1, x.2, x.3), fun _ => rfl, fun _ => rfl⟩
  have : ∀ z, Fintype (Anchored.Ora.Ans S F C Pf Sd z) := fun z => by rcases z with (_ | _) | _ | _ <;> infer_instance
  refine valued (.inl ⟨rfl, rfl⟩) (by norm_num) le_rfl (ideally_one fun _ => pr_sub ..) fun μ => ?_
  refine sealing_le inn out (fun z => .inr (.inl z)) (fun | .inr (.inl _), v => v | _, _ => 0)
    (fun | .inl (.inl x) => .inl x | .inl (.inr x) => .inr (.inl x) | .inr x => .inr (.inr x))
    (fun | .inl (.inl _), v => v | .inl (.inr _), v => v | .inr _, v => v) D (o := (· matches .inr (.inl _)))
    (Proof.whole_beside (Proof.whole_random _) hE) (Via.assoc.congr fun x => ?_) (fun _ _ e => Sum.inl.inj (Sum.inr.inj e))
    (fun _ => ⟨rfl, PMF.map_id _⟩) (fun _ _ => rfl) (fun x => ?_) b μ
  · rcases x with (_ | _) | _ <;> rfl
  · rcases x with ((_ | _ | _) | _) | _ <;> exact le_rfl
theorem modeFigures : ModeFigures := by
  refine ⟨fun r hr W w h => ?_, fun r => ?_, ?_⟩
  · have r4 : (r : ℝ) ≤ 4 := by exact_mod_cast hr
    have a : √(16 * W / 2 ^ 128) ≤ 0.36 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have b : (r ^ 2 * W / 2 ^ 128) ^ 3 + r ^ 2 * W / 2 ^ 184 ≤ (4 ^ 2 * 2 ^ 121 / 2 ^ 128) ^ 3 + 4 ^ 2 * 2 ^ 121 / 2 ^ 184 := by gcongr
    have c : ((4 : ℝ) ^ 2 * 2 ^ 121 / 2 ^ 128) ^ 3 + 4 ^ 2 * 2 ^ 121 / 2 ^ 184 + 1 / 2 ^ 60 ≤ 0.1 := by norm_num
    unfold modeFigure; linarith
  · have : √(16 * 2 ^ 122 / 2 ^ 128 : ℝ) = 1 / 2 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    unfold modeFigure; rw [this, add_assoc, add_assoc]; exact lt_add_of_pos_right _ (by positivity)
  · rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
end Vrf.Transparency.Post
