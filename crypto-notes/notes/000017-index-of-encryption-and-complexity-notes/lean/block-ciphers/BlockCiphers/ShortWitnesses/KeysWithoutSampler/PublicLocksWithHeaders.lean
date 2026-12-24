import BlockCiphers.ShortWitnesses.KeysWithoutSampler.PadsWithHeaders
import BlockCiphers.ShortWitnesses.Summation.PublicPointSizeBounds
import Foundations.Circuit.Degree

/-! Builds secure locks of bounded size for a public point, with one level for each doubling of the degree
(`exists_pubH`). At each level a published header turns the key that the sides provide into a key of the
pseudorandom pad. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 2048
namespace Pke.Kdm
open Finset

namespace Pub
section
variable {lam s h d : ℕ} {δ ε : ℝ} {K : BinField h} {σ : Type} [Finite σ] {A : Str}
  {Ω' : Type} [Finite Ω'] [Nonempty Ω']

/-- Attaches the header to the string. -/
def head {T H A : Type} (hd : H) (m : T × A) : (T × H) × A := ((m.1, hd), m.2)

/-- Adds one level, with header key s + dk ω. -/
noncomputable def succH (P : Pub lam K σ (.of (Key lam))) (φ : K →+ F2) (κ : F2 → K → K)
    (pad : Key lam → (Call lam → P.T × Key lam) × A) (dk : Ω' → Key lam) : Pub lam K σ A where
  T := .of (((Call lam → F2) × (Call lam → P.T × Key lam)) × Key lam)
  X := (P.succ φ κ pad).X
  Q := (P.succ φ κ pad).Q
  Ξ := Ω' × (Call lam → F2) × (Call lam → F2) × (Call lam → P.Ξ × P.T × Key lam)
  op p := (P.succ φ κ fun k => pad (k + p.1.2)).op (p.1.1, p.2)
  W := (P.succ φ κ pad).W
  Ω := Ω' × (Call lam → F2) × (Call lam → F2) × (Call lam → P.Ω)
  make ω b Φ e Y := head (key ω.2.2.1 + dk ω.1)
    ((P.succ φ κ fun k => pad (k + (key ω.2.2.1 + dk ω.1))).make ω.2 b Φ e Y)
  wOf ω := (P.succ φ κ pad).wOf ω.2
  bOf ω := (P.succ φ κ pad).bOf ω.2
  pts := (P.succ φ κ pad).pts
  one := (P.succ φ κ pad).one
  bOf_wOf ω := (P.succ φ κ pad).bOf_wOf ω.2
  wOf_affine ω := (P.succ φ κ pad).wOf_affine ω.2
  pts_affine := (P.succ φ κ pad).pts_affine

variable {φ : K →+ F2} {P : Pub lam K σ (.of (Key lam))} {κ : F2 → K → K} (pad : Key lam → (Call lam → P.T × Key lam) × A)
  (dk : Ω' → Key lam) {Φ : (σ → K) → K} {y : σ → K} {w : (Call lam → σ → K) × (Call lam → P.W)}

theorem pseudorandom_wrapH (hpad : Pseudorandom s ε fun ω => pad (dk ω)) {C : Type} [Finite C] [Nonempty C]
    (c : Call lam → F2 → C → P.T × Key lam) (τ : Fin lam → Fin lam) (hτ : ∀ j a b, c (j, τ j) a = c (j, τ j) b) :
    Pseudorandom s ε fun p : ((Call lam → F2) × C) × Ω' =>
      (key p.1.1 + dk p.2, (fun t => c t (p.1.1 t) p.1.2, 0) + pad (dk p.2)) := by
  let emb (k : Key lam) : Call lam → F2 := fun t => if t.2 = τ t.1 then k t.1 else 0
  have resample : (law fun q : ((Call lam → F2) × C) × Key lam => (q.1.1 + emb q.2, q.1.2)) = unif _ :=
    law_fst_of_bijective (e := fun q : ((Call lam → F2) × C) × Key lam => ((q.1.1 + emb q.2, q.1.2), q.2))
      (Function.Involutive.bijective fun q => by simp only [add_assoc, LinearBits.add_self, add_zero])
  have := Pseudorandom.mix fun p : (Call lam → F2) × C =>
    (headed hpad).const_add (key p.1, (fun t => c t (p.1 t) p.2, 0))
  rw [Pseudorandom, ← law_comp (law_pair_unif resample fun _ => law_id (Ω := Ω')),
    ← law_equiv (Equiv.prodAssoc _ _ _).symm]
  refine (Indist.of_eq (law_congr fun q => ?_)).trans this |>.mono le_rfl (zero_add _).le
  refine Prod.ext ?_ (congrArg (· + pad (dk q.2.2)) ?_)
  · change key (q.1.1 + emb q.2.1) + dk q.2.2 = key q.1.1 + (q.2.1 + dk q.2.2)
    rw [← add_assoc]
    congr 1
    funext j
    simp [key, emb, sum_add_distrib]
  · refine Prod.ext (funext fun ⟨j, j'⟩ => ?_) rfl
    by_cases e : j' = τ j
    · subst e; exact congrFun (hτ _ _ _) _
    · simp [emb, e]

variable (S : ∀ t s, P.Sim fun _ q =>
  half κ s Φ (base s (w.1 t) y) (P.pts (y + base s (w.1 t) y, w.2 t) q))

noncomputable def idealH (good : Call lam → F2 → F2 → Prop) [∀ t r s, Decidable (good t r s)]
    (Y : Call lam × Option P.X.X → F2 → Key lam)
    (ξ : Ω' × (Call lam → F2) × (Call lam → F2) × (Call lam → P.Ξ × P.T × Key lam)) :
    (((Call lam → F2) × (Call lam → P.T × Key lam)) × Key lam) × A :=
  head (key ξ.2.2.1 + dk ξ.1) (ideal (fun k => pad (k + (key ξ.2.2.1 + dk ξ.1))) S good Y ξ.2)

variable (φ) in
noncomputable def succSimH : (P.succH φ κ pad dk).Sim fun _ q => Φ ((P.succH φ κ pad dk).pts (y, w) q) where
  wit ξ := (succSim φ (fun k => pad (k + (key ξ.2.2.1 + dk ξ.1))) S).wit ξ.2
  sim ξ G := ((succSim φ (fun k => pad (k + (key ξ.2.2.1 + dk ξ.1))) S).sim ξ.2 G, key ξ.2.2.1 + dk ξ.1)
  mask ξ := (succSim φ (fun k => pad (k + (key ξ.2.2.1 + dk ξ.1))) S).mask ξ.2
  shift ξ := .prodMk ((succSim φ (fun k => pad (k + (key ξ.2.2.1 + dk ξ.1))) S).shift ξ.2) (.const _)
  opens ξ Y := (succSim φ (fun k => pad (k + (key ξ.2.2.1 + dk ξ.1))) S).opens ξ.2 Y

theorem run_succSimH (Y : (P.succH φ κ pad dk).X.Mat lam) :
    (succSimH φ pad dk S).run Y = idealH pad dk S (fun t r s => side κ φ Φ y (w.1 t) r = s) Y :=
  funext fun ξ => congrArg (head (key ξ.2.2.1 + dk ξ.1))
    (congrFun (run_succSim (φ := φ) (fun k => pad (k + (key ξ.2.2.1 + dk ξ.1))) S Y) ξ.2)

theorem pseudorandom_idealH (hpad : Pseudorandom s ε fun ω => pad (dk ω)) (small : (lam : ℝ) / 2 ^ lam ≤ ε)
    (Y : Call lam × Option P.X.X → F2 → Key lam) :
    Pseudorandom s (2 * ε) (idealH pad dk S (fun t r _ => side κ φ Φ y (w.1 t) r = 0) Y) := by
  let o (r : Call lam → F2) (j : Fin lam) : Fin lam → F2 := fun j' => side κ φ Φ y (w.1 (j, j')) (r (j, j'))
  have rare : ((unif _).pr fun r => ∃ j, o r j = 0) ≤ ε := by
    have row (j : Fin lam) : (law fun r => o r j) = unif _ :=
      (law_comp (law_restrict (Prod.mk_right_injective j)) _).trans (law_pi_unif fun j' => law_add_right _)
    exact (Law.pr_exists_le_card_mul_const _ fun j => (pr_eq_of_unif (row j) 0).le).trans
      (by simpa [div_eq_mul_inv] using small)
  let e : (Call lam → F2) × ((Call lam → F2) × (Call lam → P.Ξ × P.T × Key lam)) × Ω' ≃
      Ω' × (Call lam → F2) × (Call lam → F2) × (Call lam → P.Ξ × P.T × Key lam) :=
    ⟨fun p => (p.2.2, p.1, p.2.1), fun p => (p.2.1, p.2.2, p.1), fun _ => rfl, fun _ => rfl⟩
  let e' : (Call lam → F2) × Key lam × (Call lam → P.T × Key lam) × A ≃
      (((Call lam → F2) × (Call lam → P.T × Key lam)) × Key lam) × A :=
    ⟨fun p => (((p.1, p.2.2.1), p.2.1), p.2.2.2), fun p => (p.1.1.1, p.1.2, p.1.1.2, p.2), fun _ => rfl, fun _ => rfl⟩
  rw [Pseudorandom, ← law_bijective e'.bijective, ← law_equiv e]
  refine two_mul ε ▸ Indist.law_prod_bad hpad.nonneg rare fun r hr => ?_
  choose τ hτ using fun j => Function.ne_iff.1 (not_exists.1 hr j)
  have := pseudorandom_wrapH pad dk hpad (fun t s (c : Call lam → P.Ξ × P.T × Key lam) =>
    (S t s).pick (side κ φ Φ y (w.1 t) (r t) = 0) (fun a => Y (t, some a)) (Y (t, none) 1) (c t)) τ
    fun j a b => funext fun c => (ite_eq_right (hτ j)).trans (ite_eq_right (hτ j)).symm
  convert Indist.map_shift this (f := fun p => (((r, p.2.1), p.1), p.2.2)) (by fun_prop) using 1
  refine law_congr fun p => ?_
  · have back : key p.1.1 + (key p.1.1 + dk p.2) = dk p.2 := LinearBits.add_add_cancel_left ..
    simp only [idealH, ideal, wrap, head, e, Equiv.coe_fn_mk, back]
    exact Prod.ext rfl (zero_add _).symm
  · rfl

theorem Secure.succH {pad : Key lam → (Call lam → P.T × Key lam) × A} {dk : Ω' → Key lam} (hP : P.Secure φ d s δ)
    (hκ : IsSplit κ d) (hpad : Pseudorandom s ε fun ω => pad (dk ω)) (small : (lam : ℝ) / 2 ^ lam ≤ ε) :
    (P.succH φ κ pad dk).Secure φ (2 * d) s (lam ^ 2 * δ + 2 * ε) := fun Φ hΦ y w => by
  choose S hS using fun t s => hP _ ((hκ σ Φ hΦ).1 s (base s (w.1 t) y)) (y + base s (w.1 t) y) (w.2 t)
  refine ⟨succSimH φ pad dk S, fun e Y => ?_⟩
  have replace (good : Call lam → F2 → F2 → Prop) [∀ t r s, Decidable (good t r s)]
      (iff : ∀ t r s, side κ φ Φ y (w.1 t) r = s * (1 + e + φ (Φ y)) ↔ good t r s) :
      (law fun ω => (P.succH φ κ pad dk).make ω ((P.succH φ κ pad dk).bOf ω y w) Φ e Y) ≈[s, lam ^ 2 * δ]
        law (idealH pad dk S good Y) := by
    refine Indist.law_prod fun ω => Indist.law_prod fun r => Indist.law_prod fun s => ?_
    have sh : IsShift fun c => head (key s + dk ω) (P.wrap (fun k => pad (k + (key s + dk ω))) r s c) := by
      unfold head wrap; fun_prop
    have := (Indist.pi fun t => (propext ((hκ.claim_iff φ hΦ y (w.1 t) (r t) e (s t)).trans (iff ..)) ▸
      hS t (s t) (r t + s t * (e + 1)) fun a => Y (t, some a)).pick (Y (t, none) 1)).map_shift sh
    exact this.mono le_rfl (by simp [sq])
  refine ⟨fun g => ?_, fun g => ?_⟩
  · have : 1 + e + φ (Φ y) = 1 := by rw [g, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    exact run_succSimH pad dk S Y ▸ (replace _ fun t r s => by rw [this, mul_one]).mono le_rfl (by linarith [hpad.nonneg])
  · have : 1 + e + φ (Φ y) = 0 := by rw [← F2.add_one_eq_of_ne g]; generalize φ _ = a; decide +revert
    exact (replace _ fun t r s => by rw [this, mul_zero]).trans (pseudorandom_idealH pad dk S hpad small Y)
end

variable {lam h t S N : ℕ} {K : BinField h} {σ : Type} [Finite σ] {A : Str} {P : Pub lam K σ (.of (Key lam))}
  {φ : K →+ F2} {κ : F2 → K → K} {pad : Key lam → (Call lam → P.T × Key lam) × A}
  {Ω' : Type} [Finite Ω'] [Nonempty Ω'] {dk : Ω' → Key lam}

abbrev SuccInH (P : Pub lam K σ (.of (Key lam))) : Type :=
  (((Call lam → F2) × (Call lam → P.T × Key lam)) × Key lam) × (Call lam × Option P.X.X → F2) ×
    (Call lam × K × Option (F2 × P.Q) → K)

theorem hasCirc_succH (b : Bound lam h N) (hP : P.Small S t) (hS : 1 ≤ S) (key_le : lam ≤ S) (ht : 1 ≤ t)
    (hpad : LocalCirc pad t) : HasCirc (P.succH φ κ pad dk).op (64 * N ^ 3 * S * (len A + 1) * t) := by
  have sides := (hasCirc_sides (φ := φ) (κ := κ) b).comp_proj (f := fun p : P.SuccInH => (p.1.1.1, p.2)) (by fun_prop)
  have found : HasCirc (fun p : P.SuccInH × (Call lam → F2) => key p.2 + p.1.1.2) _ :=
    ((hasCirc_key b).comp_proj (f := fun p : P.SuccInH × (Call lam → F2) => p.2) (by fun_prop)).add
      (IsProj.hasCirc (s := 0) (by fun_prop))
  have mask := hpad.hasCirc.comp found
  have opened : HasCirc (fun (p : (P.SuccInH × (Call lam → F2)) × (Call lam → P.T × Key lam) × A) c =>
      P.openCall κ (p.1.2 c, p.1.1.1.1.2 c + p.2.1 c, fun o => p.1.1.2.1 (c, o), fun q => p.1.1.2.2 (c, q))) _ :=
    HasCirc.pi_const fun c => (hasCirc_openCall b hP hS ht).comp ((IsProj.hasCirc (s := 0) (by fun_prop)).prodMk
      (((IsProj.hasCirc (s := 0) (by fun_prop)).add (IsProj.hasCirc (s := 0) (by fun_prop))).prodMk
        (IsProj.hasCirc (s := 0) (by fun_prop))))
  have flat : IsProj fun (v : Call lam → Option P.X.X → Key lam) (a : Call lam × Option P.X.X) => v a.1 a.2 := by
    fun_prop
  refine (sides.share (mask.share ((IsProj.id.snd.snd.hasCirc (s := 0)).prodMk (flat.comp_circ opened)))).mono ?_
  have one := one_le_two.trans b.two_le
  have calls := card_call b
  have strings := len_calls b hP key_le
  have call : len (P.T × Key lam) ≤ 2 * S := by have := hP.len_T; simp; omega
  have bound (i x : ℕ) (hi : i ≤ 3) (hx : x ≤ S * (len A + 1) * t) : N ^ i * x ≤ N ^ 3 * (S * (len A + 1) * t) := by
    gcongr
  have le : S ≤ S * t := Nat.le_mul_of_pos_right _ ht
  have le' : S * t ≤ S * (len A + 1) * t := by gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
  have le'' : len A * t ≤ S * (len A + 1) * t := by gcongr; exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hS)
  have keys : len (Key lam) ≤ S := by simpa using key_le
  rw [len_prod (α := Call lam → _)]
  calc _ ≤ N ^ 2 * (6 * N) + ((N ^ 2 * (2 * S) + len A) * t + (N ^ 2 + 0 + S) +
        (0 + N ^ 2 * (18 * N * (S * t) + (0 + (0 + 0 + 2 * S + 0))))) := by gcongr
    _ ≤ _ := by
      linarith [bound 3 1 le_rfl (by omega), bound 2 _ (by decide) le', bound 0 _ (by decide) le'',
        bound 2 1 (by decide) (by omega), bound 3 _ le_rfl le', bound 2 S (by decide) (by omega),
        bound 0 S (by decide) (by omega), Nat.zero_le (N ^ 3 * (S * (len A + 1) * t))]

theorem small_succH (b : Bound lam h N) (hP : P.Small S t) (hS : 1 ≤ S) (key_le : lam ≤ S) (ht : 1 ≤ t)
    (hpad : LocalCirc pad t) : (P.succH φ κ pad dk).Small (64 * N ^ 3 * S) t := by
  have old := small_succ (φ := φ) (κ := κ) b hP hS key_le ht hpad
  have le : S ≤ N ^ 3 * S := Nat.le_mul_of_pos_left _ (pow_pos (two_pos.trans_le b.two_le) _)
  refine ⟨?_, old.card_X.trans (by linarith), old.card_Q.trans (by linarith), hasCirc_succH b hP hS key_le ht hpad⟩
  have := old.len_T
  have keys : len (Key lam) ≤ S := by simpa using key_le
  change len ((P.succ φ κ pad).T × Key lam) ≤ _
  rw [len_prod]
  linarith

end Pub

theorem exists_pubH : ∃ c, ∀ {lam s M t h : ℕ} {ε : ℝ}, SecH lam s ε M t → 1 ≤ h → ∀ (K : BinField h) (φ : K →+ F2)
    (σ : Type) [Finite σ], ∀ i ≤ h, ∀ (A : Str) (S : ℕ), S = (lam * 2 ^ h) ^ (c * (i + 1)) → S + len A ≤ M →
      ∃ P : Pub lam K σ A, P.Small S t ∧ P.Secure φ (2 ^ i) s (S * ε) := by
  refine ⟨15, fun {lam s M t h ε} sec pos K φ σ _ i => ?_⟩
  have two := sec.two_le
  have nonneg := sec.nonneg
  have b := sec.bound pos
  have key_le : lam ≤ lam * 2 ^ h := Nat.le_mul_of_pos_right _ (by positivity)
  generalize lam * 2 ^ h = n at b key_le
  induction i with
  | zero => exact fun _ A S _ _ => ⟨.zero lam φ σ A, Pub.small_zero, Pub.secure_zero.mono (by positivity)⟩
  | succ i ih =>
    rintro hi A _ rfl fits
    obtain ⟨S, hS⟩ : ∃ S, S = n ^ (15 * (i + 1)) := ⟨_, rfl⟩
    have key : lam ≤ S := hS ▸ key_le.trans (Nat.le_self_pow (by omega) n)
    have step : 64 * (n ^ 3) ^ 3 * S ≤ n ^ (15 * (i + 1 + 1)) := by
      rw [mul_add 15, pow_add, ← hS, mul_comm S, ← pow_mul]
      exact Nat.mul_le_mul_right _ (le_pow_add 6 (by omega) le_rfl)
    have calls : (n ^ 3) ^ 2 * S ≤ (n ^ 3) ^ 3 * S := by have := one_le_two.trans b.two_le; gcongr; decide
    have le : S ≤ (n ^ 3) ^ 2 * S := Nat.le_mul_of_pos_left _ (pow_pos (two_pos.trans_le b.two_le) _)
    obtain ⟨P, small, secure⟩ := ih (by omega) (.of (Key lam)) S hS (by simp; linarith)
    obtain ⟨κ, hκ⟩ := exists_isSplit K (show i < h by omega)
    obtain ⟨Ω', _, _, dk, pad, random, circ⟩ := sec.pads (.of ((Pub.Call lam → P.T × Key lam) × A)) <| by
      have := Pub.len_calls b small key
      rw [len_prod]
      linarith
    refine ⟨P.succH φ κ pad dk, (Pub.small_succH b small (by omega) key sec.one_le circ).mono step step (by gcongr), ?_⟩
    rw [pow_succ' 2 i]
    refine (secure.succH hκ random sec.small).mono ?_
    have sq : lam ^ 2 * S ≤ (n ^ 3) ^ 2 * S := by have := b.key.le; gcongr
    have : lam ^ 2 * S + 2 ≤ n ^ (15 * (i + 1 + 1)) := by linarith
    calc _ = ((lam ^ 2 * S + 2 : ℕ) : ℝ) * ε := by push_cast; ring
      _ ≤ _ := by gcongr

end Pke.Kdm
