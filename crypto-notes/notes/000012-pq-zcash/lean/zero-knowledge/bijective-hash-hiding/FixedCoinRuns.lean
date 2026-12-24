import Mathlib
/-! Against any deterministic adaptive verifier, a view whose coins are those that the
verifier picks has the same probability as in the run with those coins fixed in advance.
A verifier's "coin" is a challenge; the prover's coins are its randomness. -/
open Finset
namespace AdaptiveViews
variable {M C : Type}

/-- History, newest first. The prover (coins fixed) maps past verifier coins to its next
message; the verifier maps history and message to a coin. -/
def run (P : List C → M) (f : List (M × C) → M → C) : ℕ → List (M × C)
  | 0 => []
  | n + 1 =>
    let h := run P f n
    let m := P (h.map Prod.snd)
    (m, f h m) :: h

/-- The run with the coins given in advance. -/
def fixed (P : List C → M) : List C → List (M × C)
  | [] => []
  | c :: cs => (P cs, c) :: fixed P cs

/-- The coins of a view are those that f gives: no prover, no witness. -/
def Cons (f : List (M × C) → M → C) : List (M × C) → Prop
  | [] => True
  | (m, c) :: h => c = f h m ∧ Cons f h

theorem run_iff (P : List C → M) (f : List (M × C) → M → C) :
    ∀ v : List (M × C),
      run P f v.length = v ↔ Cons f v ∧ fixed P (v.map Prod.snd) = v
  | [] => by simp [run, fixed, Cons]
  | (m, c) :: h => by
    have ih := run_iff P f h
    simp only [List.length_cons, run, List.map_cons, fixed, Cons, List.cons.injEq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [h3] at h1 h2
      obtain ⟨a, b⟩ := ih.1 h3
      refine ⟨⟨?_, a⟩, ⟨h1, trivial⟩, b⟩
      rw [← h2, h1]
    · rintro ⟨⟨h1, a⟩, ⟨h2, -⟩, b⟩
      have h3 := ih.2 ⟨a, b⟩
      rw [h3]
      exact ⟨⟨h2, by rw [h2, h1]⟩, rfl⟩

theorem run_length (P : List C → M) (f : List (M × C) → M → C) :
    ∀ n, (run P f n).length = n
  | 0 => rfl
  | n + 1 => by simp [run, run_length P f n]

open Classical in
/-- WI for every f, view by view. Good is any set of views to which the two provers, fed the
view's coins, give the same weight; w0, w1 weight the prover coins. -/
theorem wi {R0 R1 : Type} [Fintype R0] [Fintype R1]
    (w0 : R0 → ℝ) (w1 : R1 → ℝ) (P0 : R0 → List C → M) (P1 : R1 → List C → M)
    (Good : List (M × C) → Prop)
    (fed : ∀ v, Good v →
      ∑ r ∈ univ.filter (fun r => fixed (P0 r) (v.map Prod.snd) = v), w0 r =
      ∑ r ∈ univ.filter (fun r => fixed (P1 r) (v.map Prod.snd) = v), w1 r)
    (f : List (M × C) → M → C) (n : ℕ) (v : List (M × C)) (hg : Good v) :
    ∑ r ∈ univ.filter (fun r => run (P0 r) f n = v), w0 r =
    ∑ r ∈ univ.filter (fun r => run (P1 r) f n = v), w1 r := by
  by_cases hl : v.length = n
  · subst hl
    by_cases hc : Cons f v
    · simp only [run_iff, hc, true_and]
      exact fed v hg
    · simp [run_iff, hc]
  · have e0 : ∀ r, ¬ run (P0 r) f n = v := fun r h => hl (by rw [← h, run_length])
    have e1 : ∀ r, ¬ run (P1 r) f n = v := fun r h => hl (by rw [← h, run_length])
    simp [e0, e1]

/-- A prover for a secret bit w, with mask bits r. It sends w + r.1, receives c, and sends r.1,
masked by r.2 if c is set. -/
def masked (w : Bool) (r : Bool × Bool) : List Bool → Bool
  | [] => xor w r.1
  | c :: _ => xor r.1 (c && r.2)

/-- Two rounds, with the first challenge set. -/
def FirstSet (v : List (Bool × Bool)) : Prop := ∃ m c m', v = [(m', c), (m, true)]

open Classical in
/-- The two secrets look alike to every verifier on views whose first challenge is set. -/
theorem masked_wi (f : List (Bool × Bool) → Bool → Bool) (v : List (Bool × Bool)) (hv : FirstSet v) :
    ∑ _r ∈ univ.filter (fun r => run (masked false r) f 2 = v), (1 / 4 : ℝ) =
    ∑ _r ∈ univ.filter (fun r => run (masked true r) f 2 = v), (1 / 4 : ℝ) := by
  convert wi (fun _ => 1 / 4) (fun _ => 1 / 4) (masked false) (masked true) FirstSet ?_ f 2 v hv
  rintro v ⟨m, c, m', rfl⟩
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  cases m <;> cases c <;> cases m' <;> simp [fixed, masked]

open Classical in
/-- Off that set a verifier whose challenge is the first message tells them apart: this view has
probability 1/2 for one secret and 0 for the other. -/
theorem masked_leak :
    ∑ _r ∈ univ.filter (fun r => run (masked false r) (fun _ m => m) 2 = [(false, false), (false, false)]), (1 / 4 : ℝ) = 1 / 2 ∧
    ∑ _r ∈ univ.filter (fun r => run (masked true r) (fun _ m => m) 2 = [(false, false), (false, false)]), (1 / 4 : ℝ) = 0 := by
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [run, masked]; norm_num
end AdaptiveViews
namespace CommitCollisions
open Classical in
/-- Collision count of Com(g; U) = phi(U, h(U)) (g absorbed in h), averaged over a pairwise
independent family, for phi regular onto Y: collision probability <= 1/|U| + 1/|Y|,
that is chi-square <= |Y|/|U|. -/
theorem coll {H U V Y : Type} [Fintype H] [Fintype U] [Fintype V] [Fintype Y]
    (h : H → U → V) (phi : U → V → Y) (a r : ℝ) (ha : 0 ≤ a)
    (pw : ∀ u u', u ≠ u' → ∀ v v',
      (∑ k, if h k u = v ∧ h k u' = v' then (1:ℝ) else 0) = a)
    (reg : ∀ y, (∑ u, ∑ v, if phi u v = y then (1:ℝ) else 0) = r) :
    (∑ u, ∑ u', ∑ k, if phi u' (h k u') = phi u (h k u) then (1:ℝ) else 0)
      ≤ Fintype.card U * Fintype.card H + Fintype.card U * (Fintype.card V * r * a) := by
  have key : ∀ u u', (∑ k, if phi u' (h k u') = phi u (h k u) then (1:ℝ) else 0)
      ≤ (if u' = u then (Fintype.card H : ℝ) else 0)
        + ∑ v, ∑ v', (if phi u' v' = phi u v then (1:ℝ) else 0) * a := by
    intro u u'
    have nn : 0 ≤ ∑ v, ∑ v', (if phi u' v' = phi u v then (1:ℝ) else 0) * a := by
      apply Finset.sum_nonneg; intro v _; apply Finset.sum_nonneg; intro v' _
      split_ifs <;> simp [ha]
    by_cases e : u' = u
    · subst e
      simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linarith
    · rw [if_neg e, zero_add]
      apply le_of_eq
      have : ∀ k, (if phi u' (h k u') = phi u (h k u) then (1:ℝ) else 0)
          = ∑ v, ∑ v', (if phi u' v' = phi u v then (1:ℝ) else 0)
              * (if h k u = v ∧ h k u' = v' then (1:ℝ) else 0) := by
        intro k
        rw [Finset.sum_eq_single (h k u), Finset.sum_eq_single (h k u')]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v' _
      rw [← Finset.mul_sum, pw u u' (Ne.symm e) v v']
  have row : ∀ u, (∑ u', ∑ k, if phi u' (h k u') = phi u (h k u) then (1:ℝ) else 0)
      ≤ Fintype.card H + Fintype.card V * r * a := by
    intro u
    refine (Finset.sum_le_sum (fun u' _ => key u u')).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]
    congr 1
    · simp
    · rw [Finset.sum_comm]
      have : ∀ v, (∑ u', ∑ v', (if phi u' v' = phi u v then (1:ℝ) else 0) * a) = r * a := by
        intro v
        rw [← reg (phi u v), Finset.sum_mul]
        apply Finset.sum_congr rfl; intro u' _
        rw [Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun v _ => this v)]
      simp [mul_assoc]
  refine (Finset.sum_le_sum (fun u _ => row u)).trans (le_of_eq ?_)
  simp [mul_add]
open Classical in
/-- The chi-square divergence from uniform of com(u), for a uniform salt u. -/
noncomputable def chiSq {U Y : Type} [Fintype U] [Fintype Y] (com : U → Y) : ℝ :=
  (∑ y, ((∑ u, if com u = y then (1:ℝ) else 0) * Fintype.card Y / Fintype.card U - 1) ^ 2)
    / Fintype.card Y

open Classical in
theorem chiSq_eq {U Y : Type} [Fintype U] [Fintype Y] [Nonempty U] [Nonempty Y] (com : U → Y) :
    chiSq com = (∑ u, ∑ u', if com u' = com u then (1:ℝ) else 0) * Fintype.card Y
      / (Fintype.card U : ℝ) ^ 2 - 1 := by
  have hU : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set Z : Y → ℝ := fun y => ∑ u, if com u = y then (1:ℝ) else 0 with hZ
  have s1 : ∑ y, Z y = Fintype.card U := by
    simp only [hZ]; rw [Finset.sum_comm]; simp
  have s2 : ∑ y, Z y ^ 2 = ∑ u, ∑ u', if com u' = com u then (1:ℝ) else 0 := by
    have : ∀ y, Z y ^ 2 = ∑ u, if com u = y then Z (com u) else 0 := by
      intro y
      rw [pow_two]; nth_rewrite 1 [hZ]; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro u _
      split_ifs with e
      · rw [e, one_mul]
      · rw [zero_mul]
    rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, if_true, hZ]
  have e : ∀ y, (Z y * Fintype.card Y / Fintype.card U - 1) ^ 2
      = Z y ^ 2 * ((Fintype.card Y : ℝ) / Fintype.card U) ^ 2
        - Z y * (2 * Fintype.card Y / Fintype.card U) + 1 := by
    intro y; field_simp; ring
  unfold chiSq
  rw [Finset.sum_congr rfl (fun y _ => e y), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, s1, s2]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp; ring

open Classical in
/-- A surjective additive map has fibers of one size. -/
theorem fiber {F V : Type} [AddCommGroup F] [AddCommGroup V] [Fintype F] [Fintype V]
    (π : F →+ V) (hπ : Function.Surjective π) (v : V) :
    (∑ x, if π x = v then (1:ℝ) else 0) = Fintype.card F / Fintype.card V := by
  have same : ∀ w, (∑ x, if π x = w then (1:ℝ) else 0) = ∑ x, if π x = v then (1:ℝ) else 0 := by
    intro w
    obtain ⟨d, hd⟩ := hπ (w - v)
    rw [← Equiv.sum_comp (Equiv.addRight d)]
    apply Finset.sum_congr rfl; intro x _
    simp only [Equiv.coe_addRight, map_add, hd]
    congr 1; apply propext; constructor
    · intro e; have := congrArg (fun t => t - (w - v)) e; simpa using this
    · intro e; rw [e]; abel
  have tot : (∑ w, ∑ x, if π x = w then (1:ℝ) else 0) = Fintype.card F := by
    rw [Finset.sum_comm]; simp
  rw [Finset.sum_congr rfl (fun w _ => same w)] at tot
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at tot
  have hV : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← tot]; field_simp

open Classical in
/-- Lemma 1(a). Salts lie in a finite field F, the key is h(u) = π(a u + b) for uniform a and b,
P is any bijection, and the digest is the first part of P(u, c + h(u)). -/
theorem mean_chiSq_le {F V W : Type} [Field F] [Fintype F] [AddCommGroup V] [Fintype V] [Fintype W]
    (π : F →+ V) (hπ : Function.Surjective π) (P : F × V ≃ V × W) (c : V) :
    (∑ k : F × F, chiSq (fun u => (P (u, c + π (k.1 * u + k.2))).1)) / Fintype.card (F × F)
      ≤ (Fintype.card V : ℝ) / Fintype.card F := by
  have hF : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hV : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hW : (Fintype.card W : ℝ) = Fintype.card F := by
    have := Fintype.card_congr P
    simp only [Fintype.card_prod] at this
    have h2 : (Fintype.card F : ℝ) * Fintype.card V = Fintype.card V * Fintype.card W := by
      exact_mod_cast this
    have : (Fintype.card V : ℝ) * Fintype.card W = Fintype.card V * Fintype.card F := by linarith
    exact mul_left_cancel₀ hV.ne' this
  have pw : ∀ u u' : F, u ≠ u' → ∀ v v' : V,
      (∑ k : F × F, if c + π (k.1 * u + k.2) = v ∧ c + π (k.1 * u' + k.2) = v' then (1:ℝ) else 0)
        = ((Fintype.card F : ℝ) / Fintype.card V) ^ 2 := by
    intro u u' ne v v'
    have inj : Function.Injective (fun k : F × F => (k.1 * u + k.2, k.1 * u' + k.2)) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ e
      simp only [Prod.mk.injEq] at e
      have h1 : (a - a') * (u - u') = 0 := by linear_combination e.1 - e.2
      have h2 : a = a' := by
        rcases mul_eq_zero.1 h1 with h | h
        · exact sub_eq_zero.1 h
        · exact absurd (sub_eq_zero.1 h) ne
      subst h2
      exact Prod.ext rfl (add_left_cancel e.1)
    have bij := Finite.injective_iff_bijective.1 inj
    rw [show (∑ k : F × F, if c + π (k.1 * u + k.2) = v ∧ c + π (k.1 * u' + k.2) = v'
          then (1:ℝ) else 0)
        = ∑ x : F × F, if c + π x.1 = v ∧ c + π x.2 = v' then (1:ℝ) else 0 from
      Function.Bijective.sum_comp bij
        (fun x : F × F => if c + π x.1 = v ∧ c + π x.2 = v' then (1:ℝ) else 0)]
    rw [pow_two]
    nth_rewrite 1 [← fiber π hπ (v - c)]
    rw [← fiber π hπ (v' - c), Finset.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro x' _
    simp only [eq_sub_iff_add_eq', ite_and]
    split_ifs <;> simp
  have reg : ∀ y : V, (∑ u : F, ∑ v : V, if (P (u, v)).1 = y then (1:ℝ) else 0)
      = Fintype.card F := by
    intro y
    rw [← Fintype.sum_prod_type' (fun u v => if (P (u, v)).1 = y then (1:ℝ) else 0),
      Equiv.sum_comp P (fun z => if z.1 = y then (1:ℝ) else 0), Fintype.sum_prod_type,
      Finset.sum_comm, ← hW]
    simp
  have cnt := coll (fun (k : F × F) u => c + π (k.1 * u + k.2)) (fun u v => (P (u, v)).1)
    _ _ (by positivity) pw reg
  have sw : (∑ k : F × F, ∑ u : F, ∑ u' : F,
        if (P (u', c + π (k.1 * u' + k.2))).1 = (P (u, c + π (k.1 * u + k.2))).1 then (1:ℝ) else 0)
      = ∑ u : F, ∑ u' : F, ∑ k : F × F,
        if (P (u', c + π (k.1 * u' + k.2))).1 = (P (u, c + π (k.1 * u + k.2))).1
          then (1:ℝ) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_comm]
  simp only [chiSq_eq]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, sw]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_prod,
    Nat.cast_mul] at cnt ⊢
  rw [div_le_div_iff₀ (by positivity) hF]
  have : (Fintype.card F : ℝ) * (Fintype.card F * Fintype.card F)
      + Fintype.card F * (Fintype.card V * Fintype.card F * (Fintype.card F / Fintype.card V) ^ 2)
      = Fintype.card F ^ 3 + Fintype.card F ^ 4 / Fintype.card V := by field_simp
  rw [this] at cnt
  have h3 := mul_le_mul_of_nonneg_right cnt
    (show (0:ℝ) ≤ Fintype.card V / (Fintype.card F : ℝ) ^ 2 by positivity)
  have h4 : ((Fintype.card F : ℝ) ^ 3 + Fintype.card F ^ 4 / Fintype.card V)
      * (Fintype.card V / (Fintype.card F : ℝ) ^ 2)
      = Fintype.card F * Fintype.card V + Fintype.card F * Fintype.card F := by field_simp
  rw [h4, ← mul_div_assoc] at h3
  nlinarith [mul_le_mul_of_nonneg_right h3 hF.le]

open Classical in
/-- Lemma 1(a) in the coordinates of the page: P is a bijection of K^24 = K^16 × K^8, the salt space
K^16 is the field of p^16 elements, read through coordinates e, and key and digest keep the first 8. -/
theorem page_chiSq_le (p : ℕ) [Fact p.Prime] [Fintype (GaloisField p 16)]
    (e : GaloisField p 16 ≃+ (Fin (8 + 8) → ZMod p))
    (P : (Fin (8 + 8 + 8) → ZMod p) ≃ (Fin (8 + 16) → ZMod p)) (c : Fin 8 → ZMod p) :
    (∑ k : GaloisField p 16 × GaloisField p 16, chiSq (fun u (i : Fin 8) =>
        P (Fin.append (e u) (c + fun j => e (k.1 * u + k.2) (Fin.castAdd 8 j))) (Fin.castAdd 16 i)))
      / Fintype.card (GaloisField p 16 × GaloisField p 16) ≤ 1 / (p : ℝ) ^ 8 := by
  let π : GaloisField p 16 →+ (Fin 8 → ZMod p) :=
    { toFun := fun x j => e x (Fin.castAdd 8 j), map_zero' := by ext; simp, map_add' := by intros; ext; simp }
  have hπ : Function.Surjective π := fun v => ⟨e.symm (Fin.append v 0), by ext j; simp [π]⟩
  let Q : GaloisField p 16 × (Fin 8 → ZMod p) ≃ (Fin 8 → ZMod p) × (Fin 16 → ZMod p) :=
    ((Equiv.prodCongr e.toEquiv (Equiv.refl _)).trans (Fin.appendEquiv (8 + 8) 8)).trans
      (P.trans (Fin.appendEquiv 8 16).symm)
  have h := mean_chiSq_le π hπ Q c
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have cF : (Fintype.card (GaloisField p 16) : ℝ) = p ^ 16 := by
    rw [Fintype.card_congr e.toEquiv]; simp
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 2
  · rw [cF]; simp; field_simp

theorem page_prime : Nat.Prime 2130706433 := by
  refine lucas_primality _ (3 : ZMod 2130706433) (by reduce_mod_char) fun q hq h => ?_
  have : q = 2 ∨ q = 127 := by
    rcases (Nat.Prime.dvd_mul hq).1 (show q ∣ 2 ^ 24 * 127 from h) with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 h)
  rcases this with rfl | rfl <;> (reduce_mod_char; decide)

/-- Such coordinates exist, and the page's p is prime. -/
theorem page_field : Nat.Prime (2 ^ 31 - 2 ^ 24 + 1) ∧ ∀ (p : ℕ) [Fact p.Prime],
    Nonempty (GaloisField p 16 ≃+ (Fin (8 + 8) → ZMod p)) :=
  ⟨page_prime, fun p _ => ⟨(Module.finBasisOfFinrankEq (ZMod p) (GaloisField p 16)
    (GaloisField.finrank p (by norm_num))).equivFun.toAddEquiv⟩⟩

open Classical in
/-- Without the key the bound fails: the bijection that swaps its inputs gives a digest equal to
the message, at the largest possible divergence. -/
theorem no_key {U V : Type} [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] (c : V) :
    chiSq (fun u : U => (Equiv.prodComm U V (u, c)).1) = Fintype.card V - 1 := by
  have hU : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [chiSq_eq]
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, if_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

open Classical in
/-- No commitment has a larger divergence. -/
theorem chiSq_le {U Y : Type} [Fintype U] [Fintype Y] [Nonempty U] [Nonempty Y] (com : U → Y) :
    chiSq com ≤ Fintype.card Y - 1 := by
  have hU : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have h : (∑ u, ∑ u', if com u' = com u then (1:ℝ) else 0) ≤ (Fintype.card U : ℝ) ^ 2 :=
    calc _ ≤ ∑ _u : U, ∑ _u' : U, (1:ℝ) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = _ := by simp [pow_two]
  rw [chiSq_eq, sub_le_sub_iff_right, div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
end CommitCollisions
#print axioms AdaptiveViews.wi
#print axioms AdaptiveViews.masked_wi
#print axioms AdaptiveViews.masked_leak
#print axioms CommitCollisions.coll
#print axioms CommitCollisions.mean_chiSq_le
#print axioms CommitCollisions.page_chiSq_le
#print axioms CommitCollisions.page_field
#print axioms CommitCollisions.no_key
#print axioms CommitCollisions.chiSq_le
