import Vrf.Symmetric.Rows.Statement.Table
import Vrf.Symmetric.Rows.Proof.Secret
import Vrf.Symmetric.Rows.Proof.Size
import Vrf.Symmetric.Rows.Proof.Pairs
import Vrf.Symmetric.Rows.Proof.UpTo
import Vrf.Symmetric.Rows.Proof.Figures
import Vrf.Vole.AesHide.Witness.Premises
/-! # From the general theorems to a parameter set -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Fintype AsconVrf
open Common hiding beside right
variable {G : Type} {RG : G → Type} {t : ℕ}

theorem AnyKey.mono {Q : Type} {A : Q → Type} {S : Verifier Q A} {E T μ} {b b' : Effort → ℕ → ℝ} (h : AnyKey S E T μ b)
    (l : ∀ e m, b e m ≤ b' e m) : AnyKey S E T μ b' :=
  ⟨fun e m A u s => (h.wrong e m A u s).trans (l ..), fun e A u => (h.forks e A u).trans (l ..), h.hits,
    fun e m N χ w A ε u a c => (h.steers e m N χ w A ε u a c).trans (by have := l e m; gcongr)⟩
theorem ground {b d : ℕ} (hb : 64 ≤ b) : d * (2 ^ (b - 64) / d) * 2 ^ 128 ≤ 2 ^ 64 * 2 ^ b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← pow_add, mul_comm (2 ^ _)]
  exact Nat.mul_le_mul_right _ (Nat.mul_div_le ..)
theorem card_dg : card Cipher.Dg = 2 ^ 256 := by rw [card_fun, ZMod.card, card_fin]

theorem priced {Γ τ b c d} (v : Even Γ τ b) (s : (Γ.τ, b, c) ∈ Count.sets) (hd : 2 ≤ d) : Priced Γ d c b (sizes b d) :=
  ⟨s, v.depth, v.lead, v.exact, Nat.card_eq_fintype_card.symm.trans v.field, card_dg, card_dg, hd, ground (by have := v.range; omega)⟩
/-- What a row has to meet. Statements have at most 2^N values beside the input, and the quadratic constraints do not read the input. -/
structure Meets (k : ℕ) (R : Direct RG (8 * k)) (C : Circuits R) (d : ℕ) : Prop where
  exact : ∀ (K : Type) [Field K] [Algebra F2 K] β, R.Exact (C K β) (Size.dm d + 1)
  opens : R.Opens
  degree : 2 ≤ d ∧ d ≤ 15
  zero : ∀ g, fixed g ((R.offset ·.2 = 0) <$> R.keygen) True ≤ .ofReal (1 / 2 ^ 128)
  small : ∀ (K : Type) [Field K] [Algebra F2 K] β, 8 * (128 + 8 * k) + 4 * card (C K β).NQ + card (C K β).NH + 100 ≤ 2 ^ 20
  value : Finite R.Val
  finite : Finite (R.PK × R.Val × R.D × R.H) ∧ Nat.card (R.PK × R.Val × R.D × R.H) ≤ 2 ^ 2 ^ 50
  blind : ∀ (K : Type) [Field K] [Algebra F2 K] β (s : R.St) x, (C K β).quad { s with x } = (C K β).quad s
variable {k d y : ℕ} {R : Direct RG (8 * k)} {C : Circuits R} (h : Meets k R C d) (ρ : (x : G) → PMF (RG x))
  {ε : Option ℝ} (hε : ∀ a ∈ ε, ∃ o, R.Binds (.random ρ) o 2 a) (hy : Nat.card R.Val = 2 ^ (8 * y))
include h
include hε hy in
theorem hashedAt {τ b c n : ℕ} (am : Ample b d) (p : (τ, b) ∈ pairs) (s : (τ, b, c) ∈ Count.sets) (l : 256 ≤ 8 * c * τ)
    (e : Size.bytes τ b c (128 + 8 * k) d y 0 = n) : HashedAt R C d y ρ ε (τ, b, c, n) := by
  intro Γ β hΓ
  have v := even p hΓ
  clear hΓ
  obtain rfl := v.τ
  have pr := priced v s h.degree.1
  have hE := Proof.whole_random ρ
  refine ⟨?_, fromValues _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rom_eq .. ▸ Qrom.Normal.tabled_beside (Proof.whole_tabled hE _) _)
      (leanUnique _ _ _ R Γ _ d c b _ _ (h.exact _ β) h.opens pr hE _),
    fun a m => let ⟨o, x⟩ := hε a m; leanAnyKey _ _ _ R Γ _ d c b _ _ (h.exact _ β) h.opens pr hE _ o 2 a x,
    Correct.mono (leanCorrect _ _ _ R Γ _ d c b _ _ (h.exact _ β) h.opens pr hE _) (times_le (invalid_small am pr.chal)),
    fun y₀ B u n a => (leanSecret _ _ _ R Γ _ d c b _ _ (h.exact _ β) h.opens pr hE () y₀ B u n a l).trans ?_⟩
  · obtain ⟨j, a, a'⟩ := Size.count Γ b c k d 0 _ _ _ (naming (R.lean Γ (C _ β) d c (sizes b d) (.derived ()) 1).ops Stmt.name)
      ⟨v.lead, v.field, v.products, v.bits, Nat.card_unique (α := Unit), rfl, rfl, Nat.card_unique (α := Unit), Nat.card_unique (α := Unit), rfl⟩
    exact ⟨hy, j, a, (a' y).trans e⟩
  · have : R.zero (.random ρ) ≤ 1 / 2 ^ 128 := (steady_of_tabled (Proof.whole_tabled hE _)).one fun g => by
      rw [Math.fixed_pr]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h.zero g)
    exact add_le_add_left (add_le_add (add_le_add_right this _) (many_le (stuck_small _ am pr.chal rfl))) _
theorem lists (u : Setting) : let Q := Set.range (R.params u (C _ u.toK) d).quad; Q.Finite ∧ Real.logb 2 Q.ncard ≤ 2 ^ 50 := by
  intro Q
  have := h.finite.1
  by_cases x : Nonempty R.In
  swap
  · have : Q = ∅ := Set.range_eq_empty_iff.2 ⟨fun s => x ⟨s.x⟩⟩
    simp [this]
  let f (z : R.PK × R.Val × R.D × R.H) := (R.params u (C _ u.toK) d).quad ⟨z.1, x.some, z.2.1, z.2.2.1, z.2.2.2, ()⟩
  have sub : Q ⊆ Set.range f := by
    rintro _ ⟨s, rfl⟩
    refine ⟨(s.pk, s.y, s.d, s.h), funext₂ fun n w => ?_⟩
    have := h.blind _ u.toK s x.some
    simp only [f, Circuit.rel, plain]; rw [← this]
  refine ⟨(Set.finite_range f).subset sub, ?_⟩
  have : Q.ncard ≤ 2 ^ 2 ^ 50 := ((Set.ncard_le_ncard sub).trans (Finite.card_range_le f)).trans h.finite.2
  generalize Q.ncard = a at this
  rw [show (2 : ℝ) ^ 50 = ((2 ^ 50 : ℕ) : ℝ) by norm_cast]
  generalize 2 ^ 50 = N at this
  rcases a.eq_zero_or_pos with rfl | a0
  · simp
  · exact (Real.logb_le_iff_le_rpow one_lt_two (by exact_mod_cast a0)).2 (by rw [Real.rpow_natCast]; exact_mod_cast this)
omit h in
theorem err_le (P : Cipher.Params) {b d : ℕ} (hd : 2 ≤ d) (hm : P.dm = Size.dm d) (hb : 64 ≤ b) (c : card P.G.Chal = 2 ^ b)
    (t : P.thr = 2 ^ (b - 64) / d) {B : ℝ} (hB : B ≤ 128.8) : Cipher.err P (2 ^ B) ≤ 1.00001 / 2 ^ 128 := by
  have n : ((2 : ℝ) ^ B) ^ 3 / 6 / 2 ^ 512 ≤ 1 / 2 ^ 128 := by
    have : (2 : ℝ) ^ B ≤ 2 ^ 128 * 1.75 := by
      refine (Real.rpow_le_rpow_of_exponent_le one_le_two hB).trans ?_
      rw [show (128.8 : ℝ) = (128 : ℕ) + 4 / 5 by norm_num, Real.rpow_add two_pos, Real.rpow_natCast]
      refine mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_) (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
    calc _ ≤ ((2 : ℝ) ^ 128 * 1.75) ^ 3 / 6 / 2 ^ 512 := by gcongr
      _ ≤ _ := by rw [show 512 = 128 * 4 from rfl, pow_mul]; generalize hx : (2 : ℝ) ^ 128 = x
                  have : 0 < x := hx ▸ by positivity
                  rw [div_div, div_le_div_iff₀ (by positivity) this]; nlinarith [pow_pos this 4]
  have m : (max 2 ((P.dm : ℝ) + 1)) = d := by rw [hm]; exact_mod_cast dm_eq hd
  have g : (d : ℝ) * (2 ^ (b - 64) / d : ℕ) * 2 ^ 128 ≤ 2 ^ 64 * 2 ^ b := by exact_mod_cast ground (d := d) hb
  calc _ ≤ (1 + 1 / 2 ^ 19) * (1 / 2 ^ 128 : ℝ) := by
        unfold Cipher.err; rw [m, c, t]; gcongr; refine max_le n (max_le le_rfl ?_)
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
    _ ≤ _ := by norm_num
omit h in
theorem aesErr_le (P : Cipher.Params) {n : ℝ} (er : Cipher.err P n ≤ 1.00001 / 2 ^ 128) (e m) :
    aesErr P n (2 ^ (-140 : ℝ)) e m ≤ aesFigure (Cipher.nv P) e m := by
  have e140 : (2 : ℝ) ^ (-140 : ℝ) = 1 / 2 ^ 140 := by rw [Real.rpow_neg zero_le_two, one_div, ← Real.rpow_natCast]; norm_num
  have := e.work_nonneg ((m + 1) * Cipher.nv P + 13); have := e.work_nonneg ((m + 1) * Cipher.nv P + 1)
  cases e <;> simp only [aesErr, aesFigure, e140] <;> refine add_le_add_left ?_ _
  · refine add_le_add_left ?_ _
    calc _ ≤ _ * (1.00001 / 2 ^ 128 + 1 / 2 ^ 140 : ℝ) := by gcongr
      _ ≤ _ * (1.001 / 2 ^ 128 : ℝ) := by gcongr; norm_num
      _ = _ := by ring
  · rw [mul_one_div]; exact add_le_add le_rfl (shared_mono this (pow_nonneg zero_le_two _) er)
/-- The keys of a proof and the calls in its trees are few. -/
def Modest (τ b c t d : ℕ) : Prop := let n := fun i => Crt.depth τ b i - 1; let l := fun i => (c + t + (Size.dm d + 4) * (n i + 1) + 127) / 128
  ∑ i, (n i + l i + 1) + 2 * 312 ≤ 2 ^ 10 ∧ ∑ i, 2 ^ (n i + 2) * (l i + 2) ≤ 119 * 2 ^ 17
omit h in
instance (τ b c t d) : Decidable (Modest τ b c t d) := by unfold Modest; infer_instance
theorem modest {τ b c : ℕ} (m : Modest τ b (8 * c) (8 * k) d) (u : Setting) (hG : u.G = Crt.even τ b) (hc : u.c = 8 * c) :
    let P := R.params u (C _ u.toK) d; Cipher.keys P ≤ 2 ^ 10 ∧ Cipher.nvHide P ≤ 2 ^ 24 := by
  have sm := h.small _ u.toK
  have hq : (R.params u (C _ u.toK) d).nq = card (C _ u.toK).NQ + (128 + 8 * k) := by
    show card ((C _ u.toK).NQ ⊕ Fin 128 ⊕ Fin (8 * k)) = _
    simp only [card_sum, card_fin]
  have dm : Size.dm d ≤ 14 := by have := h.degree; unfold Size.dm; split_ifs <;> omega
  obtain ⟨Γ, b', c', _, _, _, _, _⟩ := u
  dsimp only at hG hc; subst hG hc
  intro P
  have e : card (Crt.even τ b).E = 312 := Nat.card_eq_fintype_card.symm.trans Crt.card_products
  have a : Cipher.keys P ≤ 2 ^ 10 := by rw [Cipher.keys, e]; exact m.1
  have g {x E q r z : ℕ} (hx : x ≤ 119 * 2 ^ 17) (hE : E = 312) (hz : z ≤ 2 ^ 10) (s : 8 * (128 + 8 * k) + 4 * q + r + 100 ≤ 2 ^ 20) {q'}
      (hq : q' = q + (128 + 8 * k)) : x + 4 * E + 4 * (128 + 8 * k + Size.dm d + q') + r + z + 16 ≤ 2 ^ 24 := by omega
  exact ⟨a, g m.2 e a sm hq⟩
/-- The premises and figures at a parameter set with AES trees. -/
theorem aesFacts {τ b c : ℕ} {B : ℝ} (am : Ample b d) (p : (τ, b) ∈ pairs) (s : Aes.At τ b (8 * c) B) (hB : B ≤ 128.8) (c₀ : c ≤ 32)
    (mo : Modest τ b (8 * c) (8 * k) d) (u : Setting) (hG : u.G = Crt.even τ b) (hb : u.b = b) (hc : u.c = 8 * c) (hw : u.Wired) : let P := R.params u (C _ u.toK) d
    P.Ok ∧ P.Sound ∧ Aes.Holds u.G (2 ^ u.c) (2 ^ B) (2 ^ (-140 : ℝ)) ∧
    (∀ e m, aesErr P (2 ^ B) (2 ^ (-140 : ℝ)) e m ≤ aesFigure (Cipher.nv P) e m) ∧ P.thr ≤ 2 ^ 64 ∧
    (2 ^ 256 * (1 - (P.thr * 2 ^ 64 - 2 ^ 32 : ℕ) / 2 ^ 128 * (1 - 1 / Nat.card u.G.Chal)) ^ 2 ^ 32 : ℝ) ≤ 1 / 2 ^ 444 ∧
    Hides P ∧ (Finite R.In → Finite R.St) := by
  intro P
  let C' := C _ u.toK
  have v := even p hG
  obtain ⟨d2, d15⟩ := h.degree
  obtain ⟨b1, b2⟩ := v.range
  have dm : Size.dm d ≤ 14 := by unfold Size.dm; split_ifs <;> omega
  have ok : P.Ok := ⟨v.few, v.low, v.lead, by show Size.dm d + 4 ≤ 128; omega, by show u.c ≤ 256; omega, hw.eno, hw.few, hw.sno, hw.lane, by
    have := h.small _ u.toK
    show 4 * (128 + 8 * k + Size.dm d + 4 + card ((C _ u.toK).NQ ⊕ Fin 128 ⊕ Fin (8 * k))) + card (C _ u.toK).NH ≤ _
    simp only [card_sum, card_fin]; omega⟩
  have ch : card u.G.Chal = 2 ^ b := card_chal (Nat.pos_of_ne_zero fun z => by
    have : IsEmpty u.G.Pos := ⟨fun x => absurd x.1.pos (by omega)⟩
    have := v.bits; rw [Nat.card_of_isEmpty] at this; omega) v.lead v.depth
  have thr : 2 ^ 32 ≤ 2 ^ (u.b - 64) / d := by
    rw [Nat.le_div_iff_mul_le (by omega), show u.b = b from hb]
    exact (Nat.mul_le_mul_left _ (show d ≤ 2 ^ 4 by omega)).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  have snd : P.Sound := ⟨ok, v.exact.inj, params_graded R u C' d (h.exact _ _).graded, thr, (lists h u).1, (lists h u).2⟩
  have hA := s u.G ⟨v.τ, fun i => v.τ ▸ v.depth i⟩ _ hc.ge
  have er := aesErr_le P (err_le P d2 rfl (by omega) ch (congrArg (fun x => 2 ^ (x - 64) / d) hb) hB)
  have th : P.thr = 2 ^ (b - 64) / d := congrArg (fun x => 2 ^ (x - 64) / d) hb
  have sm := am.small (c := 1 / 2 ^ 96) (by positivity) le_rfl
  obtain ⟨-, lo, hi⟩ := am.range
  have mo := modest h mo u hG hc
  refine ⟨ok, snd, hA, er, th ▸ hi, times_le (le_of_eq_of_le (by
      rw [show (R.params u C' d).thr = _ from th, Nat.card_eq_fintype_card, ch, Nat.cast_sub (by omega)]; push_cast; congr 3; ring) sm),
    ⟨(Cipher.stuck P (th ▸ hi) (by omega)).trans (le_of_eq_of_le (by rw [th, show card P.G.Chal = _ from ch, Nat.cast_pow 2 b, Nat.cast_ofNat]) sm),
      fun q => Cipher.level₂ P q mo.1 mo.2 ((Nat.le_self_pow (by omega) 2).trans ch.ge) (th ▸ lo) (th ▸ hi)⟩,
    fun _ => ?_⟩
  have := h.finite.1
  exact Finite.of_injective (fun s : R.St => (s.x, s.pk, s.y, s.d, s.h)) (by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl)
include hε hy in
theorem aesAt [∀ x, Fintype (RG x)] {τ b c n : ℕ} {B : ℝ} (am : Ample b d) (p : (τ, b) ∈ pairs) (s : Aes.At τ b (8 * c) B) (hB : B ≤ 128.8)
    (c₀ : c ≤ 32) (mo : Modest τ b (8 * c) (8 * k) d) (e : Size.bytes τ b c (128 + 8 * k) d y 0 = n) : AesAt R C d y ρ ε c (τ, b, n) := by
  intro u hG hb hc hw C' P E
  have v := even p hG
  obtain ⟨ok, snd, hA, er, th, cor, st, fin⟩ := aesFacts h am p s hB c₀ mo u hG hb hc hw
  refine ⟨?_, fromValues _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Proof.whole_tabled (Proof.whole_beside (Proof.whole_random _) whole_ideal) _) fun e m B f l =>
      (aesUnique _ _ _ R u C' d ρ (h.exact _ _) h.opens ok v.exact _ _ (by positivity) snd hA e m B f l).trans (add_le_add_left (er e m) _),
    fun a m => let ⟨o, x⟩ := hε a m; AnyKey.mono (aesAnyKey _ _ _ R u C' d ρ (h.exact _ _) h.opens ok v.exact o 2 a _ _ (by positivity) x snd hA)
      fun e m => add_le_add_left (er e m) _,
    Correct.mono (aesCorrect _ _ _ R u C' d ρ (h.exact _ _) h.opens ok v.exact th) cor, st,
    fun ν y₀ B q j hν fi fl a => aesSecret _ _ _ R u C' d ρ (h.exact _ _) h.opens ok v.exact ν y₀ B q j hν (fin fi) h.value fl a⟩
  · obtain ⟨Γ, b', c', _, _, _, _, _⟩ := u
    obtain rfl : c' = 8 * c := hc
    obtain ⟨j, a, a'⟩ := Size.count Γ b c k d 0 _ _ _ (naming (R := P.R) (Cipher.ops P) Stmt.name)
      ⟨v.lead, v.field, v.products, v.bits, Nat.card_unique (α := Unit), rfl, rfl, Nat.card_unique (α := Unit), Nat.card_unique (α := Unit), rfl⟩
    exact ⟨hy, j, a, (a' y).trans (v.τ ▸ e)⟩
end Vrf.Symmetric.Rows
