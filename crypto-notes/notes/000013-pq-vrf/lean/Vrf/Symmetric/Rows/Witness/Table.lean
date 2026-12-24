import Vrf.Symmetric.Rows.Top
import Vrf.Symmetric.Rows.Witness.Spends
import Vrf.Symmetric.Ruled.Proof.Figures
/-! # Numbers from the claims on the rows, at each set of the tables -/
noncomputable section
namespace Vrf.Symmetric.Rows.Witness
open Classical Vrf.Core Vole Fintype AsconVrf Qrom
open Common hiding beside right
variable {G Z W P : Type} {RG : G → Type} {V : Z → Type} {t : ℕ}

/-- 2^99 classical calls, or 2^48 quantum queries in sequence and 2^64 classical calls. -/
def Strong (e : Effort) : Prop := e = .classical (2 ^ 99) ∨ e = .quantum (2 ^ 48) (2 ^ 48) (2 ^ 64)
/-- A strong owner hits targets of chance 2^-128 with chance 2^-28. On two late inputs, where no input has a chance above 2^-200, it gains
2^-26 on holding outputs back, beside the chance of two openings. -/
structure Fair {K : Type} (F : Frame RG V W K) {rel} (Γ : Nizk.System rel V P K) (E : Env (G ⊕ Z) (Two RG V)) : Prop where
  hits : ∀ e target A, Strong e → e.Fits all (A ()) → (∀ k x, mass (unif Cipher.Dg) (target k x) ≤ 1 / 2 ^ 128) →
    (F.scheme Γ Cipher.Dg).toVerifier.hits (beside E (.random fun _ => unif _)) target A ≤ 1 / 2 ^ 28
  steers : ∀ e N χ want (A : (F.scheme Γ Cipher.Dg).toVerifier.Owner 2 N), Strong e → e.Fits Sum.isLeft (A ()) →
    (∀ x, mass χ {xs | ∃ i, xs i = x} ≤ 1 / 2 ^ 200) → let S := (F.scheme Γ Cipher.Dg).toVerifier; let E' := beside E (.random fun _ => unif _)
    S.steers E' χ want A ≤ S.allowed E' χ want A (unif Cipher.Dg) + 1 / 2 ^ 26 +
      F.ambiguous Γ E ((Normal.toClaims (S := (F.core Γ).toVerifier) (unif Cipher.Dg) χ).run A)
/-- A proof with its value takes n bytes. A strong owner forks with chance 2^-27 beside the chance of two openings.
Proofs fail with chance 2^-444. Each tester with u calls of the proof's oracles and 2^64 requests gains δ on the listing game. -/
structure Shows (F : Frame RG V W Blk) {rel} (Γ : Nizk.System rel V P Blk) (E : Env (G ⊕ Z) (Two RG V)) (n u : ℕ) (δ : ℝ)
    (listing : (F.user Γ Cipher.Dg).Tester → ℝ) : Prop where
  size : ∃ k, Nat.card (F.scheme Γ Cipher.Dg).Proof = 2 ^ k ∧ (k + 7) / 8 = n
  forks : ∀ e A, Strong e → e.Fits all (A ()) →
    (F.scheme Γ Cipher.Dg).toVerifier.forks (beside E (.random fun _ => unif _)) A ≤ 1 / 2 ^ 27 +
      F.ambiguous Γ E ((Normal.holding (S := (F.core Γ).toVerifier) (unif _) id).run ((F.scheme Γ Cipher.Dg).toVerifier.pair.run A))
  correct : Correct (F.scheme Γ Cipher.Dg) (beside E (.random fun _ => unif _)) (1 / 2 ^ 444)
  secret : ∀ B, Asks B u (2 ^ 64) →
    (F.user Γ _).pseudorandom (beside E (.random fun _ => unif _)) (fun _ => unif _) B ≤ listing B + δ
  fair : Fair F Γ E
variable (R : Direct RG t) (C : Circuits R) (d : ℕ) (ρ : (x : G) → PMF (RG x))
def HashedShows (x : ℕ × ℕ × ℕ × ℕ) : Prop := ∃ Γ β, Γ = Crt.even x.1 x.2.1 ∧ ∀ y₀, let C := C Γ.K β; let s := sizes x.2.1 d
  Shows (R.frame _) (R.leanSystem Γ C d x.2.2.1 s (.derived ())) (Nizk.rom (.random ρ) Pt.law) x.2.2.2 (2 ^ 100) (1 / 2 ^ 51)
    fun B => (R.keyed R.offset).listing (.random ρ) (R.leanLister Γ C d x.2.2.1 s _ y₀ B)
def AesShows (c : ℕ) (x : ℕ × ℕ × ℕ) : Prop := ∃ u : Setting, u.G = Crt.even x.1 x.2.1 ∧ u.b = x.2.1 ∧ u.c = 8 * c ∧ ∀ y₀, let C := C _ u.toK
  Shows (R.frame _) (R.aesSystem u C d) (beside (.random ρ) (Cipher.ideal (R.params u C d))) x.2.2 (2 ^ 100) (1 / 2 ^ 34)
    fun B => (R.keyed R.offset).listing (.random ρ) (R.aesLister u C d 2 y₀ B)

theorem Strong.work {e} (h : Strong e) {n : ℕ} (l : n ≤ 2 ^ 64) : e.work n ≤ 2 ^ 100 := (work_mono e l).trans <| by
  rcases h with rfl | rfl
  · norm_num [Effort.work]
  · have a : √((2 ^ 64 + 2 ^ 64 : ℕ) : ℝ) ≤ 2 ^ 33 := Real.sqrt_le_iff.2 (by norm_num)
    have b : √(((2 ^ 48 : ℕ) : ℝ) * (2 ^ 48 : ℕ)) = 2 ^ 48 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
    rw [Effort.work, Core.work, b]
    exact (pow_le_pow_left₀ (by positivity) (add_le_add_left a _) 2).trans (by norm_num)
theorem Strong.lean {e} (h : Strong e) {v : ℕ} (l : v ≤ 2 ^ 32) : leanErr v e 2 ≤ 1.05 / 2 ^ 28 := by
  have a := h.work (show (2 + 1) * v ≤ _ by omega); have b := h.work (show (2 + 2) * v ≤ _ by omega)
  have a0 := e.work_nonneg ((2 + 1) * v); have c := chain_le (e.work_nonneg _) b
  have := pow_le_pow_left₀ a0 a 2
  rcases h with rfl | rfl <;> simp only [leanErr] <;> norm_num only at * <;> linarith
theorem Strong.aes {e} (h : Strong e) {v : ℕ} (l : v ≤ 2 ^ 32) : aesFigure v e 2 ≤ 1.05 / 2 ^ 28 := by
  have a := h.work (show (2 + 1) * v + 13 ≤ _ by omega); have b := h.work (show (2 + 1) * v + 1 ≤ _ by omega)
  have a0 := e.work_nonneg ((2 + 1) * v + 13); have c := shared_le (e.work_nonneg _) b
  have := pow_le_pow_left₀ a0 a 2
  have z : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by gcongr <;> norm_num
  rcases h with rfl | rfl <;> simp only [aesFigure] <;> generalize (1 : ℝ) / 2 ^ 1000 = u at z ⊢ <;> norm_num only at * <;> linarith
theorem Strong.hit {e} (h : Strong e) : e.work 1 * (1 / 2 ^ 128) ≤ 1 / 2 ^ 28 :=
  (mul_le_mul_of_nonneg_right (h.work (by norm_num)) (by positivity)).trans (by norm_num)
theorem Strong.late {e} (h : Strong e) : √(e.work 0 * (1 / 2 ^ 200)) ≤ 1 / 2 ^ 50 := Real.sqrt_le_iff.2
  ⟨by positivity, (mul_le_mul_of_nonneg_right (h.work (by norm_num)) (by positivity)).trans (by norm_num)⟩
section
variable {K : Type} {F : Frame RG V W K} {rel} {Γ : Nizk.System rel V P K} {E : Env (G ⊕ Z) (Two RG V)} {b : Effort → ℕ → ℝ}
theorem fair_upTo (h : UpTo F Γ E (unif Cipher.Dg) b) (s : ∀ e, Strong e → b e 2 ≤ 1 / 2 ^ 27) : Fair F Γ E :=
  ⟨fun e T A st f p => (h.hits e T A _ f (by positivity) p).trans st.hit, fun e N χ w A st f p => by
    have a := h.steers e 2 N χ w A _ f (by positivity) p; have := s e st; have := st.late
    intro S E'; refine a.trans ?_; norm_num only at *; linarith⟩
end
theorem Takes.both {A B : Type} {y n} (h : Takes A B y n) : ∃ k, Nat.card (A × B) = 2 ^ k ∧ (k + 7) / 8 = n :=
  let ⟨a, k, b, c⟩ := h; ⟨8 * y + k, by rw [Nat.card_prod, a, b, pow_add], by omega⟩
theorem nv_lean {Γ τ b} (v : Even Γ τ b) (C d c s co g) : nv (R.lean Γ C d c s co g).S (R.lean Γ C d c s co g).R ≤ 2 ^ 29 := by
  have a : ∑ i, 2 ^ (Γ.n i + 1) ≤ 20 * 2 ^ 22 := (Finset.sum_le_card_nsmul _ _ (2 ^ 22) fun i _ =>
    Nat.pow_le_pow_right two_pos (v.low i)).trans (by rw [Finset.card_univ, card_fin]; exact Nat.mul_le_mul_right _ v.few)
  have b : card Γ.E = 312 := Nat.card_eq_fintype_card.symm.trans v.products
  have c {x y : ℕ} (h : x ≤ 20 * 2 ^ 22) (e : y = 312) : 4 * x + 2 * y + 2 * 0 + 16 ≤ 2 ^ 29 := by omega
  exact c a b
theorem nv_aes (P : Cipher.Params) : Cipher.nv P ≤ Cipher.nvHide P + 16 := by
  have : ∑ i, 2 ^ (P.G.n i + 1) * (2 * Cipher.blocks P i + 4) = ∑ i, 2 ^ (P.G.n i + 2) * (Cipher.blocks P i + 2) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [Cipher.nv, Cipher.nvHide, this]; omega
theorem last_terms (a : ℝ) {u n w : ℕ} (hu : u ≤ 2 ^ 100) (hn : n ≤ 2 ^ 64) (v : w ≤ 2 ^ 29) :
    a + (n : ℝ) / 2 ^ 700 + 4 * ((u : ℝ) + 2 * n * w) ^ 2 / 2 ^ 256 ≤ a + 1 / 2 ^ 52 + 1 / 2 ^ 128 := by
  have u' : (u : ℝ) ≤ 2 ^ 100 := by exact_mod_cast hu
  have n' : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have w' : (w : ℝ) ≤ 2 ^ 29 := by exact_mod_cast v
  have b : (n : ℝ) / 2 ^ 700 ≤ 2 ^ 64 / 2 ^ 200 := by gcongr <;> norm_num
  have c : ((u : ℝ) + 2 * n * w) ^ 2 ≤ (2 ^ 100 + 2 * 2 ^ 64 * 2 ^ 29) ^ 2 := by gcongr
  generalize (n : ℝ) / 2 ^ 700 = x at b ⊢
  norm_num only at b c ⊢; linarith
theorem hides_figure {P} (h : Hides P) : Cipher.hideErr₂ P 2 (2 ^ 100) (2 ^ 64) ≤ 1 / 2 ^ 34 := (h.2 _ (by norm_num)).trans <| by
  rw [show (-35 : ℝ) = -((35 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two, Real.rpow_natCast]; norm_num
variable {R C d ρ} {y : ℕ} {ε : Option ℝ}
theorem hashed_shows {x} (p : (x.1, x.2.1) ∈ pairs) (h : HashedAt R C d y ρ ε x) : HashedShows R C d ρ x := by
  obtain ⟨⟨β⟩, -⟩ := sets_exist _ p
  obtain ⟨Γ, e⟩ : ∃ Γ, Γ = Crt.even x.1 x.2.1 := ⟨_, rfl⟩
  replace β : Blk ≃ₗ[F2] Γ.K := e ▸ β
  obtain ⟨a, b, -, co, s⟩ := h Γ β e
  have v := nv_lean R (even p e) (C _ β) d x.2.2.1 (sizes x.2.1 d) (.derived ()) 1
  refine ⟨Γ, β, e, fun y₀ => ⟨Takes.both a, fun e A st f => (b.forks e A f).trans ?_, co,
    fun B k => (s y₀ B _ _ k).trans ?_,
    fair_upTo b fun e st => (st.lean (v.trans (by norm_num))).trans (by norm_num)⟩⟩
  · exact add_le_add_left ((st.lean (v.trans (by norm_num))).trans (by norm_num)) _
  · exact (last_terms _ le_rfl le_rfl v).trans (by linarith)
theorem aes_shows {k c x} {R : Direct RG (8 * k)} {C} [Finite R.In] (m : Meets k R C d) (p : (x.1, x.2.1) ∈ pairs ∧ Modest x.1 x.2.1 (8 * c) (8 * k) d)
    (h : AesAt R C d y ρ ε c x) : AesShows R C d ρ c x := by
  obtain ⟨u, hG, hb, hc, w, fl⟩ := (sets_exist _ p.1).2 c
  obtain ⟨a, b, -, co, hi, s⟩ := h u hG hb hc w
  have v := (nv_aes _).trans (Nat.add_le_add_right (modest m p.2 u hG hc).2 16)
  refine ⟨u, hG, hb, hc, fun y₀ => ⟨Takes.both a, fun e A st f => (b.forks e A f).trans ?_, co,
    fun B a => (s 2 y₀ B _ _ two_pos ‹_› fl a).trans (add_le_add le_rfl (hides_figure hi)),
    fair_upTo b fun e st => (st.aes (v.trans (by norm_num))).trans (by norm_num)⟩⟩
  exact add_le_add_left ((st.aes (v.trans (by norm_num))).trans (by norm_num)) _
abbrev In := Bits (Fin 256)
/-- **Ascon's 128-bit form, the AES-sum VRF and the AES-mode VRF,** up to two openings. -/
theorem other_rows : let A := Ascon128.short In; let S := Aes.aesSum In; let M := Aes.aesMode In
    (∀ x ∈ [(12, 118, 17, 3867), (9, 114, 17, 3488)], HashedShows A (fun K _ _ _ => Ascon128.shortCircuit In K) 9 (fun _ => unif _) x) ∧
    (∀ x ∈ [(11, 115, 3714), (9, 112, 3455), (7, 109, 3197)], AesShows A (fun K _ _ _ => Ascon128.shortCircuit In K) 9 (fun _ => unif _) 17 x) ∧
    AesShows A (fun K _ _ _ => Ascon128.shortCircuit In K) 9 (fun _ => unif _) 19 (14, 117, 4089) ∧
    (∀ x ∈ [(17, 121, 18, 6940), (9, 115, 17, 4962)], HashedShows S (fun K _ _ _ => Aes.aesSumCircuit K) 15 (sumLaw In) x) ∧
    (∀ x ∈ [(11, 114, 5412), (7, 110, 4415)], AesShows S (fun K _ _ _ => Aes.aesSumCircuit K) 15 (sumLaw In) 17 x) ∧
    (∀ x ∈ [(14, 120, 17, 4975), (9, 115, 17, 4170)], HashedShows M (fun K _ _ _ => Aes.aesModeCircuit K) 15 (modeLaw In) x) ∧
    ∀ x ∈ [(10, 114, 4299), (7, 110, 3799)], AesShows M (fun K _ _ _ => Aes.aesModeCircuit K) 15 (modeLaw In) 17 x := by
  obtain ⟨a, s, o⟩ := Top.others In
  refine ⟨fun x m => hashed_shows ?_ (a.1 x m), fun x m => aes_shows short_meets ?_ (a.2 x m),
    aes_shows short_meets (by decide +kernel) (Top.quick In), fun x m => hashed_shows ?_ (s.1 x m),
    fun x m => aes_shows sum_meets ?_ (s.2 x m), fun x m => hashed_shows ?_ (o.1 x m),
    fun x m => aes_shows mode_meets ?_ (o.2 x m)⟩
  all_goals (revert x; clear a s o; decide +kernel)
/-- **The AES-sum VRF at 4,962 bytes.** A tester hashes 2^98 inputs, calls the proof's oracles and H′ as often, and makes 2^63 requests and
2^63 challenges. It gains 2^-24 on the advantage against AES, and the reduction lists 2^98 keys. -/
theorem sum_figure : ∃ Γ, Γ = Crt.even 9 115 ∧ ∀ x, let R := Aes.aesSum In; let C := Aes.aesSumCircuit (In := In) Γ.K
    let S := R.leanSystem Γ C 15 17 (sizes 115 15) (.derived ())
    ∀ B : ((R.frame _).user S Cipher.Dg).Tester, Asks B (2 ^ 98) (2 ^ 63) → Also B Sum.isRight (2 ^ 63) (2 ^ 98) (2 ^ 98) →
    let D := R.leanLister Γ C 15 17 (sizes 115 15) _ 0 B
    ((R.frame _).user S _).pseudorandom (R.outer (Nizk.rom (.random (sumLaw In)) Pt.law)) (fun _ => unif _) B ≤
      prp (sumSetting In).world (sumSetting In).aes (sumLister In x (2 ^ 98) D) + 1 / 2 ^ 24 ∧
    Budget D Sum.isRight (2 ^ 99 + 2 ^ 63) (2 ^ 64) (2 ^ 98) (2 ^ 98) := by
  obtain ⟨Γ, e⟩ : ∃ Γ, Γ = Crt.even 9 115 := ⟨_, rfl⟩
  have v := even (by decide) e
  refine ⟨Γ, e, fun x => ?_⟩
  intro R C S B a a' D
  refine ⟨(Top.aesSum In x Γ 17 115 B _ _ _ _ _ (2 ^ 100) (priced v (by rw [v.τ]; decide +kernel) (by omega)) (by omega) (by omega)
    (by rw [v.τ]; omega) a a' (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans
      ((last_terms _ (by norm_num) (by norm_num) (nv_lean R v C 15 17 _ _ 1)).trans ?_), ?_⟩
  · rw [add_assoc, add_assoc]; exact add_le_add le_rfl (by norm_num)
  · exact (Top.held.2 _ _ _ R Sum.isRight 0 1 (0 : Blk) _ _ _ _ _ ⟨⟨0, fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩,
      fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩).1 Γ C 15 17 _ _ B a a'
/-- With AES trees at ν = 2, the reduction from such a tester lists four offsets for each call of the proof's oracles. -/
theorem aes_budget (u : Setting) (k z j m e) (q n : ℕ) : let R := Aes.aesSum In; let C := Aes.aesSumCircuit (In := In) u.G.K
    Budget (R.aesLister u C 15 2 0 (tester (.inr k) z j m e q q q n n)) Sum.isRight (2 * q + n) (2 * n) (2 * q)
      (4 * (q + n * Cipher.nv (R.params u C 15))) := by
  intro R C
  have := (Top.held.2 _ _ _ R Sum.isRight 0 1 (0 : Blk) q n n q q ⟨⟨0, fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩⟩,
    fun _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ => ⟨le_rfl, fun _ => trivial⟩⟩).2 u C 15 2 _ (tester_meets (.inr k) z j m e q q q n n Sum.isRight).1
    (tester_meets ..).2
  rwa [show q + 2 * 0 + (q + n) * 1 = 2 * q + n by omega, ← two_mul, ← two_mul] at this
end Vrf.Symmetric.Rows.Witness
