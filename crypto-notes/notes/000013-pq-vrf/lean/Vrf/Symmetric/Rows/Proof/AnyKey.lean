import Vrf.Symmetric.Rows.Statement.Schemes
import Vrf.Symmetric.Rows.Proof.Row
import Vrf.Symmetric.AnyKey.Proof.Crate
import Vrf.Vole.CipherSound.Main
import Vrf.Symmetric.Proof.Ends
/-! # Rows under any key -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Effort Fintype AsconVrf
open Common hiding beside right
open Quantum (Tabled)
open Nizk (World own)
variable {G Z W O P : Type} {RG : G → Type} {V : Z → Type} {t ℓ : ℕ}

section
variable (R : Row RG ℓ) (offset : R.Key → O) (wit : R.St → R.Key → W)
theorem Row.stmt_free (pk x y) : Law.Calls Sum.isRight ((R.frame V offset wit).stmt pk x y) 0 :=
  lawCalls_bind (a := 0) (b := 0) (calls_left_right _) fun _ => lawCalls_bind (a := 0) (b := 0) (calls_left_right _) fun _ =>
    lawCalls_bind (a := 0) (b := 0) (calls_left_right _) fun _ => trivial
theorem Row.stmt_quiet (m : Z → Bool) (pk x y) : Law.Calls (Sum.elim (fun _ => false) m) ((R.frame V offset wit).stmt pk x y) 0 :=
  lawCalls_bind (a := 0) (b := 0) (calls_left (calls_none _ fun _ => rfl)) fun _ =>
    lawCalls_bind (a := 0) (b := 0) (calls_left (calls_none _ fun _ => rfl)) fun _ => trivial
variable {rel : R.St → W → Prop} (Γ : Nizk.System rel V P O) {E : Env _ (Two RG V)} (hE : Tabled E all)
  (hf : (R.frame V offset wit).Forces rel) {n : ℕ} (hv : ∀ s π, Brief (Γ.verify s π) n) {s : Effort → ℝ} (s0 : ∀ e, 0 ≤ s e)
  (hs : ∀ (e : Effort) B, e.Has all Sum.isRight B → Γ.sound E (B >>= (R.frame V offset wit).told Γ) ≤ s e)
include hE hf hv s0 hs
theorem Row.wrong_le (e : Effort) (m A) (u : e.Fits all (A ())) (l : Short m A) :
    ((R.frame V offset wit).core Γ).wrong E (R.frame V offset wit).truth A ≤ s (e.add (m * n)) + (R.frame V offset wit).ambiguous Γ E A := by
  let F := R.frame V offset wit
  by_cases c : Nonempty (F.core Γ).Claim
  · refine (unique _ _ _ _ _ _ _ F rel Γ E (steady_of_tabled hE) hf (fun s π => (hv s π).1) c.some A).trans (add_le_add_left ?_ _)
    rw [Frame.liar_eq, ← LawfulMonad.bind_assoc]
    refine hs _ _ ((u.has _).leaves l c.some fun y hy => lawCalls_mono ?_ (Nat.mul_le_mul_right _ hy))
    clear hy
    induction y with
    | nil => trivial
    | cons c y ih =>
      refine lawCalls_mono (lawCalls_bind (R.stmt_free offset wit ..) fun _ => lawCalls_bind (b := y.length * n) (calls_own (hv ..)) fun _ => ?_)
        (by rw [List.length_cons]; exact le_of_eq (by ring))
      split_ifs; exacts [trivial, ih]
  · refine (Nizk.pr_zero _ (Hop.leaves_bind (Hop.leaves_true _) fun y _ => ?_)).trans_le (add_nonneg (s0 _) (Env.pr_nonneg ..))
    cases y with
    | nil => exact id
    | cons a _ => exact (c ⟨a⟩).elim
end
theorem Row.Binds.le {R : Row RG ℓ} {E : Env G RG} {o n ε} (h : R.Binds E o n ε) {E' : Env Z V} (hE : Tabled E' all) (offset : R.Key → O)
    (wit : R.St → R.Key → W) {rel} (Γ : Nizk.System rel V P O) (e : Effort) (m A) (u : e.Fits all (A ())) (l : Short m A) :
    (R.frame V offset wit).ambiguous Γ (beside E E') A ≤ e.work (n * m) * ε := by
  simpa only [Nat.cast_one, one_mul, ← work_eq] using h _ _ _ _ _ E' offset wit rel Γ A m 1 _ _ _ hE (u.has _).counted l

/-! ## Hashed trees -/
theorem card_chal {Γ : Gadget} {b : ℕ} (hτ : 0 < Γ.τ) (l : ∀ i, Γ.lead i) (d : ∀ i, Γ.n i + 1 = Count.depth Γ.τ b i) : card Γ.Chal = 2 ^ b := by
  rw [card_fun, ZMod.card, card_congr (Equiv.subtypeUnivEquiv fun p => l _), card_sigma]
  simp only [card_fin, d, Count.depth, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, Fin.card_filter_val_lt, min_eq_right (Nat.mod_lt _ hτ).le, Nat.div_add_mod]
theorem sets_pos : ∀ y ∈ Count.sets, 0 < y.1 := by decide +kernel
theorem dm_eq {d : ℕ} (h : 2 ≤ d) : max 2 (Size.dm d + 1) = d := by unfold Size.dm; split_ifs <;> omega
theorem leanErr_eq (nv e m) : leanErr nv e m = Symmetric.leanErr nv (e.add (m * nv)) := by
  cases e <;> simp only [leanErr, Symmetric.leanErr, add, Effort.work, boundTwo, add_mul, one_mul, add_assoc, Nat.cast_add]
theorem leanUnique : LeanUnique := by
  intro G RG t R Γ C d c b s E hx ho hp hE co e m B u l L S W
  have tE := Proof.whole_tabled hE all
  rw [show W = _ from rom_eq .., leanErr_eq]
  refine R.toRow.wrong_le _ _ S (Normal.tabled_beside tE _) (R.forces hx _ fun _ _ h => h)
    (fun _ _ => brief_verify (small_naming L.small _) ..) (s := Symmetric.leanErr (nv L.S L.R)) (fun e => ?_) (fun e B u => ?_) e m B u l
  · have := e.work_nonneg (nv L.S L.R); have := e.work_nonneg (2 * nv L.S L.R)
    cases e <;> simp only [Symmetric.leanErr, boundTwo, Select.chainBound] <;> positivity
  · refine Frame.sound_renamed (R.frame _) S (read := R.read) R.plain.1 hashedSubjects tE hashedSubjects_law (fun _ => rfl) (L.system (.fixed (S := L.S) L.R _)) _
      (fun σ s π => lean_renames L rfl _ _ σ s π) (fun B u => ?_) u
    exact lean_sound L ⟨hp.field, rfl, card_chal (sets_pos _ hp.set) hp.lead hp.depth, hp.digest.ge, hp.exact.inj⟩
      (by rw [Form.Ground, Form.d, dm_eq hp.degree, mul_comm (2 ^ b)]; exact hp.ground) ⟨_, hp.set, rfl, by simp [L], hp.depth⟩ (card_fin _)
      (C.graded hx.graded) C.flat C.boolean _ tE (.inr (show (2 ^ 256 : ℝ) ≤ card s.Salt by rw [hp.salt]; exact_mod_cast le_rfl)) e B u
theorem leanAnyKey : LeanAnyKey := fun G RG t R Γ C d c b s E hx ho hp hE co _ _ _ hb =>
  anyKey_of_firm (rom_eq E _ ▸ Normal.tabled_beside (Proof.whole_tabled hE all) _) (fun e m A u l =>
    (leanUnique G RG t R Γ C d c b s E hx ho hp hE co e m A u l).trans (add_le_add_right
      (rom_eq E _ ▸ hb.le (Quantum.Lifting.tabled_random ..) _ _ _ e m A u l) _)) _

/-! ## AES trees -/
section
variable (R : Direct RG t) (u : Setting) (C : Circuit u.G.K R.St (128 + t)) (d : ℕ)
theorem params_quad (s x) : (∀ n, (R.params u C d).R.quad s () n x = 0) ↔ ∀ n, C.rel.quad s () n x = 0 := by
  have e : Sum.elim (x ∘ Sum.inl) Empty.elim = x := funext fun | .inl _ => rfl
  exact ⟨fun h n => (congr (congrArg _ ((equivFin _).symm_apply_apply n)) e).symm.trans (h (equivFin _ n)),
    fun h n => (congrArg _ e).trans (h _)⟩
theorem params_high (s l x) : (∀ n, (R.params u C d).R.high s () l n x = 0) ↔ ∀ n, C.rel.high s () l n x = 0 :=
  ⟨fun h n => (congrArg (C.rel.high s () l · x) ((equivFin _).symm_apply_apply n)).symm.trans (h (equivFin _ n)), fun h _ => h _⟩
theorem params_holds (s a w) : (R.params u C d).R.Holds (s, a) w ↔ C.rel.Holds (s, a) w :=
  forall_congr' fun _ => and_congr (params_quad R u C d ..) (forall₂_congr fun _ _ => params_high R u C d ..)
theorem params_boolean : (R.params u C d).R.Boolean := fun s m l x q h =>
  C.boolean s m l x ((params_quad R u C d ..).1 q) ((params_high R u C d ..).1 h)
theorem params_graded (h : C.Graded (Size.dm d + 1)) : (R.params u C d).R.Graded (Size.dm d + 1) :=
  ⟨fun s _ _ w v => (C.graded h).quad s () _ w v, fun s _ _ _ w v => (C.graded h).high s () [] _ w v⟩
end
def aesOne (P : Cipher.Params) (n β : ℝ) (e : Effort) : ℝ := aesErr P n β e 0
theorem aesErr_eq (P : Cipher.Params) (n β : ℝ) (e : Effort) (m) : aesOne P n β (e.add (m * Cipher.nv P)) = aesErr P n β e m := by
  have (k : ℕ) : m * Cipher.nv P + ((0 + 1) * Cipher.nv P + k) = (m + 1) * Cipher.nv P + k := by ring
  cases e <;> simp only [aesErr, ← this, ← work_add _ (_ + _)] <;> rfl
theorem aesOne_nonneg (P : Cipher.Params) (n : ℝ) {β : ℝ} (β0 : 0 ≤ β) (e : Effort) : 0 ≤ aesOne P n β e := by
  have := e.work_nonneg ((0 + 1) * Cipher.nv P + 13); have := e.work_nonneg ((0 + 1) * Cipher.nv P + 1)
  cases e <;> simp only [aesOne, aesErr, Cipher.err, Select.sharedBound] <;> positivity
theorem aesUnique : AesUnique := by
  intro G RG _ t R u C d ρ hx ho ok ex P S W n β β0 hP hA e m A f l
  have tE := Proof.whole_tabled (Proof.whole_beside (Proof.whole_random ρ) (whole_ideal (P := P))) all
  refine (R.toRow.wrong_le _ _ (R.aesSystem u C d) tE (R.forces hx _ fun _ _ h => (params_holds R u C d ..).1 h)
    (fun s π => (show (R.aesSystem u C d).verify s π = _ from if_pos trivial) ▸ brief_cipher (P := P) _ s π) (aesOne_nonneg P n β0)
    (fun e B f => ?_) e m A f l).trans (add_le_add (aesErr_eq ..).le le_rfl)
  have := Frame.sound_cipher Cipher.theoremBNamed (P := P) (R.frame _) Stmt.name (R.aesSystem u C d) (.refl _) (fun _ _ => if_pos trivial) (fun _ => rfl)
    (failing P.R rfl) (fun s h => (flatSound P.S P.R (flat_plain _ _) _ (params_boolean R u C d)).1 s h () () trivial) hP hA (Nat.zero_le _)
    (R.toRow.stmt_free _ _) (R.toRow.stmt_quiet _ _ _) ρ e B f
  refine this.trans_eq ?_
  clear this
  cases e <;> simp only [aesOne, aesErr, cipherErr, Effort.work, mul_zero, zero_add, one_mul]
theorem aesAnyKey : AesAnyKey := fun G RG _ t R u C d ρ hx ho ok ex _ _ _ n β β0 hb hP hA =>
  anyKey_of_firm (Proof.whole_tabled (Proof.whole_beside (Proof.whole_random ρ) whole_ideal) all) (fun e m A f l =>
    (aesUnique G RG t R u C d ρ hx ho ok ex n β β0 hP hA e m A f l).trans
      (add_le_add le_rfl (hb.le (Proof.whole_tabled whole_ideal all) _ _ _ e m A f l))) _

/-! ## Correctness -/
theorem leanCorrect : LeanCorrect := by
  intro G RG t R Γ C d c b s E hx ho hp hE co
  let F := R.lean Γ C d c s co 0
  have gr := C.graded hx.graded
  have hT : F.ops.T.Correct fun _ => True := Vole.leanCorrect _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ => by split; exacts [noDraw_call _, trivial]
  have hO : (naming (S := F.S) F.ops Stmt.name).Plain := plain_naming (hashed_plain (Space.Chain.Known.facts (.inl rfl)).1) _
  obtain ⟨hv, hA⟩ := fixed_accepts (O := naming (S := F.S) F.ops Stmt.name) hT hO hp.exact gr ((), fun _ _ => ()) (Faker.naming F.faker _) co.once 0
  rw [rom_eq]
  refine (R.frame _).correct _ (Normal.tabled_beside (Proof.whole_tabled hE _) _)
    ((R.framed _ Γ (Bits (Fin (8 * c))) _ 4 C hx ho _).2.2 _ _ _ _).1 hv hA (fun B => ?_) _
  let X := leanSpace Γ (Fin 128) (Fin t) Empty (Bits (Fin (8 * c))) (Size.dm d) 4 s
  let bad := fun h => allOf (miss F.R (X := X) (fun _ => True) h) (List.finRange _)
  have p0 : 0 ≤ 1 - valid Γ s fun _ => True := invalid_nonneg (X := X) _
  obtain ⟨-, -, ca, hh, -⟩ := flatSound F.S F.R C.flat ((), fun _ _ => ()) C.boolean
  let : Fintype (naming (S := F.S) F.ops Stmt.name).C.D := s.finD
  rw [show (2 : ℝ) ^ 256 = card s.D by rw [hp.digest]; norm_cast]
  refine incomplete_all (O := naming (S := F.S) F.ops Stmt.name) hT hO hp.exact gr hh ca (.random _) (Φ := fun h => odds Pt.law (bad h))
    (fun h z u => (odds_step ..).le) (fun h u st => odds_one _ (noDraw_allOf (fun i => noDraw_map _ (noDraw_lastCall _ _)) _) fun g e =>
      (val_allOf ..).2 fun i _ => (val_map ..).mpr (st g e i)) (pow_nonneg p0 _) (fun (h : X.D) => (mean_pure ..).le.trans ?_) _ _ _ _ B
  show Vole.odds Pt.law (bad h) (fun _ => none) ≤ _
  rw [odds_allOf _ (fun z => z.trial.map Prod.snd) (fun i => calls_miss (by simp [Pt.trial]) (by simp [Pt.trial])) (List.nodup_finRange _)]
  rw [ENNReal.ofReal_pow p0]
  simp only [odds_miss, List.map_const', List.prod_replicate, List.length_finRange]
  rfl
theorem params_honest (R : Direct RG t) (u : Setting) (C : Circuit u.G.K R.St (128 + t)) (d) (hx : R.Exact C (Size.dm d + 1)) (ho : R.Opens)
    {P : Type} (Γ : Nizk.System (fun s => (R.params u C d).R.Holds (s, (), fun _ _ => ())) V P Blk) (h : ∀ w, Γ.secret w = w ∘ .inl) :
    (R.frame V).Honest Γ fun _ => True :=
  R.toRow.honest ho _ _ _ _ fun s k _ v => ⟨(params_holds R u C d ..).2 (R.holds hx _ v), (h _).trans (R.head_eq s k)⟩
theorem aesCorrect : AesCorrect := by
  intro G RG _ t R u C d ρ hx ho ok ex P th
  have gr := params_graded R u C d hx.graded
  have hO := plain_naming (Cipher.ops_plain (P := P)) Stmt.name
  obtain ⟨hv, hA⟩ := fixed_accepts (O := naming (R := P.R) (Cipher.ops P) Stmt.name) Cipher.ops_correct hO ex gr ((), fun _ _ => ())
    (Faker.naming (Cipher.faker P) _) True 0
  obtain ⟨-, -, ca, hh, -⟩ := flatSound P.S P.R (flat_plain _ _) ((), fun _ _ => ()) (params_boolean R u C d)
  refine (R.frame _).correct _ (Proof.whole_tabled (Proof.whole_beside (Proof.whole_random ρ) whole_ideal) _)
    (params_honest R u C d hx ho _ fun _ => rfl) hv hA (fun B => ?_) _
  let : Fintype (naming (R := P.R) (Cipher.ops P) Stmt.name).C.D := inferInstanceAs (Fintype Cipher.Dg)
  refine (incomplete_all (O := naming (R := P.R) (Cipher.ops P) Stmt.name) Cipher.ops_correct hO ex gr hh ca (Cipher.tabled P)
    (Φ := Cipher.Φ P (List.finRange _)) Cipher.Φ_step Cipher.Φ_one (Even.pow_nonneg ⟨2 ^ 31, by norm_num⟩ _)
    (Cipher.Φ_start (List.nodup_finRange _) List.length_finRange th) _ _ _ _ B).trans_eq ?_
  rw [show (card (naming (R := P.R) (Cipher.ops P) Stmt.name).C.D : ℝ) = 2 ^ 256 from
    show (card Cipher.Dg : ℝ) = _ by rw [card_fun, ZMod.card, card_fin]; norm_cast]
end Vrf.Symmetric.Rows
