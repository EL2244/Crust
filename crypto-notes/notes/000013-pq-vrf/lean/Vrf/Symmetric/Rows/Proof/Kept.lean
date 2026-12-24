import Vrf.Symmetric.Rows.Statement.QuantumServed
import Vrf.Symmetric.Rows.Proof.EndingRows
import Vrf.Symmetric.Rows.Proof.UpTo
/-! # Uniqueness of the schemes of the quantum theorems -/
noncomputable section
namespace Vrf.Symmetric.Rows
open Classical Vrf.Core Vole Qrom Effort Fintype AsconVrf
open Common hiding beside right
variable {G G' Z W P K : Type} {RG : G → Type} {RG' : G' → Type} {V : Z → Type} {m : ℕ}
theorem kept_of {R : Row RG m} {E₀ : Env G RG} {F : Frame RG' V W K} {rel rel' : F.St → W → Prop} {Γ : Nizk.System rel V P K}
    (Γ' : Nizk.System rel' V P K) (hv : Γ.verify = Γ'.verify) {E : Env _ (Two RG' V)} (hE : Quantum.Tabled E all) (hf : F.Forces rel') {nv : ℕ}
    (br : ∀ s π, Brief (Γ'.verify s π) nv) (st : ∀ pk x y, Law.Calls Sum.isRight (F.stmt pk x y) 0) {s : Effort → ℝ} (s0 : ∀ e, 0 ≤ s e)
    (hs : ∀ (e : Effort) B, e.Has all Sum.isRight B → Γ'.sound E B ≤ s e) {b : Effort → ℕ → ℝ} (hb : ∀ e k, s (e.add (k * nv)) = b e k)
    (am : ∀ o n ε, R.Binds E₀ o n ε → ∀ (e : Effort) k A, e.Fits all (A ()) → Short k A → F.ambiguous Γ' E A ≤ e.work (n * k) * ε) :
    Kept R E₀ F Γ (F.scheme Γ _).toVerifier E b := by
  have one (e : Effort) k A (u : e.Fits all (A ())) (l : Short k A) : (F.core Γ').wrong E F.truth A ≤ b e k + F.ambiguous Γ' E A := by
    by_cases c : Nonempty (F.core Γ').Claim
    · refine (unique _ _ _ _ _ _ _ F rel' Γ' E (steady_of_tabled hE) hf (fun s π => (br s π).1) c.some A).trans (add_le_add_left ?_ _)
      rw [Frame.liar_eq, ← LawfulMonad.bind_assoc, ← hb]
      refine hs _ _ (told_has F Γ' ((u.has _).leaves l c.some fun y hy => lawCalls_mono ?_ (Nat.mul_le_mul_right _ hy)) st)
      clear hy
      induction y with
      | nil => trivial
      | cons c y ih =>
        refine lawCalls_mono (lawCalls_bind (st ..) fun _ => lawCalls_bind (b := y.length * nv) (calls_own (br ..)) fun _ => ?_)
          (by rw [List.length_cons]; exact le_of_eq (by ring))
        split_ifs; exacts [trivial, ih]
    · refine (Nizk.pr_zero _ (Hop.leaves_bind (Hop.leaves_true _) fun y _ => ?_)).trans_le (add_nonneg (hb e k ▸ s0 _) (Env.pr_nonneg ..))
      cases y with
      | nil => exact id
      | cons a _ => exact (c ⟨a⟩).elim
  cases Γ; cases Γ'; cases hv
  exact ⟨rfl, fromValues _ _ _ _ _ _ _ _ _ _ _ _ _ _ hE one, fun o n ε h =>
    anyKey_of_firm hE (fun e k A u l => (one e k A u l).trans (add_le_add_right (am o n ε h e k A u l) _)) _⟩
theorem run_nonneg (k : ℕ) (e : Effort) : 0 ≤ e.work k / 2 ^ 128 := div_nonneg (work_nonneg _) (by positivity)
theorem run_eq (nv) (e : Effort) (k) : (e.add (k * nv)).work (2 * nv) / 2 ^ 128 = runErr nv e k := by simp only [runErr, work_add, ← add_mul]
theorem lean_nonneg (nv) (e : Effort) : 0 ≤ Symmetric.leanErr nv e := by
  have := e.work_nonneg nv; have := e.work_nonneg (2 * nv)
  cases e <;> simp only [Symmetric.leanErr, boundTwo, Select.chainBound] <;> positivity
theorem sound_digests (L : LeanForm) {St : Type} (U : Vole.Outer (S := L.S) L.R St W K) (M once t) (E : Env _ (Two RG _)) (B) :
    (L.ops.system M U once t).sound E B = (L.system U).sound E B := rfl
section
variable {E : Env G RG} {Γ : Gadget} {d c b : ℕ} {z : Sizes} {co : Coins z.Key z.Sent} (hE : Whole E)
include hE
section
variable {t : ℕ} {R : Direct RG t} {C : Circuit Γ.K R.St (128 + t)} {sa : Salting R.St z.Sent z.Salt} (y₀ : R.Val) (hx : R.Exact C (Size.dm d + 1)) (hp : Runs Γ d c b z)
include hx hp
omit hE hx in
theorem told_page : let L := R.form Γ C d c z co sa; L.toForm.Page b ∧ L.toForm.Ground b ∧ ∃ y ∈ Count.sets, L.Shaped y :=
  ⟨⟨hp.field, rfl, card_chal (sets_pos _ hp.set) hp.lead hp.depth, hp.points, hp.exact.inj⟩,
    by rw [Form.Ground, Form.d, dm_eq hp.degree, mul_comm (2 ^ b)]; exact hp.ground, _, hp.set, rfl, by simp, hp.depth⟩
theorem told_run (e) : let L := R.form Γ C d c z co sa; let D := R.told Γ C d c z co sa (running (S := L.S) L.R L.X e) e rfl y₀
    Kept R.toRow E D.F D.Γ (D.scheme.hashed _).toVerifier (Nizk.rom E Pt.law) (runErr (nv L.S L.R)) := by
  intro L D
  have tE := Proof.whole_tabled hE all
  obtain ⟨hP, hG, sh⟩ := told_page (R := R) (C := C) (co := co) (sa := sa) hp
  rw [rom_eq]
  exact kept_of ((L.running e).system D.M (.fixed (S := L.S) L.R ((), fun _ _ => ())) co.once 0) (by rfl) (Normal.tabled_beside tE _)
    (R.forces hx _ fun _ _ h => h) (nv := nv L.S L.R) (fun _ _ => by exact brief_verify (small_run L e) ..) (R.toRow.stmt_free _ _)
    (s := fun e => e.work (2 * nv L.S L.R) / 2 ^ 128) (run_nonneg _)
    (fun e' B u => running_sound L hP hG sh (card_fin _) (C.graded hx.graded) C.flat C.boolean _ tE e _ _ _ e' _ u) (run_eq _)
    fun _ _ _ h => h.le (Quantum.Lifting.tabled_random ..) _ _ _
theorem told_digests (hs : z.binds ∨ sa.Room (2 ^ 256)) : let L := R.form Γ C d c z co sa
    let D := R.told Γ C d c z co sa (digests (S := L.S) L.R L.X) id rfl y₀
    Kept R.toRow E D.F D.Γ (D.scheme.hashed _).toVerifier (Nizk.rom E Pt.law) (leanErr (nv L.S L.R)) := by
  intro L D
  have tE := Proof.whole_tabled hE all
  obtain ⟨hP, hG, sh⟩ := told_page (R := R) (C := C) (co := co) (sa := sa) hp
  rw [rom_eq]
  refine kept_of (L.ops.system D.M (.fixed (S := L.S) L.R ((), fun _ _ => ())) co.once 0) ?_ (Normal.tabled_beside tE _)
    ?_ (nv := nv L.S L.R) (fun _ _ => ?_) (R.toRow.stmt_free _ _) (s := Symmetric.leanErr (nv L.S L.R)) (lean_nonneg _) (fun e B u => ?_)
    (fun e k => (leanErr_eq _ e k).symm) fun _ _ _ h => ?_
  · rfl
  · exact R.forces hx _ fun _ _ h => h
  · exact brief_verify L.small ..
  · exact (sound_digests L ..).trans_le (lean_sound L hP hG sh (card_fin _) (C.graded hx.graded) C.flat C.boolean _ tE hs e B u)
  · exact h.le (Quantum.Lifting.tabled_random ..) _ _ _
end
end
theorem all_all {A B : Type} : Sum.elim Qrom.all Qrom.all = (Qrom.all : A ⊕ B → Bool) := funext fun | .inl _ | .inr _ => rfl
theorem toldKept : ToldKept := fun _ _ _ _ _ _ _ _ _ _ _ _ _ y₀ hE hx hp => ⟨told_run hE y₀ hx hp, told_digests hE y₀ hx hp⟩
theorem endedKept : EndedKept := by
  intro G RG E t R Γ C d c b z co sa μ e y₀ hE hx hp L D nz ok
  have tE := Proof.whole_tabled hE all
  obtain ⟨hP, hG, -⟩ := told_page (R := R) (C := C) (co := co) (sa := sa) hp
  rw [rom_eq]
  refine kept_of ((L.runsAt μ e).system D.M (.fixed (S := L.S) L.R ((), fun _ _ => ())) co.once 0) (by rfl) (Normal.tabled_beside tE _)
    (R.forces hx _ fun _ _ h => h) (nv := nv L.S L.R) (fun _ _ => by exact brief_verify (small_end L μ e) ..) (R.toRow.stmt_free _ _)
    (s := fun e => e.work (2 * nv L.S L.R) / 2 ^ 128) (run_nonneg _) (fun e' B u => ?_) (run_eq _)
    fun _ _ _ h => h.le (Quantum.Lifting.tabled_random ..) _ _ _
  have := (toSystem _ _ _ _ _ _ _ (L.runsAt μ e) D.M (.fixed (S := L.S) L.R ((), fun _ _ => ())) co.once 0 _ (weaker (failing L.R rfl)) _ G RG E all
    _ _ _ _ (flatSound L.S L.R C.flat _ C.boolean).1 tE (by rw [all_all]; exact u.counted)).1 _
    (sound_plain (fun _ _ k => nz (by rw [k])) ((leanEndQuantum.2.2.1 L μ b _ ok hP hG (card_fin _) (C.graded hx.graded) _ hp.set
      ⟨rfl, by simp [L], hp.depth⟩).1 e))
  simp only [Vole.work, work_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this ⊢
  exact this
end Vrf.Symmetric.Rows
