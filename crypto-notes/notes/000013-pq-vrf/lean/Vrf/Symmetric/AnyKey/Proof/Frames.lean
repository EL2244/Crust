import Vrf.Symmetric.AnyKey.Proof.Effort
import Vrf.Symmetric.Proof.Resalt
import Vrf.Vole.Statement.CipherNamed
/-! # Uniqueness of a frame from soundness and binding -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole Qrom Effort
open Common hiding beside right
open Quantum (Tabled)
open Nizk (World own)
variable {Q G Z W P P' K K' α : Type} {R : Q → Type} {RG : G → Type} {V : Z → Type}
theorem Effort.add_zero (e : Effort) : e.add 0 = e := by cases e <;> rfl
theorem Effort.Fits.has {e : Effort} {p : Prog Q R α} (u : e.Fits all p) (o : Q → Bool) : e.Has all o p :=
  via_self p ▸ (has_of_fits u).via fun _ => reads_call rfl (Bool.toNat_le _)
theorem val_left {Q' : Type} {R' : Q' → Type} (g : (x : Q ⊕ Q') → Two R R' x) (p : Prog Q R α) :
    val g (left p) = val (fun x => g (.inl x)) p := val_via ..
theorem val_right {Q' : Type} {R' : Q' → Type} (g : (x : Q' ⊕ Q) → Two R' R x) (p : Prog Q R α) :
    val g (Core.right p) = val (fun x => g (.inr x)) p := val_via ..
theorem calls_left_right {Q' : Type} {R' : Q' → Type} (p : Prog Q R α) : Law.Calls Sum.isRight (left (R' := R') p) 0 :=
  Nizk.calls_via_zero (fun _ => by exact Hop.calls_call _ le_rfl) p
namespace Frame
variable (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K)

theorem calls_stmt {o : Z → Bool} {n pk} (h : Law.Calls (Sum.elim (fun _ => false) o) (F.read pk) n) (x y) :
    Law.Calls (Sum.elim (fun _ => false) o) (F.stmt pk x y) n :=
  have f {α} (p : Prog G RG α) : Law.Calls (Sum.elim (fun _ => false) o) (left (R' := V) p) 0 :=
    Nizk.calls_via_zero (fun _ => by exact Hop.calls_call _ le_rfl) p
  lawCalls_bind (b := 0) h fun _ => lawCalls_bind (a := 0) (b := 0) (f _) fun _ => lawCalls_bind (a := 0) (b := 0) (f _) fun _ => trivial
/-- s bounds soundness for statements that are read for their claims, and t the chance of two openings. -/
theorem firm {E : Env _ (Two RG V)} (hE : Tabled E all) (hf : F.Forces rel) (hv : ∀ s π, NoDraw (Γ.verify s π)) {o : G ⊕ Z → Bool}
    {c₁ c₂ : ℕ} (h₁ : ∀ pk x y, Law.Calls o (F.stmt pk x y) c₁) (h₂ : ∀ s π, Law.Calls o (own (RG := RG) (Γ.verify s π)) c₂)
    {s : Effort → ℝ} (s0 : ∀ e, 0 ≤ s e) (hs : ∀ (e : Effort) B, e.Has all o B → Γ.sound E (B >>= F.told Γ) ≤ s e)
    {t : Effort → ℕ → ℝ} (ht : ∀ (e : Effort) m A, e.Fits all (A ()) → Short m A → F.ambiguous Γ E A ≤ t e m) :
    Firm (F.core Γ).toVerifier E F.truth fun e m => s (e.add (m * (c₁ + c₂))) + t e m := fun e m A u l => by
  obtain ⟨⟨c₀⟩⟩ | n := (isEmpty_or_nonempty (F.core Γ).Claim).symm
  swap
  · refine (Nizk.pr_zero E (Hop.leaves_bind (Hop.leaves_true _) fun y _ => ?_)).le.trans
      (add_nonneg (s0 _) ((Env.pr_nonneg ..).trans (ht e m A u l)))
    rcases y with _ | ⟨c, _⟩; exacts [id, n.elim c]
  refine (unique _ _ _ _ _ _ _ F rel Γ E (steady_of_tabled hE) hf hv c₀ A).trans (add_le_add ?_ (ht e m A u l))
  rw [liar_eq, ← LawfulMonad.bind_assoc]
  refine hs _ _ ((u.has o).leaves l c₀ fun y hy => lawCalls_mono ?_ (Nat.mul_le_mul_right _ hy))
  clear hy
  induction y with
  | nil => trivial
  | cons c y ih =>
    refine lawCalls_mono (lawCalls_bind (h₁ ..) fun _ => lawCalls_bind (b := y.length * (c₁ + c₂)) (h₂ ..) fun _ => ?_)
      (by rw [List.length_cons]; exact le_of_eq (by ring))
    split_ifs; exacts [trivial, ih]

section Renamed
variable [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] {read : F.PK → Prog G RG F.D} (nr : ∀ pk, NoDraw (read pk))
include nr in
theorem noDraw_flips (s) : NoDraw (F.flips read s) :=
  noDraw_map _ (noDraw_bind (nr _) fun _ => noDraw_bind (F.plain.2.1 ..) fun _ => noDraw_bind (F.plain.2.2.1 ..) fun _ => trivial)
omit [Nonempty F.D] [Nonempty F.H] [Nonempty F.X] in
theorem val_whole (g s) : val g (F.whole read s) =
    ⟨s.pk, s.x, s.y, val g (read s.pk), val g (F.point s.pk s.x), val g (F.extra s.pk s.x s.y)⟩ := by
  simp only [whole, val_bind]; rfl
theorem val_flips (g) : (fun s => val g (F.flips read s)) = flip Stmt.name fun s => val g (F.whole read s) :=
  funext fun _ => val_map ..
theorem flips_flips (g) : Function.Involutive fun s => val g (F.flips read s) := by
  rw [val_flips]; exact flip_flip (fun s => by rw [val_whole]; rfl) (fun s => by simp only [val_whole]; rfl) (fun _ => rfl)
    fun s => by simp only [val_whole]
theorem flips_name (g s) : val g (F.flips read s.name) = val g (F.whole read s) :=
  (congrFun (F.val_flips g) _).trans (flip_name (name := Stmt.name) (fun s => by simp only [val_whole]; rfl) (fun _ => rfl) s)
variable (J : Subjects V F.St)
include nr
theorem reads_relay (c) : Reads all Sum.isRight (J.world (F.flips read) c) (if c.isRight then 1 else 0) := by
  rcases c with x | z
  · exact reads_call rfl le_rfl
  simp only [Subjects.world, Subjects.relay]
  cases J.get z
  · exact reads_call rfl le_rfl
  · exact (reads_of_calls (noDraw_left (F.noDraw_flips nr _)) (calls_left_right _)).bind (n := 1) fun _ => (reads_call rfl le_rfl).map _
theorem fixed_relay (g) (p : Prog Z V α) : fixed g ((own p).via (J.world (F.flips read))) =
    fixed (fun z => g (.inr z)) (p.via (J.relay (fun s => pure (val (fun x => g (.inl x)) (F.flips read s))) call)) := by
  rw [own, via_via]
  refine (Math.fixed_via g _ (fun z => val g (J.world (F.flips read) (.inr z))) (fun z => ?_) p).trans (Math.fixed_via _ _ _ (fun z => ?_) p).symm
  · rw [via_call]; exact fixed_eq_val g (F.reads_relay nr J _).noDraw
  · simp only [Subjects.world, Subjects.relay]
    cases J.get z
    · rfl
    · simp only [Option.elim_some, pure_bind, val_bind, val_map, Math.fixed_map, Math.fixed_call, PMF.pure_map]
      rw [← val_left g]; rfl
/-- A proof that hashes names is as sound as the proof that hashes statements, if the key's data come from G. -/
theorem sound_renamed {E : Env G RG} (hE : Tabled E all) {ν} (hν : ∀ z s, (ν (J.put z s)).map (J.back z s) = ν z)
    (hr : ∀ pk, F.read pk = left (read pk)) (Γ' : Nizk.System rel V P' K') (rc : P → P')
    (hv : ∀ (σ : F.St → F.St) s π, σ s.name = s → (Γ.verify s π).via (J.relay (fun s => pure (σ s)) call) = Γ'.verify s (rc π))
    {e : Effort} {c : ℝ} (hs : ∀ B, e.Has all Sum.isRight B → Γ'.sound (beside E (.random ν)) B ≤ c) {B} (u : e.Has all Sum.isRight B) :
    Γ.sound (beside E (.random ν)) (B >>= F.told Γ) ≤ c := by
  have st (pk x y) : F.stmt pk x y = left (F.whole read ⟨pk, x, y, Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _⟩) := by
    simp only [stmt, whole, hr, left, via_bind, via_pure]
  have lv {β} (p : Prog G RG β) : (left p).via (J.world (F.flips read)) = left p := by rw [left, via_via]; simp only [via_call, Subjects.world]
  refine le_trans ?_ (hs (B.via (J.world (F.flips read)) >>= fun c => (fun s => (s, rc c.2.2.2)) <$> F.stmt c.1 c.2.1 c.2.2.1)
    (e.add_zero ▸ (u.via (F.reads_relay nr J)).bind fun c => lawCalls_map _ (st .. ▸ calls_left_right _)))
  rw [Nizk.System.sound, (J.via hE hν (F.noDraw_flips nr) F.flips_flips).pr]
  refine Normal.pr_mono (Normal.tabled_beside hE _) fun g => le_of_eq ?_
  change fixed g (Prog.via (J.world (F.flips read)) _) True = _
  simp only [via_bind, told, LawfulMonad.bind_assoc, Math.fixed_seq, pure_bind, bind_map_left, via_pure]
  congr 2; funext c
  rw [st, lv, ← st, fixed_eq_val g (F.noDraw_stmt ..), PMF.pure_bind, PMF.pure_bind, F.fixed_relay nr J, hv, own, ← Core.right, Math.fixed_right]
  rw [flips_name, st, val_left, val_whole, val_whole]
end Renamed
end Frame

/-- The slim proof with a hashed salt meets the premise. -/
theorem lean_renames (L : LeanForm) (hs : L.sa = .hashed) (a : L.R.Say) (name σ : L.R.St → L.R.St) (s π) (h : σ (name s) = s) :
    ((AsconVrf.hashSystem L a name).verify s π).via (hashedSubjects.relay (fun s => pure (σ s)) call) =
      (L.system (.fixed (S := L.S) L.R a)).verify s (recast (n' := id) π) := by
  refine (congrArg _ (if_pos trivial)).trans (.trans ?_ (if_pos trivial).symm)
  exact (verify_via (lean_blind L) (fun z hz => hashedSubjects.relay_none hz) (n' := id) (lean_sees L hs (σ := fun s => pure (σ s)) (congrArg pure h)) π).trans (via_self _)

def cipherErr (P : Cipher.Params) (k : ℕ) (n β : ℝ) : Effort → ℝ
  | .classical h => let N : ℝ := h + (2 * k + Cipher.nv P + 13 : ℕ); N * (Cipher.err P n + β) + 18 * N ^ 2 / 2 ^ 256
  | e => let W := e.work (2 * k + Cipher.nv P + 1); W * β + Select.sharedBound W (Cipher.err P n) (2 ^ 256) 12
/-- The game of Cipher.Names.cheats, for any steps O on the oracles of P. -/
def cheatsBy {P : Cipher.Params} (O : Ops P.R (Cipher.Z P) (Cipher.V P)) (A : Cipher.Names P RG) {ε : ℝ} (D : P.R.Doom ε)
    (ρ : (x : G) → PMF (RG x)) (p : Prog _ (Two (Two (Cipher.V P) RG) fun _ : Empty => Unit) (P.St × Proof (naming O A.name))) : ℝ :=
  Vole.cheats (beside (beside (Cipher.ideal P) (.random ρ)) .closed) p (fun y => left do
    let ok ← left ((naming O A.name).verify y.1 y.2); let s ← A.resolve (A.name y.1); pure (ok && decide (s = y.1))) fun y => D.False y.1 () ()
/-- Theorem B for a frame whose statements are those of P. -/
theorem Frame.sound_by {P : Cipher.Params} (O : Ops P.R (Cipher.Z P) (Cipher.V P)) [∀ x, Fintype (RG x)] (F : Frame RG (Cipher.V P) W K)
    {rel : F.St → W → Prop} (name : P.St → P.St) (Γ : Nizk.System rel _ (Proof (naming O name)) K)
    (ι : F.St ≃ P.St) (hv : ∀ s π, Γ.verify s π = (naming O name).verify (ι s) π)
    (hn : ∀ s, let t := ι.symm (name (ι s)); (t.pk, t.x, t.y) = (s.pk, s.x, s.y))
    {ε n β : ℝ} (D : P.R.Doom ε) (hD : ∀ s, (¬ ∃ w, rel s w) → D.False (ι s) () ())
    (H : ∀ (A : Cipher.Names P RG) ρ p, A.Ok →
      (∀ h : ℕ, Law.Calls (Sum.elim Sum.isLeft fun _ => false) p h → let N : ℝ := h + Cipher.nv P + A.n + 13
        cheatsBy O A D ρ p ≤ N * (Cipher.err P n + β) + 18 * N ^ 2 / 2 ^ 256 + 1 / 2 ^ 1000) ∧
      ∀ a (q d h : ℕ), Tabled Env.closed a → Select.Player a Sum.isLeft q d h p → let W := Core.work q d (h + Cipher.nv P + A.n + 1)
        cheatsBy O A D ρ p ≤ W * β + Select.sharedBound W (Cipher.err P n) (2 ^ 256) 12 + 1 / 2 ^ 1000)
    {k : ℕ} (hk : k ≤ 2 ^ 64) (h₁ : ∀ pk x y, Law.Calls Sum.isRight (F.stmt pk x y) k)
    (h₀ : ∀ pk x y, Law.Calls (Sum.elim (fun _ => false) Sum.isLeft) (F.stmt pk x y) 0) (ρ) (e : Effort) (B) (u : e.Has all Sum.isRight B) :
    Γ.sound (beside (.random ρ) (Cipher.ideal P)) (B >>= F.told Γ) ≤ cipherErr P k n β e + 1 / 2 ^ 1000 := by
  have sw {β} {p : World RG (Cipher.V P) β} {m} {o : Cipher.Z P → Bool} (h : Law.Calls (Sum.elim (fun _ => false) o) p m) :
      Law.Calls (Sum.elim o fun _ => false) (p.via Proof.swap) m := by
    simpa only [one_mul] using Hop.calls_via (k := 1) (c' := Sum.elim o fun _ => false) (r := Proof.swap) h
      fun | .inl _ => Hop.calls_call _ le_rfl | .inr _ => Hop.calls_call _ (by simp)
  have r : (Sum.isRight : G ⊕ Cipher.Z P → Bool) = Sum.elim (fun _ => false) all := funext fun | .inl _ | .inr _ => rfl
  have l : (Sum.isLeft : Cipher.Z P ⊕ G → Bool) = Sum.elim all fun _ => false := funext fun | .inl _ | .inr _ => rfl
  let A : Cipher.Names P RG := ⟨name, fun s => let t := ι.symm s; ι <$> (F.stmt t.pk t.x t.y).via Proof.swap, k⟩
  have ok : A.Ok := ⟨fun _ => noDraw_map _ (Hop.noDraw_via (F.noDraw_stmt ..) fun | .inl _ | .inr _ => fun _ => trivial),
    fun _ => lawCalls_map _ (l ▸ sw (r ▸ h₁ ..)), hk, fun _ => lawCalls_map _ (sw (h₀ ..))⟩
  let m : (c : G ⊕ Cipher.Z P) → Prog _ (Two (Two (Cipher.V P) RG) fun _ : Empty => Unit) _ := fun c => left (Proof.swap c)
  let p := (fun y => (ι y.1, y.2)) <$> (B >>= F.told Γ).via m
  have hp : (e.add k).Has all (Sum.elim Sum.isLeft fun _ => false) p :=
    ((u.bind (f := F.told Γ) fun _ => lawCalls_bind (b := 0) (h₁ ..) fun _ => by trivial).via (f := m)
      fun | .inl _ => reads_call rfl le_rfl | .inr _ => reads_call rfl le_rfl).map _
  have le : Γ.sound (beside (.random ρ) (Cipher.ideal P)) (B >>= F.told Γ) ≤ cheatsBy O A D ρ p := by
    rw [Nizk.System.sound, (Via.swap.trans (Via.left (E' := Env.closed))).pr]
    refine Normal.pr_mono (Proof.whole_tabled (Proof.whole_beside (Proof.whole_beside (Proof.whole_beside (Proof.whole_random _)
      (Proof.whole_beside (Proof.whole_table ..) (Proof.whole_table ..))) (Proof.whole_random _)) (Proof.whole_fixed _)) _) fun g => ?_
    change fixed g (Prog.via m _) True ≤ _
    simp only [p, via_bind, Frame.told, LawfulMonad.bind_assoc, Math.fixed_seq, pure_bind, bind_map_left, via_pure, ← mean_ind_true,
      mean_bind, Math.fixed_left, Math.fixed_pure, mean_pure]
    refine mean_mono _ fun c _ => mean_mono _ fun s hs => ?_
    have e₁ : fixed g ((own (Γ.verify s c.2.2.2)).via m) = fixed (fun z => g (.inl (.inl z))) ((naming O name).verify (ι s) c.2.2.2) := by
      rw [hv, own, via_via]; exact Math.fixed_via g _ _ (fun z => by rw [via_call]; rfl) _
    have v (pk x y) : fixed (fun x => g (.inl x)) ((F.stmt pk x y).via Proof.swap) = fixed g ((F.stmt pk x y).via m) := by
      rw [← Math.fixed_left g, left, via_via]; rfl
    have n (pk x y) : NoDraw ((F.stmt pk x y).via m) := Hop.noDraw_via (F.noDraw_stmt ..) fun | .inl _ | .inr _ => fun _ => trivial
    have e₂ : fixed (fun x => g (.inl x)) (A.resolve (A.name (ι s))) = .pure (ι s) := by
      obtain ⟨a, b, c'⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using hn s
      have hs := (mem_fixed_val g (n ..)).1 hs
      have : (s.pk, s.x, s.y) = (c.1, c.2.1, c.2.2.1) := by rw [hs]; simp only [Frame.stmt, via_bind, val_bind]; rfl
      obtain ⟨a', b', c''⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using this
      simp only [A, Math.fixed_map, v, a, b, c', a', b', c'', fixed_eq_val g (n ..), PMF.pure_map, ← hs]
    rw [e₁, e₂]
    refine mean_mono _ fun ok _ => ?_
    rw [mean_pure]
    exact ind_mono fun h => ⟨by simp [h.1], hD s h.2⟩
  refine le.trans ?_
  have := H A ρ p ok
  cases e with
  | classical h =>
    refine (this.1 _ hp).trans (le_of_eq ?_)
    have : ((h + k : ℕ) + Cipher.nv P + k + 13 : ℝ) = h + (2 * k + Cipher.nv P + 13 : ℕ) := by push_cast; ring
    simp only [cipherErr, Effort.work, A, this]
  | quantum q d h =>
    refine (this.2 all q d (h + k) (Proof.whole_tabled (Proof.whole_fixed _) _) ?_).trans (le_of_eq ?_)
    · have : (Sum.elim all all : (Cipher.Z P ⊕ G) ⊕ Empty → Bool) = all := funext fun | .inl _ | .inr _ => rfl
      rw [Select.Player, this]; exact hp
    · have : ((h + k : ℕ) + Cipher.nv P + k + 1 : ℝ) = (h + (2 * k + Cipher.nv P + 1) : ℕ) := by push_cast; ring
      simp only [cipherErr, Effort.work, A, this]
theorem Frame.sound_cipher (H : Cipher.SoundNamed) {P : Cipher.Params} [∀ x, Fintype (RG x)] (F : Frame RG (Cipher.V P) W K)
    {rel : F.St → W → Prop} (name : P.St → P.St) (Γ : Nizk.System rel _ (Proof (naming (R := P.R) (Cipher.ops P) name)) K)
    (ι : F.St ≃ P.St) (hv : ∀ s π, Γ.verify s π = (naming (R := P.R) (Cipher.ops P) name).verify (ι s) π)
    (hn : ∀ s, let t := ι.symm (name (ι s)); (t.pk, t.x, t.y) = (s.pk, s.x, s.y))
    {ε n β : ℝ} (D : P.R.Doom ε) (hD : ∀ s, (¬ ∃ w, rel s w) → D.False (ι s) () ()) (hP : P.Sound) (hA : Aes.Holds P.G (2 ^ P.c) n β)
    {k : ℕ} (hk : k ≤ 2 ^ 64) (h₁ : ∀ pk x y, Law.Calls Sum.isRight (F.stmt pk x y) k)
    (h₀ : ∀ pk x y, Law.Calls (Sum.elim (fun _ => false) Sum.isLeft) (F.stmt pk x y) 0) (ρ) (e : Effort) (B) (u : e.Has all Sum.isRight B) :
    Γ.sound (beside (.random ρ) (Cipher.ideal P)) (B >>= F.told Γ) ≤ cipherErr P k n β e + 1 / 2 ^ 1000 :=
  F.sound_by _ name Γ ι hv hn D hD (fun A ρ p => H P ε n β D G Empty RG _ A ρ .closed p hP hA) hk h₁ h₀ ρ e B u
end Vrf.Symmetric
