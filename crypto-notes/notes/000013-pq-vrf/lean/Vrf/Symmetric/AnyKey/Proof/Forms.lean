import Vrf.Symmetric.AnyKey.Proof.Frames
import Vrf.Vole.Sound.Figures
import Vrf.Symmetric.Proof.Plain
/-! # Soundness and counts of calls for the forms in use -/
noncomputable section
namespace Vrf.Symmetric
open Classical Vrf.Core Vole Qrom Effort Fintype
open Common hiding beside right
open Quantum (Tabled)
open Nizk (World own)
variable {G Z : Type} {RG : G → Type} {V : Z → Type}
theorem calls_own {o : G ⊕ Z → Bool} {α n} {p : Prog Z V α} (h : Brief p n) : Law.Calls o (own (RG := RG) p) n := by
  simpa only [one_mul, own] using Hop.calls_via (k := 1) (c' := o) h.2.law fun _ => Hop.calls_one _
theorem small_naming {S : Shape} {R : Rel S.K S.Wit S.Pad} {O : Ops R Z V} (h : O.Small) (n : R.St → R.St) : (naming O n).Small :=
  ⟨h.1, h.2, h.3, h.4, h.5, fun _ => h.6 _, fun _ => h.7 _, h.8, h.9, fun _ => h.10 _, h.11, h.12, h.13, h.14, h.15, h.16, h.17⟩
theorem brief_verify {S : Shape} {R : Rel S.K S.Wit S.Pad} {O : Ops R Z V} (h : O.Small) (F a once t s π) :
    Brief ((O.system F (.fixed R a) once t).verify s π) (nv S R) := by
  rw [show (O.system F (.fixed R a) once t).verify s π = O.verify s π from if_pos trivial]
  exact (h.verify s π).mono (le_trans (by omega) (le_nv S R))
/-- A doom with a larger share. -/
def weaker {K W P : Type} [Field K] {R : Rel K W P} (D : R.Doom 0) : R.Doom (2 ^ (-128 : ℤ)) :=
  ⟨D.doomed, fun s m x l a b c => (D.step s m x l a b c).trans (by gcongr; positivity), D.last⟩

def leanErr (nv : ℕ) : Effort → ℝ
  | .classical h => boundTwo (h + nv)
  | e => let W := e.work (2 * nv); W / 2 ^ 134 + Select.chainBound W (1 / 2 ^ 128) (2 ^ 256) 4
section LeanForm
variable (L : LeanForm) {b : ℕ} (hP : L.toForm.Page b) (hG : L.toForm.Ground b) (hy : ∃ y ∈ Count.sets, L.Shaped y) (hH : card L.Head = 128)
  (hR : L.R.Graded (L.dm + 1)) (hF : Flat L.R) (hB : L.R.Boolean) (a : L.R.Say) {E : Env G RG} (hE : Tabled E all)
include hP hG hy hH hR hF hB hE
/-- The slim proof with digests. -/
theorem lean_sound (hs : L.z.binds ∨ L.sa.Room (2 ^ 256)) (e : Effort) (B) (u : e.Has all Sum.isRight B) :
    (L.system (.fixed (S := L.S) L.R a)).sound (beside E (.random Pt.law)) B ≤ leanErr (nv L.S L.R) e := by
  obtain ⟨y, hy, sh⟩ := hy
  cases e with
  | classical h =>
    have := (((theorem2 L b hP hG hs hH hR).2 y hy sh).2 ⟨hF.1, hF.2, hF.3, hF.4⟩ hB a).2 G RG E B h u
    rwa [Nizk.System.sound, (Via.rom _).pr, via_self] at this
  | quantum q d h =>
    have := (toSystem _ _ _ _ _ _ _ L.ops L.faker (.fixed (S := L.S) L.R a) L.co.once L.t _ (weaker (failing L.R hF.more)) _ G RG E all B q d h
      (flatSound L.S L.R hF a hB).1 hE (by rwa [show Sum.elim Qrom.all Qrom.all = Qrom.all from funext fun | .inl _ | .inr _ => rfl])).1 _
      ((leanQuantum.2.2 L b _ hP hG hH hR y hy sh).2 hs)
    simp only [Vole.work, hF.more, zero_add] at this
    simp only [leanErr, Effort.work, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; exact this
/-- The slim proof with a running transcript. -/
theorem running_sound (c F once t) (e : Effort) (B) (u : e.Has all Sum.isRight B) :
    ((L.running c).system F (.fixed (S := L.S) L.R a) once t).sound (beside E (.random Pt.law)) B ≤ e.work (2 * nv L.S L.R) / 2 ^ 128 := by
  obtain ⟨y, hy, sh⟩ := hy
  have := (toSystem _ _ _ _ _ _ _ (L.running c) F (.fixed (S := L.S) L.R a) once t _ (weaker (failing L.R hF.more)) _ G RG E all B _ _ _
    (flatSound L.S L.R hF a hB).1 hE (by rw [show Sum.elim Qrom.all Qrom.all = Qrom.all from funext fun | .inl _ | .inr _ => rfl]; exact u.counted)).1 _
    ((leanQuantum.2.2 L b _ hP hG hH hR y hy sh).1 c)
  simpa only [Vole.work, work_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using this
end LeanForm

section Cipher
variable {P : Cipher.Params}
theorem brief_regrow {H : Type} {T : (n : ℕ) → Idx n → Bits H → Prog Z V (Bits H)} (hT : ∀ n p s, Brief (T n p s) 2) (n hid sib) :
    Brief (regrowTree T n hid sib) (2 ^ (n + 1) * 2) := by
  induction n with
  | zero => exact .pure _ _
  | succ n ih =>
    refine ((ih ..).bind (b := 2 ^ (n + 1) * 2) fun _ => ?_).bind_le (fun _ => .pure _ 0) (by omega)
    exact (Brief.all fun p => .ite (.pure _ 2) (hT n p _)).bind_le (fun _ => .pure _ 0) (by simp [ZMod.card])
theorem brief_hash (z : Cipher.Pt P) : Brief (Cipher.hash z) 1 := .call (V := Cipher.V P) (.inl z)
theorem brief_aes256 (k x) : Brief (Cipher.aes256 (P := P) k x) 1 := .call (V := Cipher.V P) (.inr (.inr _))
theorem brief_under (σ a x) : Brief (Cipher.under (P := P) σ a x) 2 := (brief_aes256 ..).bind fun k => .call (V := Cipher.V P) (.inr (.inl (k, true, x)))
theorem brief_leaf (σ i j s) : Brief (Cipher.leaf P σ i j s) (2 * Cipher.blocks P i + 2) := by
  unfold Cipher.leaf
  exact (brief_under ..).bind_le (fun _ => (Brief.all fun _ => brief_under ..).bind fun _ => .pure _ 0) (by simp; omega)
attribute [local irreducible] Brief
theorem brief_recover (n : P.St → P.St) (π σ) : Brief ((naming (R := P.R) (Cipher.ops P) n).recover σ π)
    (∑ i, 2 ^ (P.G.n i + 1) * (2 * Cipher.blocks P i + 4) + 4 * card P.G.E) := by
  refine Brief.bind_le ((Brief.allD_sum fun i => brief_regrow (fun _ _ _ => (brief_under ..).map _) ..).map _)
    (b := ∑ x : Σ i, Idx (P.G.n i), (2 * Cipher.blocks P x.1 + 2) + (card P.G.E * 4 + 0)) (fun y => ?_) (le_of_eq ?_)
  · rcases y with _ | y
    · exact .pure _ _
    exact (Brief.allD_sum fun x => .ite (.pure _ _) (brief_leaf ..)).bind fun _ =>
      (Brief.all fun _ => (brief_under ..).bind fun _ => (brief_under ..).bind fun _ => .pure _ 0).bind fun _ => .pure _ 0
  · rw [Fintype.sum_sigma, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by simp [ZMod.card]; ring
    · ring
theorem brief_one (h) : Brief ((Cipher.chain P).one h) (4 * (128 + P.tl + P.dm + P.nq)) := by
  refine Brief.map _ ((Brief.all (ι := Fin 4 × P.R.Col) fun _ => brief_aes256 ..).mono ?_)
  simp only [card_prod, card_sum, card_fin, card_of_isEmpty, mul_one]
  exact le_of_eq (by rw [show card P.R.NQ = P.nq from card_fin _]; ring)
theorem brief_first (s σ f m) : Brief ((Cipher.chain P).first s σ f m) 9 :=
  Brief.bind_le (Brief.all (ι := Fin 8) fun _ => brief_hash _) (fun _ => brief_hash _) (by simp)
theorem brief_chi (h) : Brief ((Cipher.chain P).chi h) P.nh :=
  (Brief.all (f := fun k : Fin P.nh => P.toK <$> Cipher.aes256 h k) fun _ => (brief_aes256 ..).map _).mono (by simp)
theorem brief_last (h i) : Brief ((Cipher.chain P).last h i) 2 :=
  (brief_aes256 ..).bind_le (fun _ => .ite ((brief_hash _).map _) (.pure _ _)) le_rfl
theorem brief_flat {S : Shape} {R : Rel S.K S.Wit S.Pad} (O : Ops R Z V) (hm : R.more = 0) {s π} {a b c d e f g h : ℕ}
    (salt : Brief (O.salt s π.sent) a) (recover : ∀ σ, Brief (O.recover σ π) b) (first : ∀ σ x m, Brief (O.C.first s σ x m) c)
    (one : ∀ x, Brief (O.C.one x) d) (second : ∀ x α β m, Brief (O.C.second x α β m) e) (chi : ∀ x, Brief (O.C.chi x) f)
    (third : ∀ x y z, Brief (O.C.third x y z) g) (last : ∀ x i, Brief (O.C.last x i) h) :
    Brief (O.verify s π) (a + (b + (c + (d + (e + (0 + (f + g)))) + (h + 0)))) := by
  have r (k) (hk : k = 0) (x y z) : Brief (O.C.rounds k x y z) 0 := by subst hk; exact .pure _ _
  refine salt.bind fun σ => (recover σ).bind fun y => ?_
  rcases y with _ | y
  · exact .pure _ _
  exact ((first ..).bind fun _ => (one _).bind fun _ => (second ..).bind fun _ => (r _ hm ..).bind fun _ =>
    (chi _).bind fun _ => third ..).bind fun _ => (last ..).bind fun _ => .pure _ 0
theorem brief_cipher (n : P.St → P.St) (s π) : Brief ((naming (R := P.R) (Cipher.ops P) n).verify s π) (Cipher.nv P) :=
  (brief_flat _ rfl (brief_hash (.salt (n s))) (brief_recover n π) (brief_first (n s)) brief_one (fun x α β _ => brief_hash (.second x α β))
    brief_chi (fun x y z => brief_hash (.third x y z)) brief_last).mono (by unfold Cipher.nv; omega)
end Cipher
end Vrf.Symmetric
