import VrfRefine.AsconRing.Proof.Model
import Vrf.Vole.Proof.CompleteTrees
import Vrf.Vole.Proof.CompleteRun
import Vrf.Ring.Proof.Instance
import Vrf.Ring.Witness.Code
/-! # The model's prover at fixed tables -/
set_option linter.unusedSectionVars false
noncomputable section
namespace VrfRefine.AsconRing
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar Classical Finset ascon_ring_vrf Vrf.Ring Vrf.Ring.Code Vrf.Vole Vrf.Math
open VrfRefine.Primitives (el)
open Common (Bytes)
open Vrf.Vole (val)

/-- All that the prover computes before its search, from the tapes τ, the string w and the coins n. -/
structure Course (T : Tables) (s : W.R.St) (w : Vrf.Vole.Bits (Wire c10)) (n : ℕ) (τ : W.S.Tapes) where
  (σ h1 h2 h3 : BitVec 256) (r : W.S.Rows) (y : W.S.Mask → Gf 128) (fix : W.S.Fix) (γ : G.E → Vrf.Vole.Bits W.S.Mask) (u v : W.S.Tags)
  (α : Fin 4 → Gf 128) (a : Fin 8 → Gf 128)
  hσ : σ = T.g (.salt s (word n 0 128))
  hr : r = fun p => (∑ j with j p.2 = 1, strAt τ p.1 j : Str)
  hy : y = fun m => Gadget.mask (S := G) (fun p => (∑ j, strAt τ p.1.1 j).2 m p.1.2) fun b => bit n (384 + 8 * mask m + b)
  hfix : ∀ i k, fix.1 i k = w k + (∑ j, strAt τ i j).1 (.inr k)
  hγ : ∀ e m, γ e m = hashes T σ (Shape.label (S := W.S) r) e m + hashes T σ (fun e => Shape.label (S := W.S) r e + w) e m + G.f e (y m)
  hu : u = (up (Sum.elim 0 w : Vrf.Vole.Bits W.S.Wit) fun a => y (.inr a), fun m => y (.inl m))
  hv : v = Shape.tags (S := W.S) r (hashes T σ (Shape.label (S := W.S) r))
  hh1 : h1 = T.g (.first none σ (fun i j => (τ i j).1, fix, γ) ())
  hα : α = Rel.lines (S := W.S) W.R (T.g (.one h1)).1 u Empty.elim
  hh2 : h2 = T.g (.second h1 α (Rel.lines (S := W.S) W.R (T.g (.one h1)).1 v Empty.elim) ())
  ha : a = fun k => Rel.coeffA (S := W.S) (weighed T s h2) u v (k.val + 1)
  hh3 : h3 = T.g (.third h2 a (Rel.coeffA (S := W.S) (weighed T s h2) u v 0))
variable {T : Tables} {s w n τ} (C : Course T s w n τ) (ν : ℕ → BitVec 128)
/-- The proof, if the search ends at i. -/
def Course.proof (i : Fin (2 ^ 32)) : Proof W.ops :=
  let c := drawn T C.h3 i
  ⟨word n 0 128, C.fix, C.γ, (opened c).map ν, fun g => (τ g (Gadget.part c g)).1, (), C.α, (), fun _ => (), C.a, c, i⟩
theorem rows_zero (s) (τ : W.S.Tapes) : Shape.rows (S := W.S) s τ 0 = fun p => (∑ j with j p.2 = 1, strAt τ p.1 j : Str) := funext fun p => by
  have : ∀ y : ZMod 2, y ≠ 0 ↔ y = 1 := by decide
  rw [Shape.rows, spot_eq]
  exact sum_congr (filter_congr fun j _ => this _) fun _ _ => rfl
theorem commit_of {Z : Type} {V : Z → Type} {O : Ops (S := W.S) W.R Z V} (g) {w σ k seeds} {t : W.S.Tapes} {H : G.E → _ → Vrf.Vole.Bits W.S.Mask}
    (e1 : val g (O.T.grow σ k.1 (w ∘ .inl)) = seeds) (e2 : ∀ i j, val g (O.leaf σ i j (seeds i j)) = t i j)
    (e3 : ∀ c e l, val g (O.hash σ c e l) = H e l) {r y f γ u v} (hr : r = Shape.rows seeds t 0) (hy : y = masks seeds t k.2)
    (hf : f = fixes seeds t w k.2) (hγ : γ = fun e m => H e (Shape.label r e) m + H e (Shape.label r e + W.S.cut w) m + W.S.f e (y m))
    (hu : u = (up w fun a => y (.inr a), fun m => y (.inl m))) (hv : v = Shape.tags r fun e => H e (Shape.label r e)) :
    val g (O.commit w σ k) = ((fun i j => (t i j).1, f, γ), fun a => y (.inr a), u, v) := by
  subst hr hy hf hγ hu hv
  simp only [Ops.commit, val_bind, val_pure, val_all, val_allD, e1, e2, e3, slopes]
theorem recover_of {S : Shape} {R : Vrf.Vole.Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} {O : Ops R Z V} (g) {short} (hT : O.T.Correct short)
    (hS : S.Exact) {w σ k f p u v} (hc : val g (O.commit w σ k) = (f, p, u, v)) (π : Proof O)
    (ho : val g (O.T.reveal σ k.1 (w ∘ .inl) π.later.c) = some π.opening) (e : (π.fix, π.garbled) = f.2)
    (e' : ∀ i, π.hidden i = f.1 i (Gadget.part π.later.c i)) : val g (O.recover σ π) = some (f, v + S.lift π.later.c • u) := by
  rw [Ops.val_recover g hT hS w σ k π ho (by rw [hc]; exact e) (by rw [hc]; exact e'), hc]
theorem fixes_eq (z) (τ : W.S.Tapes) (w k) (i) (x) : (fixes (S := W.S) z τ (Sum.elim 0 w) k).1 i x = w x + (∑ j, strAt τ i j).1 (.inr x) := by
  simp only [fixes, share_eq, Sum.elim_inr]
theorem masks_eq (z) (τ : W.S.Tapes) (k) : masks (S := W.S) z τ k =
    fun m => Gadget.mask (S := G) (fun p => (∑ j, strAt τ p.1.1 j).2 m p.1.2) (k m) := funext fun m => by simp only [masks, share_eq]
/-- The coins. -/
abbrev coinsOf (n : ℕ) : W.ops.T.Tops × (W.S.Mask → Vrf.Vole.Bits W.S.Spare) :=
  ((word n 128 128, word n 256 128), fun m b => bit n (384 + 8 * mask m + b))
theorem Course.talk_val : val T.g (W.ops.C.talk s C.σ (fun i j => (τ i j).1, C.fix, C.γ) () (fun _ => ()) C.u C.v) =
    (C.h3, fun c i => ⟨(), C.α, (), fun _ => (), C.a, c, i⟩) := by
  have em : ∀ f : Empty → Gf 128, f = Empty.elim := fun f => funext fun e => e.elim
  rw [C.hh3, C.ha, C.hh2, C.hα, C.hh1]
  simp only [Chain.talk, val_bind, val_pure]
  exact congrArg₂ (fun (f f' : Empty → Gf 128) =>
    let h1 := T.g (.first none C.σ (fun i j => (τ i j).1, C.fix, C.γ) ()); let α := Rel.lines (S := W.S) W.R (T.g (.one h1)).1 C.u f
    let h2 := T.g (.second h1 α (Rel.lines (S := W.S) W.R (T.g (.one h1)).1 C.v f') ()); let A := Rel.coeffA (S := W.S) (weighed T s h2) C.u C.v
    ((T.g (.third h2 (fun k => A (k.val + 1)) (A 0)), fun c i => ⟨(), α, (), fun _ => (), fun k => A (k.val + 1), c, i⟩) :
      W.ops.C.D × (G.Chal → Fin W.ops.C.counters → W.ops.C.Later))) (em _) (em _)
variable {ν} (ha : ν 2 = word n 128 128) (hb : ν 3 = word n 256 128) (k2 : Kids T.g (expandAt C.σ) ν 2)
  (k3 : Kids T.g (expandAt C.σ) ν 3) (hτ : ∀ i j, τ i j = T.g (.leaf C.σ i j (ν (spotOf ⟨i, j⟩))))
include ha hb k2 k3 hτ
theorem Course.commit_val : val T.g (W.ops.commit (Sum.elim 0 w) C.σ (coinsOf n)) =
    ((fun i j => (τ i j).1, C.fix, C.γ), fun a => C.y (.inr a), C.u, C.v) := by
  exact commit_of (O := W.ops) T.g (H := fun e l => T.g (.label C.σ none e l)) (grow_val ha hb k2 k3 _) (fun i j => (hτ i j).symm)
    (fun _ _ _ => rfl) (C.hr.trans (rows_zero _ _).symm) (C.hy.trans (masks_eq ..).symm) (Prod.ext (funext₂ fun i k => (C.hfix i k).trans (fixes_eq ..).symm)
    (funext₂ fun _ p => (p.2 trivial).elim)) (funext₂ C.hγ) C.hu C.hv
theorem Course.val_prove : (val T.g ((seeded n).prove (s, (), fun _ _ => ()) (Sum.elim 0 w))).map unseeded =
    ((List.finRange _).find? (Serves T C.h3)).map (C.proof ν) := by
  have d : val T.g ((seeded n).draft (s, (), fun _ _ => ()) (Sum.elim 0 w) (word n 0 128) C.σ (coinsOf n)) = (C.h3, fun y =>
      ⟨word n 0 128, C.fix, C.γ, y.2.2, fun i => (τ i (Gadget.part y.2.1 i)).1, (), C.α, (), fun _ => (), C.a, y.2.1, y.1⟩) := by
    have c : val T.g ((seeded n).commit (Sum.elim 0 w) C.σ (coinsOf n)) = _ := C.commit_val ha hb k2 k3 hτ
    have t : val T.g ((seeded n).C.talk s C.σ (fun i j => (τ i j).1, C.fix, C.γ) () (fun _ => ()) C.u C.v) = _ := C.talk_val
    simp only [Ops.draft, val_bind, val_pure, c]; erw [t]; rfl
  have e1 : val T.g (seeded n).nonce = word n 0 128 := rfl
  have e2 : val T.g ((seeded n).salt s (word n 0 128)) = C.σ := C.hσ.symm
  have e3 : val T.g ((seeded n).coins s C.σ (Sum.elim 0 w)) = coinsOf n := rfl
  rw [Ops.prove_eq, val_bind, e1, val_bind, e2, val_bind, e3, val_bind, d, val_map]
  dsimp only
  erw [val_search (O := seeded n) T.g C.h3 _ (work T C.h3 · < 128) (drawn T C.h3) (fun c => (opened c).map ν) (Serves T C.h3)
      (last_val C.h3) (reveal_val ha hb k2 k3 _) (fun _ => .rfl)]
  rw [Option.map_map, Option.map_map]; rfl
theorem Course.val_ground (hw : W.R.Holds (s, (), fun _ _ => ()) (Sum.elim 0 w)) {i} (hi : Serves T C.h3 i) :
    val T.g (ground s (C.proof ν i)) = work T C.h3 i := by
  have rc := recover_of (O := W.ops) T.g (wholeCorrect _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun _ _ _ => noDraw_call _) Vrf.Ring.Code.exact
    (C.commit_val ha hb k2 k3 hτ) (C.proof ν i) ((reveal_val ha hb k2 k3 _ _).trans (if_pos hi.2.2)) rfl fun _ => rfl
  have rp := W.ops.C.replay_talk T.g (setup.graded In Bytes) (s := s) (σ := C.σ) (f := (fun i j => (τ i j).1, C.fix, C.γ)) (m0 := ())
    (say := fun _ => ()) (u := C.u) (v := C.v) (fun k => k.elim) (fun l e k => by rw [C.hu]; exact (hw _).2 l e k)
    (c := drawn T C.h3 i) (fun e => hi.2.1 (Vrf.Ring.Code.exact.inj (e.trans (map_zero _).symm))) i
  rw [C.talk_val] at rp
  exact ground_val C.hσ.symm rc rp
end VrfRefine.AsconRing
