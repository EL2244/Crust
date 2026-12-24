import RangeAvoidance.Proximity.Test
import RangeAvoidance.Proximity.Listing
import RangeAvoidance.Encoding.Transform
import RangeAvoidance.Layers.Encodable

/-!
# The low-degree extension has an encoding

The encoding of a table is its Reed–Solomon codeword with the proof of proximity. At each position it holds one field
element for each of polynomially many frames. It is computed in layers by two Fourier transforms: one finds the
coefficients of the polynomial, and the other evaluates it on all frames at once.
-/

noncomputable section

namespace RangeAvoidance

open Complexity

/-- The entry of the table `Φ`, among the entries that are stored at one position. -/
def stored {F : Type} [Field F] {h : ℕ} (v : {Φ // Φ ∈ frames h} → F) (Φ : Frame h) : F :=
  if mem : Φ ∈ frames h then v ⟨Φ, mem⟩ else 0

variable {α : Type} {e : α → Tree} {F : α → Type} [∀ p, Coded (F p)] [∀ p, Field (F p)] {b : ∀ p, ℕ → F p} {h : α → ℕ}

theorem ptime_stored {v : ∀ p, {Φ // Φ ∈ frames (h p)} → F p} {Φ : ∀ p, Frame (h p)} (hF : PAdd e F) (hh : PTime e h)
    (hv : PTime e v) (hΦ : PTime e Φ) : PTime e fun p => stored (v p) (Φ p) := by
  unfold stored; ptime

theorem Arithmetic.ptime_inv {x : ∀ p, F p} (hF : Arithmetic e b) (hx : PTime e x) : PTime e fun p => (x p)⁻¹ :=
  PTime.subst (f := fun p (x : F p) => x⁻¹) hF.inv hx

variable [∀ p, Algebra F2 (F p)]

/-- The test takes polynomial time. -/
theorem pdec_onLine {ν : ∀ p, Claim (h p)} {a : ∀ p, Str (h p)} {v : ∀ p, Around (h p) ({Φ // Φ ∈ frames (h p)} → F p)}
    (hF : Arithmetic e b) (hh : PTime e h) (hν : PTime e ν) (ha : PTime e a) (hv : PTime e v) :
    PDec e fun p => (ν p).OnLine (b p) (a p) fun Φ j => stored (v p j) Φ := by
  have add := hF.add
  have mul := hF.mul
  have basis := hF.basis
  have inv := hF.ptime_inv (x := fun p => (vanishing (b p) (ν p).start).eval (b p (ν p).start)) (by ptime)
  unfold Claim.OnLine Claim.direction neighbour
  ptime [ptime_stored]

/-- The values of the extension of a table on all eight cosets can be read from an encoding. -/
theorem encodable_extension (hF : Arithmetic e b) (hh : PTime e h)
    (hb : ∀ p, Independent (b p) (h p + 3)) (s₀ : Str 3) :
    Encodable e fun p (T : Str (h p) → F p) a (s : Str 3) => (extension (b p) s₀ T).eval (point (b p) (Fin.append a s)) := by
  obtain ⟨coeffs, interpolate, right⟩ := exists_coefficients hF hh hb s₀
  have evaluate := inLayers_multilinear (ι := fun p => {Φ // Φ ∈ frames (h p)}) hF hh (.coeFinset (ptime_frames hh))
    (fun p Φ => Frame.arguments (b p) Φ.1) (by unfold Frame.arguments; ptime)
    fun _ _ _ _ _ same => Placement.value_congr fun k le _ => same k le
  refine .of_inLayers (interpolate.andThen evaluate hh) hh (fun p a v => ProximityTest (b p) a fun Φ j => stored (v j) Φ)
    (fun p v z => stored v ((Claim.root (h p)).frame false z)) (fun p => 8 * 32 ^ ((h p).log2 + 1))
    (.ballList (Claim.ptime_leaves hh.weaken) (pdec_onLine (by ptime) (by ptime) (by ptime) (by ptime) (by ptime)))
    (by have := hF.add; ptime [ptime_stored]) (by have := pbound_pow_log2 hh; ptime)
    (fun p T a ν mem => ?_) (fun p T a => ?_) fun p E => ?_
  · simpa only [Claim.OnLine, around, stored, dite_eq_left (mem_frames (.tail _ mem) _ _)] using
      proximity_complete (hb p) (coeffs p T) a ν mem
  · funext z
    simp only [stored, dite_eq_left (mem_frames (.head _) _ _), Claim.arguments_root, right]
  · obtain ⟨P, deg, near⟩ := proximity_sound (hb p) fun Φ a => stored (E a) Φ
    refine ⟨fun a => P.eval (point (b p) (Fin.append a s₀)), ?_⟩
    rw [extension_eval (hb p) s₀ deg]
    push_cast
    exact (Law.pr_mono _ fun _ => Function.ne_iff.1).trans near

end RangeAvoidance
