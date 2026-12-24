import DecodingHard.Definitions
import Shared.Complexity.Circuit.Verifier
import Shared.Complexity.PolyTime.Calculus.Matrix

/-! In promise-UP, the witnesses may be taken to be words of one length. -/

noncomputable section

namespace DecodingHard

open Complexity PromiseProblem

variable {X Y : Type} [Coded X] [Coded Y] {A : PromiseProblem X} {B : PromiseProblem Y}

theorem inUP_iff : InUP A ↔ ∃ (n : X → ℕ) (ok : ∀ a, Word (n a) → Prop), PTime enc n ∧
    (PDec (ext enc fun a => Word (n a)) fun x => ok x.1 x.2) ∧ (∀ a ∈ A.yes, ∃! x, ok a x) ∧ ∀ a ∈ A.no, ∀ x, ¬ok a x := by
  let pad (n : ℕ) (w : List Bool) : Word n := fun i => F2.ofBool (w.getD i false)
  let string {n : ℕ} (x : Word n) : List Bool := List.ofFn fun i => F2.toBool (x i)
  constructor
  · -- Accept a word if it is a witness that has been padded with zeros.
    rintro ⟨V, c, hV, yes, no⟩
    have strip {n} {w : List Bool} (h : w.length ≤ n) : (string (pad n w)).take w.length = w :=
      List.ext_getElem (by simpa [string] using h) fun i _ lt => by simp [string, pad, lt]
    have short {n} (x : Word n) (k) : ((string x).take k).length ≤ n := by simp [string]
    refine ⟨fun a => poly c (codeLength a),
      fun a x => ∃ k ≤ poly c (codeLength a), x = pad _ ((string x).take k) ∧ (a, (string x).take k) ∈ V,
      by polytime, by polytime, fun a h => ?_, fun a h x ⟨k, _, _, accepts⟩ => no a h _ ⟨short x k, accepts⟩⟩
    obtain ⟨w, ⟨le, accepts⟩, unique⟩ := yes a h
    exact ⟨pad _ w, ⟨w.length, le, by rw [strip le]; exact ⟨rfl, accepts⟩⟩,
      fun x ⟨k, _, eq, accepts⟩ => eq.trans (congrArg _ (unique _ ⟨short x k, accepts⟩))⟩
  · rintro ⟨n, ok, hn, hok, yes, no⟩
    obtain ⟨c, long⟩ := hn.pbound.le_poly_size
    have := hn.polyTime
    have check : PDec enc fun p : X × List Bool => ok p.1 (pad _ p.2) :=
      PDec.substAlong (p := ok) hok Prod.fst PTree.self.fst (by polytime)
    have back {n} (x : Word n) : pad n (string x) = x := funext fun i => by simp [string, pad]
    refine ⟨{p | p.2 = string (pad (n p.1) p.2) ∧ ok p.1 (pad _ p.2)}, c, by polytime, fun a h => ?_,
      fun a h w accepts => no a h _ accepts.2.2⟩
    obtain ⟨x, hx, unique⟩ := yes a h
    exact ⟨string x, ⟨List.length_ofFn.trans_le (long a), congrArg string (back x).symm, (back x).symm ▸ hx⟩,
      fun w ⟨_, eq, accepts⟩ => Eq.trans eq (congrArg string (unique _ accepts))⟩

theorem InUP.of_reducesTo (h : A.ReducesTo B) (hB : InUP B) : InUP A :=
  let ⟨f, hf, yes, no⟩ := h
  let ⟨n, ok, hn, hok, yes', no'⟩ := inUP_iff.1 hB
  inUP_iff.2 ⟨fun a => n (f a), fun a => ok (f a), hn.pull f hf.ptime,
    hok.pull _ (PTree.ext_map (φ := f) hf.ptime fun b => Word (n b)), fun a h => yes' _ (yes a h), fun a h => no' _ (no a h)⟩

theorem UP_subset_NP : UP ⊆ NP := fun _ ⟨V, c, hV, yes, no⟩ =>
  mem_iff_pIn.2 <| (PIn.exists_length_le (C := P) (q := fun x w => (x, w) ∈ V) (PTime.self.codeLength.poly c)
    (PDec.pIn (by polytime))).congr fun x => ⟨fun h => (yes x h).exists, fun ⟨w, hw⟩ => not_not.1 fun out => no x out w hw⟩

end DecodingHard
