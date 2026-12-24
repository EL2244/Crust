import MALowerBound.Background.Oracles
import Shared.Complexity.Classes.Randomized
import Shared.Complexity.Boolean.Compose

/-! # Simple facts on MA, and the empty oracle

NP lies in MA with any oracle, and the classes with the empty oracle are the ordinary ones. -/

noncomputable section

namespace MALowerBound

open Complexity

variable {O L : Lang}

/-- A Merlin–Arthur protocol for `L`, whose verifier lies in the class `C`. -/
structure Protocol (C : Set Lang) (L : Lang) where
  /-- The verdict on an input, a witness and a string of coins. -/
  Accepts : List Bool → List Bool → List Bool → Prop
  /-- The number of coins, which also bounds the length of an honest witness. -/
  length : List Bool → ℕ
  fast : PIn enc (fun t : List Bool × List Bool × List Bool => Accepts t.1 t.2.1 t.2.2) C
  fast_length : PolyTime length
  complete : ∀ x ∈ L, ∃ w, w.length ≤ length x ∧ 2 / 3 ≤ coinProb (length x) (Accepts x w)
  sound : ∀ x ∉ L, ∀ w, coinProb (length x) (Accepts x w) ≤ 1 / 3

theorem codeLength_bits (x : List Bool) : codeLength x ≤ 4 * x.length + 1 :=
  (codeLength_eq x).trans_le (Tree.size_ofBits_le x)

namespace Protocol

variable {C : Set Lang} {α : Type} {e : α → Tree} {x w r : α → List Bool}

@[ptime] theorem ptime_length (V : Protocol C L) (hx : PTime e x) : PTime e fun a => V.length (x a) :=
  V.fast_length.call hx

@[ptime] theorem pdec_accepts (V : Protocol P L) (hx : PTime e x) (hw : PTime e w) (hr : PTime e r) :
    PDec e fun a => V.Accepts (x a) (w a) (r a) :=
  (pIn_P.1 V.fast).pull (fun a => (x a, w a, r a)) (hx.pair (hw.pair hr))

/-- The same protocol with more coins. -/
def lengthen (V : Protocol C L) (l : List Bool → ℕ) (hl : PolyTime l) (le : ∀ x, V.length x ≤ l x) : Protocol C L where
  Accepts x w r := V.Accepts x w (coinBlock (V.length x) 0 r)
  length := l
  fast := V.fast.pull _ (show PTime enc fun t : List Bool × List Bool × List Bool =>
    (t.1, t.2.1, coinBlock (V.length t.1) 0 t.2.2) by polytime)
  fast_length := hl
  complete x hx := (V.complete x hx).imp fun _ h => ⟨h.1.trans (le x), h.2.trans (coinProb_coinBlock (le x) _).ge⟩
  sound x hx w := (coinProb_coinBlock (le x) _).trans_le (V.sound x hx w)

end Protocol

theorem mem_MA_iff : L ∈ MA ↔ Nonempty (Protocol P L) := by
  refine ⟨fun ⟨V, c, hV, yes, no⟩ => ⟨fun x w r => (x, w, r) ∈ V, _, hV.pdec.pIn, by polytime, yes, no⟩, fun ⟨V⟩ => ?_⟩
  obtain ⟨c, le⟩ := V.fast_length.ptime.pbound.le_poly_size
  let V' := V.lengthen (fun x => poly c (codeLength x)) (by polytime) le
  exact ⟨{t | V'.Accepts t.1 t.2.1 t.2.2}, c, (pIn_P.1 V'.fast).polyDecidable, V'.complete, V'.sound⟩

theorem mem_MAWith_iff : L ∈ MAWith O ↔ Nonempty (Protocol (PWith {O}) L) := by
  refine ⟨fun ⟨V, hV, c, h⟩ => ⟨fun x w r => encode (x, w, r) ∈ V, fun x => poly c x.length, .of_mem hV (by ptime),
    by polytime, fun x => (h x).1, fun x => (h x).2⟩, fun ⟨V⟩ => ?_⟩
  obtain ⟨c, le⟩ := PBound.le_poly_length (x := fun x => x) V.fast_length.ptime.pbound
  let V' := V.lengthen (fun x => poly c x.length) (by polytime) le
  obtain ⟨K, hK, same⟩ := V'.fast.exists_lang
  refine ⟨K, hK, c, fun x => ?_⟩
  simp only [encode, ← same]
  exact ⟨V'.complete x, V'.sound x⟩

/-- Arthur need not look at his coins. -/
theorem NPWith_subset_MAWith : NPWith O ⊆ MAWith O := fun L hL => by
  obtain ⟨q, b, hq, hb, short, iff⟩ := PIn.verifier (C := PWith {O}) (mem_iff_pIn.1 hL)
  refine mem_MAWith_iff.2 ⟨fun x w _ => q x w, b,
    hq.pull (fun t : List Bool × List Bool × List Bool => ⟨t.1, t.2.1⟩) (PTree.self.fst.node PTree.self.snd.fst),
    hb.polyTime, fun x hx => ((iff x).1 hx).imp fun w h => ⟨short x w h, ?_⟩, fun x hx w => ?_⟩
  · rw [coinProb_eq_one fun _ => h]
    norm_num
  · rw [coinProb_eq_zero fun _ h => hx ((iff x).2 ⟨w, h⟩)]
    norm_num

/-! ## The empty oracle -/

theorem PWith_empty : PWith {∅} = P := by
  classical
  refine subset_antisymm (fun L hL => Robust.mem (pIn_P.2 ?_)) P_subset
  exact OTime.ptime (pIn_iff_ptimeWith.1 (mem_iff_pIn.1 hL)) ((PTime.const false).congr fun _ => by simp)

theorem NPWith_empty : NPWith ∅ = NP := congrArg withWitness PWith_empty

theorem MAWith_empty : MAWith ∅ = MA := Set.ext fun _ => by rw [mem_MAWith_iff, mem_MA_iff, PWith_empty]

theorem inSize_gatesWith_empty {ι : Type} {f : (ι → Bool) → Bool} {s t : ℕ} :
    InSize (gatesWith ∅ t) f s ↔ InSize .binary f s := by
  refine ⟨fun h => ?_, fun h => h.mono_gates fun _ => .inl⟩
  -- A gate that asks the empty oracle is a constant.
  refine (MapInSize.change_gates (s' := 1) h ?_).mono (mul_one _).le
  rintro g (binary | ⟨-, constant⟩)
  exacts [(InSizeDepth.gate (B := .binary) binary).size, (InSize.const false).congr (by simpa using constant)]

theorem SIZEWith_empty (s : ℕ → ℕ) : SIZEWith ∅ s = SIZE s := by
  simp only [SIZEWith, SIZE, inSize_gatesWith_empty]

theorem PPolyWith_empty : PPolyWith ∅ = PPoly := by simp only [PPolyWith, SIZEWith_empty, PPoly]

end MALowerBound
