import ThreeXors.Background.Garbling.HardwiringHiddenInputs
import ThreeXors.PublicKeys.PathHiding.EncodingRunningTime

/-! # Applying the obfuscator to node programs

The given obfuscator takes descriptions of circuits with `l` inputs. We write the input of the node program as a word of
`l` bits, and compose the obfuscator with the map from the data of a node to a description. The result is an obfuscator
for node programs, with a programmable circuit that can be garbled (`exists_maker`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 16384

namespace Pke.Path.Pass

open Unif Garble

/-- An input of the node program, a child and a group, written as a word of `l` bits. -/
def address {u w : ℕ} (l : ℕ) (x : F2 × Group u w) : V l := resize (u + w + 1) l (Fin.cons x.1 (Fin.append x.2.1 x.2.2))

/-- Reads off from a word its child and its group. -/
def ofAddress (u w : ℕ) {l : ℕ} (z : V l) : F2 × Group u w :=
  let y := resize l (u + w + 1) z
  (y 0, left (Fin.tail y), right (Fin.tail y))

/-- An input is read back correctly if `l` bits are enough to hold it. -/
theorem ofAddress_address {u w l : ℕ} (le : u + w + 1 ≤ l) (x : F2 × Group u w) : ofAddress u w (address l x) = x := by
  simp [ofAddress, address, resize_resize le]

/-- If the addresses are distinct, the hidden input at the address of a bit of the data is that bit. -/
theorem source_place {D : Type} [Bits D] {w : ℕ} {place : Idx D → V w} (inj : Function.Injective place) (x : D)
    (ρ : V w → F2) (i : Idx D) : source place x ρ (0, place i) = bit i x := by
  classical
  simp [source, inj.eq_iff]

variable {α : Type} {e : α → Unif.Tree} {n u w σ o b l m r g s : α → ℕ} {Γ : α → Type} [∀ a, Coded (Γ a)]
  [∀ a, Fintype (Γ a)]

theorem ptime_address (hl : PTime e l) :
    PTime (ext e fun a => F2 × Group (u a) (w a)) fun p => address (l p.1) p.2 := by
  unfold address
  ptime [PTime.resize_apply]

theorem ptime_ofAddress (hu : PTime e u) (hw : PTime e w) :
    PTime (ext e fun a => V (l a)) fun p => ofAddress (u p.1) (w p.1) p.2 := by
  unfold ofAddress
  ptime [PTime.resize_apply]

/-- Each input of the obfuscator's circuit is a constant, a bit of the node's data or a coin. The map `π`, which says
which, is computed in polynomial time. -/
theorem exists_sources {D : α → Type} [∀ a, Bits (D a)] [∀ a, Coded (Idx (D a))] {code : ∀ a, D a → V (m a)}
    (hcode : UProj e code) {place : ∀ a, Idx (D a) → V (w a)} (hplace : PTime e place) (hw : PTime e w)
    (hm : PTime e m) : ∃ π : ∀ a, Fin (m a + r a) → F2 ⊕ F2 × V (w a),
      (PTime (ext e fun a => Fin (m a + r a)) fun p => π p.1 p.2) ∧ ∀ a, Function.Injective (place a) → ∀ x ρ,
        (fun i => (π a i).elim id (source (place a) x ρ)) = Fin.append (code a x) fun i => ρ (bin (w a) i) := by
  obtain ⟨src, hsrc, eq⟩ := hcode
  refine ⟨fun a i => (finSumFinEquiv.symm i).elim
    (fun j : Fin (m a) => (src a ⟨j, ()⟩).elim (fun k => .inr (0, place a k)) .inl)
    fun j : Fin (r a) => .inr (1, bin (w a) j), by ptime, fun a inj x ρ => funext fun i => ?_⟩
  induction i using Fin.addCases with
  | left j =>
    simp only [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, Fin.append_left]
    refine Eq.trans ?_ (eq a x ⟨j, ()⟩).symm
    rcases src a ⟨j, ()⟩ with k | c
    exacts [source_place inj x ρ k, rfl]
  | right j => simp [source]

/-- Let `C` be the circuit of an obfuscator, and let the projection `code` turn the data of a node into a description.
Their composition is a polynomial-time obfuscator for node programs. Its programmable circuit is correct if the inputs,
gates and outputs of `C` fit in the 2^w addresses and the bits of the data have distinct addresses. -/
theorem exists_maker {K : ∀ a, Kit (n a) (u a) (w a) (σ a) (o a) (Γ a)} (hK : Kit.Computed e K)
    (few : PBound e fun a => 2 ^ w a) (hl : PTime e l) (hm : PTime e m) (hr : PTime e r) (hb : PTime e b)
    {code : ∀ a, Data (n a) (u a) (w a) (σ a) (o a) (Γ a) → V (m a)} (hcode : UProj e code)
    {C : ∀ a, Gates (Fin (m a + r a)) (Fin (b a)) (g a)} (hC : UGates e C)
    {eval : ∀ a, V (b a + l a) → Value (n a) (w a) (o a) (Γ a)}
    (heval : PTime (ext e fun a => V (b a + l a)) fun p => eval p.1 p.2) :
    ∃ M : ∀ a, Maker (n a) (u a) (w a) (σ a) (o a) (b a) (Γ a), Maker.Computed e M ∧ ∀ a,
      (∀ Δ ρ, (M a).obf Δ ρ = (C a).run (Fin.append (code a Δ) fun i => ρ (bin (w a) i))) ∧
      (∀ T x, (M a).eval T x = eval a (Fin.append T (address (l a) x))) ∧
      (m a + r a + g a + b a ≤ 2 ^ w a → Function.Injective (K a).place →
        ∃ f, (M a).net.Computes f ∧ ∀ D ρ, f (source (K a).place D ρ) 0 = (M a).obf (D, 0) ρ) := by
  have hn := hK.hn
  have hu := hK.hu
  have hw := hK.hw
  have ho := hK.ho
  have gates := hK.gates
  have data := hK.pSpace_data
  -- Turn `C` into a programmable circuit whose hidden inputs are the data and the coins.
  obtain ⟨π, hπ, eq⟩ := exists_sources (r := r) (code := fun a D => code a (D, 0))
    (hcode.comp (by ptime)) hK.place hw hm
  obtain ⟨N, hN, spec⟩ := exists_uNet_binary hC (hm.addNat hr) hb hw few hπ
  refine ⟨fun a => ⟨fun Δ ρ => (C a).run (Fin.append (code a Δ) fun i => ρ (bin (w a) i)),
    fun T x => eval a (Fin.append T (address (l a) x)), N a⟩, ⟨hb, few, ?_, ?_, hN⟩,
    fun a => ⟨fun _ _ => rfl, fun _ _ => rfl, fun le inj => ⟨_, spec a le, fun D ρ => congrArg _ (eq a inj D ρ)⟩⟩⟩
  -- The obfuscator and its evaluator run in polynomial time.
  · have run := hC.run (.fin hb)
    have written : PTime (ext e fun a => Data (n a) (u a) (w a) (σ a) (o a) (Γ a)) fun p => code p.1 p.2 :=
      (hcode.pull _ ptree_ext).eval (data.read.pull _ ptree_ext) (by ptime) .var
    ptime
  · have := ptime_address (u := u) (w := w) hl
    ptime

end Pke.Path.Pass
