import ThreeXors.Background.Garbling.ChainsOfKeys
import ThreeXors.Background.Garbling.PolynomialTimeGarbling
import Foundations.PolyTime.Program.SumCases
import Foundations.PolyTime.Program.Tests

/-! # Garbling with chains of keys in polynomial time

The running times in Lemma 14.4. The branching programs of `hasProgs_chainGarble` can be written in polynomial time
(`uProgs_chainGarble`), by the same steps that show them to exist. The garbling can also be evaluated in polynomial time
(`ptime_chainEvaluate`). -/

open scoped Classical

noncomputable section

set_option synthInstance.maxSize 4096

namespace Pke.Garble

open Unif

universe u

variable {α : Type u} {e : α → Unif.Tree} {A X I Γ O : α → Type}
  [∀ a, Coded (X a)] [∀ a, Coded (I a)] [∀ a, Coded (Γ a)] [∀ a, Coded (O a)] {n L c S : α → ℕ}
  {N : ∀ a, Net (X a) (I a) (Γ a) (O a)} {G : ∀ a, V (n a) → V (n a) × F2} {χ : ∀ a, V (L a) → Pads (n a) (Γ a)}
  [∀ a, Finite (I a)] [∀ a, Finite (O a)]

section Programs
variable [∀ a, Bits (A a)] [∀ a, Coded (Idx (A a))] [∀ a, Finite (X a)] [∀ a, Finite (Γ a)]
  {x : ∀ a, A a → X a → F2} {T : ∀ a, A a → I a → F2 → Pads (n a) (Γ a)} (hA : Listed e fun a => Idx (A a))
include hA

section
variable {ω : ∀ a, A a → Coins (n a) (Γ a)} {pad : ∀ a, A a → V (n a) → Pads (n a) (Γ a)}
  {pads : ∀ a, A a → Γ a → F2 → V (n a) → Pads (n a) (Γ a)}

omit [∀ a, Finite (O a)] [∀ a, Finite (X a)] hA in
/-- Branching programs for the pad that the predecessor v, on the side d, contributes to a row in which its select bit
is b. -/
private theorem uProgs_entry {v : ∀ z : Σ a, Row (Γ a), I z.1 ⊕ Γ z.1} {b : (Σ a, Row (Γ a)) → F2} (d : F2)
    (hv : PTime (ext e fun a => Row (Γ a)) v) (hb : PTime (ext e fun a => Row (Γ a)) b)
    (merges : ∀ z p g k, v z = .inr g → pad z.1 p k (z.2, d) = pads z.1 p g (b z) k (z.2, d))
    (hpads : UProgs (ext e fun a => Γ a × F2) (fun z p => pads z.1 p z.2.1 z.2.2
      ((ω z.1 p z.2.1).2 (z.2.2 + (ω z.1 p z.2.1).1))) fun z => S z.1) (hT : UAffine e T) :
    UProgs (ext e fun a => Row (Γ a)) (fun z p =>
      (v z).elim (T _ p · (b z + (v z).elim (fun _ => 0) fun g => (ω _ p g).1) (z.2, d)) fun g =>
        pad _ p ((ω _ p g).2 (b z + (v z).elim (fun _ => 0) fun g => (ω _ p g).1)) (z.2, d)) fun z => S z.1 + 1 := by
  refine (UProgs.sumCases (f := fun z v p => v.elim (T _ p · (b z + 0) (z.2, d)) fun g =>
    pads _ p g (b z) ((ω _ p g).2 (b z + (ω _ p g).1)) (z.2, d)) hv ?_ ?_).congr fun z p => ?_
  · simp only [Sum.elim_inl]
    exact (UAffine.uProgs (by ptime)).mono fun _ => Nat.succ_pos _
  · exact ((hpads.pull (fun z : Σ z : Σ a, Row (Γ a), Γ z.1 => ⟨z.1.1, z.2, b z.1⟩)
      ((ptree_ext.pull _ ptree_ext).node (by ptime : PTime _ _))).app (by ptime)).mono fun _ => Nat.le_succ _
  · have := merges z p
    cases h : v z with
    | inl i => rfl
    | inr g => exact this g _ h

/-- If branching programs of size S for the pads can be written in polynomial time, then so can programs of size 2S + 49
for the garbling. -/
theorem uProgs_garble_of_merges (hN : UNet e N) (merges : ∀ a p, Merges (pad a p) (N a) (pads a p))
    (hpads : UProgs (ext e fun a => Γ a × F2) (fun z p => pads z.1 p z.2.1 z.2.2
      ((ω z.1 p z.2.1).2 (z.2.2 + (ω z.1 p z.2.1).1))) fun z => S z.1)
    (hω : UAffine e ω) (hx : UAffine e x) (hT : UAffine e T) :
    UProgs e (fun a p => garble (pad a p) (N a) (ω a p) (x a p) (T a p)) fun a => 2 * S a + 49 := by
  obtain ⟨left, right, table, out⟩ := hN
  refine .prodMk (.pi ?_) ((UAffine.uProgs (by ptime)).mono fun _ => by omega)
  let R := Σ a, Row (Γ a)
  let mask (a) (v : I a ⊕ Γ a) (p) : F2 := v.elim (fun _ => 0) fun g => (ω a p g).1
  have hmask : UAffine (ext e fun a => I a ⊕ Γ a) fun z => mask z.1 z.2 :=
    .sumCases (f := fun z : Σ a, I a ⊕ Γ a => mask z.1) .var (by simp only [mask, Sum.elim_inl]; ptime)
      (by simp only [mask, Sum.elim_inr]; ptime)
  -- The two values that a row stands for are affine in the permute bits.
  have values : UAffine (ext e fun a => Row (Γ a)) fun z p =>
      (z.2.2.1 + mask z.1 ((N z.1).left z.2.1) p, z.2.2.2 + mask z.1 ((N z.1).right z.2.1) p) := by
    ptime
  -- For fixed values, the entry of the truth table is affine, and it selects one of two labels.
  let value (z : R) (u : F2 × F2) (p) : F2 := ((N z.1).table z.2.1 u.1 u.2).elim id (x z.1 p)
  have hvalue : UAffine (ext (ext e fun a => Row (Γ a)) fun _ => F2 × F2) fun z => value z.1 z.2 :=
    .sumCases (f := fun (z : Σ _ : R, F2 × F2) s p => s.elim id (x z.1.1 p)) (by ptime)
      (by simp only [Sum.elim_inl, id]; ptime) (by simp only [Sum.elim_inr]; ptime)
  let label (z : R) (b : F2) (p) : Label (n z.1) := ((ω z.1 p z.2.1).1 + b, (ω z.1 p z.2.1).2 b)
  have hlabel := UProgs.cases (f := fun z : Σ _ : R, F2 × F2 => label z.1) (S := fun _ => 1) (by ptime) (by ptime)
    (by ptime) (by ptime) hvalue.uProgs (UAffine.uProgs (by unfold label; ptime))
  -- Split into cases by the two values, and add the pads of the two predecessors.
  refine (((UProgs.cases (f := fun z u p => label z (value z u p) p)
    (S := fun _ => Fintype.card F2 * (1 + len F2 * (1 + 1)) + 1) (by ptime) (by ptime) (by ptime) (by ptime)
    values.uProgs hlabel).add
    (uProgs_entry 0 (by ptime) (by ptime) (fun z p => (merges z.1 p).left z.2) hpads hT)).add
    (uProgs_entry 1 (by ptime) (by ptime) (fun z p => (merges z.1 p).right z.2) hpads hT)).mono fun _ => ?_
  simp only [Fintype.card_prod, ZMod.card, len_prod, len_F2]
  omega
end

/-- If branching programs of size c for the generator can be written in polynomial time, then so can programs of size 4c
+ 63 for the links and the garbling. -/
theorem uProgs_chainGarble (hG : UProgs e G c) (hχ : UProj e χ) (hN : UNet e N)
    {κ : ∀ a, A a → Chains (n a) (L a) (Γ a)} (hκ : UAffine e κ) (hx : UAffine e x) (hT : UAffine e T) :
    UProgs e (fun a p => chainGarble (G a) (χ a) (N a) (κ a p) (x a p) (T a p)) fun a => 4 * c a + 63 := by
  have value : UProgs (ext (ext (ext e fun a => Γ a × F2) fun _ => F2) fun z => Fin (L z.1.1))
      (fun z p => G z.1.1.1 ((κ _ p z.1.1.2.1).2 z.1.2 z.2.castSucc)) fun z => c z.1.1.1 + 1 :=
    ((hG.pull _ ((ptree_ext.pull _ ptree_ext).pull _ ptree_ext)).comp_affine (by ptime) (by ptime)).mono
      fun _ => Nat.le_succ _
  have select : UProgs (ext e fun a => Γ a × F2) (fun z p => z.2.2 + (κ _ p z.2.1).1) fun _ => 1 :=
    UAffine.uProgs (by ptime)
  refine .prodMk ?_ ?_
  -- The links with a given select bit come from one of two chains, as the permute bit decides.
  · have links := UProgs.cases (f := fun (z : Σ a, Γ a × F2) (v : F2) p => links (G z.1) ((κ _ p z.2.1).2 v))
      (S := fun z => c z.1 + 3) (by ptime) (by ptime) (by ptime) (by ptime) select
      (.pi ((UProj.id.fst.comp_progs value (fun _ => Nat.succ_pos _) (by ptime)).add (UAffine.uProgs (by ptime))))
    refine .pi (.pi ((links.pull (fun z : Σ z : Σ a, Γ a, F2 => ⟨z.1.1, z.1.2, z.2⟩)
      ((ptree_ext.pull _ ptree_ext).node (by ptime : PTime _ _))).mono fun _ => ?_))
    simp only [ZMod.card, len_F2]
    omega
  -- So do the pads, whose bits are single output bits of the generator at the keys of the chain.
  · have pads := UProgs.cases (f := fun (z : Σ a, Γ a × F2) (v : F2) p =>
      χ z.1 fun t => (G z.1 ((κ _ p z.2.1).2 v t.castSucc)).2) (S := fun z => c z.1 + 1) (by ptime) (by ptime)
      (by ptime) (by ptime) select ((hχ.pull _ (ptree_ext.pull _ ptree_ext)).comp_progs
        (.pi (UProj.id.snd.comp_progs value (fun _ => Nat.succ_pos _) (by ptime))) (fun _ => Nat.succ_pos _) (by ptime))
    simp only [← shiftedStream_links] at pads
    refine (uProgs_garble_of_merges (S := fun a => Fintype.card F2 * (c a + 1 + len F2 * (1 + 1)) + 1) hA hN
      (fun _ _ => merges_merge _ _) pads (by unfold firstKeys; ptime) hx hT).mono fun _ => ?_
    simp only [ZMod.card, len_F2]
    omega
end Programs

omit [∀ a, Finite (I a)] [∀ a, Finite (O a)] in
/-- Following the links Λ from the key k, and collecting the output bits, takes polynomial time. -/
theorem ptime_shiftedStream (hn : PTime e n) (hG : PTime (ext e fun a => V (n a)) fun p => G p.1 p.2)
    {Λ : ∀ a, Fin (L a) → V (n a)} {k : ∀ a, V (n a)} (hΛ : PTime e Λ) (hk : PTime e k) :
    PTime e fun a => shiftedStream (G a) (L a) (Λ a) (k a) := by
  have hL := PTime.of_listed_fin hΛ.listed
  have state (a) (j : ℕ) (Λ : Fin j → V (n a)) (k) : shiftedStream (G a) j Λ k =
      fun t : Fin j => (G a (((List.ofFn Λ).take t).foldl (fun s l => (G a s).1 + l) k)).2 := by
    induction j generalizing k with
    | zero => exact Subsingleton.elim _ _
    | succ j ih =>
      rw [shiftedStream, ih, List.ofFn_succ]
      exact funext fun t => Fin.cases rfl (fun _ => rfl) t
  simp only [state]
  ptime

/-- The garbling can be evaluated in polynomial time from the links and the rows. -/
theorem ptime_chainEvaluate [∀ a, Fintype (Γ a)] (hN : UNet e N) (hn : PTime e n) (hΓ : Listed e Γ)
    (hO : Listed e O) (hG : PTime (ext e fun a => V (n a)) fun p => G p.1 p.2) (hχ : UProj e χ) :
    PTime (ext e fun a => (I a → F2) × (I a → Pads (n a) (Γ a)) × Links (n a) (L a) (Γ a) × Garbled (n a) (Γ a) (O a))
      fun p => chainEvaluate (G p.1) (χ p.1) (N p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  have arrange : PTime (ext e fun a => V (L a)) fun p => χ p.1 p.2 :=
    (hχ.pull _ ptree_ext).eval (by ptime) (by ptime) .var
  have left := hN.left
  have right := hN.right
  have := ptime_evaluate (e := ext e fun a => Links (n a) (L a) (Γ a))
    (pad := fun p => linkedPad (G p.1) (χ p.1) (N p.1) p.2) (hN.pull _ ptree_ext) hn.weaken (by ptime) (by ptime)
    (by unfold linkedPad merge; ptime [ptime_shiftedStream])
  unfold chainEvaluate
  ptime

end Pke.Garble
