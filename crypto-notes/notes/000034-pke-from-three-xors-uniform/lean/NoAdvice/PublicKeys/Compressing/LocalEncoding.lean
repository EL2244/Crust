import NoAdvice.Method.FastTime
import NoAdvice.PublicKeys.Notions
import NoAdvice.PublicKeys.Garbling
import ThreeXors.PublicKeys.CompressingObfuscator.PolynomialTimeLocalEncoding

/-! # Local randomized encodings

A polynomial-time map is first garbled with chains of keys, and the garbling is then encoded perfectly by bits of degree
three. The reduction has to simulate the perfect encoding from its value. To get a simulator for free, we encode
f(x) + y with a spare input y, which the scheme sets to 0. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 8192
namespace NoAdvice.Compressing
open Pke Pke.Keys Pke.Garble Pke.IndependentFactors Unif
open scoped ContextFirst Fast
reuse Pke.Garble in ThreeXors.Background.Garbling.ChainsOfKeys : law_linksOf_firstKeys

variable {α : Type} {e : α → Unif.Tree} {n c o L : α → ℕ} {G : ∀ a, V (n a) → V (n a) × F2}

/-! ## Garbling with chains of keys -/

/-- The shifted stream of Three XORs consists of the outputs of a chain of keys. -/
theorem shiftedStream_eq {K : Type} [AddCommGroup K] (G : K → K × F2) {L : ℕ} (Λ : ℕ → K) (i : ℕ) (k : K) :
    shiftedStream G L (fun t => Λ (t + i)) k =
      fun t => (G (Generator.keyAt (fun t k => G k + (Λ t, 0)) i k (t.val + i))).2 := by
  induction L generalizing i k with
  | zero => exact Subsingleton.elim _ _
  | succ L ih =>
    refine funext (Fin.cases (by simp [shiftedStream, Generator.keyAt_of_le]) fun t => ?_)
    have tail : Fin.tail (fun t : Fin (L + 1) => Λ (t + i)) = fun t : Fin L => Λ (t + (i + 1)) :=
      funext fun t => congrArg Λ (Nat.succ_add_eq_add_succ ..)
    rw [shiftedStream, Fin.cons_succ, tail, ih, Generator.keyAt_of_lt _ (show i < t.succ.val + i by simp)]
    simp [Nat.add_assoc, Nat.add_comm 1]

/-- The stream of a generator stays pseudorandom if a known string is added to its state at every step. -/
theorem shifted_stream [HasInput α] (h : LooksUniform e G) (hn : PTime e n) (hL : PTime e L)
    (hG : PTime (ext e fun a => V (n a)) fun p => G p.1 p.2) :
    LooksUniform (ext e fun a => Fin (L a) → V (n a)) fun p => shiftedStream (G p.1) (L p.1) p.2 := by
  have step : LooksUniform (ext (ext e fun a => Fin (L a) → V (n a)) fun _ => ℕ)
      fun q k => G q.1.1 k + ((List.ofFn q.1.2).getD q.2 0, 0) :=
    Generator.image (G := fun q => G q.1.1) (Secure.pull h fun q => q.1.1)
      (fun q y => y + ((List.ofFn q.1.2).getD q.2 0, 0)) fun _ => law_add_right _
  have chain := Generator.chain (e := ext e fun a => Fin (L a) → V (n a)) (K := fun p => V (n p.1)) (Y := fun _ => F2)
    (fun p t k => G p.1 k + ((List.ofFn p.2).getD t 0, 0)) step hL.weaken (by ptime) (by ptime) (by ptime)
  have outputs := Generator.image chain (fun _ p => p.1) fun _ => law_fst fun y => y
  refine Secure.congr outputs (fun p => law_congr fun k => ?_) fun _ => rfl
  simpa using shiftedStream_eq (G p.1) (L := L p.1) (fun t => (List.ofFn p.2).getD t 0) 0 k

section Chains
variable [HasInput α] {X I Γ O : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (I a)] [∀ a, Coded (Γ a)] [∀ a, Coded (O a)]
  [∀ a, Finite (X a)] [∀ a, Fintype (I a)] [∀ a, Fintype (Γ a)] [∀ a, Finite (O a)]
  {N : ∀ a, Net (X a) (I a) (Γ a) (O a)} {f : ∀ a, (X a → F2) → (I a → F2) → O a → F2}
  {χ : ∀ a, V (L a) ≃ Pads (n a) (Γ a)}

/-- Garbling with chains of keys hides the input. The links of the chains are drawn first. Given the links, it is Yao's
garbling with the shifted streams for pads. -/
theorem chains_hide (computes : ∀ a, (N a).Computes (f a)) (h : LooksUniform e G) (hN : UNet e N) (hn : PTime e n)
    (hL : PTime e L) (hI : Listed e I) (hΓ : Listed e Γ) (hO : Listed e O)
    (hG : PTime (ext e fun a => V (n a)) fun p => G p.1 p.2) (hχ : PTime (ext e fun a => V (L a)) fun p => χ p.1 p.2) :
    HidesInput e (fun a x => f a x 0) fun a => idleGarble (G a) (χ a) (N a) := by
  classical
  have : PTime (ext e fun a => (Fin (L a) → V (n a)) × V (n a)) fun p => shiftedStream (G p.1) (L p.1) p.2.1 p.2.2 :=
    ptime_shiftedStream hn.weaken (by ptime) (by ptime) (by ptime)
  have pads : PTime (ext e fun a => Links (n a) (L a) (Γ a) × V (n a))
      fun p => linkedPad (G p.1) (χ p.1) (N p.1) p.2.1 p.2.2 := by
    have := hN.left
    have := hN.right
    unfold linkedPad Garble.merge
    simp only [Pi.zero_def]
    ptime
  have safe : LooksUniform (ext (ext e fun a => (X a → F2) × Links (n a) (L a) (Γ a)) fun p => Γ p.1 × F2)
      fun q k => χ q.1.1 (shiftedStream (G q.1.1) (L q.1.1) (q.1.2.2 q.2.1 q.2.2) k) :=
    Generator.image (G := fun q => shiftedStream (G q.1.1) (L q.1.1) (q.1.2.2 q.2.1 q.2.2))
      (Secure.pull (shifted_stream h hn hL hG) fun q => ⟨q.1.1, q.1.2.2 q.2.1 q.2.2⟩) (fun q => χ q.1.1)
      fun _ => law_bijective (χ _).bijective
  have simulated := Garbling.secure_of_merges (e := ext e fun a => (X a → F2) × Links (n a) (L a) (Γ a))
    (pad := fun p => linkedPad (G p.1) (χ p.1) (N p.1) p.2.2) (x := fun p => p.2.1) (y := fun _ => 0)
    (act := fun _ => 0) (fam := fun p g b k => χ p.1 (shiftedStream (G p.1) (L p.1) (p.2.2 g b) k))
    (fun p => computes p.1) (fun _ => merges_merge _ _) safe (by ptime) (hN.pull _ ptree_ext) hn.weaken (by ptime)
    (by ptime) (by ptime) (by ptime) (by ptime) (by ptime)
  let given (a x Λ) := law fun q : Garble.Coins (n a) (Γ a) × (I a → F2 → Pads (n a) (Γ a)) =>
    garble (linkedPad (G a) (χ a) (N a) Λ) (N a) q.1 x (plant₂ 0 0 q.2)
  -- Both garblings look like the one simulation.
  have both : Secure (ext (sub (ext e fun a => (X a → F2) × (X a → F2)) fun p => f p.1 p.2.1 0 = f p.1 p.2.2 0)
      fun p => Links (n p.1.1) (L p.1.1) (Γ p.1.1))
      (fun q => given q.1.1.1 q.1.1.2.1 q.2) fun q => given q.1.1.1 q.1.1.2.2 q.2 :=
    Secure.trans (simulated.pull fun q => ⟨q.1.1.1, q.1.1.2.1, q.2⟩)
      (Secure.congr (simulated.pull fun q => ⟨q.1.1.1, q.1.1.2.2, q.2⟩).symm (fun q => by dsimp only; rw [q.1.2])
        fun _ => rfl)
  have links_first (a x) : law (idleGarble (G a) (χ a) (N a) x) = (unif _).bind fun Λ => (given a x Λ).map (Λ, ·) :=
    (law_comp_fst (fun _ => law_linksOf_firstKeys (G a)) fun q =>
      (q.1.1, garble (linkedPad (G a) (χ a) (N a) q.1.1) (N a) q.1.2 x (plant₂ 0 0 q.2))).trans
      ((law_equiv (Equiv.prodAssoc ..).symm _).symm.trans (law_prod _))
  exact Secure.congr (Secure.bind (μ := fun p Λ => (given p.1.1 p.1.2.1 Λ).map (Λ, ·))
    (ν := fun p Λ => (given p.1.1 p.1.2.2 Λ).map (Λ, ·)) (both.map fun q y => (q.2, y)))
    (fun _ => links_first ..) fun _ => links_first ..

end Chains

variable {X : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]

/-- A map that only rearranges bits is computed. -/
theorem ptime_of_proj {Y : α → Type} [∀ a, Bits (Y a)] [∀ a, Coded (Y a)] [∀ a, Coded (Idx (Y a))] {f : ∀ a, X a → Y a}
    (h : UProj e f) (hX : PSpace e X) (hY : PSpace e Y) : PTime (ext e X) fun p => f p.1 p.2 :=
  (h.uCirc (s := fun _ => 0)).ptime hX hY

/-- So is a map each of whose bits is the cubic form of five computed wires. -/
theorem ptime_of_cubic {f : ∀ a, X a → V (o a)} (h : UCubicLocal e f) (hX : PBits e X) (ho : PTime e o) :
    PTime (ext e X) fun p => f p.1 p.2 := by
  obtain ⟨wiring, hwiring, value⟩ := h
  have : PTime (ext e fun a => (Idx (X a) ⊕ F2) × X a) fun p => Pke.wire p.2.1 p.2.2 := by
    unfold Pke.wire
    rw [Function.id_def]
    ptime
  have time : PTime (ext e X) fun p (j : Fin (o p.1)) => Keys.cubic fun t => Pke.wire (wiring p.1 ⟨j, ()⟩ t) p.2 := by
    unfold Keys.cubic
    ptime
  exact time.congr fun p => funext fun j => value p.1 p.2 ⟨j, ()⟩

variable [∀ a, AddCommGroup (X a)] [∀ a, LinearBits (X a)] {g : ∀ a, X a → V (o a)}

/-- Every polynomial-time map has a randomized encoding whose bits have small branching programs. -/
theorem exists_garbling (step : UStep e G c) (hX : PSpace e X) (ho : PTime e o)
    (hg : PTime (ext e X) fun p => g p.1 p.2) :
    ∃ (r k : α → ℕ) (E : ∀ a, X a → V (r a) → V (k a)) (dec : ∀ a, V (k a) → V (o a)), PTime e r ∧ PTime e k ∧
      UProgs e (fun a (p : X a × V (r a)) => E a p.1 p.2) (fun a => 4 * c a + 63) ∧
      (PTime (ext e fun a => V (k a)) fun p => dec p.1 p.2) ∧ (∀ a x ρ, dec a (E a x ρ) = g a x) ∧
      ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
        (LooksUniform e' fun x => G (ψ x)) → HidesInput e' (fun x => g (ψ x)) fun x => E (ψ x) := by
  obtain ⟨hn, hc, hG⟩ := step
  have time : PTime (ext e fun a => V (n a)) fun p => G p.1 p.2 :=
    (hG.pull _ ptree_ext).ptime (by ptime) (by ptime) .var
  have idx := hX.idx
  -- A net for g, with two unused public inputs.
  obtain ⟨Γ, _, _, N, hΓ, hN, computes⟩ := exists_uNet (f := fun a x (_ : F2 × F2) => g a x) hX (.const _) (.cube ho)
    (by ptime) (i₀ := fun _ => .inl ()) (i₁ := fun _ => .inr ()) (.const _) (.const _) nofun
  choose F computes hF using computes
  replace hF (a x) : F a (bits x) 0 = bits (g a x) := by
    rw [← hF a x 0]
    exact congrArg _ (funext fun _ => (bit_zero _).symm)
  -- The pads, the coins and the garbling are written as strings.
  have pads : PSpace e fun a => Pads (n a) (Γ a) := by ptime
  obtain ⟨L, χ, hL, hχ⟩ : ∃ (L : α → ℕ) (χ : ∀ a, V (L a) ≃ Pads (n a) (Γ a)), PTime e L ∧ UProj e fun a => χ a :=
    let ⟨χ, _, hχ, _⟩ := pads.idx.exists_isRenaming
    ⟨_, fun a => (χ a).symm, .len pads.idx, hχ⟩
  have coins : Listed e fun a => Idx (Chains (n a) (L a) (Γ a) × (Idx (F2 × F2) → F2 → Pads (n a) (Γ a))) := by ptime
  have texts : PSpace e fun a => Links (n a) (L a) (Γ a) × Garbled (n a) (Γ a) (Idx (V (o a))) := by ptime
  obtain ⟨draw, -, hdraw, -⟩ := coins.exists_isRenaming
  obtain ⟨write, hwrite, hread, -⟩ := texts.idx.exists_isRenaming
  have hr := PTime.len coins
  have hk := PTime.len texts.idx
  refine ⟨_, _, fun a x ρ => write a (idleGarble (G a) (χ a) (N a) (bits x) ((draw a).symm ρ)),
    fun a y => (bitsEquiv _).symm (chainEvaluate (G a) (χ a) (N a) 0 0 ((write a).symm y)), hr, hk, ?_, ?_,
    fun a x ρ => ?_, fun {γ _ e'} ψ hψ h => ?_⟩
  · exact hwrite.comp_progs (uProgs_chainGarble (by ptime) hG hχ hN (UProj.uAffine (by ptime) (by ptime)) (by ptime)
      (UProj.uAffine (by ptime) (by ptime))) (fun _ => by omega) (by ptime)
  · have := ptime_chainEvaluate hN hn hΓ (by ptime) time hχ
    have := ptime_of_proj hread (.cube hk) texts
    ptime
  · simp only [Equiv.symm_apply_apply, chainEvaluate_idleGarble _ _ (computes a), hF]
    exact (bitsEquiv _).symm_apply_apply _
  · have hides := chains_hide (χ := fun x => χ (ψ x)) (fun x => computes (ψ x)) h (hN.pull ψ hψ) (hn.pull ψ hψ)
      (hL.pull ψ hψ) (.const _) (hΓ.pull ψ hψ) ((PSpace.cube ho).idx.pull ψ hψ) (ptime_along time _ hψ)
      (ptime_along (ptime_of_proj hχ (.cube hL) pads) _ hψ)
    have := ptime_along (ptime_of_proj hwrite texts (.cube hk)) _ hψ
    obtain ⟨_, _, -⟩ := hX.pull ψ hψ
    have written (a x) : (law fun ρ => write a (idleGarble (G a) (χ a) (N a) x ((draw a).symm ρ))) =
        (law (idleGarble (G a) (χ a) (N a) x)).map (write a) :=
      law_equiv (draw a).symm fun q => write a (idleGarble (G a) (χ a) (N a) x q)
    have same {a} {x x' : X a} (eq : g a x = g a x') : F a (bits x) 0 = F a (bits x') 0 := by rw [hF, hF, eq]
    exact Secure.through hides (fun p => ⟨⟨p.1.1, bits p.1.2.1, bits p.1.2.2⟩, same p.2⟩) (fun p => write (ψ p.1.1))
      (fun _ => written ..) fun _ => written ..

/-! ## The perfect encoding -/

/-- An encoding E whose bits have small branching programs has an encoding w each of whose bits reads five wires. A
sample of E is decoded from a sample of w, and a sample of w is simulated from a sample of E. -/
theorem exists_wires_of_programs {r₀ k₀ M : α → ℕ} {E : ∀ a, X a → V (r₀ a) → V (k₀ a)}
    (progs : UProgs e (fun a (p : X a × V (r₀ a)) => E a p.1 p.2) M) (hX : PSpace e X) (hr₀ : PTime e r₀)
    (hk₀ : PTime e k₀) (hM : PTime e M) :
    ∃ (r k : α → ℕ) (w : ∀ a, Wires (X a) (r₀ a + r a) (k a)) (dec : ∀ a, V (k a) → V (k₀ a))
      (simulate : ∀ a, V (k₀ a) → V (r a) → V (k a)), PTime e r ∧ PTime e k ∧ PTime e w ∧
      (PTime (ext e fun a => V (k a)) fun p => dec p.1 p.2) ∧
      (PTime (ext e fun a => V (k₀ a) × V (r a)) fun p => simulate p.1 p.2.1 p.2.2) ∧
      (∀ a x ρ, dec a ((w a).enc x ρ) = E a x (Pke.left ρ)) ∧
      ∀ a x, law ((w a).enc x) = (law (E a x)).bind fun v => law (simulate a v) := by
  have := hX.idx
  have spare := (progs.comp_affine (f := fun a (p : (X a × V (r₀ a)) × V (k₀ a)) => p.1)
    (UProj.uAffine (by ptime) (by ptime)) (by ptime)).add
    (UAffine.uProgs (f := fun a (p : (X a × V (r₀ a)) × V (k₀ a)) => p.2) (UProj.uAffine (by ptime) (by ptime)))
  obtain ⟨r, k, E', dec, hr, hk, hdec, perfect, cubic⟩ := spare.existsUCubicEnc (by ptime) (.cube hk₀) (by ptime)
  obtain ⟨wiring, hwiring, value⟩ := cubic.comp_proj
    (f := fun a (p : X a × V (r₀ a + r a)) => (((p.1, Pke.left p.2), 0), Pke.right p.2))
    (by unfold Pke.left Pke.right; ptime)
  let w (a) : Wires (X a) (r₀ a + r a) (k a) := .ofWires fun j => wiring a ⟨j, ()⟩
  have hw (a) : (w a).enc = fun x ρ => E' a ((x, Pke.left ρ), 0) (Pke.right ρ) :=
    funext₂ fun x ρ => funext fun j => (Wires.enc_ofWires ..).trans (value a (x, ρ) ⟨j, ()⟩).symm
  -- To simulate the encoding of the value v, put v into the spare input.
  refine ⟨r, k, w, dec, fun a v => E' a ((0, 0), E a 0 0 + v), hr, hk, by unfold w Wires.ofWires; ptime, hdec, ?_,
    fun a x ρ => by simp only [hw, (perfect a).correct, add_zero], fun a x => ?_⟩
  · have := hX.read
    have := hX.pAdd.zero
    have : PTime e fun a => E a 0 0 := progs.ptime (x := fun _ => (0, 0)) (by ptime) (by ptime) (by ptime)
    have := ptime_of_cubic cubic (by ptime) hk
    ptime
  · obtain ⟨sim, -, eq⟩ := (perfect a).simulated
    calc law ((w a).enc x) = law fun ρ : V (r₀ a) × V (r a) => E' a ((x, ρ.1), 0) ρ.2 := by
          rw [hw, ← law_equiv (Fin.appendEquiv (r₀ a) (r a))]
          exact law_congr fun _ => by simp [Fin.appendEquiv]
      _ = (unif _).bind fun ρ => law (E' a ((x, ρ), 0)) := law_prod _
      _ = (unif _).bind fun ρ => law (E' a ((0, 0), E a 0 0 + E a x ρ)) := by
          simp only [eq, add_zero, LinearBits.add_add_cancel_left]

/-- **Local encodings** (the first claim of Proposition 20.3). Every polynomial-time map has a randomized encoding each
of whose bits reads five wires. It is secure wherever the generator is. -/
theorem exists_wires (step : UStep e G c) (hX : PSpace e X) (ho : PTime e o) (hg : PTime (ext e X) fun p => g p.1 p.2) :
    ∃ (r k : α → ℕ) (w : ∀ a, Wires (X a) (r a) (k a)) (dec : ∀ a, V (k a) → V (o a)), PTime e r ∧ PTime e k ∧
      PTime e w ∧ (PTime (ext e fun a => V (k a)) fun p => dec p.1 p.2) ∧ (∀ a x ρ, dec a ((w a).enc x ρ) = g a x) ∧
      ∀ {γ : Type} [HasInput γ] {e' : γ → Unif.Tree} (ψ : γ → α), (PTree e' fun x => e (ψ x)) →
        (LooksUniform e' fun x => G (ψ x)) → HidesInput e' (fun x => g (ψ x)) fun x => (w (ψ x)).enc := by
  obtain ⟨r₀, k₀, E, dec₀, hr₀, hk₀, progs, hdec₀, correct, hides⟩ := exists_garbling step hX ho hg
  have := step.size
  obtain ⟨r, k, w, dec, simulate, hr, hk, hw, hdec, time, decodes, simulates⟩ :=
    exists_wires_of_programs progs hX hr₀ hk₀ (by ptime)
  refine ⟨_, k, w, fun a y => dec₀ a (dec a y), hr₀.addNat hr, hk, hw, by ptime,
    fun a x ρ => by simp only [decodes, correct], fun {γ _ e'} ψ hψ h => ?_⟩
  have := ptime_along time _ hψ
  have := hr.pull ψ hψ
  exact (Secure.random_map (hides ψ hψ h) fun p => simulate (ψ p.1.1)).congr (fun _ => simulates ..)
    fun _ => simulates ..

end NoAdvice.Compressing
