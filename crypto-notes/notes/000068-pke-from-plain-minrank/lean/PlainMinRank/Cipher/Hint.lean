import PlainMinRank.Cipher.Ciphers

/-!
# Hinting circuits from ciphers (Lemma 13.6)

Each active label is encrypted under a short key of its own, and a dummy ciphertext stands in for each inactive label. The main
key encrypts the hidden bit and the short keys. The circuit decrypts all of this.

For the proof, the dummies are replaced by true encryptions of the inactive labels. Then all that depends on the main key is
which short keys it encrypts, and that is an affine function of it.
-/

noncomputable section
namespace PlainMinRank
open Complexity Cryptography

namespace Cipher
variable {M m k g g' : ℕ} (C : Cipher M (Option (Fin M × Fin m)) g) (D : Cipher m (Fin k) g')

/-- What is wired into the circuit: the main ciphertext, and one ciphertext for each label. -/
abbrev Texts : Type := C.Text × (Fin M × F2 → D.Text)

/-- The hidden bit and the active labels, as the main key recovers them. -/
def decryptAll (x : Texts C D × Str M) : F2 × (Fin M → Str k) :=
  (C.decrypt (x.1.1, x.2) none, fun i => D.decrypt (x.1.2 (i, x.2 i), fun j => C.decrypt (x.1.1, x.2) (some (i, j))))

/-- The circuit decrypts both ciphertexts of an input, and then selects one result. -/
theorem computes_decryptAll : Computes (M * k + M * 2 * g' + g) (fun x => x) (decryptAll C D) := by
  let main (x : Texts C D × Str M) := C.decrypt (x.1.1, x.2)
  let both (x : Texts C D × Str M) (p : Fin M × F2) := D.decrypt (x.1.2 p, fun j => main x (some (p.1, j)))
  have first : Computes g (fun x => x) main := C.computes.apply _
  have second : Computes _ (fun x => (x, main x)) both := .pi fun p => D.computes.apply _
  have third := Computes.products (σ := fun x => ((x, main x), both x)) (fun x (c : Fin M × Fin k) => x.2 c.1)
    fun x c => both x (c.1, 0) c.2 + both x (c.1, 1) c.2
  refine (first.trans (second.trans (third.finish (.pair (f := fun x => main x none) (by affine)
    (.pi fun i => .pi fun e => ?_))))).mono (by simp)
  refine (((AffineIn.refl _).fst.snd.additive (fun y : Fin M × F2 → Str k => y (i, 0) e) fun _ _ => rfl).add
    ((AffineIn.refl _).snd.additive (fun y : Fin M × Fin k → F2 => y (i, e)) fun _ _ => rfl)).congr fun x => ?_
  exact (F2.apply_eq (fun b => both x (i, b) e) (x.2 i)).trans (congrArg _ (mul_comm _ _))

/-- A short key, and the encryption of a label under it. -/
def sealed (label : Str k) : Law (Str m × D.Text) := D.keys.map fun x => (x.1, x.2 label)

/-- The ciphertexts, for the main key and encryption function `x` and the given active labels. -/
def texts (τ : F2) (x : Str M × ((Option (Fin M × Fin m) → F2) → C.Text)) (active : Fin M → Str k) : Law (Texts C D) :=
  (Law.pi fun i => D.sealed (active i)).bind fun A => (D.dummy.iid (Fin M × F2)).map fun B =>
    (x.2 (·.elim τ fun c => (A c.1).1 c.2), fun p => if p.2 = x.1 p.1 then (A p.1).2 else B p)

theorem decryptAll_texts {τ x active T} (hx : x ∈ C.keys.support) (hT : T ∈ (texts C D τ x active).support) :
    decryptAll C D (T, x.1) = (τ, active) := by
  simp only [texts, sealed, Law.mem_support_bind, Law.mem_support_map, Law.mem_support_pi] at hT
  obtain ⟨A, hA, B, -, rfl⟩ := hT
  simp only [decryptAll, C.correct x hx, Option.elim, ite_true]
  refine congrArg _ (funext fun i => ?_)
  obtain ⟨y, hy, e⟩ := hA i
  exact e ▸ D.correct y hy _

variable {C D} {𝒟 : Tests} {ε ε' : ℝ}

/-- The dummies can be replaced by encryptions of the inactive labels, whose keys occur nowhere else. -/
theorem near_texts (hides : ∀ label, D.Hides 𝒟 ε' fun _ => label) (τ x) (L : Fin M → F2 → Str k) :
    𝒟.Near (Fintype.card (Fin M × F2) * ε') (texts C D τ x fun i => L i (x.1 i))
      ((Law.pi fun p : Fin M × F2 => D.sealed (L p.1 p.2)).map fun T =>
        (x.2 (·.elim τ fun c => (T (c.1, x.1 c.1)).1 c.2), fun p => (T p).2)) := by
  have dummies := Tests.Near.pi fun p : Fin M × F2 =>
    Tests.Near.symm (show 𝒟.Near ε' ((D.sealed (L p.1 p.2)).map Prod.snd) D.dummy from hides (L p.1 p.2))
  refine (Tests.Near.bind _ fun A _ => dummies.map _).congr rfl ?_
  rw [← Law.pi_map_comp (fun p : Fin M × F2 => D.sealed (L p.1 p.2)) (e := fun i => (i, x.1 i)) fun _ _ h => congrArg Prod.fst h,
    Law.pi_map]
  conv_rhs => rw [← Law.pi_resample _ fun p => p.2 ≠ x.1 p.1]
  same_law A B
  refine Prod.ext (by simp) (funext fun p => ?_)
  by_cases active : p.2 = x.1 p.1
  · simp [← active]
  · simp [active]

/-- **Step 4 of Lemma 13.6.** The ciphertexts and all labels look like something that does not depend on the hidden bit. -/
theorem near_simulation (kdm : ∀ f, Affine f → C.Hides 𝒟 ε f) (hides : ∀ label, D.Hides 𝒟 ε' fun _ => label) (τ : F2) :
    𝒟.Near (Fintype.card (Fin M × F2) * ε' + ε)
      ((unif (Fin M → F2 → Str k)).bind fun L => C.keys.bind fun x => (texts C D τ x fun i => L i (x.1 i)).map (·, L))
      ((unif (Fin M → F2 → Str k)).bind fun L => (Law.pi fun p : Fin M × F2 => D.sealed (L p.1 p.2)).bind fun T =>
        C.dummy.map fun c => ((c, fun p => (T p).2), L)) := by
  refine .bind _ fun L _ => (Tests.Near.bind _ fun x _ => (near_texts hides τ x L).map (·, L)).trans ?_
  refine (Tests.Near.bind _ fun (T : Fin M × F2 → Str m × D.Text) _ => Tests.Near.map
    (kdm (fun u o => o.elim τ fun c => (T (c.1, u c.1)).1 c.2) (.pi fun o => ?_)) fun c => ((c, fun p => (T p).2), L)).congr
    (by same_law) rfl
  rcases o with _ | c
  · exact .const τ
  · exact AffineIn.congr (f := fun u : Str M => (T (c.1, 0)).1 c.2 + ((T (c.1, 0)).1 c.2 + (T (c.1, 1)).1 c.2) * u c.1)
      (by affine) fun u => F2.apply_eq (fun b => (T (c.1, b)).1 c.2) (u c.1)

end Cipher

/-- **Lemma 13.6.** A main cipher with room for `M` short keys, and a cipher for one label, give a hinting circuit. -/
theorem Tests.HasKDMCipher.hint {𝒟 : Tests} {ε ε' : ℝ} {M m k g g' G : ℕ} (main : 𝒟.HasKDMCipher ε M (Option (Fin M × Fin m)) g)
    (short : 𝒟.HasCipher ε' m (Fin k) g') (gates : M * k + M * 2 * g' + g ≤ G) : 𝒟.Hint (4 * M * ε' + 2 * ε) M G k := by
  obtain ⟨C, kdm⟩ := main
  obtain ⟨D, hides⟩ := short
  obtain ⟨circuit, wired, outputs⟩ := ((C.computes_decryptAll D).mono gates).exists_circuit
  refine ⟨fun τ => C.keys.bind fun x => (unif _).bind fun active => (C.texts D τ x active).map fun T => (x.1, circuit T), ?_, ?_⟩
  · simp only [Law.mem_support_bind, Law.mem_support_map]
    rintro τ _ ⟨x, hx, active, -, T, hT, rfl⟩
    rw [(outputs T x.1).1, C.decryptAll_texts D hx hT]
  have same := ((Cipher.near_simulation kdm hides 0).trans (Cipher.near_simulation kdm hides 1).symm).map
    (fun y => (((circuit y.1).gate, (circuit y.1).hidden, (circuit y.1).label), y.2))
    (((AffineIn.refl _).fst.map wired).pair (AffineIn.refl _).snd)
  have view (τ : F2) : ((unif (Fin M → F2 → Str k)).bind fun L => C.keys.bind fun x =>
      (C.texts D τ x fun i => L i (x.1 i)).map fun T => (((circuit T).gate, (circuit T).hidden, (circuit T).label), L)) =
      C.keys.bind fun x => (unif _).bind fun active => (C.texts D τ x active).bind fun T => (circuit T).view x.1 := by
    refine (Law.bind_comm _ _ _).trans (Law.bind_congr_support _ fun x hx => ?_)
    -- Whatever the key, the active and the inactive labels form a uniform table.
    rw [← law_of_surjective (.mk' (fun (y : (Fin M → Str k) × (Fin M → Str k)) i β => if β = x.1 i then y.1 i else y.2 i)
      fun _ _ => by funext i β; by_cases h : β = x.1 i <;> simp [h]) fun L =>
        ⟨(fun i => L i (x.1 i), fun i => L i (x.1 i + 1)), by
          funext i β; by_cases h : β = x.1 i <;> simp [h, F2.add_one_eq_of_ne (a := β)]⟩]
    to_expectations
    match_sample active
    simp only [AddMonoidHom.mk'_apply, ite_true]
    refine (Law.ex_comm _ _ _).trans (Law.ex_congr_support _ fun T hT => ?_)
    simp only [XorAndCircuit.view, XorAndCircuit.withLabels, Law.ex_map, ex_law, (outputs T x.1).2, C.decryptAll_texts D hx hT,
      ← ite_apply]
  exact (same.congr (view 0) (view 1)).mono (by simp; linarith)

end PlainMinRank
