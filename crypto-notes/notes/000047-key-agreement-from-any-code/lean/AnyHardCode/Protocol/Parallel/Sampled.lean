import AnyHardCode.Protocol.Parallel.Time

/-! # A uniform protocol on many sampled inputs -/

noncomputable section
namespace AnyHardCode
open Complexity Cryptography Parallel

/-- A polynomial-time sampler with short inputs has short outputs. -/
theorem exists_short_outcomes {α : Type} {e : α → Tree} {X Y : α → Type} [∀ a, Coded (X a)] [∀ a, Coded (Y a)]
    (f : ∀ a, X a → Law (Y a)) (hf : PSample (ext e X) fun p => f p.1 p.2) (hX : Bounded e X) :
    ∃ L : α → ℕ, PTime e L ∧ ∀ a x, ∀ y ∈ (f a x).support, codeLength y ≤ L a := by
  obtain ⟨r, g, hr, hg, eq⟩ := PSample.common (Z := fun a _ => Y a) (f := f) hf hX
  have length : PTime (ext e fun a => X a × Str (r a)) fun p => codeLength (g p.1 p.2.1 p.2.2) := by polytime
  obtain ⟨b, hb, le⟩ := length.pbound.exists_forall_le (by polytime)
  obtain ⟨L, hL, le'⟩ := hb.exists_ptime
  refine ⟨L, hL, fun a x y hy => ?_⟩
  obtain ⟨ρ, rfl⟩ := mem_support_law.1 (eq a x ▸ hy)
  exact (le ⟨a, x, ρ⟩).trans (le' a)

variable {I J : Type} [Coded I] [Coded J] {P : J → BitAgreement}

/-- The sessions of a uniform protocol can be simulated in polynomial time. -/
theorem IsUniform.samplable (hP : IsUniform P) : Samplable fun x => sessions (P x) := by
  obtain ⟨r, f, hr, hf, alice⟩ := samplable_iff.1 hP.secretA
  obtain ⟨s, g, hs, hg, bob⟩ := samplable_iff.1 hP.secretB
  obtain ⟨c, short⟩ := hP.short
  have messages := hP.messages.ptime
  have sayA : PTime (ext enc fun _ => Word × List Word) fun p => (P p.1).sayA p.2.1 p.2.2 := efficient_iff.1 hP.sayA
  have sayB : PTime (ext enc fun _ => Word × List Word) fun p => (P p.1).sayB p.2.1 p.2.2 := efficient_iff.1 hP.sayB
  have keyA : PTime (ext enc fun _ => Word × List Word) fun p => (P p.1).keyA p.2.1 p.2.2 := efficient_iff.1 hP.keyA
  have keyB : PTime (ext enc fun _ => Word × List Word) fun p => (P p.1).keyB p.2.1 p.2.2 := efficient_iff.1 hP.keyB
  have transcript : PTime (ext enc fun x => Str (r x) × Str (s x)) fun p => (P p.1).transcript (f p.1 p.2.1) (g p.1 p.2.2) := by
    refine PTime.recurrence_of_small (σ := fun (p : Σ x, Str (r x) × Str (s x)) => (P p.1).history (f p.1 p.2.1) (g p.1 p.2.2))
      (f := fun p _ t => t ++ [(P p.1).next (f p.1 p.2.1) (g p.1 p.2.2) t]) (n := fun p => (P p.1).messages)
      (b := fun p => (codeLength p.1 + 1) ^ c) (fun _ _ _ => rfl) messages.weaken .nil (by polytime)
      (PTime.pbound (by polytime)) fun p i le => ?_
    have grows : Monotone fun i => codeLength ((P p.1).history (f p.1 p.2.1) (g p.1 p.2.2) i) :=
      monotone_nat_of_le_succ fun i => by rw [Protocol.history, Length.concat]; omega
    refine (codeLength_eq _).ge.trans ((grows le).trans ?_)
    exact_mod_cast short p.1 (f p.1 p.2.1) (by simp [alice]) (g p.1 p.2.2) (by simp [bob])
  simp only [samplable_iff, sessions, alice, bob, law_bind, law_map]
  polytime

/-- Alice samples `R` inputs, the parties run `P` on each of them, and they add the keys. -/
theorem IsUniform.exists_sampled (hP : IsUniform P) {D : I → Law J} (hD : PSample enc D) {R t : I → ℕ} (hR : PTime enc R)
    (ht : PTime enc t) :
    ∃ (Q : I → BitAgreement) (L : I → ℕ), IsUniform Q ∧ PTime enc L ∧ ∀ x, Close (1 / 2 ^ t x) (sessions (Q x))
      ((combined ((D x).iid (Fin (R x))) (fun ω k => P (ω k)) (L x)).map Session.written) := by
  -- Alice's first message ranges over the tuples that her sampler can output, and these are short.
  obtain ⟨r, g, hr, hg, eq⟩ := hD.iid (Listed.fin hR)
  let Ω (x : I) := {ω : Fin (R x) → J // ∃ ρ, g x ρ = ω}
  have hΩ : Bounded enc Ω := .of_surjective (β := fun x => Str (r x)) (f := fun x ρ => ⟨g x ρ, ρ, rfl⟩) (by polytime) hg
    fun _ ⟨_, ρ, h⟩ => ⟨ρ, Subtype.ext h⟩
  have draw : PSample enc fun x => law fun ρ => (⟨g x ρ, ρ, rfl⟩ : Ω x) := .law (by ptime) hg
  obtain ⟨c, short⟩ := hP.short
  have input : PTime (ext enc fun x => Ω x × Fin (R x)) fun p => p.2.1.1 p.2.2 := by unfold Ω; polytime
  obtain ⟨b, hb, parts⟩ := ((hP.messages.call input).addNat (input.codeLength.succ.powConst c)).pbound.exists_forall_le
    (hΩ.prod (Listed.fin hR).bounded)
  obtain ⟨b', hb', choice⟩ := id hΩ
  obtain ⟨L, hL, le⟩ := (hb.add hb').exists_ptime
  obtain ⟨Q, uniform, hQ⟩ := hP.exists_parallel hΩ draw.approx (fun _ ω k => ω.1 k) input hR hL hL ht
    (fun x ω => by linarith [codeLength_eq ω, choice x ω, le x]) fun x ω k =>
      have bound := (parts ⟨x, ω, k⟩).trans (le_of_add_le_left (le x))
      ⟨le_of_add_le_left bound, (short _).mono (mod_cast le_of_add_le_right bound)⟩
  refine ⟨Q, L, uniform, hL, fun x => ?_⟩
  convert (hQ x).2.2 using 1
  simp only [eq, combined, law_bind, Law.bind_map, Law.map_map, Session.written, combine, interleave, List.map_cons,
    List.map_map]
  rfl

end AnyHardCode
