import Vrf.Ring.Cipher.MainHeadline
import Vrf.Ring.Quantum.MainHeadline
import Vrf.Ring.Proof.Paths.Listed
import Vrf.Ring.Witness.Hashed
import Vrf.Ring.Witness.Code
import Vrf.Ring.Quantum.Witness.Ideal
/-! # Pins and witnesses for the headlines -/
noncomputable section
namespace Vrf.Ring.QHonest.Witness
open Common Classical Function Vrf.Ideal Vrf.Qrom Vrf.Ring.Scheme Fintype
open Vrf.Core (work)

/-- The prover and the verifier of a routed scheme, and the scheme on the code's calls as one. -/
theorem routed_pins : (∀ (W : Ideal.World) (K X M V T Z : Type) (S : Scheme W K X M V) (R : Z → Type) [∀ z, Fintype (R z)] [∀ z, Nonempty (R z)]
      (run : (z : S.Z) → Prog Z R (S.RZ z)) (tag : S.St × S.C → S.Pf → Prog S.Z S.RZ T),
      (∀ s w, (S.routed run tag).Γ.prove s w = (S.Γ.prove s w >>= fun π => π.elim (pure none) fun π => (fun t => some (π, t)) <$> tag s π).via run) ∧
      (∀ s π, (S.routed run tag).Γ.verify s π = (S.Γ.verify s π.1 >>= fun ok => tag s π.1 >>= fun t => pure (ok && decide (t = π.2))).via run) ∧
      (S.routed run tag).rel = S.rel ∧ (S.routed run tag).F = S.F ∧ (S.routed run tag).Γ.secret = S.Γ.secret) ∧
    ∀ (S : Setup) ℓ (X M : Type) [Fintype X] W₀ (u : S.Outputs ℓ X M),
      S.called ℓ X M W₀ u = (S.coded ℓ X M W₀).routed (S.blocks ℓ X M u).run (S.tag ℓ X M W₀) :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
/-- The objects of the headlines exist at the code's parameters, for each length of the fresh salt, in both suites. -/
theorem code_meets (s : ℕ) (W₀ : Ideal.World) : (Code.salted s).Sized ∧ 0 < (Code.salted s).z.counters ∧ Nonempty Code.In ∧
    ∃ u : (Code.salted s).Outputs (Code.saltedLanes s) Code.In Code.In,
      (∃ L : ((Code.salted s).called _ _ _ W₀ u).Listed, L.ring = (table _ Block 1024).spelled ∧ ∀ l v, (L.path l v).prog.Calls all 0) ∧
      ∃ L : ((Code.aes s _ _).scheme u W₀).Listed, L.ring = (table _ Block 1024).spelled ∧ ∀ l v, (L.path l v).prog.Calls all 0 := by
  have h := Code.small
  obtain ⟨u⟩ := outputs_exist (Code.salted s) (Code.saltedLanes s) Code.In Code.In
  have : Nonempty ((Code.salted s).called _ _ _ W₀ u).T.Path := ⟨(0 : Fin 1024)⟩
  have : Nonempty ((Code.aes s _ _).scheme u W₀).T.Path := ⟨(0 : Fin 1024)⟩
  refine ⟨⟨h.exact, h.basis, h.field, h.work, h.seed, h.salt, h.digest, h.com, h.groups, rfl⟩, show 0 < 2 ^ 32 by norm_num, ⟨⟨[], by simp⟩⟩, u,
    ⟨Scheme.listed _ (named _ Block 1024), rfl, fun l v => ?_⟩, Scheme.listed _ (named _ Block 1024), rfl, fun l v => ?_⟩ <;>
    simp only [Scheme.listed] <;> cases (table _ Block 1024).spelled l <;> trivial
/-- At the work 2^100 the terms of hiding are below 2^-11. With 16 bytes of salt, 2^32 requests and the work 2^64 they are below 2^-14. -/
theorem brief_figures : 6 * √((2 : ℝ) ^ 100 / 2 ^ 128) + 1 / 2 ^ 41 ≤ 1 / 2 ^ 11 ∧
    (2 + 3 * √((2 : ℝ) ^ 32)) * √((2 : ℝ) ^ 64 / 2 ^ 128) + 2 * (2 ^ 32) ^ 2 / 2 ^ 128 + 1 / 2 ^ 95 ≤ 1 / 2 ^ 14 := by
  rw [show (2 : ℝ) ^ 100 / 2 ^ 128 = (1 / 2 ^ 14) ^ 2 by norm_num, show (2 : ℝ) ^ 64 / 2 ^ 128 = (1 / 2 ^ 32) ^ 2 by norm_num,
    show √((2 : ℝ) ^ 32) = 2 ^ 16 by rw [show (2 : ℝ) ^ 32 = (2 ^ 16) ^ 2 by norm_num, Real.sqrt_sq (by positivity)],
    Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  norm_num
section
variable {X M : Type} [Fintype X] {W₀ : Ideal.World} {C : Scheme (hashed W₀ (Option X) Block) KeyBits X M Block} (L : C.Listed)
  (T : C.Told) (E₀ : Env C.Z C.RZ)
/-- Each clause of the headline's predicates, read back. -/
theorem parts_pins (Y : Type) [Fintype Y] [Nonempty Y] (U q d h n N v c : ℕ) (ε z s : (q d h n : ℕ) → ℝ) (z' s' : ℝ → ℝ) (η : ℝ)
    (hY : card Y = 2 ^ 256) : let P := L.vrf Y; let E := C.upon E₀ Y; let t (A : L.Player Y U Prop) := tell C.F (Scheme.side E₀) (L.teller T A)
    (∀ (α : Type) (A : L.Player Y U α), L.Within A q d h n ↔ Played Sum.isLeft Sum.isLeft 1 q d h A ∧ ∀ pk, Law.Calls (!·.isLeft) (A pk) n) ∧
    (∀ A : L.Player Y U Prop, L.Lands T A q d h n ↔ (Counted Tell.oracle (onTell all) 1 q d (h + 2 * n) (L.teller T A) ∧
      Law.Calls (!Tell.oracle ·) (L.teller T A) (U + n)) ∧ Law.Calls (Tell.off none) (L.teller T A) n) ∧
    (L.Owned E₀ N ε → (∀ A p, Core.Short n A → Counted all all 1 q d h (A ()) → Lists (L.keysOf (A ())) all 1 q d h (n * N) ∧
        P.wrong E (C.truth Y p) A ≤ ε q d h n + twin C.F (Scheme.side E₀) (L.keysOf (A ())) ∧
        P.exceeds E A ≤ ε q d h n + twin C.F (Scheme.side E₀) (L.keysOf (A ()))) ∧
      ∀ (N' B' : Type) (β : PMF B') (A : L.QOwner Y N' B') (p : ℝ), Leaves (·.length ≤ n) A → Counted first first 1 q d h A →
        let B := L.pairsOf (Prod.fst <$> A.run β); Lists B all 1 q d h (n * (N + 1)) ∧
        (∀ (j : ℕ) (x : Fin j → X) (D : Fin j → Finset Y), Injective x → (∀ i, ((D i).card : ℝ) ≤ p * card Y) →
          L.reaches E₀ β (qhitsAll x D) A ≤ work q d (h + n + 1) * p ^ j + ε q d h n + twin C.F (Scheme.side E₀) B) ∧
        ∀ (m k : ℕ) (input : B' → X) (D : Said Block N' B' → Finset Y) (η : ℝ), (∀ s, ((D s).card : ℝ) ≤ p * card Y) →
          Core.Spread (β.map input) η → L.reaches E₀ β (qsteers m k input D) A ≤
            k * p + √(work q d (h + n) * η) + ε q d h n + twin C.F (Scheme.side E₀) B) ∧
    (L.Kept T E₀ z s v → (L.told T Y U).Still (unif Y) 1 ∧
      (∀ A, L.Within A q d h n → L.Lands T A q d h n ∧ Core.Ring.Blind.delta E (L.told T Y U) (unif Y) A ≤
        z q d h n + t A + √(work q d h * (U / 2 ^ 320)) + n * U / 2 ^ 320 + n * U / 2 ^ 256) ∧
      (∀ A, L.Within A q d h n → L.Lands T (L.forging A) q d (h + (2 + v)) n ∧
        (P.system U false).chance E P.forges A ≤ z q d (h + v) n + t (L.forging A) + s q d h n + U / 2 ^ 160) ∧
      ∀ A, L.Within A q d h n → L.Lands T (L.framing A) q d (h + (2 + v)) (n + 1) ∧ (P.system U false).chance E P.frames A ≤
        z q d (h + v) n + t (L.framing A) + s q d h n + work q d (h + n + 1) ^ 2 / 2 ^ 256 + (n + 1) * (2 ^ 160 + U) / 2 ^ 320) ∧
    (L.Correct E₀ N η → ∀ A, (∀ pk, Leaves (·.2.1.length = N) (A pk)) → (P.system U false).chance E P.gaps A ≤ η) ∧
    (L.Brief T E₀ N n v c z' s' → U ≤ 2 ^ 29 → let W₀ := work q d (h + v); let W := work q d (h + c)
      (∀ A p, Core.Short n A → Counted all all 1 q d h (A ()) → Lists (L.keysOf (A ())) all 1 q d h (n * N) ∧
        P.wrong E (C.truth Y p) A ≤ s' W + twin C.F (Scheme.side E₀) (L.keysOf (A ())) ∧
        P.exceeds E A ≤ s' W + twin C.F (Scheme.side E₀) (L.keysOf (A ()))) ∧
      (∀ (N' B' : Type) (β : PMF B') (A : L.QOwner Y N' B') (p : ℝ), 0 ≤ p → Leaves (·.length ≤ n) A → Counted first first 1 q d h A →
        let B := L.pairsOf (Prod.fst <$> A.run β); Lists B all 1 q d h (n * (N + 1)) ∧
        (∀ (j : ℕ) (x : Fin j → X) (D : Fin j → Finset Y), Injective x → (∀ i, ((D i).card : ℝ) ≤ p * card Y) →
          L.reaches E₀ β (qhitsAll x D) A ≤ W * p ^ j + s' W + twin C.F (Scheme.side E₀) B) ∧
        ∀ (m k : ℕ) (input : B' → X) (D : Said Block N' B' → Finset Y) (η : ℝ), 0 ≤ η → (∀ s, ((D s).card : ℝ) ≤ p * card Y) →
          Core.Spread (β.map input) η → L.reaches E₀ β (qsteers m k input D) A ≤ k * p + √(W * η) + s' W + twin C.F (Scheme.side E₀) B) ∧
      (L.told T Y U).Still (unif Y) 1 ∧
      (∀ A, L.Within A q d h n → L.Lands T A q d h n ∧ Core.Ring.Blind.delta E (L.told T Y U) (unif Y) A ≤ z' W₀ + t A) ∧
      (∀ A, L.Within A q d h n → L.Lands T (L.forging A) q d (h + (2 + v)) n ∧
        (P.system U false).chance E P.forges A ≤ z' W₀ + s' W + t (L.forging A)) ∧
      ∀ A, L.Within A q d h n → L.Lands T (L.framing A) q d (h + (2 + v)) (n + 1) ∧
        (P.system U false).chance E P.frames A ≤ z' W₀ + s' W + W ^ 2 / 2 ^ 256 + t (L.framing A)) :=
  ⟨fun _ _ => .rfl, fun _ => .rfl, fun O => ⟨fun A p a b => let r := (O Y q d h n).1 A a b; ⟨r.1, r.2.1 p, r.2.2⟩, (O Y q d h n).2⟩,
    fun K => K Y U q d h n hY, fun G => G Y U, fun B hU => let r := B Y U q d h hY hU
      ⟨fun A p a b => ⟨(r.1 A a b).1, (r.1 A a b).2.1 p, (r.1 A a b).2.2⟩, r.2⟩⟩
end
/-- The world with Ascon's permutation, and the order of the mode's world. -/
theorem mode_pins (X : Type) [Fintype X] (x : Block) (a : Option X) (H : Option X → Block) (k : KeyBits) :
    asconWorld.g () (.inl x) = Ascon.P x ∧ asconWorld.g () (.inr x) = Ascon.P.symm x ∧
    (atAscon X).μ = (unif (Option X → Block)).map (fun H => ((H, Ascon.P), ())) ∧
    (modeAt k a).val ((H, Ascon.P), ()) = Ascon.P (H a + inMap k) + outMap k ∧
    toMode (X := X) (RG := fun _ : Unit => Unit) (.inl (.inl a)) = .ask (.inl (hashCall a)) .ret ∧
    toMode (X := X) (RG := fun _ : Unit => Unit) (.inl (.inr (.inl x))) = .ask (.inl (permCall x)) .ret ∧
    toMode (X := X) (RG := fun _ : Unit => Unit) (.inr ()) = .ask (.inr ()) .ret := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- The headline on hashed trees, read at the code's objects with its numbers. -/
theorem called_at (W₀ : Ideal.World) : let In := Code.In; let sim (W : ℝ) := soundErr 13 W + W ^ 2 / 2 ^ 256
    (∃ u, ∃ L : ((Code.salted 192).called (Code.saltedLanes 192) In In W₀ u).Listed, let E₀ : Env _ _ := .random ((Code.salted 192).called _ In In W₀ u).ν
      let c := (Code.salted 192).calls In In
      L.Owned E₀ 1024 (fun q d h n => soundErr 13 (work q d (h + n * (2 * c) + (c + (Code.salted 192).nv In In)))) ∧
      L.Kept (Setup.told u W₀) E₀ (fun q d h n => √(work q d h / 2 ^ 128) + n * (Code.salted 192).stuck In In +
        2 * prefixes (card (Code.salted 192).z.Sent) (work q d h) n + 8 * prefixes (2 ^ 256) (work q d h) n)
        (fun q d h n => sim (work q d (h + (n + 3) * c))) (2 * c) ∧
      L.Correct E₀ 1024 (2 ^ 256 * (Code.salted 192).stuck In In) ∧ L.Correct E₀ 1024 (1 / 2 ^ 744) ∧ L.Read ∧
      (∀ s π, Law.Calls all (((Code.salted 192).called _ In In W₀ u).Γ.verify s π) (2 * c)) ∧
      L.Brief (Setup.told u W₀) E₀ 1024 (2 ^ 64) (2 ^ 18) (2 ^ 83) (fun W => 4 * √(W / 2 ^ 128) + 1 / 2 ^ 62) sim) ∧
    ∃ u, ∃ L : ((Code.salted 128).called (Code.saltedLanes 128) In In W₀ u).Listed, ∀ n ≤ 2 ^ 64,
      L.Brief (Setup.told u W₀) (.random ((Code.salted 128).called _ In In W₀ u).ν) 1024 n (2 ^ 18) ((n + 3) * 2 ^ 18)
        (fun W => (2 + 3 * √n) * √(W / 2 ^ 128) + 2 * n ^ 2 / 2 ^ 128 + 1 / 2 ^ 95) sim := by
  obtain ⟨h, c, x, u, ⟨L, e, p⟩, -⟩ := code_meets 192 W₀
  obtain ⟨-, -, -, u', ⟨L', e', p'⟩, -⟩ := code_meets 128 W₀
  have a := calledQuantum _ _ _ _ W₀ u L h x x c e p
  have b := calledQuantumAt 192 _ _ W₀ u L x x e p
  have f := (suiteFacts _ _ _ _ W₀ u).1
  exact ⟨⟨u, L, a.1, a.2.1, a.2.2, b.1, f.2.2.2 L e, f.2.2.1, b.2.1 rfl⟩, u', L', (calledQuantumAt 128 _ _ W₀ u' L' x x e' p').2.2 rfl⟩
/-- The same in the suite Aes. -/
theorem aes_at (W₀ : Ideal.World) : let In := Code.In; let sim (W : ℝ) := aesErr W + W ^ 2 / 2 ^ 256
    (∃ u : (Code.salted 192).Outputs (Code.saltedLanes 192) In In, ∃ L : ((Code.aes 192 In In).scheme u W₀).Listed,
      let E₀ := Setup.Aes.ideal u; let a := Code.aes 192 In In
      L.Owned E₀ 1024 (fun q d h n => aesErr (work q d (h + n * (2 * a.calls) + a.calls + (Code.salted 192).nv In In))) ∧
      L.Kept (a.told u W₀) E₀ (fun q d h n => a.hideErr (card (BitVec 108)) 3 (work q d h) n)
        (fun q d h n => sim (work q d (h + (n + 3) * a.calls))) (2 * a.calls) ∧
      L.Correct E₀ 1024 (2 ^ 256 * (Code.salted 192).stuck In In) ∧ L.Correct E₀ 1024 (1 / 2 ^ 744) ∧ L.Read ∧
      (a.scheme u W₀).Plain ∧ Quantum.Tabled E₀ all ∧ (∀ s π, Law.Calls all ((a.scheme u W₀).Γ.verify s π) (2 * a.calls)) ∧
      L.Brief (a.told u W₀) E₀ 1024 (2 ^ 64) (2 ^ 22) (2 ^ 87) (fun W => 6 * √(W / 2 ^ 128) + 1 / 2 ^ 41) sim) ∧
    ∃ u : (Code.salted 128).Outputs (Code.saltedLanes 128) In In, ∃ L : ((Code.aes 128 In In).scheme u W₀).Listed, ∀ n ≤ 2 ^ 32,
      L.Brief ((Code.aes 128 In In).told u W₀) (Setup.Aes.ideal u) 1024 n (2 ^ 22) ((n + 3) * 2 ^ 22)
        (fun W => (4 + 2 * √n) * √(W / 2 ^ 128) + 1 / 2 ^ 62) sim := by
  obtain ⟨h, c, x, u, -, L, e, p⟩ := code_meets 192 W₀
  obtain ⟨-, -, -, u', -, L', e', p'⟩ := code_meets 128 W₀
  obtain ⟨-, nr, bd, -⟩ := Top.codeBinds 192 Code.In Code.In
  have a := aesOwned _ _ _ _ W₀ u _ L h e
  have b := aesQuantumAt 192 _ _ W₀ u L e
  have f := (suiteFacts _ _ _ _ W₀ u).2 (Code.aes 192 _ _)
  exact ⟨⟨u, L, a.2 nr bd x x c, aesKept _ _ _ _ W₀ u _ _ 3 L h nr bd (Top.codeCounts ..) x x c e p, a.1, b.1, f.2.2.2 L e, f.1, f.2.1,
    f.2.2.1, (b.2 x x p).1 rfl⟩, u', L', ((aesQuantumAt 128 _ _ W₀ u' L' e').2 x x p').2 rfl⟩
/-- A teller and a lister that query Ascon's permutation in superposition land, at 2^29 members and the largest number of values. In both
suites so do the tellers and listers of the headlines. -/
theorem lands_at (x : Block) : let F' := mode (W₀ := .none) (A := Option Unit) inMap outMap; let n := 2 ^ 65
    let D : Teller (hashed asconWorld (Option Unit) Block) (fun _ : Empty => Unit) (2 ^ 29) KeyBits (Option Unit) Block Prop :=
      IdealWitness.super (fun y => .ask (.inl (.inl (.inr (.inl y)))) .ret) x (· = 0)
    let B : Prog _ (Two (hashed asconWorld (Option Unit) Block).R fun _ : Empty => Unit) _ :=
      IdealWitness.super (fun y => .ask (.inl (.inr (.inl y))) .ret) x fun _ => [((none : Option Unit), x)]
    tell (Setup.F Unit asconWorld) .closed D = tell modeAt .closed D.toMode ∧
    tell F' .closed D.toMode ≤ √(8 * work (1 : ℕ) (max (1 : ℕ) ((n : ℕ) + 1)) (0 : ℕ) / 2 ^ 128) + 1 / 2 ^ 60 ∧
    twin (Setup.F Unit asconWorld) .closed B = twin modeAt .closed (B.via toMode) ∧
    twin F' .closed (B.via toMode) ≤ work (1 : ℕ) (1 : ℕ) ((0 : ℕ) + 3 * (n : ℕ)) / 2 ^ 160 ∧
    ∀ s u (L : ((Code.salted s).called (Code.saltedLanes s) Unit Unit asconWorld u).Listed) (L' : ((Code.aes s Unit Unit).scheme u asconWorld).Listed)
      (q d h : ℕ), (∀ A : L.Player Bool (2 ^ 29) Prop, L.Lands (Setup.told u _) A q d h n →
        tell F' (Scheme.side (.random ((Code.salted s).called _ Unit Unit asconWorld u).ν)) (L.teller (Setup.told u _) A).toMode ≤
          √(8 * work q (max d ((n : ℕ) + 1)) (h + 2 * (n : ℕ)) / 2 ^ 128) + 1 / 2 ^ 60) ∧
      ∀ B, Lists B all 1 q d h n → let E : Env _ (((Code.aes s Unit Unit).scheme u asconWorld).Side Bool) := Scheme.side (Setup.Aes.ideal u)
        twin ((Code.aes s Unit Unit).scheme u asconWorld).F E B = twin modeAt E (B.via toMode) ∧
        twin F' E (B.via toMode) ≤ work q d (h + 3 * (n : ℕ)) / 2 ^ 160 := by
  intro F' n D B
  have H := landsIdeal Unit _ _ .closed 1 1 0 n (stillTabled _ _ _ _ fun _ _ _ => ⟨(), rfl⟩)
  have cD : Counted Tell.oracle (onTell all) 1 1 1 0 D := Counted.map (Counted.mono (j := 1 * 1) (h := 1 * 0)
    (Qrom.Witness.oneQuery.1.via fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩) le_rfl le_rfl le_rfl le_rfl) _
  have cB : Counted all (Sum.elim all fun _ => false) 1 1 1 0 B := Counted.map (Counted.mono (j := 1 * 1) (h := 1 * 0)
    (Qrom.Witness.oneQuery.1.via fun _ => by exact ⟨rfl, le_rfl, fun _ => trivial⟩) le_rfl le_rfl le_rfl le_rfl) _
  have none {m : _ → Bool} (e : ∀ c, m (.inl c) = false) (k) : Law.Calls m D k :=
    Law.calls_mono (Law.calls_map.2 (calls_via_zero fun _ => ⟨by simp [e], fun _ => trivial⟩)) (Nat.zero_le k)
  exact ⟨(H.1 _ 0 D).1, (H.1 _ 0 D).2 le_rfl le_rfl ⟨cD, none (fun _ => rfl) _⟩ (none (fun _ => rfl) _), (H.2 B).1,
    (H.2 B).2 ⟨cB, Hop.leaves_map _ fun _ => by norm_num [n]⟩, fun s u L L' q d h =>
      ⟨fun A l => (((joinedIdeal _ _ _ _ u).1 L Bool _ q d h n).1 A le_rfl le_rfl l).2.1, ((joinedIdeal _ _ _ _ u).2 _ L' Bool 0 q d h n).2⟩⟩
end Vrf.Ring.QHonest.Witness
