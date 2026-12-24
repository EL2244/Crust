import Vrf.Symmetric.Quantum.Witness.Figures
/-! # Pins: the classes, the marks, the reductions, and the claims read in full -/
noncomputable section
namespace Vrf.Symmetric.Quantum.Witness
open Classical Vrf.Core Vole Qrom AsconVrf
open Common hiding right
open Nizk (rom)

/-- The claims are on all frames that are well formed, on all forms, and on all exact forms whose coins are not derived. -/
theorem classes : (∀ C : ∀ {G Z : Type} {RG : G → Type} {V : Z → Type}, Told RG V → Env G RG → ((z : Z) → PMF (V z)) → Prop, EachTold C ↔
      ∀ (G Z : Type) (RG : G → Type) (V : Z → Type) [∀ g, Finite (RG g)] [∀ g, Nonempty (RG g)] [∀ z, Finite (V z)] [∀ z, Nonempty (V z)]
        (D : Told RG V) E ν, D.Ok → Quantum.Tabled E all → C D E ν) ∧
    (∀ P, EachForm P ↔ ∀ In G c z co sa C dg n₀, P In G c z co sa C dg n₀) ∧
    ∀ P, EachRuled P ↔ ∀ In G c z co sa, G.Exact → Finite (Pt (S := (AsconVrf.form In G c z co sa).S) (AsconVrf.form In G c z co sa).R
      (AsconVrf.form In G c z co sa).X) → co.Underived → P In G c z co sa :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
/-- Each mark counts its own calls alone, and the error of hiding is that of QHides for one call in a routine. -/
theorem marks {G Z M N En A Pk : Type} (o : G → Bool) (g : G) (z : Z) (m : M) (y : N) (e : En) (a : A) (p : Pk) (u : (G ⊕ Z) ⊕ M → Bool) :
    let at' (f : (G ⊕ Z) ⊕ Asks En A Pk → Bool) := [f (.inl (.inl g)), f (.inl (.inr z)), f (.inr (.output e)), f (.inr (.act a)),
      f (.inr (.peek p))]
    at' onZ = [false, true, false, false, false] ∧ at' (onG o) = [o g, false, false, false, false] ∧
    at' tests = [false, false, false, false, true] ∧ at' asks = [false, false, true, false, false] ∧
    at' (hashes o) = [o g, false, true, false, false] ∧ (∀ c, belowOuter (N := N) u (fun _ => false) (.inl (.inl c)) = u (.inl c)) ∧
    belowOuter u (fun _ => false) (.inl (.inr y)) = false ∧ belowOuter (N := N) u (fun _ => false) (.inr m) = false ∧
    ∀ one ε q d h n, hideAt one ε 1 q d h n = ε (work q d h) n (work q d (h + n + 1)) :=
  ⟨rfl, rfl, rfl, rfl, by simp [hashes, onG, asks], fun _ => rfl, rfl, rfl, fun _ _ _ _ _ _ => by simp [hideAt]⟩
section
variable {G Z : Type} {RG : G → Type} {V : Z → Type} (D : Told RG V)
/-- Each branch of the teller. It passes hashes and requests on, runs the simulator with tests, and returns the player's answer. -/
theorem teller : let up (c : G ⊕ Z) := left (R' := D.F.keyed.tested.Reply) (call c)
    let ask (c : D.F.keyed.tested.Ask) := right (R := Two RG V) (call c); let test := fun δ => ask (.peek δ)
    (∀ pk, D.teller.first pk = left (D.F.read pk) >>= fun d => pure (fun _ => pk, pk, d, [])) ∧ (∀ a s, D.teller.last a s = pure a) ∧
    (∀ g s, D.teller.host (.inl (.inl g)) s = (·, s) <$> up (.inl g)) ∧
    (∀ z s, D.teller.host (.inl (.inr z)) s = (·, s) <$> (D.T.query s.2.2 z).via (D.answer up test)) ∧
    (∀ e s, D.teller.host (.inr (.output e)) s = (·, s) <$> ask (.output e.2)) ∧
    (∀ i x s, D.teller.host (.inr (.act (.prove i x ()))) s = ask (.output x) >>= fun y =>
      (left (D.F.claim s.1 s.2.1 x (y.getD D.y₀))).via up >>= fun t =>
        (fun r => ((r.1.map (y.getD D.y₀, ·), ()), s.1, s.2.1, r.2)) <$> (D.T.host D.once (.prove (D.st t)
          ()) s.2.2).via (D.answer up test)) ∧
    (∀ g, D.answer up test (.other g) = up (.inl g)) ∧ (∀ z, D.answer up test (.hash z) = up (.inr z)) ∧
    (∀ s, D.answer up test (.said s) = pure (some D.say)) ∧
    ∀ s δ, D.answer up test (.test s δ) = test δ >>= fun r => r.elim (pure none) fun k =>
      (fun w => if D.Fit s w ∧ D.S.cut w = δ then some w else none) <$> (left (D.F.witness (D.back s) k)).via up :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => bind_congr fun _ => (_root_.map_bind ..).trans (bind_congr fun _ => Functor.map_map ..), fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
/-- The reductions are compositions, and the renamer passes requests on and returns the player's answer. -/
theorem reductions (Y : Type) (μ : PMF Y) [Nonempty D.F.D] [Nonempty D.F.H] [Nonempty D.F.X] (N : D.Named) :
    (∀ A, D.reduce μ A = D.teller.run ((Normal.toValues id Normal.named μ).run A)) ∧
    (∀ A, N.reduce μ A = D.teller.run (N.renamer.run ((Normal.toValues id Normal.named μ).run A))) ∧
    (∀ k, N.renamer.first k = (k, ·) <$> left (D.F.read (k 0))) ∧ (∀ a d, N.renamer.last a d = pure a) ∧
    (∀ c d, N.renamer.host (.inl c) d = (·, d) <$> left (N.J.world (D.F.flips fun _ => pure d) c)) ∧
    (∀ e d, N.renamer.host (.inr (.output e)) d = (·, d) <$> right (call (R := D.values.Reply) (.output e))) ∧
    (∀ i x d, N.renamer.host (.inr (.act (.prove i x ()))) d =
      (fun r => ((r.1.map (Prod.map id N.rc), ()), d)) <$> right (call (R := D.values.Reply) (.act (.prove i x ())))) ∧
    D.user = D.scheme.lasting 1 false true ∧ N.user = N.scheme.lasting 1 false true ∧ D.scheme.toVerifier = (D.F.core D.Γ).toVerifier :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, rfl⟩
end
/-- The claims on δ keep the simulator still, and the landing states the budget of the reduction and the first ideal bound. -/
theorem conjuncts {In Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) :
    (∀ (D : Told (Ans direct In) V) ω η ε, Reduces ν D ω η ε → ∀ (Y : Type) (μ : PMF Y) (A : (D.outputs Y).Player Prop) q d h n,
      AsconVrf.Meets A q d h n → (D.simulator Y ω η).Still (fun _ => μ) 3) ∧
    ∀ B₀ B q d h n, Lands (In := In) ν B₀ B q d h n → Budget (ordered B) q d h q d (h + 2 * n + 1) n ∧
      (keyedOn (V := V) direct In (·.elim)).telling (idealWorld direct In (.random ν)) (unif _) (unif _) (ordered B) ≤
        min (Ideal.split q d h n load 0) (Ideal.rounds q d h n load 0) + rare n (work q d (h + 2 * n + 3 : ℕ)) + 1 / 2 ^ 234 :=
  ⟨fun _ _ _ _ r Y μ A q d h n m => (r Y μ A q d h n m).1, fun _ _ _ _ _ _ l => ⟨l.2.1, l.2.2.1⟩⟩
/-- With no key for the coins, the reduction and the ideal game hold too. With named hashes the scheme is AsconVrf.hashed,
for each error of hiding. -/
theorem unkeyed (In G c z co) (o : Coins.Unkeyed co) : (∀ sa C dg n₀, let D := noKey In G c z co sa C dg n₀
      (∀ one ε, (AsconVrf.form In G c z co sa).QHides C dg n₀ one ε →
        Reduces Pt.law D (unif _) (unif _) (ε (leanFaker G z C dg n₀ sa co).stuck)) ∧
      ∀ (Y : Type) (μ : PMF Y) q d h n (A : Calling (D.outputs Y)), A.Meets q d h n →
        AsconVrf.Meets A.real q d h n ∧ Lands Pt.law (D.reduce μ A.real) (passed D μ A) q d h n) ∧
    let N := named In G c z co; let L := lean In G c z co 0
    N.scheme.hashed Cipher.Dg = hashed In G c z co ∧ (∀ μ : PMF Cipher.Dg, (N.simulator _ (unif _) (unif _)).Still (fun _ => μ) 3) ∧
      ∀ one ε, L.QHides (digests (S := L.S) _ _) id rfl one ε → NamedReduces In G c z co (ε L.faker.stuck) :=
  have N := Main.named In G c z co o
  ⟨fun sa C dg n₀ => ⟨fun one ε h => (Main.reduction In G c z co sa C dg n₀ one ε h).2 o,
    fun Y μ q d h n => (Main.idealGame In G c z co sa C dg n₀ Y μ q d h n).2 o⟩, N.1, N.2.1, N.2.2.2.1⟩
/-- For each form with a key for its coins, a tester's advantage is at most δ at two players with its counts. -/
theorem tester (In G c z co sa C dg n₀) (Y : Type) (μ : PMF Y) : let D := withKey In G c z co sa C dg n₀
    ∀ (M : (D.outputs Y).Sim) E (A : (D.outputs Y).Tester) q d h n, Sends Sum.isLeft A n → (∀ k,
      Counted Sum.isLeft Sum.isLeft 1 q d h (A k)) →
    let B (b : Bool) := ((D.outputs Y).answers (fun _ => μ) b).run A
    |(D.outputs Y).pseudorandom E (fun _ => μ) A| ≤ M.delta E (fun _ => μ) (B true) + M.delta E (fun _ => μ) (B false) ∧
      ∀ b, AsconVrf.Meets (B b) q d h n := fun M E A q d h n s u => by
  have t := Main.tested _ _ _ _ _ _ Pt.law (forms In G c z co sa C dg n₀).1 tabled_law Y μ M E A
  have e {α β : Type} : (Sum.elim (fun _ => true) fun _ => false : α ⊕ β → Bool) = Sum.isLeft := funext fun | .inl _ | .inr _ => rfl
  refine ⟨t.1, fun b => ⟨?_, (t.2 b n s).1⟩⟩
  have := (t.2 b n s).2 (fun _ => true) 1 q d h
  rw [e, e] at this; exact this u
end Vrf.Symmetric.Quantum.Witness
