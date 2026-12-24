import Vrf.Transparency.Cipher.Statement.Forms
/-! # Pins: the simulators with tests read a guess from the query, and from nothing else -/
noncomputable section
namespace Vrf.Transparency.Post.Guesses
open Classical Common Vrf.Nizk Vrf.Vole Transparency.Lists Function
/-- Pin: for padded messages, the guess is the witness that the query spells. -/
theorem blank_guess {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z W : Type} {V : Z → Type} (B : Blank R W) {O : Ops R Z V} {F : Faker O}
    (T : O.Tells F) (once : Prop) (l : List (R.St × Option (O.Kept F))) (z : Z) :
    (B.tester T once).guess l z = (B.target T l z).map (fun x => (x.1.x.1, x.2)) ∧
    B.target T l z = ((l.findSome? fun y => y.2.bind fun m => (T.guess m z).map (m, ·)).bind fun x =>
      ((B.read x.1.x.1 x.2).filter fun w => S.cut (B.str x.1.x.1 w) = x.2).map (x.1, ·)) ∧
    (∀ b, (B.tester T once).set l b z = (l.findSome? fun y => y.2.bind fun m => F.install m.plan m.v.h z).or
      (if b then (B.target T l z).bind fun x => T.tell (B.unshift x.1 x.2) (B.str x.1.x.1 x.2) z else none)) ∧
    ∀ s, l.find? (fun y => decide (once ∧ y.1 = s)) = none →
      (B.tester T once).simulate s l = (fun m => (m.map (·.proof), (s, m) :: l)) <$> O.keep F (s, B.blank s) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ h => by simp only [Blank.tester, h]⟩
/-- Pin: each form of the list proof has this simulator, which reads the witness as the wrapper does. -/
theorem list_guess {F : Whole} {T R J W Wit : Type} [Fintype T] [Fintype W] {z : Size} {L : Lists F.G.K (Empty ⊕ T) R J W z}
    (U : L.Use Wit) : (∀ s, (blank U).read s = U.read ∧ (blank U).blank s = L.blank) ∧
    tester U = (blank U).tester (hashedTells (wrap F L).faker ⟨fun _ _ => none, fun _ _ _ => none⟩) False ∧
    (∀ e, testerRunning U e = (blank U).tester (hashedTells
      (wholeFaker F.G (wrap F L).z F.tree F.cap (Vole.running (S := (wrap F L).S) L.rel _ e) e rfl (wrap F L).sa (wrap F L).co)
      ⟨fun _ _ => none, fun _ _ _ => none⟩) False) ∧
    ∀ (K : Blocks F) [Fintype L.St] [Nonempty L.St] (Y : Layout K L),
      let X := Blank.tester (S := Y.form.S) (blank U) (hashedTells Y.form.faker ⟨fun _ _ => none, fun _ _ _ => none⟩) True
      ∀ u c, (Y.tester U).guess u (.inr c) = X.guess u c ∧ (∀ b, (Y.tester U).set u b (.inr c) = X.set u b c) ∧
        ∀ s, (Y.tester U).simulate s u = (X.simulate s u).via Y.grow :=
  ⟨fun _ => ⟨rfl, rfl⟩, rfl, fun _ => rfl, fun _ _ _ _ _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl⟩⟩
/-- Pin: joined and numbered simulators pass on the guesses of their parts. -/
theorem joined_guess {S W I C Z P N : Type} {rel : S → W → Prop} {VC : C → Type} {V : Z → Type} [Fintype N] [Nonempty N] :
    (∀ (A : I → Piece rel) (T : Testers A) at' u z, (T.pi A at').guess u z = ((T z.1).guess (u z.1) z.2).bind (fun x =>
        if at' ((A z.1).claim x.1) = ⟨z.1, x.1⟩ then some ((A z.1).claim x.1, ((A z.1).turn x.1).symm x.2) else none) ∧
      ∀ b, (T.pi A at').set u b z = (T z.1).set (u z.1) b z.2) ∧
    (∀ (A : I → Piece rel) (T : Testers A), joinedTester A T = T.orIdle.pi (orIdle A) (place A) ∧ (∀ i, T.orIdle (some i) = T i) ∧
      ∀ u z, (T.orIdle none).guess u z = none) ∧
    (∀ (A : I → Part rel VC) u i z, (Part.tester A).guess u (.inr ⟨i, z⟩) = ((A i).T.guess (u i) (.inr z)).bind (fun y =>
        if Part.spot A ((A i).claim y.1) = some ⟨i, y.1⟩ then some ((A i).claim y.1, ((A i).turn y.1).symm y.2) else none) ∧
      ∀ c, (Part.tester A).guess u (.inl c) = none) ∧
    ∀ (T : Tester (S × N) W P V) u z, T.unnumbered.guess u z = ((T.guess u.1 z).filter (·.1 ∈ u.2)).map fun x => (x.1.1, x.2) :=
  ⟨fun _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩, fun _ _ => ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩,
    fun _ _ _ => rfl⟩
/-- Pin: the directory's simulators join those of its jobs. -/
theorem directory_guess (F : Whole) {Key Pub U Y S I : Type} {C : Keys F.G.K Key Pub U Y} (e : C.Exact (F.dm + 1))
    {rel : S → Key × Key → Prop} (J : I → Job C rel) :
    digestTester F e J = joinedTester (fun i => (J i).piece F e) (fun i => tester (use F e (J i))) ∧
    (∀ w, runningTester F e J w = joinedTester (fun i => runningPiece F e (J i) (w i)) (fun i => testerRunning (use F e (J i)) (w i)) ∧
      ∀ i, (runningPiece F e (J i) (w i)).Γ = (use F e (J i)).running (w i) ∧ (runningPiece F e (J i) (w i)).turn = ((J i).turn ·.1)) ∧
    (∀ j : Job C rel, use F e j = (j.live F).use ((j.live F).faithful e) j.π) ∧
    ∀ (K : Blocks F) (j : Job C rel) (a : Laid K j), letI := a.fin; letI := a.ne
      (a.part e).T = a.Y.tester (use F e j) ∧ (a.part e).Γ = a.Y.system (use F e j) ∧ (a.part e).turn = fun t => j.turn t.1 :=
  ⟨rfl, fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, fun _ => rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
end Vrf.Transparency.Post.Guesses
