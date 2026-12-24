import ClearCoins.GrabStatement
import Authority.AuthorityProofs.GapGamesProof
/-! The pseudorandomness terms of Owned as advantages in the games of Authority/GapGames, for any event that the end of the play decides. -/
open Classical
namespace ByteValidator
noncomputable section
/-- E holds only if the tree ends, and is then decided by V's coins, the words, the output, the log and the marks. -/
def Final {V : Validator} {U T : ℕ} (E : Play V U → Tape T → Prop) : Prop := ∃ F : Coin → (Fin U → Str) → Out V → Log → (Mark → Prop) → Prop,
  ∀ P ω, E P ω ↔ ∃ o, (P.t.go (.ofFn ω) fun _ => none) = .done o ∧ F P.r P.Y o (P.G ω T) (P.Marks ω)
namespace World
variable {W : Warden} {U : ℕ} (X : World W U) (E : Play W.1 U → Tape X.T → Prop) (x : X.Coins)
/-- onTapes, onLeaves and onWords, with E in place of theft. -/
def tapes (t : Req U → Fields) : Prop := X.sees x E (X.words x) fun h q =>
  X.dev x 2 h q {x.2.2.1 q with sy := (t q).1, key := (t q).2.1, salt := (t q).2.2}
def leaves (y : Req U × Fin 1024 → Wd 64) : Prop := X.sees x E (X.words x) fun h q => X.dev x 4 h q {x.2.2.1 q with leaf := fun p => y (q, p)}
def blocks (y : Fin U → Wd 47) : Prop := X.sees x E (fun u => (y u).1 ++ [0]) fun h q => press (W.dev h) 6 h [] [] ((y q.u).1 ++ [0]) (x.2.2.1 q) q
/-- The gaps on E are a sum of advantages, but for Shade, whose chance on uniform digests is at most T²/2^480.
Tapes and leaves are read at T/15 requests at most; Shade is a guess at T digests in T tries. -/
def Games : Prop := let p := fun n => X.pr n E
  (|p 1 - p 2| = Prg tapeOf (X.tapes E) ∧ X.pr 3 Play.Shade = Keyed h60 X.shadeMsg X.onShades ∧
    |p 3 - p 4| = Prf h64 X.leafMsg (X.leaves E) ∧ |p 5 - p 6| = Prg aes3 (X.blocks E)) ∧
  |p 1 - p 2| + 2 * X.pr 3 Play.Shade + |p 3 - p 4| + |p 5 - p 6| ≤
    Prg tapeOf (X.tapes E) + 2 * (Prf h60 X.shadeMsg X.onShades + X.T ^ 2 / 2 ^ 480) + Prf h64 X.leafMsg (X.leaves E) + Prg aes3 (X.blocks E) ∧
  ∀ x, Reads (X.T / 15) (X.tapes E x) ∧ Reads (X.T / 15) (fun y : Req U → Fin 1024 → Wd 64 => X.leaves E x fun i => y i.1 i.2) ∧
    Guesses X.T (X.onShades x)
end World
def FinalGames (W : Warden) : Prop := ∀ U (X : World W U) E, Final E → X.Games E
def GrabGames (W : Warden) : Prop := ∀ U (X : World W U), X.Games Play.Grab
end

/-! ## Proof -/
open TapeTheorems ByteValidator.Core
namespace Gap
variable {W : Warden} {U : ℕ} (X : World W U) {E : Play W.1 U → Tape X.T → Prop}
theorem sees_last (h : Final E) : ∃ F : Coin → (Fin U → Str) → View (Out W.1) → Prop, (∀ r Y v, v.1 = none → ¬ F r Y v) ∧
    ∀ x Y D, X.sees x E Y D ↔ F x.1 Y (last X x Y D) := by
  obtain ⟨F, h⟩ := h
  refine ⟨fun r Y v => ∃ o, v.1 = some o ∧ F r Y o v.2.1 fun n => ∃ p, (p, n) ∈ v.2.2, fun _ _ _ e ⟨_, a, _⟩ => (nomatch e.symm.trans a), fun x Y D => (h ..).trans ?_⟩
  have k : ∀ (P : Play W.1 U) (ω : Tape X.T), let s := P.fin (.ofFn ω); (∃ o, (P.t.go (.ofFn (P.eff ω)) fun _ => none) = .done o ∧ F P.r P.Y o (P.G (P.eff ω) X.T) (P.Marks (P.eff ω))) ↔
      ∃ o, s.t.out = some o ∧ F P.r P.Y o s.g fun n => ∃ p, (p, n) ∈ s.ms := fun P ω => by
    rw [P.G_st _ X.T le_rfl, Play.take_all, funext fun n => propext (P.marks_iff (P.eff ω) n), show P.t.go _ (fun _ => none) = (P.st _).t from go_step _ P.t.init,
      Play.ofFn_eff, Play.st_eff]
    exact exists_congr fun o => and_congr_left' (by cases (P.fin _).t <;> simp [Q.out])
  exact k ..
attribute [local irreducible] press World.sees aes xof
theorem pr1 : X.pr 1 E = Keyed (fun k (_ : Unit) => tapeOf k) (fun _ _ => ()) (X.tapes E) :=
  swap X (fun z => ((z.1.1, z.1.2.1, fun q => {z.1.2.2.1 q with tk := z.2 q}, z.1.2.2.2), fun q => (z.1.2.2.1 q).tk)) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) fun z =>
    sees_eq X _ fun _ _ _ => by exact press12 _
theorem pr2 : X.pr 2 E = Blank (X.tapes E) :=
  swap X (fun z => ((z.1.1, z.1.2.1, fun q => {z.1.2.2.1 q with sy := (z.2 q).1, key := (z.2 q).2.1, salt := (z.2 q).2.2}, z.1.2.2.2),
    fun q => let L := z.1.2.2.1 q; (L.sy, L.key, L.salt))) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) fun z => .rfl
theorem pr3 (h : Final E) : X.pr 3 E = Keyed h64 X.leafMsg (X.leaves E) := by
  let o := fun (x : X.Coins) q (p : Fin 1024) => p.1 ∈ opened (W.dev (X.hm x)) (x.2.2.1 q)
  refine swap X (fun z => ((z.1.1, z.1.2.1, fun q => {z.1.2.2.1 q with salt := fun p => if o z.1 q p then (z.1.2.2.1 q).salt p else z.2 (q, p)}, z.1.2.2.2),
    fun i => if o z.1 i.1 i.2 then z.2 i else (z.1.2.2.1 i.1).salt i.2)) (fun z => ?_) (fun _ => ⟨rfl, rfl⟩) fun z => ?_
  · refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun q => congrArg (fun s => {z.1.2.2.1 q with salt := s}) (funext fun p => ?_)) rfl))) (funext fun i => ?_)
    · show (if o z.1 q p then if o z.1 q p then _ else _ else if o z.1 q p then _ else _) = _
      split <;> rfl
    · show (if o z.1 i.1 i.2 then if o z.1 i.1 i.2 then _ else _ else if o z.1 i.1 i.2 then _ else _) = _
      split <;> rfl
  · obtain ⟨F, -, f⟩ := sees_last X h
    exact (f ..).trans (.trans (iff_of_eq (congrArg (F _ _) (last_hm X _ (funext₂ fun q _ => by exact press34 fun p => z.2 (q, p))))) (f ..).symm)
theorem pr4 : X.pr 4 E = Blank (X.leaves E) :=
  swap X (fun z => ((z.1.1, z.1.2.1, fun q => {z.1.2.2.1 q with leaf := fun p => z.2 (q, p)}, z.1.2.2.2),
    fun i => (z.1.2.2.1 i.1).leaf i.2)) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) fun z => .rfl
theorem pr5 : X.pr 5 E = Keyed (fun k (_ : Unit) => aes3 k) (fun _ _ => ()) (X.blocks E) :=
  swap X (fun z => ((z.1.1, fun u => (z.2 u, (z.1.2.1 u).2), z.1.2.2), fun u => (z.1.2.1 u).1)) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) fun z =>
    sees_eq X _ fun _ _ _ => by exact press56 (.inl rfl)
theorem pr6 : X.pr 6 E = Blank (X.blocks E) :=
  swap X (fun z => ((z.1.1, fun u => ((z.1.2.1 u).1, (z.1.2.1 u).2.1, z.2 u), z.1.2.2), fun u => (z.1.2.1 u).2.2)) (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) fun z =>
    sees_eq X _ fun _ _ _ => by exact press56 (.inr rfl)
theorem reads {R : Type} (k : Final E) (x : X.Coins) {n} (h : n ≠ 0) (f : Req U → R → Luck) :
    Reads (X.T / 15) fun y => X.sees x E (X.words x) fun h q => X.dev x n h q (f q (y q)) := by
  obtain ⟨F, a, b⟩ := sees_last X k
  simp only [b, last, World.all_eq]
  have u := fun hm (β : Type) e => Rd.play (α := Out W.1) (β := β) (R := R) (E := F x.1 (X.words x)) (hE := a _ _)
    (P := fun y q => X.dev x n hm q (f q (y q))) (t := fun q a => X.dev x n hm q (f q a) .done)
    (p := fun _ _ e => (press_bind e _ _ _ _ _ _ _ _ .done).symm) (d := fun _ _ => press_deep h) (e := e)
  simpa only [List.length_ofFn, Nat.sub_zero, World.rest] using Rd.bind (d := 0) (s := X.first)
    (fun z => u z.1 _ _ (fun y => u z.1 _ (fun o _ => .done ⟨y.1, y.2.1, o.1, o.2⟩) (fun o _ _ _ => Reads.stop ..) (y.2.2 x.1)) (z.2 (X.words x))) (.ofFn x.2.2.2) (fun _ => none) [] trivial
end Gap
open Gap in
theorem final_games (W : Warden) : FinalGames W := fun U X E h => by
  have a : |X.pr 1 E - X.pr 2 E| = Prg tapeOf (X.tapes E) := by rw [pr1, pr2]; rfl
  have b : |X.pr 3 E - X.pr 4 E| = Prf h64 X.leafMsg (X.leaves E) := by rw [pr3 X h, pr4]; rfl
  have c : |X.pr 5 E - X.pr 6 E| = Prg aes3 (X.blocks E) := by rw [pr5, pr6]; rfl
  refine ⟨⟨a, shade3 X, b, c⟩, ?_, fun x => ⟨?_, ?_, shade_guess X x⟩⟩
  · have k : ∀ {a b p t x y z : ℝ}, a - b ≤ p → b ≤ t → x + 2 * a + y + z ≤ x + 2 * (p + t) + y + z := fun _ _ => by linarith
    rw [a, b, c, shade3]; exact k (le_abs_self _) (blank_le X)
  · exact reads X h x two_ne_zero fun q (t : Fields) => {x.2.2.1 q with sy := t.1, key := t.2.1, salt := t.2.2}
  · exact reads X h x four_ne_zero fun q y => {x.2.2.1 q with leaf := y}
theorem grab_games (W : Warden) : GrabGames W := fun U X => final_games W U X _
  ⟨fun r Y o g M => ∃ R, W.1.run o.c o.files r g o.bs = some R ∧ o.N.Fits ∧ ∀ ch ∈ parse o.c o.bs,
    o.N.Grab o.c o.bs ch fun y m => ∃ u, y = Y u ∧ ∀ n, M n → n.u ≠ u ∨ n.m ≠ m,
   fun _ _ => exists_congr fun _ => ⟨fun ⟨R, ⟨a, b⟩, c⟩ => ⟨a, R, b, c⟩, fun ⟨a, R, b, c⟩ => ⟨R, ⟨a, b⟩, c⟩⟩⟩
end ByteValidator
#print axioms ByteValidator.final_games
#print axioms ByteValidator.grab_games
