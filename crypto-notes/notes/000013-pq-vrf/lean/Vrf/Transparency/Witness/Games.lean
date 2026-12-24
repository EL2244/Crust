import Vrf.Transparency.Statement.Extract
import Vrf.Transparency.Statement.Marks
/-! # Pins: the game of extraction from a root, and the challenges and proofs of knowledge of Theorem 3 -/
noncomputable section
namespace Vrf.Transparency.Witness
open Classical Common Vrf.Nizk Vrf.Core Merkle
open Extract in
/-- Pin: the directory is read from the queries before the root and one extracted key, and the finder gets the keys of two checks. -/
theorem extract_game {G₀ G X U Y Key Pub Pk D N Z P K σ : Type} {R₀ : G₀ → Type} {R : G → Type} {V : Z → Type}
    (s : Setup R₀ X U Y Key Pub Pk N) (B : World (Extract.Hashes R X U Pk Y D N) V (Published Pk N P × σ))
    (B' : σ → List (X × D) → World (Extract.Hashes R X U Pk Y D N) V (Lookup X U Y D N P)) :
    game (K := K) s B B' = (do
      let ((a, t), seen) ← System.plain (B.serve watch ⟨[], []⟩)
      let r ← call (Try.check (.direct (s.pub a.pk) []) a.pok)
      let dir := r.2.elim [] fun w => Extract.directory (s.inv w.1 (s.pub a.pk)) s.known s.bits seen a.root
      let b ← System.plain (B' t dir)
      let u : U ← call (Try.other (Sum.inr (Sum.inl b.x)))
      let ok ← (accepts s.zero b.path s.bits a.root a.pk).via fun c => call (Try.other (Sum.inr (Sum.inr c)))
      let r' ← call (Try.check (.direct (s.pub a.pk) b.rows) b.proof)
      pure (r.1 ∧ r'.1 ∧ (u, b.path.y) ∈ b.rows ∧ ok ∧ b.path.leaf ≠ find dir b.x, a.pk, keys (r.2.toList ++ r'.2.toList))) ∧
    watch (R := R) (X := X) (U := U) (Pk := Pk) (Y := Y) (D := D) (N := N) (V := V) = fun
      | .inl (.inr (.inl x)), s => (fun u => (u, { s with names := (x, u) :: s.names })) <$> call (Sum.inl (Sum.inr (Sum.inl x)))
      | .inl (.inr (.inr a)), s => (fun v => (v, { s with points := (a, v) :: s.points })) <$> call (Sum.inl (Sum.inr (Sum.inr a)))
      | c, s => (·, s) <$> call c :=
  ⟨rfl, by funext c s; rcases c with (_ | _ | _) | _ <;> rfl⟩
open Anchored in
/-- Pin: the two proofs of knowledge that a challenge hashes, and the challenges of the game with marks. -/
theorem known_pin {X S F Sh Ch C Sd A P G Z Key O : Type} [Field F] {n : ℕ} {V : Z → Type} {R : G → Type} (H : Hash X S F C Sd)
    (know : A → P × P) (x : Closing S F C A) :
    pok (Sh := Sh) H know x = [(.direct (H.pub x.1) [], (know x.2.2.2.2).1), (.direct (H.pub x.2.1) [], (know x.2.2.2.2).2)] ∧
    Changed.pok (Sh := Sh) (Ch := Ch) H know x =
      [(.direct (H.pub x.1) [], (know x.2.2.2.2).1), (.direct (H.pub x.2.1) [], (know x.2.2.2.2).2)] ∧
    ∀ (f : O → Changed.Fork X Key S F Sh Ch C A P n) (B : World (Changed.Others R S F Ch C A Sd) V O), Changed.challenged f B =
      B >>= fun o => (o, ·) <$> each n fun i => call (Sum.inl (Sum.inr (closing ((f o).g i.castSucc) ((f o).g i.succ)))) :=
  ⟨rfl, rfl, fun _ _ => rfl⟩
end Vrf.Transparency.Witness
