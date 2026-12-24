import NodeHiding.AttemptFromRecord
import NodeHiding.NodeBounds
import NodeHiding.FieldTestsSampler
/-! Wire bytes, stops and search times are functions of records. -/
open Finset Classical
noncomputable section
namespace NodeHiding.HidingResults
open Reproofs Law MaskedHiding NodeHiding
variable {K F Z By : Type} [Field K] [Field F] [Algebra K F] [Finite K] [Finite F] (S : Setup K F) {P : Circ F}

/-- for any table and draws; read has no table among its arguments -/
theorem record_fixes_attempt {e : ℕ} (R : Tail K F Z By e) (x W d) :
    R.attempt S P x W d = R.read S x (prec (iop S P) R.hsh x W d) := attempt_read S R d

/-- one proof as it runs: place of the stop, nonces tried and bytes are within n₀ δ of a law fixed by x -/
theorem attempt_hidden [CharP F 2] [Finite Z] (hZ : Nat.card Z = 2 ^ 256) (h : P.Z) (R : Tail K F Z By 8) :
    ∃ D : (Fin 8 → K) → Law _, ∀ x W, Sat S P x W →
      KLle ((unif _).map (R.attempt S P x W)) (D x) (n0 * δ) := by
  obtain ⟨D, hD⟩ := prec_law (iop S P) R.hsh ⟨iop_hid S P h, fun _ _ => rfl, Nat.succ_pos _⟩
  refine ⟨fun x => (D x).map (R.read S x), fun x W s => ?_⟩
  have := ((hD x W s).map (R.read S x)).kl
  rw [delta_is (words_card S) hZ, Nat.card_fin, Reproofs.map_map] at this
  rwa [funext (record_fixes_attempt S R x W)]

/-- non-vacuity: some hashes let every attempt run to its end and release -/
theorem attempt_ends [CharP F 2] [Nonempty Z] (hK : Nat.card K = 2 ^ 64) (hF : Nat.card F = 2 ^ 192) :
    ∃ R : Tail K F Z Unit 8, ∀ x W d, R.attempt S P x W d = (43, 1, 1, some ()) := by
  obtain ⟨c, h⟩ := passing_coins S hK hF
  have t : Fin 48 ↪ Fin n0 := Fin.castLEEmb (by norm_num)
  let R : Tail K F Z Unit 8 := ⟨2 ^ 29, 2 ^ 24, fun _ _ _ => Classical.arbitrary Z,
    fun _ ms => ((c (ms.length - 1)).a, (c (ms.length - 1)).b), fun _ _ => True, fun _ _ _ => True, fun _ _ _ => t,
    fun _ _ => True, fun _ _ _ => True, fun _ _ _ _ => some ()⟩
  have l : ∀ k, least (fun _ => True) (2 ^ k) = some 0 := fun k => by
    have : ∀ g : ℕ → Prop, g 0 → least g (2 ^ k) = some 0 := fun g h => by
      rw [least, dif_pos ⟨0, by positivity, h⟩, (Nat.find_eq_zero _).mpr ⟨by positivity, h⟩]
    exact this _ trivial
  have g : ∀ q ms, R.strat q ms = ⟨(c (ms.length - 1)).a, (c (ms.length - 1)).b, some t⟩ := fun q ms => by
    simp only [Tail.strat, R, l, if_true, Option.map_some]
  have a : ∀ q Pv n, (run Pv (R.strat q) n).1.length = n ∧
      Ag n (fun j => ⟨(c j).a, (c j).b, some t⟩) (feed (run Pv (R.strat q) n).2) := fun q Pv n => by
    induction n with
    | zero => exact ⟨rfl, fun _ e => absurd e (Nat.not_lt_zero _)⟩
    | succ n ih =>
      refine ⟨by simp only [run, List.length_cons, ih.1], fun j e => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp e with e | rfl
      · exact (ih.2 j e).trans (feed_app [_] _ j (by rwa [run_len])).symm
      · simp [run, feed, g, ih.1, run_len]
  have e : ∀ q Pv, (trace (InLive S) Pv (R.strat q) 43).2.length = 43 := fun q Pv => by
    obtain ⟨m, u, e, -, b⟩ := trace_run (InLive S) Pv (R.strat q) 43
    rw [e, run_len]
    by_contra n
    refine b (by omega) ?_
    rw [InLive, run_len]
    exact (a q Pv m).2.live S ⟨(h m).1.1, (h m).1.2.1, (h m).1.2.2.1, (h m).1.2.2.2.1, fun _ => by simp⟩
  refine ⟨R, fun x W d => ?_⟩
  rw [Tail.attempt, e]
  simp only [Tail.out, R, tries, l, and_true, if_true, Option.elim_some, Option.bind_some, Nat.reduceLeDiff]
end NodeHiding.HidingResults
