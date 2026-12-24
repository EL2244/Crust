import Vrf.Lattice.Witness.Secrecy
/-! # Pins for Gaussian noise on the proof's samples -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Quantum Vrf.Core Claims Claims.Step6 Vrf.Lattice.Streams Vrf.Streams

/-- The noise is a ternary vector followed by an independent vector of the law ψ. The Gaussian has the weights exp(-x²/(2·3.2²)). -/
def NoiseLaw : Prop := (∀ (S : Step6) ψ, S.noise ψ =
    (Vrf.Streams.both (vecLaw tern S.P.bind) (vecLaw ψ S.M)).map fun e => modq S.Q' (Fin.append e.1 e.2)) ∧
  0 < gauss 3.2 0 0 ∧ ∀ x : ℤ, gauss 3.2 0 x = .ofReal (Real.exp (-x ^ 2 / 20.48)) * gauss 3.2 0 0
/-- One distinguisher serves both problems, which differ in the noise alone, and ternary noise gives Theorems 4 and 5 as stated. -/
def SameCode : Prop := ∀ (S : Step6) [NeZero S.P.q], (∀ A v, ∃ D,
    let π (u : Fin (S.P.bind + S.M) → Ring S.Q') :=
      (fun i : Fin S.P.bind => u (.castAdd _ i), fun (n : Fin S.M) (i : Fin S.P.m) => u (.natAdd _ n) (Fin.ofNat 256 i))
    S.term v A = mlweShown (rom S.P) (ternaryVec S.Q' S.P.n6) (ternaryVec _ _) π D ∧
      ∀ ψ, S.termWith ψ v A = mlweShown (rom S.P) (ternaryVec S.Q' S.P.n6) (S.noise ψ) π D) ∧
  (∀ ψ A, S.latticesWith ψ A = keyTerms S.P A + max |S.termWith ψ True A| |S.termWith ψ False A|) ∧
  S.SecrecyWith tern = S.Secrecy ∧ S.PseudorandomWith tern = S.Pseudorandom ∧ S.UnalteredWith tern = S.Unaltered
/-- `Gives`, for Gaussian noise and any number of quantum queries. -/
def GivesWide (S : Step6) [NeZero S.P.q] (w : ℕ) (ε : ℝ) : Prop := ∀ rule, Precise S.P rule → ∀ q d h N : ℕ, N ≤ 2 ^ 64 →
  let U := user S.P rule; let μ := fun _ => unif Output; let lat := S.latticesWith (gauss 3.2)
  (work q d (h + 2 * N + 8 : ℕ) ≤ 2 ^ w →
    (∀ A : Attacker _ _ (Reply S.P) Prop, Uses A Sum.isLeft q d h N → (simulator S.P rule).delta (rom S.P) μ A.shadow ≤ lat A.shadow + ε) ∧
    ∀ A : Attacker _ _ U.Tests Prop, Uses A Sum.isLeft q d h N → |U.pseudorandom (rom S.P) μ A.shadow| ≤
      lat ((U.answers μ true).run A.shadow) + lat ((U.answers μ false).run A.shadow) + 2 * ε) ∧
  (work q d (h + 2 * N + 18 : ℕ) ≤ 2 ^ w → ∀ A : Attacker _ _ (Reply S.P) _, Uses A Sum.isLeft q d h N →
    U.chance (rom S.P) (Scheme.mauls _) A.shadow ≤ lat ((tester S.P).run A.shadow) + ε + 2 ^ w / 2 ^ S.P.T)
/-- The seven rows after 2^64 requests. -/
def WideRows : Prop := GivesWide ⟨cat1, 144, 43800⟩ 70 (1 / 2 ^ 32) ∧ GivesWide ⟨cat1, 132, 42400⟩ 70 (1.003 / 2 ^ 24) ∧
  GivesWide ⟨cat3, 140, 60400⟩ 130 (1 / 2 ^ 33) ∧ GivesWide ⟨cat3, 128, 58400⟩ 130 (1.012 / 2 ^ 28) ∧
  GivesWide ⟨cat5, 148, 80400⟩ 186 (1 / 2 ^ 33) ∧ GivesWide ⟨cat5, 136, 77900⟩ 186 (1.006 / 2 ^ 27) ∧
  GivesWide ⟨tight, 172, 51900⟩ 67 (1.0001 / 2 ^ 34)
/-- The rows have the sets, moduli and roots of `Moduli`. The last term is the same at the larger moduli, and at most four times as large
at the others. -/
def WideTable : Prop := let row (l : List (Params × ℕ × ℕ × ℕ)) (S : Step6) [NeZero S.P.q] root last := (S.P, S.logD, root, last) ∈ l
  ∀ l, (Moduli (row l) ↔ ∀ r ∈ [(cat1, 144, 135, 99), (cat1, 132, 135, 90), (cat3, 140, 199, 98), (cat3, 128, 199, 93), (cat5, 148, 255, 98),
      (cat5, 136, 255, 93), (tight, 172, 135, 129)], r ∈ l) ∧
    (WideModuli (row l) ↔ ∀ r ∈ [(cat1, 144, 135, 99), (cat1, 132, 135, 88), (cat3, 140, 199, 98), (cat3, 128, 199, 92), (cat5, 148, 255, 98),
      (cat5, 136, 255, 91), (tight, 172, 135, 127)], r ∈ l)
def WidePins : Prop := NoiseLaw ∧ SameCode ∧ WideRows ∧ WideTable

theorem each_append {α : Type} (p p' : PMF α) (n m : ℕ) : (each (n + m) fun i => if i.val < n then p else p') =
    (Vrf.Streams.both (each n fun _ => p) (each m fun _ => p')).map fun e => Fin.append e.1 e.2 := by
  ext v
  refine .trans ?_ (Subgaussian.map_equiv_apply _ (Fin.appendEquiv n m) v).symm
  have key (a : Fin n → α) (b : Fin m → α) : Vrf.Streams.both (each n fun _ => p) (each m fun _ => p') (a, b) = (each n fun _ => p) a * (each m fun _ => p') b := by
    simp only [Vrf.Streams.both, PMF.bind_apply, PMF.map_apply, Prod.mk.injEq]
    rw [tsum_eq_single a fun a' h => by simp [h.symm]]; simp
  refine .trans ?_ (key _ _).symm
  simp [each_apply, Fin.prod_univ_add]
theorem noiseLaw : NoiseLaw := by
  refine ⟨fun S ψ => ?_, Gauss.gauss_pos (by norm_num) _ _, fun x => (Gauss.gauss_ratio (by norm_num) 0 x 0).trans (by norm_num)⟩
  have := each_append (each 256 fun _ => tern) (each 256 fun _ => ψ) S.P.bind S.M
  simp only [← apply_ite fun p : PMF ℤ => each 256 fun _ => p] at this
  exact (congrArg (PMF.map (modq S.Q')) this).trans (PMF.map_comp ..)
theorem givesWide {S : Step6} [NeZero S.P.q] {root last w ε} (a : let ψ := gauss 3.2
    S.SecrecyWith ψ root last ∧ S.PseudorandomWith ψ root last ∧ S.UnalteredWith ψ root last ∧ S.Lifts ∧ TestLifts S.P)
    (r : RestLe root last w (fun _ => True) ε) : GivesWide S w ε := fun rule p q d h N n =>
  ⟨fun l => have := r q d _ N trivial n l
    ⟨fun A u => ((a.1 rule p).2 A q d h N u.caps u.sends n).trans (by linarith),
      fun A u => (a.2.1 rule p A q d h N u.caps u.sends n).trans (by linarith)⟩, fun l A u => by
    have := r q d _ N trivial n l
    have : work q d (h + 2 * N + 18) / 2 ^ S.P.T ≤ 2 ^ w / 2 ^ S.P.T := by gcongr; exact_mod_cast l
    linarith [a.2.2.1 rule p A q d h N u.caps u.sends n]⟩
theorem widePins : WidePins := by
  obtain ⟨a, b, c, d, e, f, g⟩ := wideNoise
  refine ⟨noiseLaw, fun S _ => ⟨fun _ _ => ⟨_, rfl, fun _ => rfl⟩, fun _ _ => rfl, Secrecy.claims_tern S⟩,
    ⟨givesWide a (restLe (0.7072 / 2 ^ 32) ?_ ?_ ?_ ?_), givesWide b (restLe (0.7072 / 2 ^ 32) ?_ ?_ ?_ ?_),
      givesWide c (restLe (0.7072 / 2 ^ 34) ?_ ?_ ?_ ?_), givesWide d (restLe (0.7072 / 2 ^ 34) ?_ ?_ ?_ ?_),
      givesWide e (restLe (0.7072 / 2 ^ 34) ?_ ?_ ?_ ?_), givesWide f (restLe (0.7072 / 2 ^ 34) ?_ ?_ ?_ ?_),
      givesWide g (restLe (1 / 2 ^ 34) ?_ ?_ ?_ ?_)⟩,
    fun l => by simp only [Moduli, WideModuli, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]⟩
  all_goals norm_num
end Vrf.Lattice.Witness
