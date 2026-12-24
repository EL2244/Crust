import Vrf.Lattice.Witness.Secrecy
import Vrf.Lattice.Witness.Pins
/-! # Pins: the solvers, Theorems 4 and 5 at every work, several keys, and the numbers of step 6 -/
noncomputable section
namespace Vrf.Lattice.Witness
open Classical Common Quantum Vrf.Core Claims Claims.Step6 Qrom

/-! ## The solvers -/
/-- Each term is the advantage of the code that `Lifts` counts, at every set and under each noise. -/
def Solvers : Prop := ∀ (S : Step6) [NeZero S.P.q] A, let P := S.P; let t := ternaryVec P.q P.n2
  keyTerms P A = adv P P.L1.q _ _ (weightVec P) ((red1 P).run A) + adv P P.L2.q _ _ (ternaryVec _ _) ((red2 P).run A) +
    adv P P.q _ _ t ((red3 P).run A) + adv P P.q _ _ t ((red4 P).run A) + adv P P.q _ _ t ((red5 P).run A) +
    adv P P.q _ _ t ((red6 P).run A) ∧
  ∀ v,
    let last (noise : PMF (Fin (P.bind + S.M) → Ring S.Q')) := mlweShown (rom P) (ternaryVec S.Q' P.n6) noise
      (fun u => (fun i : Fin P.bind => u (.castAdd _ i), fun n : Fin S.M => S.shown (u (.natAdd _ n)))) fun z =>
      (S.rerand.reduction _ (some v)).run (S.around.run A) ((z.1.submatrix (.castAdd _) id, z.2.1), fun n => (z.1 (.natAdd _ n), z.2.2 n))
    S.term v A = last (ternaryVec S.Q' (P.bind + S.M)) ∧ ∀ ψ, S.termWith ψ v A = last (S.noise ψ)
/-- For an attacker that always says b, whatever it asks, the six terms of the key are 0, and so is the term that says b at a fragile
value. -/
def Steadfast : Prop := ∀ (S : Step6) [NeZero S.P.q] (b : Prop) (A : Player S.P Prop), (∀ pk, Leaves (· = b) (A pk)) →
  keyTerms S.P A = 0 ∧ S.term b A = 0 ∧ ∀ ψ, S.termWith ψ b A = 0
/-- The tester keeps the key that it is given, passes each call on, and notes the proofs alone. -/
def Forwards : Prop := ∀ (P : Params) pk s, (tester P).first pk = pure (pk, pk 0, []) ∧
  (∀ p, (tester P).host (.inl p) s = (·, s) <$> call (R := Reply P) (.inl p)) ∧
  (∀ e, (tester P).host (.inr (.output e)) s = (·, s) <$> call (R := Reply P) (.inr (.output e))) ∧
  ∀ i x rnd, (tester P).host (.inr (.act (.prove i x rnd))) s =
    (fun r => (r, s.1, (x, r.1) :: s.2)) <$> call (R := Reply P) (.inr (.act (.prove i x rnd)))
def SolverPins : Prop := Solvers ∧ Steadfast ∧ Forwards

/-! ## The theorems at every work -/
/-- √(W/2^root) or W/2^root, and (N + 1)/2^last, with c classical calls. -/
def beyond (root last q d c N : ℕ) : ℝ :=
  (if q = 0 then (c : ℝ) / 2 ^ root else (√c + 2 * √(q * d)) / √(2 ^ root)) + (N + 1) / 2 ^ last
/-- Theorems 4 and 5, with the lattice terms `lat`. -/
def OneKey (S : Step6) [NeZero S.P.q] (lat : Player S.P Prop → ℝ) (root last : ℕ) : Prop := ∀ rule, Precise S.P rule →
  let U := user S.P rule; let μ := fun _ => unif Output
  Law.Pointwise U.mark (fun _ => true) 3 ((simulator S.P rule).game μ).host ∧ ∀ q d h N : ℕ, N ≤ 2 ^ 64 →
    (∀ A : Attacker _ _ (Reply S.P) Prop, Uses A Sum.isLeft q d h N →
      (simulator S.P rule).delta (rom S.P) μ A.shadow ≤ lat A.shadow + beyond root last q d (h + 2 * N + 8) N) ∧
    (∀ A : Attacker _ _ U.Tests Prop, Uses A Sum.isLeft q d h N → |U.pseudorandom (rom S.P) μ A.shadow| ≤
      lat ((U.answers μ true).run A.shadow) + lat ((U.answers μ false).run A.shadow) + 2 * beyond root last q d (h + 2 * N + 8) N) ∧
    ∀ A : Attacker _ _ (Reply S.P) _, Uses A Sum.isLeft q d h N → U.chance (rom S.P) (Scheme.mauls _) A.shadow ≤
      (√(h + 2 * N + 18) + 2 * √(q * d)) ^ 2 / 2 ^ S.P.T + lat ((tester S.P).run A.shadow) + beyond root last q d (h + 2 * N + 18) N
/-- The same for n keys. -/
def AllKeys (S : Step6) [NeZero S.P.q] (root last : ℕ) : Prop := ∀ rule, Precise S.P rule → ∀ n q d h N : ℕ, N ≤ 2 ^ 64 →
  let U := user S.P rule; let μ := fun _ => unif Output; let V := (scheme S.P rule).lasting n false true
  let all := (scheme S.P rule).system V; let c := 8 * n + 8195 * N + h
  (∀ A : Attacker _ _ all.Tests Prop, Uses A Sum.isLeft q d h N → |all.pseudorandom (rom S.P) (fun _ => unif Output) A.shadow| ≤
    ∑ j, (let B := (Scheme.hybrid V j fun _ => unif Output).run A.shadow
      S.lattices ((U.answers μ true).run B) + S.lattices ((U.answers μ false).run B)) + n * (2 * beyond root last q d (c + 8) N)) ∧
  ∀ A : Attacker _ _ (Two _ all.Reply) _, Uses A Sum.isLeft q d h N → all.chance (rom S.P) (Scheme.mauls _) A.shadow ≤
    ∑ j, S.lattices ((tester S.P).run ((Scheme.embeds V j fun g => ((0 : Fin 1), g.2)).run A.shadow)) +
      n * ((√(c + 18) + 2 * √(q * d)) ^ 2 / 2 ^ S.P.T + beyond root last q d (c + 18) N)
/-- The circuits run the reductions that the terms name. -/
def Circuits (S : Step6) [NeZero S.P.q] : Prop := (S.Lifts ∧ TestLifts S.P) ∧ ∀ q d h N : ℕ, N ≤ 2 ^ 64 →
  (∀ A v, Uses A Sum.isLeft q d h N → let L := S.rerand.reduction (fun _ : Bytes => S.P.Stream) (some v)
    ∀ z, Same (L.run (S.around.run A.shadow) z) (aside L.ν (((A.inside S.around).through L).shadow z))) ∧
  (∀ A, Uses A Sum.isLeft q d h N → ∀ z, Same ((tester S.P).run A.shadow z) ((A.inside (tester S.P)).shadow z)) ∧
  ∀ rule b A, Uses A Sum.isLeft q d h N → let c := (user S.P rule).answers (fun _ => unif Output) b
    ∀ z, Same (c.run A.shadow z) ((A.inside c).shadow z)
/-- The exponents of proofs.md, sections 6, 8 and 9. `ManyCounts` pins the circuits for several keys. -/
def EveryWork : Prop :=
  let row (S : Step6) [NeZero S.P.q] root last := OneKey S S.lattices root last ∧ Circuits S ∧ AllKeys S root last ∧ ManyLifts S.P
  row ⟨cat1, 144, 11180⟩ 135 99 ∧ row ⟨cat1, 132, 10830⟩ 135 90 ∧ row ⟨cat3, 140, 15390⟩ 199 98 ∧ row ⟨cat3, 128, 14900⟩ 199 93 ∧
  row ⟨cat5, 148, 20480⟩ 255 98 ∧ row ⟨cat5, 136, 19860⟩ 255 93 ∧ row ⟨tight, 172, 13220⟩ 135 129
/-- The exponents for Gaussian noise on the further samples of step 6. -/
def EveryWorkWide : Prop :=
  let row (S : Step6) [NeZero S.P.q] root last := OneKey S (S.latticesWith (gauss 3.2)) root last ∧ Circuits S
  row ⟨cat1, 144, 43800⟩ 135 99 ∧ row ⟨cat1, 132, 42400⟩ 135 88 ∧ row ⟨cat3, 140, 60400⟩ 199 98 ∧ row ⟨cat3, 128, 58400⟩ 199 92 ∧
  row ⟨cat5, 148, 80400⟩ 255 98 ∧ row ⟨cat5, 136, 77900⟩ 255 91 ∧ row ⟨tight, 172, 51900⟩ 135 127

/-! ## Step 6 -/
/-- At each modulus, a uniform value is fragile with chance at most 2^(-a/2), and the noise passes E with chance at most 2^-b. A uniform
value has no clear claim with the chance of its set. -/
def FragileAt : Prop :=
  (∀ r ∈ [((⟨cat1, 144, 11180⟩ : Step6), 204, 149), (⟨cat1, 132, 10830⟩, 180, 149), (⟨cat3, 140, 15390⟩, 212, 212),
      (⟨cat3, 128, 14900⟩, 188, 212), (⟨cat5, 148, 20480⟩, 210, 276), (⟨cat5, 136, 19860⟩, 186, 276), (⟨tight, 172, 13220⟩, 259, 149)],
    let (S, a, b) := r
    mass (unif (Value S.P)) {w | Fragile S.P S.B w} ^ 2 ≤ 1 / 2 ^ a ∧
    Leftover.tail S.P.m (S.P.n6 * 256) (2 / 3) (S.M / 3) (9 / 16) S.E ≤ 1 / 2 ^ b) ∧
  (∀ r ∈ [(cat1, 265), (cat3, 389), (cat5, 517), (tight, 313)],
    mass (unif (Value r.1)) {w | claimOf r.1 (lift r.1 w) = none} ^ 2 ≤ 1 / 2 ^ r.2) ∧
  Digits ∧ Steady ∧ Meets ∧ ValueIsDot

theorem shown_const {Q : Type} {R : Q → Type} {A T : Type} [CommRing A] [Fintype A] {k m : ℕ} (E : Env Q R) (χ ψ)
    (π : (Fin m → A) → T) (b : Prop) {D : Matrix (Fin m) (Fin k) A × T → Prog Q R Prop}
    (u : ∀ z, Yields (D z) (· = b)) : mlweShown E χ ψ π D = 0 := by
  have law {p : Prog Q R Prop} (u : Yields p (· = b)) (s) : (lawWith E.answer p s).map Prod.fst = .pure b := by
    induction p generalizing s with
    | ret a => exact (PMF.pure_map ..).trans (congrArg _ u)
    | draw q k ih => exact (PMF.map_bind ..).trans ((bind_congr_support q fun b hb => ih b (u b hb) s).trans (PMF.bind_const ..))
    | ask x k ih => exact (PMF.map_bind ..).trans ((congrArg (E.answer x s).bind (funext fun r => ih r.1 (u.2 r.1) r.2)).trans
        (PMF.bind_const ..))
  have one (p : PMF _) : E.Pr (sample p >>= D) = (PMF.pure b True).toReal := by
    simp only [Env.Pr, Env.law, law (p := sample p >>= D) fun b _ => u b]
    simp
  simp only [mlweShown, Common.tell, one, sub_self]
theorem steadfast : Steadfast := by
  intro S _ b A u
  have sim {G D J : Type} {RG : G → Type} {first : J → Prog G RG (Public S.P × D)} {H secret} (j : J) :
      Yields ((simCode first H secret).run A j) (· = b) :=
    yields_of_leaves (Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Live.serve (u _) _ _) fun _ h => h)
  have key {J : Type} (i patch put) (z : J) : Yields ((hybrid S.P i patch put).run A z) (· = b) := by
    unfold hybrid; exact sim z
  have yes (z) : Yields (S.around.run A z) (· = b) := by
    unfold Step6.around; exact sim z
  have last (ψ) : S.termWith ψ b A = 0 ∧ S.term b A = 0 := by
    constructor <;> refine shown_const _ _ _ _ b fun z => ?_
    all_goals
      refine yields_map.2 (yields_served (F := (· = b)) (yields_bind.2 ((yields_served (yes _) _ _).imp fun r h => ?_)) _ _)
      show (if _ then b else r.1) = b
      split
      exacts [rfl, h]
  refine ⟨?_, (last (.pure 0)).2, fun ψ => (last ψ).1⟩
  simp only [keyTerms, red1, red2, red3, red4, red5, red6, keyReduction, shown_const _ _ _ _ b (key _ _ _), abs_zero, add_zero]
theorem solverPins : SolverPins :=
  ⟨fun _ _ _ => ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩, steadfast, fun _ _ _ => ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩⟩
theorem beyond_eq (root last q d c N : ℕ) : rest root last q d c N = beyond root last q d c N := by
  by_cases h : q = 0
  · subst h; rw [(restForms ..).1, beyond, if_pos rfl]
  · rw [(restForms _ _ _ _ _).2 q h, beyond, if_neg h]
theorem circuits {S : Step6} [NeZero S.P.q] (a : S.Lifts) (b : TestLifts S.P) : Circuits S :=
  ⟨⟨a, b⟩, fun _ _ _ _ n => ⟨fun A v u => (a.2.2.2.2.2.2.1 A _ _ _ _ u.caps u.sends n v).2,
    fun A u => (a.2.2.2.2.2.2.2 A _ _ _ _ u.caps u.sends n).2.2, fun rule c A u => (b rule c A _ _ _ _ u.caps u.sends).2.2⟩⟩
theorem oneKey {S : Step6} [NeZero S.P.q] {root last} (a : S.Secrecy root last) (b : S.Pseudorandom root last)
    (c : S.Unaltered root last) : OneKey S S.lattices root last := fun rule p => ⟨(a rule p).1, fun q d h N n =>
  ⟨fun A u => beyond_eq .. ▸ (a rule p).2 A q d h N u.caps u.sends n, fun A u => beyond_eq .. ▸ b rule p A q d h N u.caps u.sends n,
    fun A u => beyond_eq .. ▸ c rule p A q d h N u.caps u.sends n⟩⟩
theorem oneKeyWith {S : Step6} [NeZero S.P.q] {ψ root last} (a : S.SecrecyWith ψ root last) (b : S.PseudorandomWith ψ root last)
    (c : S.UnalteredWith ψ root last) : OneKey S (S.latticesWith ψ) root last := fun rule p => ⟨(a rule p).1, fun q d h N n =>
  ⟨fun A u => beyond_eq .. ▸ (a rule p).2 A q d h N u.caps u.sends n, fun A u => beyond_eq .. ▸ b rule p A q d h N u.caps u.sends n,
    fun A u => beyond_eq .. ▸ c rule p A q d h N u.caps u.sends n⟩⟩
theorem allKeys {S : Step6} [NeZero S.P.q] {root last} (c : S.ManyPseudorandom root last ∧ S.ManyUnaltered root last ∧ ManyLifts S.P) :
    AllKeys S root last := by
  refine fun rule p n q d h N l => ⟨fun A u => ?_, fun A u => ?_⟩
  · have := c.1 rule p n A q d h N u.caps u.sends l
    beta_reduce at this
    rw [beyond_eq, show 8 * n + 8193 * N + h + 2 * N = 8 * n + 8195 * N + h by omega] at this
    exact this
  · have := c.2.1 rule p n A q d h N u.caps u.sends l
    beta_reduce at this
    rw [beyond_eq, show 8 * n + 8193 * N + h + 2 * N = 8 * n + 8195 * N + h by omega, work,
      show ((8 * n + 8193 * N + h : ℕ) : ℝ) + 2 * N = (8 * n + 8195 * N + h : ℕ) by push_cast; ring] at this
    exact this
theorem everyWork : EveryWork := by
  have row {S : Step6} [NeZero S.P.q] {root last} (a : S.Secrecy root last ∧ S.Pseudorandom root last ∧ S.Lifts ∧ TestLifts S.P)
      (b : S.Unaltered root last ∧ S.Lifts) (c : S.ManyPseudorandom root last ∧ S.ManyUnaltered root last ∧ ManyLifts S.P) :=
    And.intro (oneKey a.1 a.2.1 b.1) (And.intro (circuits b.2 a.2.2.2) (And.intro (allKeys c) c.2.2))
  obtain ⟨a, b, c, d, e, f, g⟩ := theorem4; obtain ⟨a', b', c', d', e', f', g'⟩ := theorem5
  obtain ⟨a'', b'', c'', d'', e'', f'', g''⟩ := manyKeys
  exact ⟨row a a' a'', row b b' b'', row c c' c'', row d d' d'', row e e' e'', row f f' f'', row g g' g''⟩
theorem everyWorkWide : EveryWorkWide := by
  have row {S : Step6} [NeZero S.P.q] {ψ root last}
      (a : S.SecrecyWith ψ root last ∧ S.PseudorandomWith ψ root last ∧ S.UnalteredWith ψ root last ∧ S.Lifts ∧ TestLifts S.P) :=
    And.intro (oneKeyWith a.1 a.2.1 a.2.2.1) (circuits a.2.2.2.1 a.2.2.2.2)
  obtain ⟨a, b, c, d, e, f, g⟩ := wideNoise
  exact ⟨row a, row b, row c, row d, row e, row f, row g⟩
theorem fragileAt : FragileAt := by
  obtain ⟨di, un, st, ra, ⟨n1, n2, n3, n4, n5, n6, n7, -⟩, ⟨c1, c3, c5, c9⟩, me, va⟩ := rescaling
  have one {S : Step6} {l t} (h : S.Holds l t) : mass (unif (Value S.P)) {w | Fragile S.P S.B w} ^ 2 ≤ 1 / 2 ^ t ∧
      Leftover.tail S.P.m (S.P.n6 * 256) (2 / 3) (S.M / 3) (9 / 16) S.E ≤ 1 / 2 ^ l :=
    ⟨(pow_le_pow_left₀ ENNReal.toReal_nonneg (ra _ h.1 _ (by unfold Step6.B; positivity)) 2).trans
      (by simpa using (Rat.cast_le (K := ℝ)).2 h.2.2.2.2.2.2), h.2.2.2.2.2.1⟩
  have two {P t} (f : Fits P) (h : (P.m * Claims.one P P.longest) ^ 2 ≤ 1 / 2 ^ t) :
      mass (unif (Value P)) {w | claimOf P (lift P w) = none} ^ 2 ≤ 1 / 2 ^ t :=
    (pow_le_pow_left₀ ENNReal.toReal_nonneg (un P f).2 2).trans (by simpa using (Rat.cast_le (K := ℝ)).2 h)
  refine ⟨?_, ?_, di, st, me, va⟩ <;> simp only [List.forall_mem_cons]
  · exact ⟨one n1, one n2, one n3, one n4, one n5, one n6, one n7, nofun⟩
  · exact ⟨two n1.1 c1, two n3.1 c3, two n5.1 c5, two n7.1 c9, nofun⟩
end Vrf.Lattice.Witness
