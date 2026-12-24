import MaskedHiding.LeafFedMass
import MaskedHiding.LongCoinSimulation
import Reproof.UniversalKeys
/-! The leaf: its statements, and their join with the stop chance under the nonce rule. -/
open Finset Classical
noncomputable section
namespace MaskedHiding.HidingStatements
open Reproofs Law MaskedHiding LeafRounds
variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra (ZMod 2) F] [Algebra F K] [Algebra F L]
  [Algebra (ZMod 2) K] [Finite F] [Finite L] [Finite K]

/-- when true values are arbitrary functions of what they may read -/
theorem leaf_view_model {s : LeafRounds.Shape} {In J T : Type} [Finite T] (c : Fed s F L K In J) (pt : T → J)
    (g : Good c) (i : Interp c pt) :
    (∀ md u, (unif (Mask s F L K)).map (blocks c pt md u) = unif _) ∧
    (∀ u, Complete c u → ∀ m, view c pt none u m = fill c pt (blocks c pt none u m)) ∧
    (∀ u, Complete c u → (unif _).map (view c pt none u) = LeafRounds.sim c pt) ∧
    (∀ u₀, (unif _).map (view c pt (some c.β) u₀) = LeafRounds.sim c pt) ∧
    ∀ md u, UnifGiven (unif (Mask s F L K)) (fun m => (pub c u m, gv c u m))
      fun m => (e2 c u m, e1 c md u m, e3 c m) :=
  ⟨fun md u => blocks_unif c pt md u g i, fun u h m => view_fill c pt none u m g h,
    fun u h => view_law c pt none u g i h, fun u => view_law c pt _ u g i rfl, fun md u => e_given c md u g⟩

variable [IsScalarTower (ZMod 2) F K]
section fed
variable (P : Prog F K) {J T : Type} (pF : J ↪ F) (x : Fin 8 → K) (ξ : Fin P.ϱ → L × L) (h : ℕ → Ans K)

/-- hn: the divisors exist -/
theorem leaf_complete {u : P.Tb} (hv : P.Valid x (P.wit u)) (hn : ∀ I, Prog.eqQ (Prog.xs (P.lc h 0) 0) I ≠ 0) (m) :
    let c := P.fed pF x ξ h
    c.v (pub c u m) = v0 c u m ∧ e2 c u m + c.β * c.v (pub c u m) + c.β ^ 2 * e1 c none u m
      + c.β ^ 3 * e3 c m = ∑ p, (LeafRounds.lam c p + c.β * c.α p) * χ c u m p :=
  ⟨P.complete pF x ξ h hv hn m, vprime _ none u m (.inr rfl) (P.complete pF x ξ h hv hn)⟩
end fed

variable (hF : Nat.card F = 2 ^ 16) (hK : Nat.card K = 2 ^ 128)
include hF hK
section rounds
variable {P : Prog F K} {J Val M T Nn Sn St V : Type} [AddCommGroup V] [Fintype T]
  (Z : Sched P L J Val M T Nn Sn St V) (x : Fin 8 → K)
/-- traces under the nonce rule have a witness-free law against every strategy -/
theorem leaf_traces (hT : Fintype.card T ≤ 31) {u u'} (hv : P.Valid x (P.wit u)) (hv' : P.Valid x (P.wit u'))
    (Γ : List Z.Msg → Val) (n : ℕ) :
    (unif _).map (fun m => trace (Z.iop x).InP ((Z.prover x none u).msg m) Γ n)
      = (unif _).map fun m => trace (Z.iop x).InP ((Z.prover x none u').msg m) Γ n :=
  trace_law _ _ _ _ _ _ n fun cs p _ => by
    obtain ⟨h, e, g, -⟩ := Z.ext x hF hK p Z.y0.2.2
    exact (Z.law_at x hK hT e g (md := none) hv).trans (Z.law_at x hK hT e g (md := none) hv').symm
/-- (e₂, e₁, e₃) is uniform given all messages before it: any table, prover and P* -/
theorem leaf_e_uniform (md u) {cs} (p : (Z.iop x).InP cs) (l : cs.length = P.q + 24) : UnifGiven (unif _)
    (fun m => fed ((Z.prover x md u).msg m) cs) fun m => ((Z.prover x md u).msg m cs).elim Prod.snd 0 :=
  Z.e_unif x hF hK md u p l
end rounds

/-- the premises of the main statements hold for the leaf -/
theorem leaf_premises {P : Prog F K} {J Val M T Nn Sn St : Type} [Fintype T] [LinearOrder Nn]
    (Z : Sched P L J Val M T Nn Sn St (Fin 5 → K)) (hT : Fintype.card T ≤ 31) (hB : Z.Built) (x) :
    (Z.iop x).Hyp (1 / 2 ^ 640) ∧ (Z.iop x).HypWI (1 / 2 ^ 640) ∧
    ∀ {Wd Dg Rc : Type} (H : Hsh Z.Msg Val Nn St Wd J _ _ Dg Rc), Z.AbsorbsE H →
      Mass (Z.iop x) H (Z.iop x).s (1 / 2 ^ 384) := by
  have k : Universal Z.key := fun s hs => by
    obtain ⟨pack, e⟩ := hB.key
    have := Top.unif_equiv pack.toEquiv (hankel_univ s hs)
    rw [← this, e]
    exact ext_E fun f => by simp only [E_map]; rfl
  have s : ∀ s, Z.salt.w s ≤ 1 / 2 ^ 640 := fun s => by
    rw [hB.salt, w_unif, Nat.card_fun, hK, Nat.card_fin, ← pow_mul, Nat.cast_pow, one_div]; rfl
  exact ⟨Z.hyp x hF hK hT k s hB.num, Z.hypWI x hF hK hT k s, fun H a => Z.mass x hF hK H a⟩

/-! Families: x ranges over (format, statement), with program P x and public words st x.  How answers
are read (long coins, points, step 8) may depend on H at other tags.  n bounds the columns. -/
variable {X P0 Val M T Nn Sn St Wd Dg Rc J : Type} [Fintype T] [LinearOrder Nn] [Fintype J] [Finite Dg]
  (P : X → Prog F K) (st : X → Fin 8 → K) (hT : Fintype.card T ≤ 31) (hD : Nat.card Dg = 2 ^ 256)
  {n N : ℕ} (hn : Fintype.card J ≤ n)
include hT hD hn
omit hF hK hT in
theorem n_delta : (Fintype.card J : ℝ) * (Nat.card Dg * (1 / 2 ^ 640)) ≤ n * (1 / 2 ^ 384) := by
  rw [hD, show (2 : ℝ) ^ 640 = 2 ^ 256 * 2 ^ 384 from pow_add 2 256 384, Nat.cast_pow, Nat.cast_ofNat,
    mul_one_div, div_mul_cancel_left₀ (by positivity), one_div]
  gcongr

end MaskedHiding.HidingStatements
#print axioms MaskedHiding.HidingStatements.leaf_complete
