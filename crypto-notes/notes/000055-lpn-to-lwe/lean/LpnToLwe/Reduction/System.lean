import LpnToLwe.Garbling.Garble
import LpnToLwe.Garbling.ManyPads
import LpnToLwe.LPN.Locks
import LpnToLwe.Reduction.Multiply

/-!
# The secret is the record of a decryption

The system of Section 10. The input wires `[f(y) = v]` encode the LPN secret `y`. Each of them is covered by a pad,
whose key is encrypted under the condition of the wire, and the garbled circuit decrypts the keys of the active wires
and removes their pads. One uniform vector `u f` is added to the columns of all wires of `f`. Three facts follow.

* The record `x` of the decryption solves the system: `U x + e = ∑ u f` (`rarely_unsolved`).
* The matrix `U` is pseudorandom given `x` and `e`, because the keys of the other wires are erased (`matrix_hidden`).
* The pair `(U, ∑ u f)` is pseudorandom, because without `y` all keys look erased (`public_uniform`).

So `(A, A x + e)` is pseudorandom for a uniform `A`. The paper concludes only that `x` is hard to find, and passes from
search to decision later. The third fact makes that unnecessary.
-/

noncomputable section
namespace LpnToLwe
open Complexity Cryptography Matrix Finset

/-- Put some columns in front of a matrix. -/
def join {ι In Col R : Type} : (In → ι → R) × Matrix ι Col R ≃ Matrix ι (In ⊕ Col) R where
  toFun q := fromCols (of q.1)ᵀ q.2
  invFun U := (U.toCols₁.col, U.toCols₂)
  left_inv _ := rfl
  right_inv := fromCols_toCols

theorem join_affine {ι In Col R : Type} [AddCommGroup R] : Affine (join (ι := ι) (In := In) (Col := Col) (R := R)) :=
  fun _ _ _ => by ext r (_ | _) <;> rfl

theorem join_mulVec {ι In Col R : Type} [Fintype In] [Fintype Col] [CommRing R] (q : (In → ι → R) × Matrix ι Col R)
    (a : In → R) (x : Col → R) : join q *ᵥ Sum.elim a x = ∑ ν, a ν • q.1 ν + q.2 *ᵥ x :=
  (fromCols_mulVec_sumElim _ _ a x).trans (by rw [mulVec_transpose, vecMul_eq_sum]; rfl)

/-- The ingredients of the system. The circuit's input consists of the secret and of the public ciphertexts. -/
structure Setup (Q : ℕ) [NeZero Q] (ι F A Ct : Type) [Fintype ι] [Fintype F] [Fintype A] [Bits Ct] [Finite Ct]
    [Nonempty Ct] (k d b S : ℕ) (ε δ ε' : ℝ) where
  symbol : F → Str k → A
  decrypt : Str k → Ct → Fin d → Str b
  locks : Locks S ε δ (fun (ν : F × A) y => symbol ν.1 y = ν.2) decrypt
  pad : Pad Q ι d b
  secure : pad.Secure S ε
  garbling : Garbling Q ι S ε' (Set.range fun i (z : Str k × (F × A → Ct)) => bit i z.2)
    (fun (ν : F × A) z => symbol ν.1 z.1 = ν.2)
    fun (o : (F × A) × Fin d × Str b) z => 𝟙[symbol o.1.1 z.1 = o.1.2 ∧ decrypt z.1 (z.2 o.1) o.2.1 = o.2.2]

namespace Setup
variable {Q : ℕ} [NeZero Q] {ι F A Ct : Type} [Fintype ι] [Fintype F] [Fintype A] [Bits Ct] [Finite Ct] [Nonempty Ct]
  {k d b S : ℕ} {ε δ ε' : ℝ} (D : Setup Q ι F A Ct k d b S ε δ ε')

/-- A key and a noise for each input wire. -/
def keys : Law (F × A → (Fin d → Str b) × (ι → ZMod Q)) := ((unif _).prod D.pad.noise).iid (F × A)

section
variable (z : Str k × (F × A → Ct)) (p : F × A → (Fin d → Str b) × (ι → ZMod Q)) (ω : D.garbling.Coins)

/-- The matrix `U`, for the family `P` and the vectors `u`. -/
def matrix (P : Fin d → Str b → ι → ZMod Q) (u : F → ι → ZMod Q) : Matrix ι (F × A ⊕ D.garbling.Col) (ZMod Q) :=
  join (fun ν => D.garbling.inputColumn ω z (fun o => P o.2.1 o.2.2) ν - (∑ l, P l ((p ν).1 l) + (p ν).2) + u ν.1,
    D.garbling.matrix ω z fun o => P o.2.1 o.2.2)

/-- The record `x`, and the error: the noises of the active wires plus the errors at the failing checks. -/
def solution : (F × A ⊕ D.garbling.Col → ZMod Q) × (ι → ZMod Q) :=
  (Sum.elim (fun ν => 𝟙[D.symbol ν.1 z.1 = ν.2]) (D.garbling.secret ω z),
    ∑ f, (p (f, D.symbol f z.1)).2 + D.garbling.error ω z)

/-- The solution, the matrix and the right-hand side, for a given input and given keys. -/
def outcome := D.pad.family.bind fun P => D.garbling.coins.bind fun ω =>
  law fun u : F → ι → ZMod Q => (D.solution z p ω, D.matrix z p ω P u, ∑ f, u f)

/-- Equation (10.1). -/
theorem solves (right : ∀ ν, D.symbol ν.1 z.1 = ν.2 → D.decrypt z.1 (z.2 ν) = (p ν).1) (P u) :
    D.matrix z p ω P u *ᵥ (D.solution z p ω).1 + (D.solution z p ω).2 = ∑ f, u f := by
  classical
  have pick {K : Type} [Fintype K] (a : K) (g : K → ι → ZMod Q) : ∑ v, (𝟙[a = v] : ZMod Q) • g v = g a := by
    simp [ind_eq]
  have garbled := D.garbling.solves ω z fun o => P o.2.1 o.2.2
  simp only [Fintype.sum_prod_type, ind_and, mul_smul, ← smul_sum, pick,
    fun f => right (f, D.symbol f z.1) rfl] at garbled
  simp only [matrix, solution, join_mulVec, Fintype.sum_prod_type, pick, sum_add_distrib, sum_sub_distrib]
  rw [← garbled]
  abel

end

/-- The whole experiment. -/
def experiment := (unif (Str k)).bind fun y => D.keys.bind fun p =>
  (Law.pi fun ν => D.locks.encrypt y ν (p ν).1).bind fun c => D.outcome (y, c) p

/-- The law of the record and the error. -/
def secret := D.experiment.map Prod.fst

/-- The record solves the system unless a decryption fails. -/
theorem rarely_unsolved : (D.experiment.pr fun o => o.2.1 *ᵥ o.1.1 + o.1.2 ≠ o.2.2) ≤ Fintype.card (F × A) * δ := by
  classical
  simp only [experiment, Law.pr_bind]
  refine Law.ex_le_const _ fun y => Law.ex_le_const _ fun p => le_trans ?_ <|
    (Law.pi fun ν => D.locks.encrypt y ν (p ν).1).pr_exists_le_card_mul_const
      (E := fun ν c => D.symbol ν.1 y = ν.2 ∧ D.decrypt y (c ν) ≠ (p ν).1) fun ν =>
        (Law.pr_pi_apply (fun ν => D.locks.encrypt y ν (p ν).1) ν
          fun c => D.symbol ν.1 y = ν.2 ∧ D.decrypt y c ≠ (p ν).1).trans_le (D.locks.opens y ν _)
  rw [Law.pr_eq]
  refine Law.ex_mono _ fun c => ?_
  split_ifs with wrong
  · exact Law.pr_le_one _ _
  · simp [outcome, D.solves (y, c) p _ fun ν active => by_contra fun ne => wrong ⟨ν, active, ne⟩]

/-- Fresh pads may be replaced by uniform vectors. If a part `mix` of the system is then uniform, this part and the
columns of the gates are together pseudorandom given the record of the gates. -/
theorem padded {X : Type} [AddCommGroup X] [Finite X] (z)
    (mix : (Fin d → Str b → ι → ZMod Q) × (F × A → ι → ZMod Q) → (F × A → ι → ZMod Q) × (F → ι → ZMod Q) → X)
    (affine : Affine fun q : _ × _ => mix q.1 q.2) (onto : ∀ c, Function.Surjective (mix c)) :
    (D.keys.bind fun p => D.pad.family.bind fun P => D.garbling.coins.bind fun ω => law fun u =>
      ((D.garbling.secret ω z, D.garbling.error ω z),
        mix (P, D.garbling.inputColumn ω z fun o => P o.2.1 o.2.2) (fun ν => ∑ l, P l ((p ν).1 l) + (p ν).2, u),
        D.garbling.matrix ω z fun o => P o.2.1 o.2.2)) ≋[S, Fintype.card (F × A) * ε + ε']
      (D.garbling.coins.map fun ω => (D.garbling.secret ω z, D.garbling.error ω z)).prod (unif _) := by
  have columns (ω) := (D.garbling.affine ω z).comp
    (f := fun (q : (Fin d → Str b → ι → ZMod Q) × (F × A → ι → ZMod Q)) o => q.1 o.2.1 o.2.2) fun _ _ _ => rfl
  have pads := (D.secure.many (F × A)).reduce (D.garbling.coins.prod (unif (F → ι → ZMod Q)))
    (fun a q => ((D.garbling.secret a.1 z, D.garbling.error a.1 z),
      mix (q.1, D.garbling.inputColumn a.1 z fun o => q.1 o.2.1 o.2.2) (q.2, a.2),
      D.garbling.matrix a.1 z fun o => q.1 o.2.1 o.2.2)) fun a => .prodMk (.const _) <| .prodMk
        (affine.comp ((Affine.id.fst.prodMk (columns a.1).fst).prodMk (Affine.id.snd.prodMk (.const a.2))))
        (columns a.1).snd
  have gates := AffIndist.bind D.pad.family fun P =>
    AffIndist.reduce (D.garbling.hides z fun o => P o.2.1 o.2.2) (unif X) fun m q => (q.1, m, q.2)
  refine (pads.congr ?_ ?_).trans (gates.congr rfl ?_) <;> ext φ <;>
    simp only [Pad.sample, Law.iid, Law.pi_map, Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law]
  · exact Law.ex_comm _ _ _
  · refine Law.ex_congr _ fun P => (Law.ex_comm _ _ _).trans (Law.ex_congr _ fun ω => ?_)
    rw [← (affine.comp ((Affine.const (P, D.garbling.inputColumn ω z fun o => P o.2.1 o.2.2)).prodMk .id)).law_eq_unif
      (onto _), ex_law, ex_unif_pair]
  · simp only [Law.ex_const, ex_unif_pair, Law.ex_comm (unif X)]

/-- The ciphertexts say nothing about the keys of the inactive wires, so these can be drawn again afterwards. -/
theorem redraw [DecidableEq A] {X : Type} (y : Str k) (next : (F × A → Ct) → _ → Law X) :
    (D.keys.bind fun p => (Law.pi fun ν => D.locks.encrypt y ν (p ν).1).bind (next · p)) =
      D.keys.bind fun p => (Law.pi fun ν => D.locks.encrypt y ν (p ν).1).bind fun c =>
        D.keys.bind fun fresh => next c fun ν => if D.symbol ν.1 y ≠ ν.2 then fresh ν else p ν := by
  conv_lhs => rw [keys, Law.iid, ← Law.pi_resample _ fun ν : F × A => D.symbol ν.1 y ≠ ν.2, Law.bind_bind]
  refine Law.bind_congr _ fun p => ?_
  rw [Law.bind_comm _ D.keys, Law.map_bind]
  refine Law.bind_congr _ fun fresh => congrArg (Law.bind · _) (congrArg Law.pi (funext fun ν => ?_))
  dsimp only
  split_ifs with inactive
  exacts [by simp only [D.locks.erases y ν _ inactive], rfl]

/-- The matrix is pseudorandom given the record and the error. For each `f`, all but one of the wires `[f(y) = v]`
have a fresh pad, and all have the summand `u f`. -/
theorem matrix_hidden :
    (D.experiment.map fun o => (o.1, o.2.1)) ≋[S, Fintype.card (F × A) * ε + ε'] D.secret.prod (unif _) := by
  classical
  simp only [secret, experiment, Law.bind_map, ← Law.bind_prod_left]
  refine .bind _ fun y => ?_
  rw [D.redraw y fun c p => (D.outcome (y, c) p).map fun o => (o.1, o.2.1)]
  refine .bind _ fun p => .bind _ fun c => ?_
  let old (P : Fin d → Str b → ι → ZMod Q) (ν : F × A) := ∑ l, P l ((p ν).1 l) + (p ν).2
  refine ((D.padded (y, c) (fun a q ν => a.2 ν - (if D.symbol ν.1 y ≠ ν.2 then q.1 ν else old a.1 ν) + q.2 ν.1)
    (by fun_prop) fun a U => ?_).map (fun q => ((Sum.elim (fun ν : F × A => (𝟙[D.symbol ν.1 y = ν.2] : ZMod Q)) q.1.1,
      ∑ f, (p (f, D.symbol f y)).2 + q.1.2), join q.2)) ?_).congr ?_ ?_
  · let u (f) := U (f, D.symbol f y) - (a.2 (f, D.symbol f y) - old a.1 (f, D.symbol f y))
    refine ⟨(fun ν => a.2 ν + u ν.1 - U ν, u), funext fun ⟨f, v⟩ => ?_⟩
    obtain rfl | inactive := eq_or_ne (D.symbol f y) v
    · simp [u]
    · simp only [ite_eq_left inactive]; abel
  · exact .prodMk (.prodMk (.pi ((Affine.const _).sumElim Affine.id.fst.fst)) (by fun_prop))
      (join_affine.comp Affine.id.snd)
  · simp only [outcome, Law.bind_map, law_map]
    refine Law.bind_congr _ fun fresh => Law.bind_congr _ fun P => Law.bind_congr _ fun ω => law_congr fun u =>
      Prod.ext (by simp [solution]) (congrArg join (Prod.ext (funext fun ν => ?_) rfl))
    by_cases active : D.symbol ν.1 y = ν.2 <;> simp [old, active]
  · ext φ
    simp only [outcome, Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law, Law.ex_const, ← ex_unif_equiv join]
    rfl

/-- The matrix and the right-hand side are pseudorandom. They are affine in the ciphertexts, which can be replaced by
uniform ones, and then every pad is fresh. -/
theorem public_uniform [Nonempty F] :
    D.experiment.map Prod.snd ≋[S, ε + (Fintype.card (F × A) * ε + ε')] unif _ := by
  have isPublic (p ω P u) : (D.matrix · p ω P u) ∈ affineIn (Set.range fun i (z : Str k × _) => bit i z.2) _ :=
    affineIn.map (D.garbling.isPublic ω fun o => P o.2.1 o.2.2)
      (f := fun q => join (fun ν => q.1 ν - (∑ l, P l ((p ν).1 l) + (p ν).2) + u ν.1, q.2))
      (join_affine.comp (by fun_prop))
  have noSecret (y c p ω P u) : D.matrix (0, c) p ω P u = D.matrix (y, c) p ω P u :=
    affineIn.eq_of_bits (isPublic p ω P u) (Set.forall_mem_range.2 fun _ => rfl)
  let advice := D.keys.prod (D.pad.family.prod (D.garbling.coins.prod (unif (F → ι → ZMod Q))))
  have lpn := AffIndist.bind advice fun a => D.locks.looksUniform (fun ν => (a.1 ν).1) _
    (fun c => (D.matrix (0, c) a.1 a.2.2.1 a.2.1 a.2.2.2, ∑ f, a.2.2.2 f)) <| affineIn.prodMk
      (affineIn.comp (isPublic _ _ _ _) (Prod.mk 0) (Set.forall_mem_range.2 fun i => affineIn.of_bit ⟨i, rfl⟩))
      (affineIn.const _)
  refine (lpn.congr ?_ (Law.bind_comm advice (unif _) _)).trans
    ((AffIndist.bind (unif (F × A → Ct)) fun c => ?_).congr rfl (Law.bind_const _ _))
  · ext φ
    simp only [experiment, outcome, advice, Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law,
      Law.ex_comm _ (unif (Str k))]
    refine Law.ex_congr _ fun y => Law.ex_congr _ fun p => ?_
    simp only [noSecret y, Law.ex_comm _ (Law.pi fun ν => D.locks.encrypt y ν (p ν).1)]
  refine ((D.padded (0, c) (fun a q => (fun ν => a.2 ν - q.1 ν + q.2 ν.1, ∑ f, q.2 f)) (by fun_prop)
    fun a U => ?_).map (fun q => (join (q.2.1.1, q.2.2), q.2.1.2))
      (.prodMk (join_affine.comp (by fun_prop)) (by fun_prop))).congr rfl ?_
  · classical
    let u : F → ι → ZMod Q := Pi.single (Classical.arbitrary F) U.2
    exact ⟨(fun ν => a.2 ν + u ν.1 - U.1 ν, u), Prod.ext (funext fun ν => by dsimp only; abel) (by simp [u])⟩
  · ext φ
    simp only [Law.ex_map, Law.ex_prod, Law.ex_const, ex_unif_pair,
      ← ex_unif_equiv (join (ι := ι) (In := F × A) (Col := D.garbling.Col) (R := ZMod Q))]
    exact Law.ex_congr _ fun _ => Law.ex_comm _ _ _

/-- The record and the error make a pseudorandom system with a uniform matrix. -/
theorem hard [Nonempty F] {N : ℕ} (hS : N ^ 6 ≤ S) (hι : Fintype.card ι ≤ N)
    (hκ : Fintype.card (F × A ⊕ D.garbling.Col) ≤ N) (hQ : Q ≤ N) (hN : 20 ≤ N) :
    system D.secret ≋[N, Fintype.card (F × A) * (2 * ε + δ) + 2 * ε' + ε] unif _ := by
  have garbled := (D.matrix_hidden.symm.mono hS le_rfl).multiply hι hκ hQ hN
  have solved := (close_map_map D.experiment (fun o => (o.2.1, o.2.1 *ᵥ o.1.1 + o.1.2)) Prod.snd).affIndist (S := N)
  have rare := (D.experiment.pr_mono (E := fun o => (o.2.1, o.2.1 *ᵥ o.1.1 + o.1.2) ≠ o.2)
    fun _ ne eq => ne (Prod.ext rfl eq)).trans D.rarely_unsolved
  exact ((garbled.trans solved).trans (D.public_uniform.mono ((Nat.le_self_pow (by simp) N).trans hS) le_rfl)).le
    (by linarith)

/-- The error is the sum of one noise for each map, and of an independent error of the gates at a random input. -/
theorem error_law : ∃ inputs : Law (Str k × (F × A → Ct)), D.secret.map Prod.snd =
    Fintype.card F • D.pad.noise + inputs.bind fun z => D.garbling.coins.map (D.garbling.error · z) := by
  refine ⟨(unif (Str k)).bind fun y => ((unif (Fin d → Str b)).iid (F × A)).bind fun keys =>
    (Law.pi fun ν => D.locks.encrypt y ν (keys ν)).map (Prod.mk y), ?_⟩
  rw [secret, experiment, Law.map_map, Law.bind_map, Law.bind_bind, add_bind_law]
  refine Law.bind_congr _ fun y => ?_
  have noise : Fintype.card F • D.pad.noise = (D.pad.noise.iid (F × A)).map fun e => ∑ f, e (f, D.symbol f y) := by
    rw [← card_univ, ← sum_const, ← Law.map_map _ (fun (e : F × A → ι → ZMod Q) f => e (f, D.symbol f y)) (∑ f, · f),
      Law.pi_map_comp (fun _ => D.pad.noise) fun _ _ h => congrArg Prod.fst h]
    exact (pi_map_sum (fun _ : F => D.pad.noise) (fun _ e => e) univ).symm
  ext φ
  simp only [noise, keys, outcome, solution, Law.iid, Law.pi_prod, Law.ex_bind, Law.ex_map, Law.ex_prod, ex_law,
    ex_add_law, Law.ex_const, Law.ex_comm (Law.pi fun _ : F × A => D.pad.noise)]

theorem weight_le {γ : ℕ∞} (gates : ∀ z, ∀ ω ∈ D.garbling.coins.support, weight (D.garbling.secret ω z) ≤ γ) :
    ∀ p ∈ D.secret.support, weight p.1 ≤ Fintype.card (F × A) + γ := by
  simp only [secret, experiment, outcome, Law.mem_support_map, Law.mem_support_bind, mem_support_law]
  rintro _ ⟨_, ⟨y, -, p, -, c, -, P, -, ω, hω, u, rfl⟩, rfl⟩
  refine (weight_sumElim _ _).trans_le (add_le_add (weight_le_card fun ν => ?_) (gates _ ω hω))
  by_cases active : D.symbol ν.1 y = ν.2 <;> simp [active]

end Setup
end LpnToLwe
