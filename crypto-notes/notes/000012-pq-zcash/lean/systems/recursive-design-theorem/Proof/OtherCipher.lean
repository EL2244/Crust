import Proof.StepWitness
import Proof.GameShares
/-! A cipher other than BLAKE3's: the same seven rounds, after the top bit of the counter is flipped. -/
namespace ReadStatement
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.ByteBridge
theorem ror_inj {k : UInt32} (h : k = 16 ∨ k = 12 ∨ k = 8 ∨ k = 7) {x y : UInt32} (e : ror x k = ror y k) : x = y := by
  have r : ∀ z : UInt32, (ror z k).toBitVec = z.toBitVec.rotateRight k.toNat := fun z => by rcases h with rfl | rfl | rfl | rfl <;> rfl
  have e := congrArg UInt32.toBitVec e; rw [r, r] at e
  refine UInt32.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun i hi => ?_)
  have l : 0 < k.toNat ∧ k.toNat < 32 := by rcases h with rfl | rfl | rfl | rfl <;> decide
  have := congrArg (·.getLsbD ((i + 32 - k.toNat) % 32)) e
  simp only [BitVec.getLsbD_rotateRight, Nat.mod_eq_of_lt l.2] at this
  split at this
  · rwa [show k.toNat + (i + 32 - k.toNat) % 32 = i by omega] at this
  · rwa [show (i + 32 - k.toNat) % 32 - (32 - k.toNat) = i by omega, decide_eq_true (by omega), Bool.true_and, Bool.true_and] at this
theorem gU_inj {a b c d a' b' c' d' x y} (e : gU a b c d x y = gU a' b' c' d' x y) : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  simp only [gU, Prod.mk.injEq] at e; obtain ⟨eA, eB, eC, eD⟩ := e
  have xr : ∀ {u v w : UInt32}, u ^^^ w = v ^^^ w → u = v := fun h => (UInt32.xor_left_inj _).1 h
  have ad : ∀ {u v w : UInt32}, u + w = v + w → u = v := fun h => (UInt32.add_left_inj _).1 h
  have b1 := ror_inj (by simp) eB; rw [eC] at b1; replace b1 := xr b1
  have d1 := ror_inj (by simp) eD; rw [eA] at d1; replace d1 := xr d1
  have a1 := ad eA; rw [b1] at a1; replace a1 := ad a1
  have c1 := eC; rw [eD] at c1; replace c1 := ad c1
  have b0 := ror_inj (by simp) b1; rw [c1] at b0; replace b0 := xr b0
  have d0 := ror_inj (by simp) d1; rw [a1] at d0; replace d0 := xr d0
  have a0 := ad a1; rw [b0] at a0; rw [d1] at c1
  exact ⟨ad a0, b0, ad c1, d0⟩
theorem rnd_inj {s t m : S} (e : rnd s m = rnd t m) : s = t := by
  simp only [rnd, S.mk.injEq] at e; obtain ⟨e0, f0, g0, h0, h1, e1, f1, g1, g2, h2, e2, f2, f3, g3, h3, e3⟩ := e
  obtain ⟨a0, b1, c2, d3⟩ := gU_inj (Prod.ext e0 (Prod.ext e1 (Prod.ext e2 e3))); obtain ⟨b0, c1, d2, a3⟩ := gU_inj (Prod.ext f0 (Prod.ext f1 (Prod.ext f2 f3)))
  obtain ⟨c0, d1, a2, b3⟩ := gU_inj (Prod.ext g0 (Prod.ext g1 (Prod.ext g2 g3))); obtain ⟨d0, a1, b2, c3⟩ := gU_inj (Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3)))
  obtain ⟨_, _, _, _⟩ := gU_inj (Prod.ext a0 (Prod.ext a1 (Prod.ext a2 a3))); obtain ⟨_, _, _, _⟩ := gU_inj (Prod.ext b0 (Prod.ext b1 (Prod.ext b2 b3)))
  obtain ⟨_, _, _, _⟩ := gU_inj (Prod.ext c0 (Prod.ext c1 (Prod.ext c2 c3))); obtain ⟨_, _, _, _⟩ := gU_inj (Prod.ext d0 (Prod.ext d1 (Prod.ext d2 d3)))
  cases s; cases t; simp_all
theorem rnds_inj : ∀ n {s t m : S}, rnds n s m = rnds n t m → s = t
  | 0, _, _, _, e => e
  | n + 1, _, _, _, e => rnd_inj (rnds_inj n e)
theorem pk_inj {a b c d} (e : pk a b = pk c d) : a = c ∧ b = d := by
  have k := fun i => (pk_bit a b i).symm.trans ((congrArg (·.toBitVec.getLsbD i) e).trans (pk_bit c d i))
  refine ⟨UInt32.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun i h => ?_), UInt32.toBitVec_inj.1 (BitVec.eq_of_getLsbD_eq fun i h => ?_)⟩
  · simpa [h] using k i
  · simpa using k (32 + i)
/-- BLAKE3's rounds permute the states. -/
theorem rounds_inj (m : Blk) : Function.Injective (rounds m) := fun s t e => by
  simp only [rounds_eq, Prod.mk.injEq, W.mk.injEq] at e
  have k : rnds 7 (ByteBridge.un (toW s.1) (toW s.2)) (ByteBridge.un (toW m.1) (toW m.2)) = rnds 7 (ByteBridge.un (toW t.1) (toW t.2)) (ByteBridge.un (toW m.1) (toW m.2)) := by
    generalize rnds 7 (ByteBridge.un (toW s.1) _) _ = u at e; generalize rnds 7 (ByteBridge.un (toW t.1) _) _ = v at e
    obtain ⟨⟨a, b, c, d⟩, e, f, g, h⟩ := e; have := pk_inj a; have := pk_inj b; have := pk_inj c; have := pk_inj d
    have := pk_inj e; have := pk_inj f; have := pk_inj g; have := pk_inj h; cases u; cases v; simp_all
  have k := rnds_inj 7 k; simp only [ByteBridge.un, S.mk.injEq, toW] at k
  have u : ∀ {x y : UInt64}, lo x = lo y → hi x = hi y → x = y := fun {x y} a b => by rw [← pk_un x, a, b, pk_un]
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ := s; obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ := t
  obtain ⟨a, a', b, b', c, c', d, d', e, e', f, f', g, g', h, h'⟩ := k
  simp only [Prod.mk.injEq, W.mk.injEq]; exact ⟨⟨u a a', u b b', u c c', u d d'⟩, u e e', u f f', u g g', u h h'⟩
def flip (s : Blk) : Blk := (s.1, { s.2 with c := s.2.c ^^^ 0x8000000000000000 })
theorem flip_flip (s : Blk) : flip (flip s) = s := by simp [flip, UInt64.xor_assoc]
noncomputable def other : Ciph := fun m => .ofBijective (rounds m ∘ flip) (Finite.injective_iff_bijective.1 ((rounds_inj m).comp (Function.LeftInverse.injective flip_flip)))
def otherF : Cf := fun u => real { u with t := u.t ^^^ 0x8000000000000000 }
/-- So wit applies where witB passes on otherF. -/
theorem otherF_eq : cmp (other ·) = otherF := by
  funext u; simp only [cmp, other, otherF, real, Equiv.ofBijective_apply, Function.comp, flip, Call.st]
#print axioms otherF_eq
end ReadStatement
