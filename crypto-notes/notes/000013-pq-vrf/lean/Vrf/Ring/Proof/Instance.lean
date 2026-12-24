import Vrf.Ring.Statement.Instance
import Vrf.Ring.Proof.Degree
import Vrf.Ring.Proof.Nonzero
import Vrf.Vole.Sound.Main
noncomputable section
namespace Vrf.Ring
open Common Classical Vrf.Ascon Vrf.Vole
namespace Setup
variable (S : Setup) (X M : Type)

theorem graded : (S.whole X M).R.Graded 9 where
  quad _ _ k := k.elim
  high s _ _ n w v := circuitDegree _ S.β S.c (S.data s) n (fun i => w (.inl (.inr i))) fun i => v (.inl (.inr i))
theorem boolean : (S.whole X M).R.Boolean := fun s m l x _ h i => by
  haveI : CharP S.G.K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) S.G.K).injective 2
  rcases i with i | i
  · exact i.elim
  · rw [sq]; exact CharTwo.add_eq_zero.1 (h (.inr i))
/-- A point is doomed if it fails a constraint. -/
def doom : (S.whole X M).R.Doom 0 where
  doomed s m x _ := ∃ n, (S.whole X M).R.high s m [] n x ≠ 0
  step _ _ _ l _ h h' := absurd (h.trans_le h') (lt_irrefl 0)
  last _ _ _ _ h _ := h
theorem reads (hβ : LinearIndependent (ZMod 2) S.β) : (S.outer X M).Reads (S.doom X M) := fun s m _ a l w u _ h => by
  have h0 : ∀ n, constraint S.β (S.data s) n (fun i => algebraMap (ZMod 2) S.G.K (w (.inr i))) = 0 := fun n => by
    by_contra e; exact h (.inr ⟨n, e⟩)
  obtain ⟨k, i, h1, h2, e⟩ := (circuitExact _ _ hβ _ _ _).1 h0
  have e' : w ∘ .inr = (Wires.honest s.2.1 s.2.2 k i).write :=
    funext fun n => (algebraMap (ZMod 2) S.G.K).injective (congrFun e n)
  have ex : ∃ i, (Wires.read (w ∘ Sum.inr)).s = selector i := ⟨i, by rw [e']; rfl⟩
  have hi : ex.choose = i := by
    have a : (selector ex.choose : Sel S.c (ZMod 2)) = selector i := ex.choose_spec.symm.trans (by rw [e']; rfl)
    funext b
    have := full_selector (K := ZMod 2) ex.choose b (i b)
    rw [a, full_selector, if_pos rfl] at this
    by_contra n; rw [if_neg n] at this; exact one_ne_zero this
  have hk : (S.keyBits (w ∘ Sum.inr)).key = k := by rw [e']; rfl
  refine ⟨(S.keyBits (w ∘ .inr), S.place ex.choose), by simp only [outer, dif_pos ex]; rfl, ?_⟩
  show s.1.root (S.place ex.choose) = asconF (S.keyBits _).key s.2.1 ∧ asconF (S.keyBits _).key s.2.2 = s.1.v
  rw [hk, hi]; exact ⟨h1.symm, h2⟩
theorem honest (hβ : LinearIndependent (ZMod 2) S.β) : (S.outer X M).Honest := fun s w h y hy => by
  rw [show (S.outer X M).wit s w = PMF.pure _ from rfl, PMF.mem_support_pure_iff] at hy
  subst hy
  refine fun u => ⟨fun k => k.elim, fun l _ n => ?_⟩
  exact (circuitExact _ _ hβ _ (S.data s) _).2 ⟨w.1.key, S.digits w.2, by
    show _ = s.1.root _; rw [S.onto]; exact h.1.symm, h.2, rfl⟩ n
theorem round_le (h : S.Small) : roundErr (S.whole X M).S S.z (Fintype.card S.G.Chal) 0 ≤ 3 / 2 ^ 128 := by
  have d : (0 : ℝ) < S.z.den := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have f : Fintype.card (S.whole X M).S.K = 2 ^ 128 := h.field
  have c0 : (0 : ℝ) < Fintype.card S.G.Chal := by exact_mod_cast Fintype.card_pos
  have c1 : (Fintype.card S.G.Chal : ℝ) ≤ 2 ^ 128 := by
    exact_mod_cast h.field ▸ Fintype.card_le_of_injective _ h.exact.inj
  have w : (9 : ℝ) * S.z.num * 2 ^ 128 ≤ 3 * Fintype.card S.G.Chal * S.z.den := by exact_mod_cast h.work
  unfold roundErr
  rw [f, show (S.whole X M).S.ln = 4 from rfl, show max 2 ((S.whole X M).S.dm + 1) = 9 from rfl]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  refine max_le (max_le ?_ (by positivity)) (max_le (by norm_num) ?_)
  · calc _ ≤ ((2 : ℝ) ^ 128) ^ 3 / 6 / (2 ^ 128) ^ 4 := by gcongr
      _ ≤ _ := by norm_num
  · show 9 / (Fintype.card S.G.Chal : ℝ) * _ ≤ _
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
end Setup

theorem asconExtracts_of (H : WholeExtracts) : AsconExtracts := fun S X M h G α RG E A q n m c => by
  refine (H (S.whole X M) _ _ _ (S.outer X M) 0 (2 ^ 256) (S.doom X M) h.exact.inj (S.graded X M) (S.boolean X M)
    (S.reads X M h.basis) ⟨fun _ _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩ (by positivity)
    (.inr (by show _ ≤ (Fintype.card S.z.Salt : ℝ); rw [h.salt]; norm_num)) (by rw [h.digest]; norm_num)
    (by rw [h.com]; norm_num) G α RG E A q n m c).trans ?_
  have := S.round_le X M h
  have hN : (0 : ℝ) ≤ q + (n + m) * (S.nv X M : ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left this hN
  simp only
  linarith [show (q + (n + m) * (S.nv X M : ℝ)) * (3 / 2 ^ 128) = 3 * (q + (n + m) * (S.nv X M : ℝ)) / 2 ^ 128 by ring]
theorem asconExtracts : AsconExtracts := asconExtracts_of wholeExtracts

end Vrf.Ring
