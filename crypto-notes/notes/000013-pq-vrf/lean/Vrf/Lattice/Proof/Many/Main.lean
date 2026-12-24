import Vrf.Core.Proof.Many
import Vrf.Lattice.Statement.Many
import Vrf.Lattice.Proof.Bytes.Calls
import Vrf.Core.Proof.Lifts
import Vrf.Core.Proof.Tables
/-! # Several keys, from one -/
noncomputable section
namespace Vrf.Lattice.Many
open Classical Common Vrf.Core Quantum Claims Claims.Step6

theorem costs (P : Params) (rule : Rule) : (scheme P rule).Costs 8 8193 := ⟨(keygen_calls P _).law, fun _ k x =>
  ⟨Law.calls_map.2 (Law.calls_mono ((evaluate_total P x k).law _) (by norm_num)), fun a => Law.calls_map.2 ((prove_total P x k a rule).law _)⟩⟩
theorem keeps {I J Q G α β : Type} {R : Bytes ⊕ Q → Type} {RG : Bytes ⊕ G → Type} {c : Code I R α J RG β} (b : β) {A : Attacker I _ R α}
    {f : Q → G} {q d h n N : ℕ} (pw : Law.Pointwise Sum.isLeft Sum.isLeft 1 c.host) (r : Relays c (Sum.map id f) 0 Sum.isRight)
    (l : Lifted c Sum.isLeft Sum.isLeft n A) (hA : A.Caps Sum.isLeft 1 q d h) (hN : Sends Sum.isLeft A.shadow N) :
    Carries c b A q d (n + h) N := by
  obtain ⟨w, same⟩ := l q d h hA
  have cut i := Log.cutOff _ _ _ _ ((A.inside c).tree i) Sum.isLeft b A.start (n + h) _ _ q d 0 (w.2 i) (w.1.2 i)
  have al (z) : Alike (c.run A.shadow z) ((A.inside c).shadow z) := by
    refine (congrArg (Alike _) (shadow_after _ _ A.start)).mpr ?_
    exact Alike.bind_right _ fun y => shadow_serve _ (hA.2 y.1) (fun f u => stays_plain pw u) _ _
  refine ⟨⟨hA.1, fun i => (cut i).2.2⟩, fun z => (Alike.calls_iff ((al z).trans (cut z).1.symm) _).1 ?_,
    fun z => same_of_alike ((al z).trans (cut z).1.symm)⟩
  refine r (!Sum.isLeft ·) _ N (fun y => by cases y <;> simp) (fun i => ?_) z
  exact (congrArg (Law.Calls · _ _) (funext fun x => by cases x <;> rfl)).mp (hN i)
theorem manyLifts (P : Params) : ManyLifts P := fun rule n j => by
  obtain ⟨e, t⟩ := (Proof.manyUsers _ _ (scheme P rule) (crowd P rule n)).2 j
  refine ⟨fun A q d h N hA hN _ => ?_, fun A q d h N hA hN _ => ?_⟩ <;> rw [mul_comm 8 n]
  · exact keeps (c := single P rule j) _ (fun | .inl x, _, _ => ⟨call (R := (user P rule).Tests) (.inl x), Proof.plain_call rfl le_rfl, rfl⟩) (t _).1
      ((t _).2 8 8193 N A (costs P rule) hN) hA hN
  · exact keeps (c := forger P rule j) _ (fun | .inl x, _, _ => ⟨call (R := Reply P) (.inl x), Proof.plain_call rfl le_rfl, rfl⟩) (e _ _ _).1
      ((e _ _ _).2 8 8193 N A (costs P rule) hN) hA hN

theorem tell_same {Q β : Type} {R : Q → Type} (E : Env Q R) (a b : Prog Q R β) {D D' : β → Prog Q R Prop} (e : ∀ z, Same (D z) (D' z)) :
    tell E a b D = tell E a b D' := by
  unfold Common.tell
  rw [(Prog.Same.right a e).pr, (Prog.Same.right b e).pr]
variable (S : Step6) [NeZero S.P.q]
/-- The advantages read a player's law alone. -/
theorem lattices_same {A A' : Player S.P Prop} (e : ∀ z, Same (A z) (A' z)) : S.lattices A = S.lattices A' := by
  have t (v) : S.term v A = S.term v A' := tell_same _ _ _ fun z =>
    Same.aside _ (Proof.same_run (fun i => Proof.same_run e S.around i) (codeOf (S.rerand.reduction _ (some v))) _)
  have k {J : Type} (c : Code _ (Reply S.P) Prop J (fun _ : Bytes => S.P.Stream) Prop) (a b) :
      tell (rom S.P) a b (c.run A) = tell (rom S.P) a b (c.run A') := tell_same _ _ _ (Proof.same_run e c)
  have m {q m n : ℕ} [NeZero q] (c : Code _ (Reply S.P) Prop (Instance q m n) (fun _ : Bytes => S.P.Stream) Prop) (χ ψ) :
      mlwe (rom S.P) χ ψ (c.run A) = mlwe (rom S.P) χ ψ (c.run A') := k c _ _
  rw [lattices, lattices, t, t, keyTerms, keyTerms, m (red1 _), m (red2 _), m (red3 _), m (red4 _), m (red5 _), m (red6 _)]
theorem sum_le {n : ℕ} {f g : Fin n → ℝ} {c : ℝ} (h : ∀ j, f j ≤ g j + c) : ∑ j, f j ≤ ∑ j, g j + n * c :=
  (Finset.sum_le_sum fun j _ => h j).trans_eq (by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul])
variable {root last : ℕ}
theorem tabled (P : Params) : Tabled (rom P) fun _ => true := (Lifting.mixtures.1 _ _ _).2 _
theorem manyPseudorandom (H : S.Pseudorandom root last) : S.ManyPseudorandom root last := by
  intro rule hr n U μ all A q d h N hA hN hl
  rw [((Proof.manyUsers _ _ (scheme S.P rule) (crowd S.P rule n)).1 _ (tabled _)).2.2.2.2]
  refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le fun j => ?_)
  obtain ⟨c, s, same⟩ := (manyLifts S.P rule n j).1 A q d h N hA hN hl
  have := H rule hr _ q d _ N c s hl
  rw [← lattices_same S (Proof.same_run same _), ← lattices_same S (Proof.same_run same _)] at this
  refine le_of_eq_of_le ?_ this
  unfold System.pseudorandom
  rw [(Proof.same_run same _ ()).pr, (Proof.same_run same _ ()).pr]
theorem manyUnaltered (H : S.Unaltered root last) : S.ManyUnaltered root last := by
  intro rule hr n all A q d h N hA hN hl
  refine (((Proof.manyUsers _ _ (scheme S.P rule) (crowd S.P rule n)).1 _ (tabled _)).2.2.2.1 _).trans (sum_le fun j => ?_)
  obtain ⟨c, s, same⟩ := (manyLifts S.P rule n j).2 A q d h N hA hN hl
  have := H rule hr _ q d _ N c s hl
  beta_reduce at this
  rw [← lattices_same S (Proof.same_run same _), add_comm (_ / _), add_assoc (S.lattices _)] at this
  refine le_of_eq_of_le ?_ this
  unfold System.chance
  rw [(Proof.same_run same _ ()).pr]
end Vrf.Lattice.Many
