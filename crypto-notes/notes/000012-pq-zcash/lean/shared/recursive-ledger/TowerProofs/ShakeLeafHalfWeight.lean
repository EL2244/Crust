import TowerProofs.PlainOracleStep
/-! The leaf in SHAKE mode at weight 1/2. Seeds hang on one step (number n0): only that step is shown with its seeds. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum FinEnum.decEq
namespace TowerProofs.FamilyFormats
open TowerField Rows BlakeCipher BlakeCompression
attribute [-instance] instDecidableEqD
variable (π : Par) (hJ : π.J + 1 ≤ 2 ^ 16) (n0 : ℕ)
noncomputable def sqStep (z : St) (y : Bn π) : St ⊕ St := if IsStep π z ∧ jj π z = n0 then .inl (seed π (dig π z (y 0)) 0) else .inr z
noncomputable def twoIdeal : (pw π hJ).Two St (St ⊕ St) := { two π hJ with sq := sqStep π n0 }
/-- The ideal model: the same uniform permutation, forward and backward -/
@[reducible] noncomputable def ideal1 := (twoIdeal π hJ n0).ideal
theorem showsIdeal (ω z) : Shows π ((ideal1 π hJ n0).ans ω (.inl z)) (z, ω none z) := ⟨rfl, cell_own π hJ ω z⟩
theorem prim1 {ω B z y} (h : ∀ e, B e → (ideal1 π hJ n0).Gr ω e) (m : prim π B (z, y)) : y = ω none z := by
  obtain ⟨e, m, a, b⟩ := m; rw [← cell_own π hJ, ← a]; exact b.symm.trans (congrFun (congrArg Prod.fst (h e m)).symm _)
theorem late1 {D z c} (f : ∀ e ∈ D, e.1 ≠ z) (l : (twoIdeal π hJ n0).Late D z c.1) : (sig π).dg (z, c) ∈ (sig π).L1 D z := by
  have l : sqStep π n0 z c.1 = .inl z ∨ ∃ e ∈ D, sqStep π n0 z c.1 = .inl e.1 ∨ sqStep π n0 z c.1 = sqStep π n0 e.1 e.2.1 := l
  have sd := fun d => seed_spec π d (j := 0) (by omega)
  unfold sqStep at l; split_ifs at l with s
  · rcases l with l | ⟨e, m, l | l⟩
    · have := (sd (dig π z (c.1 0))).1; rw [Sum.inl.inj l, s.1.2] at this; omega
    · refine mem_union_right _ (mem_biUnion.mpr ⟨e, m, mem_union_right _ ?_⟩)
      rw [show (sig π).cls z = _ from if_pos s.1.1, ← Sum.inl.inj l]
      simp [off, cl, (sd _).1, s.1.2, (sd _).2.2.1]
    · split_ifs at l with t
      · refine mem_union_right _ (mem_biUnion.mpr ⟨e, m, mem_union_left _ ?_⟩)
        rw [if_pos (by rw [cls_step t.1, cls_step s.1, t.2, s.2])]; exact mem_singleton.mpr ((sd _).2.2.1.symm.trans ((congrArg (d4 · 0) (Sum.inl.inj l)).trans (sd _).2.2.1))
  · rcases l with l | ⟨e, m, l | l⟩
    · cases l
    · cases l
    · split_ifs at l; exact (f e m (Sum.inr.inj l).symm).elim
theorem step1 (k : π.kf = false) {Bad : Log St (Cell π) → St × Cell π → Prop} {ε : ℝ} (he : 1 / 2 ^ 256 ≤ ε) (hB : ∀ B x, (#{y | Bad B (x, y)} : ℝ) ≤ ε * Fintype.card (Cell π)) (hw : ∀ B e, Bad B e → Wf π e.1) :
    (ideal1 π hJ n0).Step ((sig π).Rb Bad) (2 ^ 130) (ρ ^ 2 * ε) (ρ ^ 2 * (1 / 2 ^ 256)) := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  refine (twoIdeal π hJ n0).step (ν := ε) (by norm_num) rho1 e0 (by positivity) le_rfl (Wf π) (fun q => ?_) (fun D z n f => ?_) fun D z c j f h => ?_
  · rcases q with z | y
    · exact .inl ⟨(own π z).1, fun _ => rfl⟩
    · refine .inr fun D hD => ?_
      have := (bun π).inv_set (rho_ok π hJ).1 (rho_pow (rho_ok π hJ).1 (Nat.succ_pos _) (rho_ok π hJ).2 (zero_le_one.trans rho1)).2 e0 (Wf π) (k := none) rfl y
        (le_trans (Fmt.card_mono fun x h => h.2 k) ((d4_density true _).trans (mul_le_mul_of_nonneg_right he (by positivity)))) D hD
      have e : (pw π hJ).con D = (bun π).ideal.con D := by ext; rw [Pw.mem_con, Ideal.mem_con]
      rw [e]
      refine le_trans (Nat.cast_le.mpr (card_le_card fun ω m => ?_)) this
      obtain ⟨m, f, w⟩ := mf.mp m
      replace w : Wf π (own π ((ω none)⁻¹ y)).1 := w
      exact mf.mpr ⟨m, f, by rwa [own_wf π w] at w⟩
  · have h1 := Sig.hit_card (wt π).hp z ((sig π).L1 D z)
    have h2 : (#((sig π).L1 D z) : ℝ) ≤ #D := by have a := Sig.L1_card (wt π).hw (wt π).h0 D z; exact_mod_cast a.trans (by omega)
    have h3 := add_le_add (hB ((sig π).Reach (· ∈ D) ((sig π).W z)) z) (h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)))
    rw [← Nat.cast_add] at h3
    refine le_trans (Nat.cast_le.mpr ((card_le_card fun c m => ?_).trans (card_union_le _ _))) (h3.trans (le_of_eq (by ring)))
    rw [mem_union, mf, mf]
    exact or_iff_not_imp_right.mpr fun g => ⟨mem_univ _, ((Sig.flip (n := (z, c)) fun l => g ⟨mem_univ _, l⟩).mp ((mf.mp m).2.resolve_right fun l => g ⟨mem_univ _, late1 π hJ n0 f l⟩)).resolve_left n⟩
  · have s : ¬ Wf π z := j.elim id fun ⟨z', y, j⟩ w => by
      replace j : sqStep π n0 z' y = .inl z := j
      unfold sqStep at j; split_ifs at j
      have := w.1.2; rw [← Sum.inl.inj j, (seed_spec π _ (by omega)).1] at this; omega
    exact ((Sig.flip (n := (z, c)) (L1_none π s f)).mp h).resolve_right fun b => s (hw _ _ b)
variable {π} {α : Type}
/-- no coin but number n0 reads its seeds -/
def Loc : IOP St (Cell0 π) (List K) α → ℕ → Prop
  | .send _ k, n => ∀ m, Loc (k m) n
  | .commit _ k, n => Loc k n
  | .coin _ k, n => (n ≠ n0 → ∀ c c', c.1 = c'.1 → k c = k c') ∧ ∀ c, Loc (k c) (n + 1)
  | .read _ _ k, n => ∀ s, Loc (k s) n
  | _, _ => True
variable {n0} {N : KFm π}
theorem Loc.bind {β} {p : IOP St (Cell0 π) (List K) α} {F : α → IOP St (Cell0 π) (List K) β} (f : ∀ a n, Loc n0 (F a) n) {n} (h : Loc n0 p n) : Loc n0 (p.bind F) n := by
  induction p generalizing n with
  | ret => exact f _ _
  | rej => trivial
  | send _ _ i | read _ _ _ i => exact fun m => i m (h m)
  | commit _ _ i => exact i h
  | coin _ _ i => exact ⟨fun a c c' e => congrArg (·.bind F) (h.1 a c c' e), fun c => i c (h.2 c)⟩
theorem Ex.acc1 {C ω} (g : ∀ e, C e → (ideal1 π hJ n0).Gr ω e) {f} {p : IOP St (Cell0 π) (List K) α} {st zs rts a} (h : Ex (prim π C) N f p st zs rts a) : ∀ L pre, Loc n0 p zs.length → rts = roots pre →
    (∀ d, st = some d → (∀ z, IsStep π z → jj π z = zs.length → d4 z 0 = d → Tx π C (N.cid f) L z) ∧ ∀ L' z, N.items f [] (L ++ L') z = pre ++ N.items f zs L' z) →
    ∃ suf, N.fmt.Acc C f (up p) pre suf a := by
  induction h with
  | ret => exact fun _ _ _ _ _ => ⟨[], .ret⟩
  | free m _ ih => exact fun L pre l t _ => have ⟨suf, c⟩ := ih L (pre ++ [.msg m]) (l m) (by simp [t, roots_append, roots]) nofun; ⟨.msg m :: suf, .send c⟩
  | read m q k o _ ih => exact fun L pre l t i => have ⟨suf, c⟩ := ih L pre (l _) t i; ⟨suf, .read (t ▸ m) (by simpa [KFm.rd, q, k, Option.filter] using o.reads) c⟩
  | @step n k n' n'' k' zs rts a z y s j m e _ ih =>
    intro L pre l t i
    obtain ⟨i1, i2⟩ := i _ rfl
    replace m := ent s.1 m; obtain ⟨c, m, rfl⟩ := m
    have l : Loc n0 (.coin n' k') zs.length := by have := l z; rw [e] at this; split at this <;> exact this
    have ch : N.fmt.Chain C f (pre ++ N.seg f zs z) z := ⟨L, i1 z s j rfl, by simpa [KFm.items] using (i2 [] z).symm⟩
    have kc : k' (c.1 0, fun q => ω none (seed π (dig π z (c.1 0)) q)) = k' (rdc c) := by
      by_cases o : zs.length = n0; swap; exact l.1 o _ _ rfl
      refine congrArg k' (Prod.ext rfl (funext fun q => ?_))
      obtain ⟨a1, a2, -, a4⟩ := seed_spec π (dig π z (c.1 0)) (j := q) (by omega)
      have u := cell_own π hJ ω (seed π (dig π z (c.1 0)) q)
      rw [show own π _ = (seed π (dig π z (c.1 0)) 0, q) from (dif_pos ⟨a1, a2.trans_lt q.2⟩).trans (Prod.ext a4 (Fin.ext a2))] at u
      obtain rfl : (twoIdeal π hJ n0).fw ω z = c := g _ m
      exact u.symm.trans (congrArg (fun x => (pw π hJ).fw ω x q) (if_pos ⟨s, j.trans o⟩).symm)
    obtain ⟨suf, x⟩ := ih (c.1 0, fun q => ω none (seed π (dig π z (c.1 0)) q)) ⟨rfl, fun q y' u => (prim1 π hJ n0 g u).symm⟩ (L ++ [(z, c)]) (pre ++ N.seg f zs z ++ [.coin c]) (by simpa using l.2 _)
      (by unfold KFm.seg; split <;> simp [t, roots_append, roots]) (by
        rintro _ ⟨⟩
        exact ⟨fun u su ju du => .more su (by simpa [j] using ju.symm) m du.symm (i1 z s j rfl), fun L' z' => by rw [List.append_assoc, i2]; simp [KFm.items]⟩)
    rw [kc] at x
    unfold KFm.seg at ch x
    split_ifs at e ch x
    · exact ⟨.msg z :: .root (zs ++ [z]) :: .coin c :: suf, .send (by rw [e]; exact .commit (.coin (by simpa using ch) m (by simpa using x)))⟩
    · exact ⟨.msg z :: .coin c :: suf, .send (by rw [e]; exact .coin ch m x)⟩
/-- knowK at weight 1/2 -/
theorem KFm.knowK1 {p : N.X → IOP St (Cell0 π) (List K) α} {Φ ε} (k : π.kf = false) (l : ∀ f, Loc n0 (p f) 0) (s : ∀ f, (p f).Safe ε (Φ f) []) (he : 1 / 2 ^ 256 ≤ ε) {β : Type} {Q : ℕ} (q0 : Q ≤ 2 ^ 129)
    (A : OP (St ⊕ St) (St × Cell π) β) (hQ : ∀ ω, (A.calls ((ideal1 π hJ n0).ans ω)).length ≤ Q) : (ideal1 π hJ n0).Pr (fun ω => ¬ N.Know p Φ ((ideal1 π hJ n0).log ω A ∅)) ≤ NF.b1 ε (1 / 2) Q := by
  have e0 : (0 : ℝ) ≤ ε := le_trans (by positivity) he
  have r0 := pow_nonneg (zero_le_one.trans rho1) 2
  refine ((ideal1 π hJ n0).bound0 (by positivity) (by positivity) (step1 π hJ n0 k (Bad := N.fmt.Bad ε (fun f => up (p f)) Φ) he (fun B x => by convert N.fmt.bad_density _ Φ e0 B x) fun _ _ ⟨_, _, _, c, _⟩ => (N.chain_w c).1)
    Sig.not_rb_empty (by omega) A hQ fun ω c => by_contra fun n => c fun f a e => (e.acc1 hJ (Ideal.log_gr _ ω _ _ fun _ m => (notMem_empty _ m).elim) [] [] (l f) rfl
      (by rintro _ ⟨⟩; exact ⟨fun z s j d => .start s j d, fun _ _ => rfl⟩)).imp fun _ k => ⟨k, N.fmt.readout (ver := fun f => up (p f)) (fun _ _ => id) n (up_safe (s f)) k⟩).trans ?_
  have : (0 : ℝ) ≤ ρ ^ 2 * Q := by positivity
  unfold NF.b1; nlinarith
end TowerProofs.FamilyFormats
/-- The classical bound of one step at round error 2^-132 and weight 1/2 is below 1/2 at 2^127.9 calls, below 0.563 at 2^128 and below 1 at 2^128.43. -/
theorem TowerProofs.b1_half : TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) (1 / 2) (2 ^ 128) < 0.563 ∧ TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) (1 / 2) (1.353 * 2 ^ 128) < 1 ∧ TowerProofs.BlakeCipher.NF.b1 (1 / 2 ^ 132) (1 / 2) (0.939 * 2 ^ 128) < 1 / 2 := by
  simp only [TowerProofs.BlakeCipher.NF.b1, TowerProofs.BlakeCipher.ρ]; norm_num
#print axioms TowerProofs.FamilyFormats.KFm.knowK1
