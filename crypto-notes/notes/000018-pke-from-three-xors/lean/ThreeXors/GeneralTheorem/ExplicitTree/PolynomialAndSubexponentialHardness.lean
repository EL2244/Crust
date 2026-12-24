import ThreeXors.GeneralTheorem.ExplicitTree.FixingThePublicString

/-! # Polynomial and subexponential hardness in a fixed setting

This is Proposition 29.12. Fixing the setting leaves a family of schemes indexed by the scale m, and m is then taken
proportional to the logarithm of the security parameter. -/

open scoped Classical

noncomputable section
set_option synthInstance.maxSize 4096
namespace Pke.GeneralProof
open Filter Pke.Keys Pke.IndependentFactors Unif Pke.WeakPrfs.Lin Pke.Schemes

/-! ## Reindexing a family -/

section
variable {ι ι' : Type} {e : ι → Unif.Tree} {e' : ι' → Unif.Tree} {m : ι → ℕ} {m' : ι' → ℕ} {H : ι → ℕ → Prop}
    {H' : ι' → ℕ → Prop}

/-- A family of schemes can be reindexed along a computable map, and its hypothesis strengthened. -/
theorem EncI.pull (h : EncI e m H) (φ : ι' → ι) (hφ : PTree e' fun i => e (φ i)) (hm : ∀ i, m' i = m (φ i))
    (hH : ∀ i β, H' i β → H (φ i) β) : EncI e' m' H' :=
  let ⟨_, _, _, _, E, time, good⟩ := h
  ⟨_, _, _, _, fun i => E (φ i), time.pull φ hφ, fun i => by
    show _ ∧ _
    rw [hm]
    exact ⟨(good (φ i)).1, fun β b => (good (φ i)).2 β (hH i β b)⟩⟩

/-- So can a family of obfuscators. -/
theorem ObfI.pull (h : ObfI e m H) (φ : ι' → ι) (hφ : PTree e' fun i => e (φ i)) (hm : ∀ i, m' i = m (φ i))
    (hH : ∀ i β, H' i β → H (φ i) β) : ObfI e' m' H' := by
  obtain ⟨w, r, b, O, time, good⟩ := h
  have tree : PTree (fun q : ι' × ℕ × ℕ => Unif.Tree.node (e' q.1) (Coded.enc q.2))
      fun q => Unif.Tree.node (e (φ q.1)) (Coded.enc q.2) :=
    PTree.node (hφ.pull Prod.fst PTree.self.fst) PTree.self.snd
  refine ⟨_, _, _, fun q => O (φ q.1, q.2), time.pull (fun q : ι' × ℕ × ℕ => (φ q.1, q.2)) tree, fun q => ?_⟩
  show _ → _ → _
  rw [hm]
  refine fun a b => le_trans (Law.pr_mono _ fun y bad => ?_) (good (φ q.1, q.2) a b)
  exact fun fine => bad ⟨fine.1, fun β c => fine.2 β (hH _ β c)⟩

/-- A larger event has a larger probability. -/
theorem prob_mono {Ω : Type} (l : List Ω) {E E' : Ω → Prop} (h : ∀ ω, E ω → E' ω) :
    ThreeXors.prob l E ≤ ThreeXors.prob l E' := by
  classical
  have : (l.filter fun ω => decide (E ω)).length ≤ (l.filter fun ω => decide (E' ω)).length := by
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact List.countP_mono_left fun x _ p => decide_eq_true (h x (of_decide_eq_true p))
  exact div_le_div_of_nonneg_right (G₀ := ℚ) (Nat.cast_le.2 this) (Nat.cast_nonneg _)

/-- The hypothesis for the security of the schemes and obfuscators may be strengthened. -/
theorem objects_mono {Ok : ι → Prop} {args : ι → List ℕ} {a₀ : ℕ} {n : ι → ℕ} {G : ι → ℕ → Prop}
    (h : Generic.Objects Ok args a₀ n m H) (hH : ∀ i β, Ok i → G i β → H i β) : Generic.Objects Ok args a₀ n m G := by
  refine ⟨h.1.imp fun S d => ⟨d.1, d.2.1, d.2.2.1, fun i ok => ⟨(d.2.2.2 i ok).1, (d.2.2.2 i ok).2.1,
    fun β le p => (d.2.2.2 i ok).2.2 β le (hH i β ok p)⟩⟩, h.2.imp fun O k => ⟨k.1, k.2.1, fun q ok => ?_⟩⟩
  refine Rat.le_trans (prob_mono _ fun w bad => ?_) (k.2.2 q ok)
  exact fun fine => bad ⟨fine.1, fun β p => fine.2 β (hH _ β ok.1 p)⟩

end

/-! ## Families indexed by the scale

From here on, index number m has the scale m + c, and `H m β` is its hypothesis for the level β. -/

open Notions

variable {c : ℕ} {H : ℕ → ℕ → Prop}

/-- The schemes at all scales form a `CcaFamily`, the form from which the main theorem also passes to security
parameters. Adding up the two terms of the advantage costs one level. -/
theorem exists_ccaFamily (h : EncI (budget id) (fun m => m + c) H) (pos : 0 < c) :
    ∃ F : CcaFamily, ∀ m β β', β + 1 ≤ β' → β ≤ 2 ^ m → H m β' → CcaAt F m β := by
  obtain ⟨ω, k, r, ct, E, time, good⟩ := h
  refine ⟨⟨_, _, _, _, E, time⟩, fun m β β' lt le hyp => ?_⟩
  have up : 2 ^ m ≤ 2 ^ (m + c) := Nat.pow_le_pow_right two_pos (by omega)
  have more : 2 ^ β * (0 + 1) ≤ 2 ^ β' := by simpa using Nat.pow_le_pow_right two_pos (show β ≤ β' by omega)
  refine ⟨(good m).1.trans (lv_le (le.trans up)), fun τ _ A₁ A₂ q₁ q₂ => ((good m).2 β' hyp τ A₁ A₂
    (q₁.wrap (q := id) (r := Prod.fst) .id IsProj.id.fst.hasCirc more)
    (q₂.wrap (q := id) (r := Prod.fst) .id IsProj.id.fst.hasCirc more)).trans ?_⟩
  have a := loss_lv (Z := 2) (x := 1) (β := β) (L := β') le_rfl lt
  have b := loss_lv (Z := 2) (x := 1) (β := β) (L := 2 ^ (m + c) + 1) le_rfl (by omega)
  rw [Nat.cast_two] at a b
  dsimp only
  linarith

/-- The obfuscators for equally many inputs and gates form an `ObfuscatorFamily`. -/
theorem exists_obfuscatorFamily (h : ObfI (budget id) (fun m => m + c) H) :
    ∃ F : ObfuscatorFamily, ∀ m β, H m (β + 1) → ObfuscatorAt F m β := by
  obtain ⟨w, r, b, O, time, good⟩ := h
  have size : PTime (fun a : ℕ × ℕ => Unif.Tree.node (budget id a.1) (Coded.enc a.2)) fun a => a.2 := PTree.self.snd
  refine ⟨⟨_, _, _, fun a => O (a.1, a.2, a.2), time.pull (fun a : ℕ × ℕ => (a.1, a.2, a.2))
    (PTree.node PTree.self.fst (size.pair size))⟩, fun m β hyp t ht => ?_⟩
  have up : 2 ^ m ≤ 2 ^ (m + c) := Nat.pow_le_pow_right two_pos (by omega)
  refine le_trans (Law.pr_mono _ fun y => mt fun g => ⟨g.1,
    hides_le (g.2 _ hyp) (Nat.pow_le_pow_right two_pos (Nat.le_succ _))
      (mul_le_mul_of_nonneg_left (lv_le (Nat.le_succ _)) (by positivity))⟩)
    ((good (m, t, t) (ht.trans up) (ht.trans up)).trans (lv_le up))

/-- If the hypothesis holds at every level q m for large m, then the conclusions of Theorem 11.1 hold. -/
theorem conclusions_of_polynomial_levels (h : EncI (budget id) (fun m => m + c) H)
    (h' : ObfI (budget id) (fun m => m + c) H) (pos : 0 < c) (T : ∀ q, ∃ N, ∀ m ≥ N, H m (q * m)) : Generic.Poly := by
  obtain ⟨F, hF⟩ := exists_ccaFamily h pos
  refine ⟨_root_.Schemes.enc_of (fun _ _ h => ⟨Nat.pow_pos h, le_rfl⟩) ((_root_.Schemes.ccaEnd F).1 fun j => ?_),
    shortObfuscation_of_polynomial_levels h' T⟩
  obtain ⟨N, T⟩ := T (j + 1)
  have ev : ∀ᶠ m : ℕ in atTop, j * m ≤ 2 ^ m := by growth
  obtain ⟨N', ev⟩ := eventually_atTop.1 ev
  exact ⟨N + N' + 1, fun m hm => hF m _ _ (by rw [add_mul]; omega) (ev m (by omega)) (T m (by omega))⟩

open _root_.Schemes in
/-- If the hypothesis holds at a level above 2^(m/s) for large m, then the conclusions of Theorem 11.2 hold. -/
theorem conclusions_of_subexponential_level (h : EncI (budget id) (fun m => m + c) H)
    (h' : ObfI (budget id) (fun m => m + c) H) (pos : 0 < c) {s N : ℕ} (hs : 0 < s)
    (T : ∀ m ≥ N, H m (2 ^ (m / s) + 1)) : Generic.Subexp := by
  obtain ⟨F, hF⟩ := exists_ccaFamily h pos
  obtain ⟨P, hP⟩ := exists_obfuscatorFamily h'
  -- Parts (c) and (d) come from the family of obfuscators. The four parts follow in the paper's order.
  obtain ⟨⟨U, _, N₁, p, q, a⟩, O, _, N₂, p', q', b⟩ := pubEnd P s N hs fun m hm => hP m _ (T m hm)
  exact ⟨enc_of (fun _ t _ => ⟨Nat.two_pow_pos t, four t⟩) ((ccaEnd F).2 s N hs fun m hm =>
      hF m _ _ le_rfl (Nat.pow_le_pow_right two_pos (Nat.div_le_self ..)) (T m hm)),
    obfuscation_of_subexponential_level h' hs T,
    ⟨U, N₁, p, q, fun t ht => Adversaries.prob_not (a t ht).2 fun _ g => hides_mono g (Nat.two_pow_pos t) (four t)⟩,
    O, N₂, p', q', fun t ht => ⟨(b t ht).2.1, hides_mono (b t ht).2.2 (Nat.two_pow_pos t) (four t)⟩⟩

/-- Theorem 29.11 needs the level a (β + U² m). For β = q m this is linear in m, and for β near 2^(m/2r) it is
eventually below 2^(m/r). -/
theorem fixed_setting_gives_conclusions : FixedSettingGivesConclusions := fun c₀ a ⟨large, enc, obf⟩ W j set => by
  have pow {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right two_pos h
  have pos : 0 < c₀ := lt_of_lt_of_le (by decide) large.2.1
  -- In a fixed setting, the code for the scale m + c₀ is computable in time polynomial in 2^m.
  let φ (m : ℕ) : {i // Ok c₀ i} := ⟨(W, j, m + c₀), set, Nat.le_add_left ..⟩
  have list : PTime (budget id) fun m => [W, j, m + c₀] :=
    .cons (.const W) (.cons (.const j) (.cons (ptime_level.addNat (.const c₀)) .nil))
  have bud : PTime (budget id) fun m => 2 ^ (U j ^ 2 * (m + c₀)) :=
    ((ptime_two_pow.mulNat (.const (2 ^ c₀))).congr (g := fun m => 2 ^ (m + c₀)) fun _ => pow_add ..).two_pow_mul _
  have tree : PTree (budget id) fun m => inp (Ok c₀) args top (φ m) := list.pair bud
  have Upos : 0 < U j := Nat.pow_pos (Nat.two_pow_pos _)
  -- Ask for the hypothesis at all larger scales, which include the two that are needed.
  let H (m β : ℕ) := ∀ z ≥ m + c₀, HypI Sig.ka W j z (a * (β + U j ^ 2 * (m + c₀)))
  have both (m β : ℕ) (h : H m β) : Both (φ m).1 (a * (β + top (φ m).1)) :=
    ⟨h _ le_rfl, h _ (Nat.le_mul_of_pos_left _ Upos)⟩
  have enc' : EncI (budget id) (fun m => m + c₀) H := enc.pull φ tree (fun _ => rfl) both
  have obf' : ObfI (budget id) (fun m => m + c₀) H := obf.pull φ tree (fun _ => rfl) both
  refine ⟨fun T => conclusions_of_polynomial_levels enc' obf' pos fun q => ?_, fun r hr ⟨N, T⟩ => ?_⟩
  -- The polynomial case.
  · obtain ⟨N, T⟩ := T (a * (q + U j ^ 2))
    refine ⟨N, fun m hm z hz => (T z (by omega)).mono ?_⟩
    rw [mul_assoc, add_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ hz))
  -- The subexponential case, with the level 2^(m/2r), whose square is assumed.
  · have spos : 0 < 2 * r := by omega
    obtain ⟨u, hu⟩ : ∃ u, u = U j ^ 2 := ⟨_, rfl⟩
    have ev : ∀ᶠ m : ℕ in atTop, a * (u * (m + c₀) + 2) ≤ 2 ^ (m / (2 * r)) :=
      Pke.UpExp.eventually_le_two_pow (α := 1) (by growth) (Pke.LowExp.id.div_const one_pos spos) one_pos
    obtain ⟨N', ev⟩ := eventually_atTop.1 ev
    refine conclusions_of_subexponential_level enc' obf' pos spos (N := N + N')
      fun m hm z hz => (T z (by omega)).mono ?_
    rw [← hu]
    have ev := ev m (by omega)
    have two : 2 ^ (m / (2 * r)) * 2 ^ (m / (2 * r)) ≤ 2 ^ (z / r) := by
      rw [← pow_add]
      refine pow ((Nat.le_div_iff_mul_le hr).2
        (le_trans (le_of_eq (by ring)) ((Nat.div_mul_le_self m (2 * r)).trans (by omega))))
    refine le_trans ?_ ((Nat.mul_le_mul_right _ ev).trans two)
    have B := Nat.two_pow_pos (m / (2 * r))
    generalize 2 ^ (m / (2 * r)) = B' at *
    rw [mul_assoc, add_mul]
    have := Nat.le_mul_of_pos_right (u * (m + c₀)) B
    exact Nat.mul_le_mul_left _ (by omega)

end Pke.GeneralProof
