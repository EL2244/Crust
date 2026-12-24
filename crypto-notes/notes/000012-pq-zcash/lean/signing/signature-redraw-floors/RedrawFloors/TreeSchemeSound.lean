import RedrawFloors.TreeCallStep
open Finset
open scoped Classical
noncomputable section
namespace PlainSigFloors
namespace Tree
variable {L : ℕ} {B K Y M : Type} [Fintype B] [Fintype K] [Fintype Y] [Nonempty Y] [Fintype M]
  [Nonempty M] {rI : Y → Fin L → B} {rD : Y → K → B} {r : ℕ} {lit : Prop}

lemma early (hL : 0 < L) (hI : Balanced rI) (hD : Balanced rD) (hr : 1 ≤ r)
    (a : EarlyR (Addr L B K Y M) Y M (Sig L B K Y)) :
    ∀ (N T : ℕ) ms sn (own : List (Addr L B K Y M × Y))
      (tb : Wd L B K Y M → List (Addr L B K Y M × Y)) (W : Wd L B K Y M → ℝ),
    a.Calls N T → WI rI rD ms sn W →
    (∀ ω x y, (x, y) ∈ tb ω ↔ (x, y) ∈ own ∨ (lit ∧ HR rI rD ω ms x ∧ y = prog rI ω x)) →
    (∀ ω, W ω ≠ 0 → ∀ x y, (x, y) ∈ own → Safe ω ms sn [] x y) →
    ((PW L B K Y M).E fun ω => W ω * (TREE M rI rD).wEG lit (ω .z) (pkH ω fun _ => none)
        (prog rI ω) a ms (tb ω))
      ≤ (PW L B K Y M).E fun ω => W ω * (Phi rI rD r ms sn [] N ω
        + ((T + L * (Fintype.card K + 1) : ℕ) : ℝ) * cc B K Y r) := by
  induction a with
  | late a =>
    intro N T ms sn own tb W hc h ht hs
    exact late hL hD hr ms N a T sn [] own (fun _ => none) tb W hc h ht fun ω hW x y H =>
      hs ω hW x y (by simpa using H)
  | query x k ih =>
    intro N T ms sn own tb W hc h ht hs
    rw [cast_T hc.1]
    refine call hD hr h x N _ (fun ω => idl rI rD ω ms x) _
      (fun y ω => (TREE M rI rD).wEG lit (ω .z) (pkH ω fun _ => none) (prog rI ω) (k y) ms
        ((if lit then [(x, y)] else []) ++ tb ω))
      (fun ω => (Scheme.wEG_01 ..).2) (fun y ω => (Scheme.wEG_01 ..).1)
      (fun ω hb => by simp only [Scheme.wEG, idl, if_neg hb]) fun y => ?_
    refine ih y N (T - 1) ms _ ((if lit then [(x, y)] else []) ++ own) _ _ (hc.2 y)
      (h.mul (fun _ _ H => H.of_insert) _ (fun _ _ H => H.idl (mem_insert_self _ _)) y)
      (fun ω x' y' => by simp only [List.mem_append, ht, or_assoc]) fun ω hW x' y' H => ?_
    have hy : idl rI rD ω ms x = y := by
      by_contra e; exact right_ne_zero_of_mul hW (ind_neg e)
    rcases List.mem_append.1 H with H | H
    · have : x' = x ∧ y' = y := by split_ifs at H <;> simpa using H
      obtain ⟨rfl, rfl⟩ := this
      exact (idl_cases (rI := rI) (rD := rD) ω ms x').imp id fun h1 =>
        Or.inl ⟨mem_insert_self _ _, hy ▸ h1⟩
    · exact (hs ω (left_ne_zero_of_mul hW) _ _ H).mono (subset_insert _ _) (List.Subset.refl _)
  | sign m k ih =>
    intro N T ms sn own tb W hc h ht hs
    simp only [Scheme.wEG, ← Law.E_mul, sign_run]
    rw [Law.E_comm]
    refine Law.E_le _ fun u => ?_
    have a := Law.tc_split (PW L B K Y M) (fun ω => sigH rI rD ω m) W _
      (fun s ω => (TREE M rI rD).wEG lit (ω .z) (pkH ω fun _ => none) (prog rI ω) (k s) (m :: ms)
        ((if lit then (((TREE M rI rD).Sign (ω .z) m ()).calls (prog rI ω)).map
          fun x => (x, prog rI ω x) else []) ++ tb ω)) fun s =>
      ih s (N - 1) T (m :: ms) sn own _ _ (hc.2 s)
        (h.mul (fun _ _ H => H.of_cons) _ (fun _ _ H => H.sigH List.mem_cons_self) s)
        (fun ω x y => by
          by_cases hl : lit
          · simp only [hl, if_true, List.mem_append, ht, HR, List.mem_map, Prod.mk.injEq, true_and,
              List.mem_cons, exists_eq_or_imp]
            constructor
            · rintro (⟨z, h1, rfl, rfl⟩ | H | H) <;> tauto
            · rintro (H | ⟨H | H | H, rfl⟩)
              · tauto
              · tauto
              · exact Or.inl ⟨x, H, rfl, rfl⟩
              · tauto
          · simp [hl, ht])
        fun ω hW x y H => (hs ω (left_ne_zero_of_mul hW) x y H).imp (fun H => H.mono m) id
    refine a.trans ?_
    have b := signE (r := r) hI h m (N - 1)
    rw [Nat.sub_add_cancel hc.1] at b
    simp only [mul_add, Law.E_add]
    linarith
  | coin Ω P k ih =>
    intro N T ms sn own tb W hc h ht hs
    simp only [Scheme.wEG, ← Law.E_mul]
    rw [Law.E_comm]
    exact Law.E_le _ fun c => ih c N T ms sn own tb W (hc c) h ht hs

/-- The bound for every r ≥ 1, L ≥ 1 and every number N of signatures. -/
theorem sound (hL : 0 < L) (hI : Balanced rI) (hD : Balanced rD) (hr : 1 ≤ r) (N T : ℕ)
    (A : _ → EarlyR (Addr L B K Y M) Y M (Sig L B K Y)) (hA : ∀ pk, (A pk).Calls N T) :
    (TREE M rI rD).advG lit A ≤ ((T + L * (Fintype.card K + 1) : ℕ) : ℝ) * cc B K Y r
      + (Fintype.card B : ℝ) ^ L * (N.choose (r + 1) * (1 / (Fintype.card B : ℝ) ^ L) ^ (r + 1)) := by
  have e := reparam (K := K) (M := M) rI fun z f => (TREE M rI rD).wEG lit ((TREE M rI rD).sk z f)
    ((TREE M rI rD).pk z f) f (A ((TREE M rI rD).pk z f)) []
    (if lit then (((TREE M rI rD).Gen z).calls f).map fun x => (x, f x) else [])
  refine le_trans (le_of_eq e) ?_
  simp only [Scheme.sk, Scheme.pk, gen_run, p0, p1]
  have h1 : WI rI rD ([] : List M) ∅ fun _ => (1 : ℝ) := ⟨fun _ => zero_le_one, fun _ _ _ => rfl⟩
  have a := Law.tc_split (PW L B K Y M) (fun ω => pkH ω fun _ => none) (fun _ => 1) _
    (fun pk ω => (TREE M rI rD).wEG lit (ω .z) (pkH ω fun _ => none) (prog rI ω) (A pk) []
      (if lit then (((TREE M rI rD).Gen (ω .z)).calls (prog rI ω)).map
        fun x => (x, prog rI ω x) else [])) fun pk =>
    early (r := r) hL hI hD hr (A pk) N T [] ∅ [] _ _ (hA pk)
      (h1.mul (fun _ _ H => H) _ (fun _ _ H => by simp only [H.pkH]) pk)
      (fun ω x y => by
        by_cases hl : lit
        · simp only [hl, if_true, HR, List.mem_map, Prod.mk.injEq, true_and, List.not_mem_nil,
            false_and, exists_false, or_false, false_or]
          exact ⟨fun ⟨z, h1, h2, h3⟩ => h2 ▸ ⟨h1, h3.symm⟩, fun H => ⟨x, H.1, rfl, H.2.symm⟩⟩
        · simp [hl])
      fun ω _ x y H => by simp at H
  simp only [one_mul] at a
  refine a.trans (Law.E_le _ fun ω => le_of_eq ?_)
  simp [Phi, Ov, Dl, ovl]
  ring

theorem tree_forge_bound : TreeForgeBound := by
  intro L B K Y M _ _ _ _ _ _ rI rD b k e r hb hk hI hD he heL hr
  subst hb hk
  refine ⟨bounds rI rD, detq rI rD, complete rI rD, fun qs T err hq herr => ?_⟩
  have hre : L + Fintype.card K ≤ r * e := by
    have := Nat.le_ceil (((L + Fintype.card K : ℕ) : ℝ) / e)
    rw [← hr, div_le_iff₀ (by positivity)] at this
    exact_mod_cast this
  have hr1 : 1 ≤ r := by
    rcases r with _ | r <;> omega
  have hB : 1 ≤ Fintype.card B := Fintype.card_pos_iff.2 ⟨rI (Classical.arbitrary Y) ⟨0, by omega⟩⟩
  have key : ∀ (lit : Prop) (A : _ → EarlyR _ _ _ _), (∀ pk, (A pk).Calls qs T) →
      (TREE M rI rD).advG lit A ≤ err := fun lit A hA => by
    refine (sound (by omega) hI hD hr1 qs T A hA).trans ?_
    rw [herr]
    refine add_le_add le_rfl ?_
    set b := Fintype.card B
    have h1 : b ^ L * qs.choose (r + 1) * b ^ (Fintype.card K + 1) ≤ (b ^ L) ^ (r + 1) := by
      calc _ ≤ b ^ L * (b ^ (L - e)) ^ (r + 1) * b ^ (Fintype.card K + 1) := by
            gcongr
            exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hq _)
        _ ≤ _ := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
            refine Nat.pow_le_pow_right hB ?_
            obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le heL.le
            rw [Nat.add_sub_cancel_left]; nlinarith
    have hb : (0 : ℝ) < b := by exact_mod_cast hB
    rw [one_div_pow, mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast h1
  exact ⟨fun A hA => ⟨by rw [Scheme.advT_eq]; exact key _ A hA, by rw [Scheme.advR_eq]; exact key _ A hA⟩,
    fun A hA => by rw [Scheme.adv_eq]; exact key _ _ fun pk => ((A pk).toR_calls _ _).2 (hA pk)⟩
end Tree
end PlainSigFloors
#print axioms PlainSigFloors.Tree.tree_forge_bound
#print axioms PlainSigFloors.Tree.sound
#print axioms PlainSigFloors.Tree.balancedExists
