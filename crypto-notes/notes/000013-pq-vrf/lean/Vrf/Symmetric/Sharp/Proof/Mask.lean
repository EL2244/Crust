import Vrf.Symmetric.Sharp.Proof.Fresh
/-! # Calls of P answered from a list of uniform blocks -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Vrf.Symmetric.Sharp
open Classical Common Vrf.Core Function Fintype Vrf.Symmetric.Ideal Vole
open scoped ENNReal
variable {Z G K α : Type} {V : Z → Type} {RG : G → Type} {M : Mode V RG K} {Act Peek : Type} {Ans : Act → Type} {Seen : Peek → Type}

/-- The calls of P with their direction and entry, the blocks that are left, and the tests. -/
abbrev Held (M : Mode V RG K) (Peek : Type) := List (Bool × M.X × M.X) × List M.X × List Peek
def entry {X : Type} (d : Bool) (x w : X) : X × X := if d then (x, w) else (w, x)
def mask : (c : M.Call ⊕ Ask M Act Peek) → Held M Peek → Prog _ (Rep M Ans Seen) (Rep M Ans Seen c × Held M Peek)
  | .inl (.inr (d, x)), u => match u.1.find? fun e => (if d then e.2.1 else e.2.2) = x with
    | some e => pure (if d then e.2.2 else e.2.1, u)
    | none => pure (u.2.1.headD 0, (d, entry d x (u.2.1.headD 0)) :: u.1, u.2.1.tail, u.2.2)
  | .inr (.peek p), u => (·, u.1, u.2.1, p :: u.2.2) <$> call (R := Rep M Ans Seen) (.inr (.peek p))
  | c, u => (·, u) <$> call c
variable (ans : (a : Act) → Ans a) (lit dark : (p : Peek) → Seen p) (base : List (M.X × M.X)) (ok : Option (M.In → M.Key))
/-- The entries of P that the owners use, where ok gives the key of each input. -/
def used (e : List (M.In × M.X × M.X)) : List (M.X × M.X) :=
  base ++ ok.elim [] fun k => e.map fun x => (x.2.1 + M.inn (k x.1), x.2.2 - M.out (k x.1))
/-- A call meets the input of such an entry, an inverse call its output, two entries have one input, or a test passes. -/
def Touch (u : Held M Peek) (e : List (M.In × M.X × M.X)) : Prop :=
  (∃ x ∈ u.1, ∃ f ∈ used base ok e, x.2.1 = f.1 ∨ x.1 = false ∧ x.2.2 = f.2) ∨ ¬ ((used base ok e).map (·.1)).Nodup ∨
    ∃ p ∈ u.2.2, lit p ≠ dark p
variable {lit dark base ok} in
theorem Touch.mono {u u' : Held M Peek} {e} (h : Touch lit dark base ok u e) (e') (h₁ : u.1 ⊆ u'.1) (h₂ : u.2.2 ⊆ u'.2.2) :
    Touch lit dark base ok u' (e ++ e') := by
  have : used base ok e <+: used base ok (e ++ e') := by cases ok <;> simp [used]
  rcases h with ⟨x, a, f, b, h⟩ | h | ⟨p, a, h⟩
  exacts [.inl ⟨x, h₁ a, f, this.subset b, h⟩, .inr (.inl fun n => h (n.sublist (this.sublist.map _))), .inr (.inr ⟨p, h₂ a, h⟩)]
variable (g : (x : Z ⊕ G) → Two V RG x) (pt : M.In → Z) (P₀ : Equiv.Perm M.X)
/-- The owners on the permutation P. -/
abbrev under (P : Equiv.Perm M.X) := owner M ans pt (R := Two V RG) call (fun x => pure (both P x))
  (fun x h => ok.elim (coin M) fun k => pure (P (h + M.inn (k x)) + M.out (k x))) fun p => pure (lit p)
/-- The run with no key and no call of P. -/
abbrev blind (p : Prog _ (Rep M Ans Seen) α) (u : Held M Peek) (s : St M Ans Seen) :=
  fixed g ((p.serve mask u).serve (under ans dark none pt P₀) s)
/-- What one step keeps, the run keeps. -/
theorem blind_keeps (I : Held M Peek → St M Ans Seen → Prop)
    (h₁ : ∀ u s d x, I u s → I ((d, entry d x (u.2.1.headD 0)) :: u.1, u.2.1.tail, u.2.2) s)
    (h₂ : ∀ u s p, I u s → I (u.1, u.2.1, p :: u.2.2) s) (h₃ : ∀ u s e l, I u s → I u (s.1 ++ e, l))
    (p : Prog _ (Rep M Ans Seen) α) (u s) (h : I u s) : ∀ z ∈ (blind ans dark g pt P₀ p u s).support, I z.1.2 z.2 := by
  induction p generalizing u s with
  | ret a => intro z hz; rw [(PMF.mem_support_pure_iff _ _).1 hz]; exact h
  | draw d f ih => intro z hz; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hz; exact ih b u s h z hb
  | ask x f ih =>
    have same (l) : I u (s.1, l) := by simpa using h₃ u s [] l h
    rcases x with (z | ⟨d, x⟩) | x | a | x
    · exact ih _ u s h
    · simp only [blind, Prog.serve, mask]
      split
      exacts [ih _ u s h, ih _ _ s (h₁ u s d x h)]
    · show ∀ z ∈ (fixed g ((under ans dark none pt P₀ (.inr (.output x)) s).bind fun r => ((f r.1).serve mask u).serve _ r.2)).support, _
      simp only [under, owner]
      split
      · exact ih _ u _ (same _)
      · intro z hz
        obtain ⟨y, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hz
        exact ih _ u _ (h₃ u s _ _ h) z hy
    · exact ih _ u _ (same _)
    · exact ih _ _ s (h₂ u s x h)
variable (φ : α → Log M Ans Seen → ℝ≥0∞)
def left' (p : Prog _ (Rep M Ans Seen) α) (n : ℕ) (C : List (Bool × M.X × M.X)) (T : List Peek) (s : St M Ans Seen) : ℝ≥0∞ := mean (draws M.X n) fun ω =>
  mean (blind ans dark g pt P₀ p (C, ω, T) s) fun z => φ z.1.1 z.2.2 * ind (¬ Touch lit dark base ok z.1.2 z.2.1)
def right' (p : Prog _ (Rep M Ans Seen) α) (s : St M Ans Seen) (P : Equiv.Perm M.X) : ℝ≥0∞ :=
  mean (fixed g (p.serve (under ans lit ok pt P) s)) fun z => φ z.1 z.2.2
variable {ans lit dark base ok g pt P₀ φ}
theorem left_zero {p : Prog _ (Rep M Ans Seen) α} {u : Held M Peek} {s} (h : Touch lit dark base ok u s.1) :
    (mean (blind ans dark g pt P₀ p u s) fun z => φ z.1.1 z.2.2 * ind (¬ Touch lit dark base ok z.1.2 z.2.1)) = 0 :=
  le_zero_iff.1 (mean_le _ fun z hz => by
    rw [ind_neg (not_not.2 (blind_keeps ans dark g pt P₀ (fun u s => Touch lit dark base ok u s.1) (fun u s d x h => by
      simpa using h.mono (u' := (_ :: _, u.2.1.tail, _)) [] (List.subset_cons_self ..) (List.Subset.refl _)) (fun u s p h => by
      simpa using h.mono (u' := (_, u.2.1, _ :: _)) [] (List.Subset.refl _) (List.subset_cons_self ..))
      (fun u s e _ h => h.mono e (List.Subset.refl _) (List.Subset.refl _)) p u s h z hz)), mul_zero])
theorem left_le (hφ : ∀ a l, φ a l ≤ 1) (p n C T s) : left' ans lit dark base ok g pt P₀ φ p n C T s ≤ 1 :=
  mean_le _ fun _ _ => mean_le _ fun _ _ => mul_le_one' (hφ ..) (ind_le_one _)
variable (ans lit dark base ok g pt P₀ φ) in
def Claim (p : Prog _ (Rep M Ans Seen) α) : Prop := ∀ (r n ℓ : ℕ) C T (s : St M Ans Seen) (L : List (M.X × M.X)),
  Law.Calls (fun x => onP x || req x) p r → r ≤ n → L.length ≤ ℓ → (∀ e, e ∈ L ↔ e ∈ C.map (·.2) ∨ e ∈ used base ok s.1) →
  wt L * left' ans lit dark base ok g pt P₀ φ p n C T s ≤ upon L (right' ans lit ok g pt φ p s) + wt L * (r * (ℓ + r) / card M.X)
theorem err {L : List (M.X × M.X)} {ℓ r : ℕ} (hl : L.length ≤ ℓ) (h : 1 ≤ r) :
    ((r - 1 : ℕ) * ((ℓ + 1 : ℕ) + (r - 1 : ℕ)) / card M.X + L.length / card M.X : ℝ≥0∞) ≤ r * (ℓ + r) / card M.X := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [← ENNReal.add_div]; gcongr; norm_cast; simp only [Nat.add_sub_cancel]; nlinarith
theorem claim_perm (hφ : ∀ a l, φ a l ≤ 1) {d x} {f : M.X → Prog _ (Rep M Ans Seen) α} (ih : ∀ w, Claim ans lit dark base ok g pt P₀ φ (f w)) :
    Claim ans lit dark base ok g pt P₀ φ (.ask (.inl (.inr (d, x))) f) := by
  intro r n ℓ C T s L hr hn hl hL
  have keep (y) := Law.calls_mono (hr.2 y) (Nat.sub_le r _)
  cases e : C.find? fun e => (if d then e.2.1 else e.2.2) = x with
  | some y =>
    have m := (hL y.2).2 (.inl (List.mem_map_of_mem (List.mem_of_find?_eq_some e)))
    have q : (if d then y.2.1 else y.2.2) = x := by simpa using List.find?_some e
    refine le_of_eq_of_le ?_ ((ih (if d then y.2.2 else y.2.1) r n ℓ C T s L (keep _) hn hl hL).trans_eq ?_)
    · simp only [left', blind, Prog.serve, mask, e]; rfl
    · refine congrArg (· + _) (upon_congr fun P h => ?_)
      have : both P (d, x) = if d then y.2.2 else y.2.1 := by
        cases d <;> simp only [Bool.false_eq_true, if_false, if_true] at q ⊢ <;> simp [both, ← q, ← h _ m]
      rw [← this]; rfl
  | none =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from le_trans hr.1 hn)
    have a : left' ans lit dark base ok g pt P₀ φ (.ask (.inl (.inr (d, x))) f) (n + 1) C T s =
        mean (unif M.X) fun w => left' ans lit dark base ok g pt P₀ φ (f w) n ((d, entry d x w) :: C) T s := by
      simp only [left', draws, mean_bind, mean_map, blind, Prog.serve, mask, e]; rfl
    rw [a]
    by_cases hit : ∃ y ∈ used base ok s.1, (if d then y.1 else y.2) = x
    · obtain ⟨y, hy, q⟩ := hit
      refine le_trans (le_of_eq ?_) zero_le
      rw [show (fun w => left' ans lit dark base ok g pt P₀ φ (f w) n ((d, entry d x w) :: C) T s) = fun _ => 0 from funext fun w =>
        (congrArg _ (funext fun ω => left_zero (.inl ⟨_, List.mem_cons_self, y, hy, by cases d <;> simp_all [entry]⟩))).trans
          (mean_const ..), mean_const, mul_zero]
    refine (fresh (entry d x) (both · (d, x)) (fun P w => by cases d; exacts [P.symm_apply_eq.trans eq_comm |>.symm, Iff.rfl])
      ((mean_mono _ fun w _ => ind_mono ?_).trans (old_le L fun y => if d then y.2 else y.1)) (fun w => left_le hφ ..)
      (R := fun w => right' ans lit ok g pt φ (f w) s) fun w => ih w (r - 1) n (ℓ + 1) _ T s _ (hr.2 w) (by omega)
        (by simpa using hl) fun y => by simp [hL, or_assoc]).trans (add_le_add le_rfl (mul_le_mul_right (err hl hr.1) _))
    simp only [New, not_forall, not_and_or, not_not]
    rintro ⟨y, hy, q⟩
    have no : (if d then y.1 else y.2) ≠ x := fun q => by
      rcases (hL y).1 hy with h | h
      · obtain ⟨y', h', rfl⟩ := List.mem_map.1 h
        simpa [q] using List.find?_eq_none.1 e y' h'
      · exact hit ⟨y, h, q⟩
    exact ⟨y, hy, by cases d <;> simp_all [entry]⟩
theorem claim_output (hφ : ∀ a l, φ a l ≤ 1) {x} {f : Option M.X → Prog _ (Rep M Ans Seen) α}
    (ih : ∀ w, Claim ans lit dark base ok g pt P₀ φ (f w)) : Claim ans lit dark base ok g pt P₀ φ (.ask (.inr (.output x)) f) := by
  intro r n ℓ C T s L hr hn hl hL
  have keep (y) := Law.calls_mono (hr.2 y) (Nat.sub_le r _)
  cases e : s.1.find? (·.1 = x) with
  | some y =>
    refine le_of_eq_of_le ?_ ((ih (some y.2.2) r n ℓ C T (s.1, ⟨.output x, some y.2.2⟩ :: s.2) L (keep _) hn hl hL).trans_eq ?_)
    · refine congrArg _ (congrArg _ (funext fun ω => ?_))
      show mean (fixed g ((under ans dark none pt P₀ (.inr (.output x)) s).bind fun r => ((f r.1).serve mask _).serve _ r.2)) _ = _
      simp only [under, owner, e]; rfl
    · refine congrArg (· + _) (upon_congr fun P _ => ?_)
      simp only [right', Prog.serve, under, owner, e]; rfl
  | none =>
    let h := M.block _ (g (.inl (pt x)))
    let s' (y : M.X) : St M Ans Seen := (s.1 ++ [(x, h, y)], ⟨.output x, some y⟩ :: s.2)
    have a : left' ans lit dark base ok g pt P₀ φ (.ask (.inr (.output x)) f) n C T s =
        mean (unif M.X) fun y => left' ans lit dark base ok g pt P₀ φ (f (some y)) n C T (s' y) := by
      simp only [left']; rw [mean_comm]
      refine congrArg _ (funext fun ω => ?_)
      show mean (fixed g ((under ans dark none pt P₀ (.inr (.output x)) s).bind fun r => ((f r.1).serve mask _).serve _ r.2)) _ = _
      simp only [under, owner, e]
      exact (mean_fixed g (coin M) (fun y => ((f (some y)).serve mask (C, ω, T)).serve (under ans dark none pt P₀) (s' y)) _).trans
        (mean_coin M g fun y => mean (blind ans dark g pt P₀ (f (some y)) (C, ω, T) (s' y)) _)
    rw [a]
    cases ok with
    | none =>
      have b : upon L (right' ans lit none g pt φ (.ask (.inr (.output x)) f) s) =
          mean (unif M.X) fun y => upon L (right' ans lit none g pt φ (f (some y)) (s' y)) := by
        simp only [upon]; rw [← mean_comm]
        refine congrArg _ (funext fun P => ?_)
        rw [mean_mul]; refine congrArg _ ?_
        simp only [right', Prog.serve, under, owner, e]
        exact (mean_fixed g (coin M) (fun y => (f (some y)).serve (under ans lit none pt P) (s' y)) _).trans
          (mean_coin M g fun y => right' ans lit none g pt φ (f (some y)) (s' y) P)
      rw [b, ← mean_mul, ← mean_add_const]
      exact mean_mono _ fun y _ => ih _ r n ℓ C T _ L (keep _) hn hl hL
    | some k =>
      by_cases hit : ∃ y ∈ L, y.1 = h + M.inn (k x)
      · obtain ⟨y, hy, q⟩ := hit
        refine le_trans (le_of_eq ?_) zero_le
        rw [show (fun y => left' ans lit dark base (some k) g pt P₀ φ (f (some y)) n C T (s' y)) = fun _ => 0 from funext fun w =>
          (congrArg _ (funext fun ω => left_zero ?_)).trans (mean_const ..), mean_const, mul_zero]
        rcases (hL y).1 hy with u | u
        · obtain ⟨y', u', rfl⟩ := List.mem_map.1 u
          exact .inl ⟨y', u', (h + M.inn (k x), w - M.out (k x)), by simp [used, s'], .inl q⟩
        · refine .inr (.inl fun nd => ?_)
          have : used base (some k) (s' w).1 = used base (some k) s.1 ++ [(h + M.inn (k x), w - M.out (k x))] := by simp [used, s']
          rw [this, List.map_append, List.nodup_append] at nd
          exact nd.2.2 _ (List.mem_map_of_mem u) _ (by simp) q
      refine (fresh (fun y => (h + M.inn (k x), y - M.out (k x))) (fun P => P (h + M.inn (k x)) + M.out (k x)) (fun P w => eq_sub_iff_add_eq)
        ((mean_mono _ fun w _ => ind_mono ?_).trans (old_le L fun y => y.2 + M.out (k x))) (fun w => left_le hφ ..)
        (R := fun w => right' ans lit (some k) g pt φ (f (some w)) (s' w)) fun w => ih _ (r - 1) n (ℓ + 1) C T _ _ (hr.2 _) (by omega)
          (by simpa using hl) fun y => by
            simp only [List.mem_cons, hL, used, s', Option.elim_some, List.map_append, List.mem_append, List.map_cons, List.map_nil,
              List.not_mem_nil, or_false]; tauto).trans (add_le_add (le_of_eq (upon_congr fun P _ => ?_))
          (mul_le_mul_right (err hl hr.1) _))
      · simp only [New, not_forall, not_and_or, not_not]
        rintro ⟨y, hy, q | q⟩
        exacts [absurd ⟨y, hy, q⟩ hit, ⟨y, hy, by rw [q, sub_add_cancel]⟩]
      · simp only [right', Prog.serve, under, owner, e]; rfl
theorem claim (hφ : ∀ a l, φ a l ≤ 1) (p : Prog _ (Rep M Ans Seen) α) : Claim ans lit dark base ok g pt P₀ φ p := by
  induction p with
  | ret a =>
    intro r n ℓ C T s L _ _ _ _
    refine le_add_right ?_
    have : upon L (right' ans lit ok g pt φ (.ret a) s) = wt L * φ a s.2 := by
      rw [wt, upon, upon, mul_comm, ← mean_mul]
      exact congrArg _ (funext fun P => by rw [right']; erw [mean_pure]; ring)
    rw [this]
    exact mul_le_mul_right (mean_le _ fun ω _ => (mean_pure ((a, C, ω, T), s) _).le.trans (mul_le_of_le_one_right' (ind_le_one _))) _
  | draw d f ih =>
    intro r n ℓ C T s L hr hn hl hL
    have a : left' ans lit dark base ok g pt P₀ φ (.draw d f) n C T s = mean d fun b => left' ans lit dark base ok g pt P₀ φ (f b) n C T s := by
      rw [left']; simp only [left']; rw [← mean_comm]; exact congrArg _ (funext fun _ => mean_bind ..)
    have b : upon L (right' ans lit ok g pt φ (.draw d f) s) = mean d fun b => upon L (right' ans lit ok g pt φ (f b) s) := by
      simp only [upon]; rw [← mean_comm]
      exact congrArg _ (funext fun P => by rw [mean_mul]; exact congrArg _ (mean_bind ..))
    rw [a, b, ← mean_mul, ← mean_add_const]
    exact mean_mono _ fun b hb => ih b r n ℓ C T s L (hr b hb) hn hl hL
  | ask x f ih =>
    intro r n ℓ C T s L hr hn hl hL
    have keep (y) := Law.calls_mono (hr.2 y) (Nat.sub_le r _)
    rcases x with (z | ⟨d, x⟩) | x | a | x
    · exact ih _ r n ℓ C T s L (keep _) hn hl hL
    · exact claim_perm hφ ih r n ℓ C T s L hr hn hl hL
    · exact claim_output hφ ih r n ℓ C T s L hr hn hl hL
    · exact ih _ r n ℓ C T (s.1, _) L (keep _) hn hl hL
    · by_cases q : lit x = dark x
      · refine le_of_eq_of_le ?_ ((ih (dark x) r n ℓ C (x :: T) s L (keep _) hn hl hL).trans_eq ?_)
        · rfl
        · rw [← q]; rfl
      · refine le_trans (le_of_eq ?_) zero_le
        rw [show left' ans lit dark base ok g pt P₀ φ (.ask (.inr (.peek x)) f) n C T s = _ from
          (congrArg _ (funext fun ω => left_zero (p := f (dark x)) (u := (C, ω, x :: T)) (.inr (.inr ⟨x, List.mem_cons_self, q⟩)))).trans
            (mean_const ..), mul_zero]
end Vrf.Symmetric.Sharp
