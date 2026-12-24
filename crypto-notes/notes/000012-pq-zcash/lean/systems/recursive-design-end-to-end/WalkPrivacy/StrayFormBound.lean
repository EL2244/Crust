import WalkPrivacy.StrayChances
/-! stray_forms and the bound on ε*. -/
open Classical
noncomputable section
namespace WalkPrivacy.WalkResults
open Reproofs Law MaskedHiding NodeHiding WalkPrivacy World
open PrunedLedger (Params Scheme Hash WForm Form tbl)
open PrunedLedger.Forge (forgesY)
variable {U Q cap N : ℕ} [NeZero U] (P : Params) (S : Scheme ℕ) (H : Hash ℕ)
  {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob Wd Dg Seed Sd Tb Key ν Tabs Brk : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)
  (atom : ℕ → ν) {g : Test U} (s : Bool) (x : Ext U (Coins Tau ν Ξ Wd N Q) Tau Td Bk Tabs Brk)

/-- **stray_forms**, for all coins c and seeds sk, and any test g within wide (stray is one) -/
theorem stray_forms (hP : P.Ok) (hg : g ≤ wide P) (hR : x.R P S H w) (c sk)
    (out : (w.ends P S H R atom g s c sk).1.isFound) (ext_ok : ¬ w.Fails P S H R atom g s x c sk) :
    w.Breaks P S H R atom g s x c sk ∨ w.Inverts P S H R atom g s x c sk ∨
      forgesY P H S sk (w.forger P S H R atom g s x c (keysOf S H sk)) [] [] = true :=
  (w.stray_found_cases P S H R atom s x hP hg hR c sk out).resolve_left ext_ok

omit [NeZero U] in
/-- coins, host keys and replies fix the end of 𝓜, so ext knows the stamp -/
theorem end_from_replies (c) (sk : Fin U → Fin N) : let e := w.ends P S H R atom g s c sk
    (w.M P S H R atom g s c (keysOf S H sk)).replay e.2.reverse = some e.1 := by
  have : ∀ (D : Dev U (End U Bk)) l, ∃ l', (D.run P S H (fun a => sk a) l).2 = l'.reverse ++ l ∧
      D.replay l' = some (D.run P S H (fun a => sk a) l).1 := fun D => by
    induction D with
    | ret y => exact fun l => ⟨[], rfl, rfl⟩
    | ask a r k ih => exact fun l => (ih _ (_ :: l)).elim fun l' e => ⟨_ :: l', e.1.trans (by simp), e.2⟩
  obtain ⟨l, a, b⟩ := this (w.M P S H R atom g s c (keysOf S H sk)) []
  intro e
  rwa [show e.2 = _ from a, List.append_nil, List.reverse_reverse]

omit [NeZero U] in
/-- instance: stamps that hold the witnesses in clear; ext replays 𝓜 and never fails -/
theorem ext_clear (w : World U Q Tau Td Ξ (List WForm) St In X Str Os D₁ D₂ Pt Rc Ob)
    (hc : ∀ τ m o, w.chk τ m o → ∀ Y ∈ m.chains.flatten.flatten, Y.pairs ≠ [] → ∃ W ∈ o, W.toForm = Y ∧ Wits P S H W) :
    let x : Ext U (Coins Tau ν Ξ Wd N Q) Tau Td _ (List WForm) Empty :=
      ⟨fun c k l => match (w.M P S H R atom g s c k).replay l.reverse with | some (.found _ _ _ o _) => o | _ => [],
        fun _ _ o _ t => t = o, fun _ _ _ t Y => .inl ((t.find? fun W => W.toForm = Y ∧ Wits P S H W).getD ⟨Y, [], []⟩), nofun⟩
    x.R P S H w ∧ ∀ c sk, ¬ w.Fails P S H R atom g s x c sk := by
  refine ⟨fun τ m o t Y e c i n => ?_, fun c sk ⟨_, _, _, _, _, e, n⟩ => n ?_⟩
  · obtain ⟨W, a, b⟩ := hc τ m o c Y i n
    cases (e : t = o)
    simp only []
    generalize y : List.find? _ _ = z
    cases z with
    | none => exact absurd (decide_eq_true b) (List.find?_eq_none.1 y W a)
    | some W => have := List.find?_some y; exact of_decide_eq_true this
  · simp only [end_from_replies P S H w R atom s c sk, e]

/-- instance: any sound Check with the branch, and an unbounded decoder -/
theorem ext_sound (hP : P.Ok) (hc : ∀ τ m o, w.chk τ m o → (∃ td, w.Fn td = τ) ∨
      ∀ Y ∈ m.chains.flatten.flatten, Y.pairs ≠ [] → ∃ W : WForm, W.toForm = Y ∧ Wits P S H W) :
    ∃ x : Ext U (Coins Tau ν Ξ Wd N Q) Tau Td Bk Unit Empty, x.R P S H w ∧ ∀ c sk, ¬ w.Fails P S H R atom g s x c sk := by
  refine ⟨⟨fun _ _ _ => (), fun _ _ _ _ _ => True, fun τ _ _ _ Y => if h : ∃ td, w.Fn td = τ then .inr (.inr h.choose)
    else .inl (if h : ∃ W : WForm, W.toForm = Y ∧ Wits P S H W then h.choose else ⟨Y, [], []⟩), nofun⟩,
    fun τ m o t Y _ c i n => ?_, fun c sk ⟨_, _, _, _, _, _, n⟩ => n trivial⟩
  by_cases h : ∃ td, w.Fn td = τ
  · simp only [dif_pos h]; exact h.choose_spec
  · have := (hc τ m o c).resolve_left h Y i n
    simp only [dif_neg h, dif_pos this]; exact this.choose_spec

omit [NeZero U] in
/-- the seeds of the table tbl Z are apart -/
theorem seeds_apart {Z : ℕ} (h : U ≤ Z + 1) : Apart U (tbl Z).atom := tbl_apart h

variable [NeZero N] [Finite ν] [Finite Tau] [Nonempty Tau] [Finite Wd] [Nonempty Wd] [Finite Td] [Nonempty Td]
  [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂] [Finite X] [Finite Str] [Finite Dg] [Finite Seed] [Nonempty Seed]
  [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key]
/-- 𝓜, which holds no seed, ends as the halted game does -/
theorem machine_is_game (hP : P.Ok) (ha : Apart U atom) (v) : w.pr0 P S N H atom R True g s v
    = w.chance N fun c sk => v (w.ends P S H R atom g s c sk).1 = true := w.pr0_M P S H R atom s hP ha v

/-- ε* ≤ failure of extraction + δ + break + forgery, the last through one forger and one distinguisher an account -/
theorem star_bound (hP : P.Ok) (ha : Apart U atom) (hg : g ≤ wide P) (hR : x.R P S H w)
    (h1 : Nat.card Td = 2 ^ 256) (h2 : Nat.card Tau = 2 ^ 512) :
    w.pr0 P S N H atom R True g s End.isFound ≤ w.chance N (w.Fails P S H R atom g s x) + HidingResults.δ
      + w.chance N (w.Breaks P S H R atom g s x) + ∑ i, (w.euf P S H R atom g s x i + w.kprf P S H R atom g s x i) := by
  have a := w.star P S H R atom s x hP ha hg hR
  have b := w.inverts_le P S H R atom s x (g := g) h1 h2
  linarith
end WalkPrivacy.WalkResults
