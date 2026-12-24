import WalkPrivacy.MachineHaltedGame
import WalkPrivacy.StrayFormCore
import NodeHiding.RetryLaw
import NodeHiding.FamilyUnlinkability
import MaskedHiding.ConditionalBounds
/-! stray_forms and its chances. -/
open Classical
noncomputable section
namespace WalkPrivacy
open Reproofs Law MaskedHiding Adv NodeHiding PrunedLedger
open PrunedLedger.Forge (AdvY forgesY hostKeys)
variable {U : ℕ} (P : Params) (S : Scheme ℕ) (H : Hash ℕ)

theorem passing {R : Rec U} {B cm} {m : Pair U} {Y} (c : Counts P R B cm m) (i : Y ∈ m.chains.flatten.flatten) (n : Y.pairs ≠ []) :
    N1 P Y ∧ R.Admits B Y := by
  obtain ⟨b, hb, hY⟩ := List.mem_flatten.1 i
  obtain ⟨ch, hc, hb⟩ := List.mem_flatten.1 hb
  have p : Passing P R B ch := by
    cases m with
    | credit x => rcases List.mem_cons.1 hc with rfl | hc; exacts [c.2.2 false, List.mem_singleton.1 hc ▸ c.2.2 true]
    | release p ch' ℓ fee => exact List.mem_singleton.1 hc ▸ c.2.2.1
    | _ => cases hc
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hb
  have f : (j, Y) ∈ forms ch := List.mem_flatMap.2 ⟨(b, j), List.mk_mem_zipIdx_iff_getElem?.2 hj, List.mem_map_of_mem hY⟩
  exact ⟨((p.1.2.2.1 _ f).resolve_right n).1, p.2 _ f⟩

theorem stray_le : stray (U := U) P ≤ wide P := fun _ _ _ _ _ _ c =>
  c.imp_right (.imp_left fun ⟨a, v, m, b⟩ => ⟨a, v, m, b.imp_left And.left⟩)

theorem resample {ν D : Type} [Finite ν] [Finite D] [Nonempty D] {atom : ℕ → ν} (a : Apart U atom)
    (f : (Fin U → D) → (ℕ → D) → ℝ) : ((unif (ν → D)).E fun ρ => f (fun a => ρ (atom (2 * a))) fun i => ρ (atom (2 * i + 1)))
      = (unif (ν → D)).E fun ρ => (unif (Fin U → D)).E fun sk => f sk fun i => ρ (atom (2 * i + 1)) := by
  let e := fun x : (ν → D) × (Fin U → D) => (Function.extend (fun a : Fin U => atom (2 * a)) x.2 x.1, fun a : Fin U => x.1 (atom (2 * a)))
  have i : Function.Involutive e := fun x => Prod.ext (funext fun j => by
    by_cases c : ∃ b : Fin U, atom (2 * b) = j
    · obtain ⟨b, rfl⟩ := c; exact a.1.extend_apply _ _ b
    · exact (Function.extend_apply' _ _ _ c).trans (Function.extend_apply' _ _ _ c)) (funext fun b => a.1.extend_apply _ _ b)
  rw [← E_unif_prod fun x : (ν → D) × (Fin U → D) => f x.2 fun i => x.1 (atom (2 * i + 1)), ← E_unif_equiv i.toPerm, E_unif_prod]
  refine E_congr _ fun ρ => (E_const (unif (Fin U → D)) _).symm.trans (E_congr _ fun sk => congrArg _ (funext fun j => ?_))
  exact (Function.extend_apply' _ _ _ fun ⟨b, c⟩ => a.2 b j c).symm

theorem pr_cast {α : Type} [Fintype α] [Nonempty α] (e : α → Bool) : (Forge.pr e : ℝ) = (unif α).Pr fun a => e a = true := by
  rw [Forge.pr, Pr, E_unif, Finset.expect_eq_sum_div_card]
  push_cast [apply_ite (Rat.cast : ℚ → ℝ)]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by congr

open PrunedLedger.Forge Finset in
/-- the union bound for forgery, account by account -/
theorem forge_sum {n : ℕ} [NeZero n] (A' : (Fin U → ℕ × ℕ) → AdvY U) : let A := fun k => (A' k).names H S (fun a => (k a).1) []
    (pr fun sk : Fin U → Fin n => forgesY P H S sk (A' fun a => hostKeys H S (sk a)) [] [])
      ≤ ∑ i, (advEuf P H S A n i + advPrf P H S A n i) := by
  intro A
  have step : ∀ i, (pr fun o : Fin U → Fin n => Forge.dist P H S A i o fun j => H .key [o i, j])
      = advEuf P H S A n i + advPrf P H S A n i := fun i => by
    rw [Forge.resample i (fun o x => Forge.dist P H S A i o fun j => H .key [x, j]) fun o x => funext fun y => by
      simp only [Forge.dist, Forge.forger, embed_update]; congr 3; funext a; split
      · rfl
      · rw [Function.update_of_ne ‹_›]]
    have : advPrf P H S A n i = _ - advEuf P H S A n i := rfl
    linarith
  simp only [← step]
  unfold pr; rw [← expect_sum_comm]
  refine expect_le_expect fun sk _ => ?_
  have nn : ∀ i ∈ univ, (0 : ℚ) ≤ if Forge.dist P H S A i sk fun j => H .key [sk i, j] then 1 else 0 :=
    fun i _ => by split <;> simp
  split
  · obtain ⟨i, -, w⟩ := win_embed P H S sk _ _ _ (names_win P H S sk _ [] [] [] nofun ‹_›)
    refine le_trans ?_ (single_le_sum nn (mem_univ i))
    rw [if_pos]
    have : (fun a => if a = i then (S.pub (H .key [sk i, 5]), H .key [sk i, 4]) else hostKeys H S (sk a)) =
        fun a => hostKeys H S (sk a) := funext fun a => by split <;> [(subst a; rfl); rfl]
    simp only [Forge.dist, Forge.forger, this]; exact w [] (by simp)
  · exact sum_nonneg nn

variable {Q cap N : ℕ} {Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob Wd Dg Seed Sd Tb Key ν Tabs Brk : Type}
  (w : World U Q Tau Td Ξ Bk St In X Str Os D₁ D₂ Pt Rc Ob) (R : Rows X Str Wd Dg Seed Sd Os Tb Key D₁ D₂ cap)
  (atom : ℕ → ν) {g : Test U} (s : Bool) (x : Ext U (World.Coins Tau ν Ξ Wd N Q) Tau Td Bk Tabs Brk)
namespace World
def envS (sk : Fin U → Fin N) (z : ℕ → ℕ) : Env U ℕ := ⟨H, fun a => sk a, z, fun a => keys H S (sk a)⟩
theorem M_run (hP : P.Ok) {Out} (v : End U Bk → Out) (f) (c : Coins Tau ν Ξ Wd N Q) (sk) :
    let E := envS S H sk fun i => c.1.2.1 (atom (2 * i + 1))
    let e := w.ends P S H R atom g s c sk
    (w.byte P S True g s v c.1.1 c.1.2.2 E (w.A c.1.1) (.init (·.tx H)) ⟨[], [], []⟩ ⟨[], []⟩ 0).eval id
      (w.seeded R c.1.1 c.2) = v e.1 ∧ ∀ R' h m o Y, e.1 = .found R' h m o Y →
      Fnd w P S g s c.1.1 E R' h m o Y ∧ (¬ NoForgery H S (signed P (host E) h R') (E.K (f e.1 e.2).1).avk (f e.1 e.2).2 →
        forgesY P H S sk ((w.M P S H R atom g s c (keysOf S H sk)).names f []) [] [] = true) :=
  mach_run w (E := envS S H sk _) hP sk (fun _ => rfl) (fun _ => rfl) v _ f _ _ _ _ _ _ _ _ _ rfl .init nofun nofun nofun

theorem stray_found_cases [NeZero U] (hP : P.Ok) (hg : g ≤ wide P) (hR : x.R P S H w) (c sk)
    (fd : (w.ends P S H R atom g s c sk).1.isFound) : w.Fails P S H R atom g s x c sk ∨ w.Breaks P S H R atom g s x c sk ∨
      w.Inverts P S H R atom g s x c sk ∨ forgesY P H S sk (w.forger P S H R atom g s x c (keysOf S H sk)) [] [] = true := by
  have k := fun f => (w.M_run P S H R atom s (g := g) hP id f c sk).2
  simp only [Fails, Breaks, Inverts, forger]
  generalize w.ends P S H R atom g s c sk = e at k fd
  obtain ⟨_ | _ | ⟨R', h, m, o, Y⟩, l⟩ := e <;> try cases fd
  refine or_iff_not_imp_left.2 fun n => ?_
  have gd := not_not.1 fun q => n ⟨_, _, _, _, _, rfl, q⟩
  obtain ⟨r, ck, i, B, cm, ct, t⟩ := (k (fun _ _ => (0, ⟨Y, [], []⟩)) _ _ _ _ _ rfl).1
  have t := hg _ _ _ _ _ _ t
  have d := hR _ _ _ _ _ gd ck i t.1
  simp only [finds, inverts]
  rcases q : x.dec c.1.1 m o (x.ext c (keysOf S H sk) l) Y with W | b | td <;> simp only [q] at d
  · obtain ⟨rfl, wt⟩ := d
    obtain ⟨n1, ad⟩ := passing P ct i t.1
    rcases stray_form_core hP r n1 ad t wt with a | ⟨a, u⟩
    · obtain ⟨b, a⟩ := Option.isSome_iff_exists.1 a
      exact .inl ⟨.inr b, congrArg (Option.map Sum.inr) a, by have := List.find?_some a; rw [decide_eq_true_eq] at this; exact this⟩
    · refine .inr (.inr ((k _ _ _ _ _ _ rfl).2 ?_))
      simp only [q, Sum.getLeft?_inl, Option.getD_some]
      generalize y : List.find? _ _ = z
      cases z with
      | none => exact absurd (decide_eq_true u) (List.find?_eq_none.1 y a (List.mem_finRange a))
      | some a => have := List.find?_some y; exact of_decide_eq_true this
  · exact .inl ⟨.inl b, rfl, d⟩
  · exact .inr (.inl ⟨td, rfl, d⟩)

variable [NeZero N] [Finite ν] [Finite Tau] [Nonempty Tau] [Finite Wd] [Nonempty Wd]
variable [Finite Td] [Nonempty Td] [Finite D₁] [Nonempty D₁] [Finite D₂] [Nonempty D₂] [Finite X] [Finite Str] [Finite Dg]
  [Finite Seed] [Nonempty Seed] [Finite Sd] [Nonempty Sd] [Finite Os] [Finite Tb] [Finite Key] [Nonempty Key]
theorem pr0_M [NeZero U] (hP : P.Ok) (ha : Apart U atom) (v) : w.pr0 P S N H atom R True g s v
    = w.chance N fun c sk => v (w.ends P S H R atom g s c sk).1 = true := by
  have k := fun c sk => (w.M_run P S H R atom s (g := g) (N := N) hP v (fun _ _ => (0, ⟨⟨⟨0, 0, 0, [], [], []⟩, 0, 0, [], 0, 0⟩, [], []⟩)) c sk).1
  simp only [pr0, Side.real, w_bind, w_map, chance, avgC, Pr, ← k]
  rw [E_comm]
  simp only [side, draw, E_bind, E_map, tree, steps_eval]
  refine E_congr _ fun τ => (resample ha fun sk z => w.coins.E fun ξ => (unif (Fin Q → Wd)).E fun κ =>
    if (w.byte P S True g s v τ ξ (envS S H sk fun i => z i) (w.A τ) (.init (·.tx H)) ⟨[], [], []⟩ ⟨[], []⟩ 0).eval id
      (w.seeded R τ κ) = true then 1 else 0).trans (E_congr _ fun ρ => ?_)
  rw [E_comm]
  exact E_congr _ fun ξ => E_comm ..

theorem star [NeZero U] (hP : P.Ok) (ha : Apart U atom) (hg : g ≤ wide P) (hR : x.R P S H w) :
    w.pr0 P S N H atom R True g s End.isFound ≤ w.chance N (w.Fails P S H R atom g s x)
      + (w.chance N (w.Breaks P S H R atom g s x) + (w.chance N (w.Inverts P S H R atom g s x)
        + ∑ i, (w.euf P S H R atom g s x i + w.kprf P S H R atom g s x i))) := by
  rw [w.pr0_M P S H R atom s hP ha]
  simp only [chance, euf, kprf, avgC, ← E_add, ← E_sum]
  refine E_mono _ fun ω => E_mono _ fun κ => Pr_le_or _ (w.stray_found_cases P S H R atom s x hP hg hR _) le_rfl
    (Pr_le_or _ (fun _ => id) le_rfl (Pr_le_or _ (fun _ => id) le_rfl ?_))
  rw [← pr_cast]
  exact_mod_cast forge_sum P S H _

theorem inverts_le (h1 : Nat.card Td = 2 ^ 256) (h2 : Nat.card Tau = 2 ^ 512) :
    w.chance N (w.Inverts P S H R atom g s x) ≤ HidingResults.δ := by
  refine le_trans ?_ (HidingResults.sim_branch_range w.Fn h1 h2)
  simp only [chance, avgC, draw, E_bind, E_map, Pr]
  refine E_mono _ fun τ => E_le _ fun ρ => E_le _ fun ξ => E_le _ fun κ => E_le _ fun sk => ?_
  split_ifs with a b
  exacts [le_rfl, absurd (a.imp fun _ => And.right) b, zero_le_one, le_rfl]
end World

theorem tbl_apart {Z : ℕ} (h : U ≤ Z + 1) : Apart U (tbl Z).atom := by
  refine ⟨fun a b e => Fin.ext ?_, fun a i e => ?_⟩
  · have := congrArg (fun x => (x.2 : ℕ)) e
    simp only [tbl, Fin.ofNat, Nat.mul_div_cancel_left _ Nat.two_pos] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · have := congrArg Prod.fst e
    simp [tbl] at this
end WalkPrivacy
