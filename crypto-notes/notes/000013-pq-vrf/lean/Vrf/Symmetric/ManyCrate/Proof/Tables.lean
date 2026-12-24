import Vrf.Symmetric.ManyCrate.Statement
import Vrf.Symmetric.Crate.Proof.Tables
/-! # The games on tables -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf.Owners
open Classical Vrf.Core Function Vole Vole.Cipher Nizk
open Qrom hiding fixed_map
open Common hiding right
open Keys (Key)
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {In : Type} {u : Setting} {m : ℕ} {α : Type}

theorem holder_spec {P : Type} {pk : Fin m → P} {p i} (h : holder pk p = some i) : pk i = p := by
  unfold holder at h; split_ifs at h with e; cases h; exact e.choose_spec
theorem holder_self {P : Type} {pk : Fin m → P} (h : Injective pk) (i) : holder pk (pk i) = some i :=
  (dif_pos ⟨i, rfl⟩).trans (congrArg _ (h (Exists.choose_spec (p := fun j => pk j = pk i) _)))
theorem act_fixed {G Z W P K : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (g)
    (pk k i x a) {y s w π} (e₁ : fixed g (F.keyed.value (pk i) (k i).2 x) = .pure y) (e₂ : fixed g (F.stmt (pk i) x y) = .pure s)
    (e₃ : fixed g (left (F.witness s (k i).2) : World RG V W) = .pure w) (e₄ : fixed g (own (Γ.prove s w) : World RG V _) = .pure π) :
    fixed g (((F.core Γ).system ((F.core Γ).lasting m false true)).act pk (.prove i x a) k) =
      .pure ((π.map (y, ·), ()), update k i ((k i).1, (k i).2)) := by
  simp only [fixed_map, fixed_bind, e₁, e₂, e₃, e₄, PMF.pure_bind, Math.fixed_pure, PMF.pure_map]
abbrev Call (In : Type) (u : Setting) (m : ℕ) := (Oracle In u ⊕ Point In) ⊕ (outputs In u m).Ask
abbrev Said (In : Type) (u : Setting) (m : ℕ) : Call In u m → Type := Two (Two (Oracles In u) fun _ => Dg) (outputs In u m).Reply
/-- The key of the owner of a statement's seed. -/
def wit (sd : Fin m → Math.Bits 128) (k : Fin m → Key) : Wits (S := (params In u).S) (params In u).R (Ans expand In) :=
  fun s => pure ((holder sd s.pk.1).bind fun i => if Valid s (k i) then some (witness s (k i), (), fun _ _ => ()) else none)
variable (side : Table (Ans expand In)) (ω : Ω (params In u)) (k : Fin m → Key) (pk : Fin m → PK) (d : Fin m → Data) (t : Own In m)
def st (e : Fin m × In) : St In := AsconVrf.st side (k e.1) (pk e.1) (d e.1) e.2
def Good (g : (Fin m × In) × Block) : Prop := fn (k g.1.1) (side (.inr (pk g.1.1, g.1.2))) = g.2
def Fit (L : List (Fin m × St In)) : Prop := ∀ s ∈ L, s.2 = st side k pk d (s.1, s.2.x)
/-- The true statement for the public key and the input of a. -/
def tru (a : St In) : St In := (holder pk a.pk).elim a fun i => st side k pk d (i, a.x)
def veiledAns (L : List (Fin m × St In)) : (c : Call In u m) → Said In u m c
  | .inl (.inl (.inr (.inl (.salt a)))) => (L.find? fun s => decide (s.2.name = a)).elim (t.1 a) fun s => ω.1 (.salt s.2)
  | .inl (.inl c) => Math.join side (tab ω) c
  | .inl (.inr z) => t.2 ((holder pk z.1.1).elim (.inl z) fun i => if ∃ s ∈ L, ((s.2.pk, s.2.x), s.2.y) = z then .inr (i, z.1.2) else .inl z)
  | .inr (.output e) => some (t.2 (.inr e))
  | .inr (.act (.prove i x _)) => ((proofOf ω (k i) (st side k pk d (i, x))).map fun π => ((st side k pk d (i, x)).y, dress π), ())
  | .inr (.act (.corrupt _)) => none
  | .inr (.peek p) => p.elim
def nextOf (L : List (Fin m × St In)) : Call In u m → List (Fin m × St In)
  | .inr (.act (.prove i x _)) => (i, st side k pk d (i, x)) :: L | _ => L
def bareAns (w : Prop) (L : List (Fin m × St In)) : (c : Call In u m) → Said In u m c
  | .inl (.inl (.inr (.inl (.salt a)))) => if Right (guess (u := u) pk) (Good side k pk) L (.inl (.inl (.inr (.inl (.salt a))))) then
      ω.1 (.salt (tru side k pk d a)) else veiledAns side ω k pk d t L (.inl (.inl (.inr (.inl (.salt a)))))
  | .inl (.inr z) => if w ∧ Right (guess (u := u) pk) (Good side k pk) L (.inl (.inr z)) then
      t.2 ((holder pk z.1.1).elim (.inl z) fun i => .inr (i, z.1.2)) else veiledAns side ω k pk d t L (.inl (.inr z))
  | c => veiledAns side ω k pk d t L c
theorem bare_off (w L c) (h : ¬ Right (guess (u := u) pk) (Good side k pk) L c) : bareAns side ω k pk d t w L c = veiledAns side ω k pk d t L c := by
  unfold bareAns
  split
  · exact if_neg h
  · exact if_neg fun a => h a.2
  · rfl
def mixed (T : St In → Dg) (a : St In) : Dg :=
  if (holder pk a.pk).isSome ∧ a = (tru side k pk d a).name then ω.1 (.salt (tru side k pk d a)) else T a
theorem named_proof (c) (s : St In) (hc : c s.name = ω.1 (.salt s)) (w) : fixed (tab (salts (fun _ => True) c ω))
    ((aesSystem (params In u) Stmt.name 0).prove s w) = .pure ((val (tab ω) ((ops _).prove (say s) w)).map dress) := by
  let σ := Equiv.swap s.name s
  have r := renamings.2 (params In u) Stmt.name 0 0 σ s w rfl (Equiv.swap_apply_left ..)
  rw [← Math.fixed_via (tab (salts (fun _ => True) (c ∘ σ) ω)) _ _ (fun z => ?_), r, fixed_map]
  · refine (congrArg (PMF.map _) (fixed_system ..)).trans ((PMF.pure_map ..).trans ?_)
    rw [prove_same s w (tab_salts ω _ _) (ω := ω)]
    exact (if_pos trivial).trans ((congrArg c (Equiv.swap_apply_right ..)).trans hc)
  · rcases z with z | z | z
    · cases z <;> try rfl
      next a => exact congrArg PMF.pure ((if_pos trivial).trans ((congrArg c (Equiv.swap_apply_self ..)).trans (if_pos trivial).symm))
    all_goals rfl
theorem opened_iff {l : List ((values In u m).Act × Bool)} (h : ∀ i, (.corrupt i, true) ∉ l) (e : (values In u m).Entry) :
    System.Opened l e ↔ (.prove e.1 e.2 (), true) ∈ l := by
  obtain ⟨i, x⟩ := e
  constructor
  · rintro ⟨l', s, ⟨l'', c, -⟩ | ⟨x', a, m, rfl | f⟩⟩
    exacts [(h _ ((c.trans s).subset (.head _))).elim, s.subset m, f.elim]
  · exact fun m => ⟨l, List.suffix_refl _, .inr ⟨x, (), m, .inl rfl⟩⟩
variable {side ω k pk d t} (inj : Injective pk)
include inj
theorem tru_st {e} {a : St In} (h : a.pk = pk e.1) (hx : a.x = e.2) : tru side k pk d a = st side k pk d e := by
  simp only [tru, h, hx, holder_self inj, Option.elim_some]
theorem mixed_st (T e) : mixed side ω k pk d T (st side k pk d e).name = ω.1 (.salt (st side k pk d e)) := by
  have a : tru side k pk d (st side k pk d e).name = st side k pk d e := tru_st inj rfl rfl
  rw [mixed, a, if_pos ⟨by rw [show (st side k pk d e).name.pk = pk e.1 from rfl, holder_self inj]; rfl, rfl⟩]
theorem salt_eq (w : Prop) {L} (fit : Fit side k pk d L) (a : St In) :
    mixed side ω k pk d t.1 a = bareAns side ω k pk d t w L (.inl (.inl (.inr (.inl (.salt a))))) := by
  simp only [bareAns, veiledAns, Right, guess, Good]
  rcases e : L.find? _ with _ | s
  · have no : ∀ s ∈ L, s.2.name ≠ a := by simpa using e
    rcases hh : holder pk a.pk with _ | i
    · simp [mixed, hh]
    have tr : tru side k pk d a = st side k pk d (i, a.x) := by simp only [tru, hh, Option.elim_some]
    simp only [mixed, hh, tr, Option.bind_some, Option.isSome_some, true_and]
    by_cases x : a = (st side k pk d (i, a.x)).name
    · have : ∀ s ∈ L, (s.1, s.2.x) ≠ (i, a.x) := fun s hs y => no s hs (by rw [fit s hs, y, ← x])
      rw [if_pos x, if_pos ⟨_, if_pos ⟨by rw [x]; rfl, this⟩, by rw [x]; rfl⟩]
    · rw [if_neg x, if_neg]; rfl
      rintro ⟨y, hy, ok⟩
      split at hy
      · next q => cases hy; exact x (by rw [← q.1]; have ok' : fn (k i) (side (.inr (pk i, a.x))) = a.y := ok; simp only [Stmt.name, st, AsconVrf.st, ok']; rw [holder_spec hh])
      · cases hy
  · have mm := List.mem_of_find?_eq_some e
    obtain rfl : s.2.name = a := by simpa using List.find?_some e
    have f := fit s mm
    have p : s.2.name.pk = pk s.1 := by rw [f]; rfl
    rw [if_neg, Option.elim_some]
    · exact (congrArg (fun a : St In => mixed side ω k pk d t.1 a.name) f).trans ((mixed_st inj ..).trans (by rw [← f]))
    rintro ⟨y, hy, -⟩
    rw [p, holder_self inj, Option.bind_some, if_neg fun q => q.2 s mm rfl] at hy; cases hy
theorem point_eq (w : Prop) {L} (fit : Fit side k pk d L) (i x y) :
    t.2 (if (w ∨ ∃ a ∈ L, (a.1, a.2.x) = (i, x)) ∧ True ∧ Good side k pk ((i, x), y) then .inr (i, x) else .inl ((pk i, x), y)) =
      bareAns side ω k pk d t w L (.inl (.inr ((pk i, x), y))) := by
  have mem : (∃ s ∈ L, ((s.2.pk, s.2.x), s.2.y) = ((pk i, x), y)) ↔ (∃ a ∈ L, (a.1, a.2.x) = (i, x)) ∧ True ∧ Good side k pk ((i, x), y) :=
    ⟨fun ⟨s, hs, e⟩ => by
      have e₁ : s.1 = i := inj (by rw [fit s hs] at e; exact congrArg (·.1.1) e)
      have e₂ : s.2.x = x := congrArg (·.1.2) e
      have e₃ : s.2.y = y := congrArg (·.2) e
      exact ⟨⟨s, hs, Prod.ext e₁ e₂⟩, trivial, by rw [fit s hs, e₁, e₂] at e₃; exact e₃⟩,
      fun ⟨⟨s, hs, e⟩, a, b⟩ => ⟨s, hs, by rw [fit s hs, e, ← show _ = y from b]; rfl⟩⟩
  have gs : Right (guess (u := u) pk) (Good side k pk) L (.inl (.inr ((pk i, x), y))) ↔
      (True ∧ ¬ ∃ a ∈ L, (a.1, a.2.x) = (i, x)) ∧ Good side k pk ((i, x), y) := by
    simp only [Right, guess, holder_self inj, Option.bind_some]
    split
    · next q => exact ⟨fun ⟨_, e, h⟩ => by cases e; exact ⟨⟨trivial, fun ⟨a, b, c⟩ => q a b c⟩, h⟩, fun h => ⟨_, rfl, h.2⟩⟩
    · next q => exact ⟨fun ⟨_, e, _⟩ => (nomatch e), fun h => (q fun a b c => h.1.2 ⟨a, b, c⟩).elim⟩
  simp only [bareAns, veiledAns, mem, gs, holder_self inj, Option.elim_some]
  convert choose_eq t.2 (.inr (i, x)) (.inl ((pk i, x), y)) w (∃ a ∈ L, (a.1, a.2.x) = (i, x)) True (Good side k pk ((i, x), y))
variable (hd : ∀ i, d i = val (Math.join side (tab ω)) ((frameOf In u).read (pk i)))
include hd in
theorem canon_eq (w : Prop) (p : Prog (Call In u m) (Said In u m) Prop) :
    mean (fixed t.2 (Prod.fst <$> Normal.play (valued In u m) id Normal.named (Math.join side (tab (salts (fun _ => True) (mixed side ω k pk d t.1) ω))) w
      (fun _ => p) (pk, fun i => (k i, k i)))) ind =
      mean (lawWith (fun c L => PMF.pure (bareAns side ω k pk d t w L c, nextOf side k pk d L c)) p []) fun r => ind r.1 := by
  set g := Math.join side (tab (salts (fun _ => True) (mixed side ω k pk d t.1) ω))
  rw [fixed_map, mean_map]
  erw [Late.fixed_serve]
  have wo (e) : Normal.worth (valued In u m) g pk e (fun i => (k i, k i)) = some (st side k pk d e).y := rfl
  have inj' : Injective (Normal.named (X := In) pk) := fun a b e => Prod.ext (inj (congrArg (·.1) e)) (congrArg (·.2) e)
  refine mean_rel (fun (s : Normal.St (values In u m)) L => s.1 = (fun i => (k i, k i)) ∧ Fit side k pk d L ∧
    (∀ i, (.corrupt i, true) ∉ s.2.1) ∧ ∀ e : Fin m × In, (.prove e.1 e.2 (), true) ∈ s.2.1 ↔ ∃ a ∈ L, (a.1, a.2.x) = e) ?_ p ⟨rfl, by simp [Fit], by simp, by simp⟩
    fun _ _ _ _ => rfl
  rintro c ⟨_, l, b⟩ L ⟨rfl, fit, op'⟩ φ φ' h
  have op (e : (values In u m).Entry) : System.Opened l e ↔ ∃ a ∈ L, (a.1, a.2.x) = e := (opened_iff op'.1 e).trans (op'.2 _)
  have same {r r' s'} (e : r = r') : mean (PMF.pure (r, ((fun i => (k i, k i)), l, s'))) φ = mean (PMF.pure (r', L)) φ' := by
    subst e; exact (mean_pure ..).trans ((h _ (_, l, s') _ ⟨rfl, fit, op'⟩).trans (mean_pure ..).symm)
  rcases c with (c | z) | (e | a | p)
  · rcases c with c | (z | z); exact same rfl; swap; exact same (by rcases z with z | z <;> rfl)
    cases z <;> try exact same rfl
    next a =>
      exact same ((if_pos trivial).trans (salt_eq inj w fit a))
  · obtain ⟨⟨pk', x⟩, y⟩ := z
    rcases hh : holder pk pk' with _ | i
    · refine same (congrArg t.2 (a₂ := .inl ((pk', x), y)) ?_ |>.trans ?_)
      · have : Normal.owner (S := values In u m) Normal.named pk (pk', x) = none :=
          dif_neg fun ⟨e, he⟩ => by rw [← show pk e.1 = pk' from congrArg Prod.fst he, holder_self inj] at hh; cases hh
        simp [Normal.point, Normal.spot, this]
      · simp [bareAns, veiledAns, hh]
    · obtain rfl := holder_spec hh
      refine same (congrArg t.2 ?_ |>.trans (point_eq inj w fit i x y))
      simp only [Normal.point, Normal.spot]
      rw [show (pk i, x) = Normal.named pk (i, x) from rfl, Normal.owner_name _ inj']
      simp only [id, op, wo, Good, st, AsconVrf.st, Option.elim_some]
      by_cases a : w ∨ ∃ a ∈ L, (a.1, a.2.x) = (i, x)
      · simp only [a, if_true, true_and, Option.some_inj]
      · simp only [a, if_false, false_and, reduceCtorEq]
  · exact same rfl
  · cases a with
    | corrupt i =>
      have : fixed g ((values In u m).act pk (.corrupt i) fun i => (k i, k i)) = .pure (none, fun i => (k i, k i)) := rfl
      simp only [Normal.canon, this, fixed_map, Math.fixed_sample, PMF.pure_map]
      refine (mean_pure ..).trans ((h _ (fun i => (k i, k i), (.corrupt i, false) :: l, b) _ ⟨rfl, fit, fun j m => ?_, fun x => .trans ?_ (op'.2 x)⟩).trans (mean_pure ..).symm)
      · rcases List.mem_cons.1 m with m | m; exacts [(nomatch congrArg Prod.snd m), op'.1 j m]
      · exact List.mem_cons.trans (or_iff_right fun m => nomatch congrArg Prod.snd m)
    | prove i x a =>
      have : fixed g ((values In u m).act pk (.prove i x a) fun i => (k i, k i)) =
          .pure (veiledAns side ω k pk d t L (.inr (.act (.prove i x a))), fun i => (k i, k i)) := by
        have rd : val g ((frameOf In u).read (pk i)) = d i := (free_salts side ω (read_free isSalt 0 (fun _ => le_rfl) _) ..).trans (hd i).symm
        have e₁ : fixed g ((frameOf In u).keyed.value (pk i) (k i) x) = .pure (st side k pk d (i, x)).y := rfl
        have e₂ : fixed g ((frameOf In u).stmt (pk i) x (st side k pk d (i, x)).y) = .pure (st side k pk d (i, x)) := by
          exact (stmt_fixed (frameOf In u) g (pk i) x _).trans (by rw [rd]; rfl)
        have e₃ := (fixed_own side _ _).trans (named_proof ω _ _ (mixed_st (side := side) (k := k) (d := d) inj t.1 (i, x)) (witness (st side k pk d (i, x)) (k i)))
        refine (act_fixed (frameOf In u) _ g pk (fun i => (k i, k i)) i x a e₁ e₂ rfl e₃).trans
          (congrArg PMF.pure (Prod.ext ?_ (update_eq_self i fun i => (k i, k i))))
        exact Prod.ext (Option.map_map ..) rfl
      simp only [Normal.canon, this, fixed_map, Math.fixed_sample, PMF.pure_map]
      refine (mean_pure ..).trans ((h _ (fun i => (k i, k i), _, b) _ ⟨rfl, List.forall_mem_cons.2 ⟨rfl, fit⟩, fun j m => ?_, fun x' => ?_⟩).trans (mean_pure ..).symm)
      · rcases List.mem_cons.1 m with m | m; exacts [(nomatch congrArg Prod.fst m), op'.1 j m]
      · simp only [List.mem_cons, exists_eq_or_imp, ← op'.2]
        refine or_congr_left ⟨fun e => ?_, fun e : (i, x) = x' => ?_⟩
        · have := UserAct.prove.inj (congrArg (·.1) e); exact Prod.ext this.1.symm this.2.1.symm
        · rw [← e]; exact Prod.ext rfl (Bool.or_true _).symm
  · exact p.elim
end Vrf.Symmetric.AsconVrf.Owners
