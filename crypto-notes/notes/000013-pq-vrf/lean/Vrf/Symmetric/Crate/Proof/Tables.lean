import Vrf.Symmetric.Crate.Proof.Watch
import Vrf.Symmetric.Secret.Proof.Ascon
import Vrf.Qrom.Normal
/-! # The games on tables -/
noncomputable section
namespace Vrf.Symmetric.AsconVrf
open Classical Vrf.Core Function Vole Vole.Cipher Nizk
open Qrom hiding fixed_map
open Common hiding right
open Keys (Key)
open scoped ENNReal
attribute [local irreducible] List.finRange
variable {In : Type} {u : Setting} {α : Type}

section Frames
variable {G Z W P K : Type} {RG : G → Type} {V : Z → Type} (F : Frame RG V W K) {rel : F.St → W → Prop} (Γ : Nizk.System rel V P K) (g)
theorem stmt_fixed (pk x y) : fixed g (F.stmt pk x y) =
    .pure ⟨pk, x, y, val g (F.read pk), val g (left (F.point pk x)), val g (left (F.extra pk x y))⟩ := by
  have l {α} {p : Prog G RG α} (h : NoDraw p) : NoDraw (left p : World RG V α) := noDraw_via (fun _ => noDraw_call _) h
  rw [Frame.stmt, fixed_bind_val _ (F.plain.1 _), fixed_bind_val _ (l (F.plain.2.1 ..)), fixed_bind_val _ (l (F.plain.2.2.1 ..))]; rfl
theorem act_fixed (pk k i x a) {y s w π} (e₁ : fixed g (F.keyed.value (pk i) (k i).2 x) = .pure y) (e₂ : fixed g (F.stmt (pk i) x y) = .pure s)
    (e₃ : fixed g (left (F.witness s (k i).2) : World RG V W) = .pure w) (e₄ : fixed g (own (Γ.prove s w) : World RG V _) = .pure π) :
    fixed g (((F.core Γ).system ((F.core Γ).lasting 1 false true)).act pk (.prove i x a) k) =
      .pure ((π.map (y, ·), ()), update k i ((k i).1, (k i).2)) := by
  simp only [fixed_map, fixed_bind, e₁, e₂, e₃, e₄, PMF.pure_bind, Math.fixed_pure, PMF.pure_map]
end Frames
abbrev Call (In : Type) (u : Setting) := (Oracle In u ⊕ Point In) ⊕ (outputs In u).Ask
abbrev Said (In : Type) (u : Setting) : Call In u → Type := Two (Two (Oracles In u) fun _ => Dg) (outputs In u).Reply
abbrev Data := Block × Mat × Mat
def wit (k : Key) : Wits (S := (params In u).S) (params In u).R (Ans expand In) :=
  fun s => pure (if Valid s k then some (witness s k, (), fun _ _ => ()) else none)
variable (side : Table (Ans expand In)) (ω : Ω (params In u)) (k : Key) (pk : PK) (d : Data) (t : Own In)
def st (x : In) : St In := ⟨pk, x, fn k (side (.inr (pk, x))), d, side (.inr (pk, x)), ()⟩
def proofOf (s : St In) : Option (Proof (ops (params In u))) := val (tab ω) ((ops _).prove (say s) (witness s k))
def Good (g : In × Block) : Prop := fn k (side (.inr (pk, g.1))) = g.2
def Fit (L : List (St In)) : Prop := ∀ s ∈ L, s = st side k pk d s.x
/-- The answers where salts and H′ are veiled. -/
def veiledAns (L : List (St In)) : (c : Call In u) → Said In u c
  | .inl (.inl (.inr (.inl (.salt a)))) => (L.find? fun s => decide (s.name = a)).elim (t.1 a) fun s => ω.1 (.salt s)
  | .inl (.inl c) => Math.join side (tab ω) c
  | .inl (.inr z) => t.2 (if ∃ s ∈ L, ((s.pk, s.x), s.y) = z then .inr (0, z.1.2) else .inl z)
  | .inr (.output e) => some (t.2 (.inr e))
  | .inr (.act (.prove _ x _)) => ((proofOf ω k (st side k pk d x)).map fun π => ((st side k pk d x).y, dress π), ())
  | .inr (.act (.corrupt _)) => none
  | .inr (.peek p) => p.elim
def nextOf (L : List (St In)) : Call In u → List (St In) | .inr (.act (.prove _ x _)) => st side k pk d x :: L | _ => L
/-- The answers with true salts, and with H′ set at all values if w holds. -/
def bareAns (w : Prop) (L : List (St In)) : (c : Call In u) → Said In u c
  | .inl (.inl (.inr (.inl (.salt a)))) => if Right (guess (u := u) pk) (Good side k pk) L (.inl (.inl (.inr (.inl (.salt a))))) then
      ω.1 (.salt (st side k pk d a.x)) else veiledAns side ω k pk d t L (.inl (.inl (.inr (.inl (.salt a)))))
  | .inl (.inr z) => if w ∧ Right (guess (u := u) pk) (Good side k pk) L (.inl (.inr z)) then t.2 (.inr (0, z.1.2))
      else veiledAns side ω k pk d t L (.inl (.inr z))
  | c => veiledAns side ω k pk d t L c
theorem bare_off (w L c) (h : ¬ Right (guess (u := u) pk) (Good side k pk) L c) : bareAns side ω k pk d t w L c = veiledAns side ω k pk d t L c := by
  unfold bareAns
  split
  · exact if_neg h
  · exact if_neg fun a => h a.2
  · rfl
/-- The salts of the crate: those of true names come from ω. -/
def mixed (T : St In → Dg) (a : St In) : Dg := if a = (st side k pk d a.x).name then ω.1 (.salt (st side k pk d a.x)) else T a
theorem prove_same {ω ω' : Ω (params In u)} (s : St In) (w) (h : ∀ z, isSalt z = false → tab ω' z = tab ω z) (e : ω'.1 (.salt s) = ω.1 (.salt s)) :
    val (tab ω') ((ops _).prove (say s) w) = val (tab ω) ((ops _).prove (say s) w) := by
  obtain ⟨f, e', c⟩ := prove_salt (P := params In u) s w
  rw [e', val_bind, val_bind, show val (tab ω') (Cipher.hash (.salt s)) = val (tab ω) (Cipher.hash (.salt s)) from e]
  exact (trace_congr (tab ω) _ fun x hx => h _ (unmarked_trace _ (c _) x hx)).1
theorem tab_salts (L c) (z) (h : isSalt z = false) : tab (salts L c ω) z = tab ω z := by
  rcases z with z | z | z
  · cases z <;> first | rfl | cases h
  all_goals rfl
theorem fixed_system {P : Params} (g t) (s : P.St) (w) : fixed g ((system₂ P t).prove s w) = .pure (val g ((ops P).prove (say s) w)) :=
  (PMF.pure_bind (w, (say s).2) fun y => fixed g ((ops P).prove (s, y.2) y.1)).trans (fixed_eq_val _ (noDraw_prove (say s) w))
theorem named_proof (T) (x : In) (w) : fixed (tab (salts (fun _ => True) (mixed side ω k pk d T) ω))
    ((aesSystem (params In u) Stmt.name 0).prove (st side k pk d x) w) =
      .pure ((val (tab ω) ((ops _).prove (say (st side k pk d x)) w)).map dress) := by
  set s := st side k pk d x
  set c := mixed side ω k pk d T
  let σ := Equiv.swap s.name s
  have r := renamings.2 (params In u) Stmt.name 0 0 σ s w rfl (Equiv.swap_apply_left ..)
  rw [← Math.fixed_via (tab (salts (fun _ => True) (c ∘ σ) ω)) _ _ (fun z => ?_), r, fixed_map]
  · refine (congrArg (PMF.map _) (fixed_system ..)).trans ((PMF.pure_map ..).trans ?_)
    rw [prove_same s w (tab_salts ω _ _) (ω := ω)]
    exact (if_pos trivial).trans ((congrArg c (Equiv.swap_apply_right ..)).trans (if_pos rfl))
  · rcases z with z | z | z
    · cases z <;> try rfl
      next a => exact congrArg PMF.pure ((if_pos trivial).trans ((congrArg c (Equiv.swap_apply_self ..)).trans (if_pos trivial).symm))
    all_goals rfl
theorem free_salts {p : World (Ans expand In) (V (params In u)) α} (h : Law.Calls (Sum.elim (fun _ => false) isSalt) p 0) (L c) :
    val (Math.join side (tab (salts L c ω))) p = val (Math.join side (tab ω)) p :=
  (trace_congr _ p fun x hx => by
    have := unmarked_trace _ h x hx
    obtain ⟨z | z, v⟩ := x; exacts [rfl, tab_salts ω L c z this]).1
attribute [local irreducible] NoDraw in
theorem read_free (m : Z (params In u) → Bool) (j) (h : ∀ c, (m (.inr (.inr c))).toNat ≤ j) (pk) :
    Law.Calls (Sum.elim (fun _ => false) m) ((frameOf In u).read pk) (640 * j) :=
  lawCalls_mono (a := 2 * (320 * j)) (read_calls (X := expand) (e := shared (params In u)) (In := In)
    (he := Sum.rec (fun _ => Hop.noDraw_call _) (·.elim)) (h₁ := plain_stream) (h₂ := plain_stream) (stream_calls _ m j h) (stream_calls _ m j h) pk) (by omega)

theorem opened_iff {l : List ((values In u).Act × Bool)} (h : ∀ i, (.corrupt i, true) ∉ l) (e : (values In u).Entry) :
    System.Opened l e ↔ (.prove 0 e.2 (), true) ∈ l := by
  obtain ⟨i, x⟩ := e
  obtain rfl : i = 0 := Subsingleton.elim ..
  constructor
  · rintro ⟨l', s, ⟨l'', c, -⟩ | ⟨x', a, m, rfl | f⟩⟩
    exacts [(h _ ((c.trans s).subset (.head _))).elim, s.subset m, f.elim]
  · exact fun m => ⟨l, List.suffix_refl _, .inr ⟨x, (), m, .inl rfl⟩⟩
theorem choose_eq {β γ : Type} (f : β → γ) (x y : β) (w A B C : Prop) {_ : Decidable ((w ∨ A) ∧ B ∧ C)} {_ : Decidable (w ∧ (B ∧ ¬ A) ∧ C)}
    {_ : Decidable (A ∧ B ∧ C)} : f (if (w ∨ A) ∧ B ∧ C then x else y) = if w ∧ (B ∧ ¬ A) ∧ C then f x else f (if A ∧ B ∧ C then x else y) := by
  split_ifs <;> first | rfl | tauto
variable {side ω k pk d t}
theorem salt_eq (w : Prop) {L} (fit : Fit side k pk d L) (a : St In) :
    mixed side ω k pk d t.1 a = bareAns side ω k pk d t w L (.inl (.inl (.inr (.inl (.salt a))))) := by
  simp only [mixed, bareAns, veiledAns, Right, guess, Good]
  rcases e : L.find? _ with _ | s
  · have no : ∀ s ∈ L, s.name ≠ a := by simpa using e
    by_cases x : a = (st side k pk d a.x).name
    · have : ∀ s ∈ L, s.x ≠ a.x := fun s hs y => no s hs (by rw [fit s hs, y, ← x])
      rw [if_pos x, if_pos ⟨_, if_pos ⟨by rw [x]; rfl, by rw [x]; rfl, this⟩, by rw [x]; rfl⟩]
    · rw [if_neg x, if_neg]; rfl
      rintro ⟨y, hy, ok⟩
      split at hy
      · next q => cases hy; exact x (by rw [← q.1]; simp only [Stmt.name, st, q.2.1, ok])
      · cases hy
  · have m := List.mem_of_find?_eq_some e
    obtain rfl : s.name = a := by simpa using List.find?_some e
    have f := fit s m
    rw [show (Stmt.name s).x = s.x from rfl, ← f, if_pos rfl, if_neg, Option.elim_some]
    rintro ⟨y, hy, -⟩
    rw [if_neg fun q => q.2.2 s m rfl] at hy; cases hy
theorem point_eq (w : Prop) {L} (fit : Fit side k pk d L) (z : Point In) :
    t.2 (if (w ∨ ∃ a ∈ L, a.x = z.1.2) ∧ z.1.1 = pk ∧ Good side k pk (z.1.2, z.2) then .inr (0, z.1.2) else .inl z) =
      bareAns side ω k pk d t w L (.inl (.inr z)) := by
  obtain ⟨⟨pk', x⟩, y⟩ := z
  have mem : (∃ s ∈ L, ((s.pk, s.x), s.y) = ((pk', x), y)) ↔ (∃ a ∈ L, a.x = x) ∧ pk' = pk ∧ Good side k pk (x, y) :=
    ⟨fun ⟨s, hs, e⟩ => by cases e; exact ⟨⟨s, hs, rfl⟩, by rw [fit s hs]; rfl, by rw [fit s hs]; rfl⟩,
      fun ⟨⟨s, hs, e⟩, a, b⟩ => ⟨s, hs, by rw [fit s hs, e, a, ← show _ = y from b]; rfl⟩⟩
  have gs : Right (guess (u := u) pk) (Good side k pk) L (.inl (.inr ((pk', x), y))) ↔ (pk' = pk ∧ ¬ ∃ a ∈ L, a.x = x) ∧ Good side k pk (x, y) := by
    simp only [Right, guess]; split <;> simp_all
  simp only [bareAns, veiledAns, mem, gs]
  exact choose_eq ..
variable (hd : d = val (Math.join side (tab ω)) ((frameOf In u).read pk))
include hd in
theorem canon_eq (w : Prop) (p : Prog (Call In u) (Said In u) Prop) :
    mean (fixed t.2 (Prod.fst <$> Normal.play (valued In u) id Normal.named (Math.join side (tab (salts (fun _ => True) (mixed side ω k pk d t.1) ω))) w
      (fun _ => p) (fun _ => pk, fun _ => (k, k)))) ind =
      mean (lawWith (fun c L => PMF.pure (bareAns side ω k pk d t w L c, nextOf side k pk d L c)) p []) fun r => ind r.1 := by
  set g := Math.join side (tab (salts (fun _ => True) (mixed side ω k pk d t.1) ω))
  rw [fixed_map, mean_map]
  erw [Late.fixed_serve]
  have wo (e) : Normal.worth (valued In u) g (fun _ => pk) e (fun _ => (k, k)) = some (st side k pk d e.2).y := rfl
  have inj : Injective (Normal.named (X := In) fun _ : Fin 1 => pk) := fun a b e => Prod.ext (Subsingleton.elim ..) (congrArg (·.2) e)
  refine mean_rel (fun (s : Normal.St (values In u)) L => s.1 = (fun _ => (k, k)) ∧ Fit side k pk d L ∧
    (∀ i, (.corrupt i, true) ∉ s.2.1) ∧ ∀ x, (.prove 0 x (), true) ∈ s.2.1 ↔ ∃ a ∈ L, a.x = x) ?_ p ⟨rfl, by simp [Fit], by simp, by simp⟩
    fun _ _ _ _ => rfl
  rintro c ⟨_, l, b⟩ L ⟨rfl, fit, op'⟩ φ φ' h
  have op (e : (values In u).Entry) : System.Opened l e ↔ ∃ a ∈ L, a.x = e.2 := (opened_iff op'.1 e).trans (op'.2 _)
  have same {r r' s'} (e : r = r') : mean (PMF.pure (r, ((fun _ => (k, k)), l, s'))) φ = mean (PMF.pure (r', L)) φ' := by
    subst e; exact (mean_pure ..).trans ((h _ (_, l, s') _ ⟨rfl, fit, op'⟩).trans (mean_pure ..).symm)
  rcases c with (c | z) | (e | a | p)
  · rcases c with c | (z | z); exact same rfl; swap; exact same (by rcases z with z | z <;> rfl)
    cases z <;> try exact same rfl
    next a =>
      exact same ((if_pos trivial).trans (salt_eq w fit a))
  · refine same (congrArg t.2 (a₂ := if (w ∨ ∃ a ∈ L, a.x = z.1.2) ∧ z.1.1 = pk ∧ Good side k pk (z.1.2, z.2) then .inr (0, z.1.2) else .inl z) ?_ |>.trans ?_)
    · obtain ⟨⟨pk', x⟩, y⟩ := z
      simp only [Normal.point, Normal.spot]
      by_cases q : pk' = pk
      · subst q
        rw [show (pk', x) = Normal.named (fun _ : Fin 1 => pk') (0, x) from rfl, Normal.owner_name _ inj]
        simp only [id, op, wo, Good, st]
        by_cases a : w ∨ ∃ a ∈ L, a.x = x <;> simp [a]
      · have : Normal.owner (S := values In u) Normal.named (fun _ : Fin 1 => pk) (pk', x) = none :=
          dif_neg fun ⟨e, he⟩ => q (congrArg Prod.fst he).symm
        simp [this, q]
    · exact point_eq w fit z
  · exact same rfl
  · cases a with
    | corrupt i =>
      have : fixed g ((values In u).act (fun _ => pk) (.corrupt i) fun _ => (k, k)) = .pure (none, fun _ => (k, k)) := rfl
      simp only [Normal.canon, this, fixed_map, Math.fixed_sample, PMF.pure_map]
      refine (mean_pure ..).trans ((h _ (fun _ => (k, k), (.corrupt i, false) :: l, b) _ ⟨rfl, fit, fun j m => ?_, fun x => .trans ?_ (op'.2 x)⟩).trans (mean_pure ..).symm)
      · rcases List.mem_cons.1 m with m | m; exacts [(nomatch congrArg Prod.snd m), op'.1 j m]
      · exact List.mem_cons.trans (or_iff_right fun m => nomatch congrArg Prod.snd m)
    | prove i x a =>
      have : fixed g ((values In u).act (fun _ => pk) (.prove i x a) fun _ => (k, k)) =
          .pure (veiledAns side ω k pk d t L (.inr (.act (.prove i x a))), fun _ => (k, k)) := by
        have rd : val g ((frameOf In u).read pk) = d := (free_salts side ω (read_free isSalt 0 (fun _ => le_rfl) pk) ..).trans hd.symm
        have e₁ : fixed g ((frameOf In u).keyed.value pk k x) = .pure (st side k pk d x).y := rfl
        have e₂ : fixed g ((frameOf In u).stmt pk x (st side k pk d x).y) = .pure (st side k pk d x) := by
          exact (stmt_fixed (frameOf In u) g pk x _).trans (by rw [rd]; rfl)
        have e₃ := (fixed_own side _ _).trans (named_proof side ω k pk d t.1 x (witness (st side k pk d x) k))
        refine (act_fixed (frameOf In u) _ g (fun _ => pk) (fun _ => (k, k)) i x a e₁ e₂ rfl e₃).trans
          (congrArg PMF.pure (Prod.ext ?_ (update_eq_self i fun _ : Fin 1 => (k, k))))
        exact Prod.ext (Option.map_map ..) rfl
      simp only [Normal.canon, this, fixed_map, Math.fixed_sample, PMF.pure_map]
      refine (mean_pure ..).trans ((h _ (fun _ => (k, k), _, b) _ ⟨rfl, List.forall_mem_cons.2 ⟨rfl, fit⟩, fun j m => ?_, fun x' => ?_⟩).trans (mean_pure ..).symm)
      · rcases List.mem_cons.1 m with m | m; exacts [(nomatch congrArg Prod.fst m), op'.1 j m]
      · simp only [List.mem_cons, exists_eq_or_imp, ← op'.2]
        refine or_congr_left ⟨fun e => (UserAct.prove.inj (congrArg (·.1) e)).2.1.symm, fun e : x = x' => ?_⟩
        rw [e, Subsingleton.elim i 0]; exact Prod.ext rfl (Bool.or_true _).symm
  · exact p.elim
end Vrf.Symmetric.AsconVrf
