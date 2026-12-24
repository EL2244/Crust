import Validator.ValidatorProofs.GOct
import Validator.ValidatorProofs.Clash
import Validator.ValidatorProofs.DeferredIface
/-! Paths; what an octet's type binds; means. -/
open Finset Classical
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace ByteValidator
open TapeTheorems ByteValidator.Core CallFormat
section paths
variable {S S' W : Str → Prop}
abbrev Op (S : Str → Prop) (d s : Str) : Prop := S s ∧ 60 ≤ d.length ∧ d <+: H s
theorem path_mono (h : ∀ s, S s → S' s) : ∀ {os d s}, Path (Op S) 64 os d s → Path (Op S') 64 os d s
  | [], _, _, x => ⟨h _ x.1, x.2⟩
  | _ :: _, _, _, ⟨s', x, y⟩ => ⟨s', ⟨h _ x.1, x.2⟩, path_mono h y⟩
theorem path_pre {os' s} : ∀ {os d}, Path (Op S) 64 (os ++ os') d s → ∃ s', Path (Op S) 64 os d s'
  | [], _, x => by cases os'; exacts [⟨_, x⟩, x.imp fun _ => And.left]
  | _ :: _, _, ⟨s', x, y⟩ => (path_pre y).imp fun _ z => ⟨s', x, z⟩
theorem path_uniq (n : ¬ Pair (·.take 60) fun s => S s ∨ S' s) : ∀ {os d s s'}, Path (Op S) 64 os d s → Path (Op S') 64 os d s' → s = s' := by
  have k : ∀ {d s s'}, Op S d s → Op S' d s' → s = s' := fun ⟨a, l, t, e⟩ ⟨a', _, t', e'⟩ => not_not.1 fun x => n ⟨_, _, .inl a, .inr a', x, by
    dsimp only; rw [← e, ← e', List.take_append_of_le_length l, List.take_append_of_le_length l]⟩
  intro os
  induction os with
  | nil => exact k
  | cons _ _ ih => rintro _ _ _ ⟨_, x, y⟩ ⟨_, x', y'⟩; exact ih y (k x x' ▸ y')
theorem Octet.Sp.mono {o : Octet} {j b} (h : ∀ s, S s → S' s) (x : o.Sp S j b) : o.Sp S' j b :=
  ⟨path_mono h x.1, path_mono h x.2.1, fun i l => path_mono h (x.2.2.1 i l), fun p m => path_mono h (x.2.2.2 p m)⟩
theorem under_eq {o o' : Octet} {i} (e : o.pts.getD i [] = o'.pts.getD i []) : o.Under S i = o'.Under S i := by
  funext g os; rw [Octet.Under, Octet.Under, e]
theorem under_pre {o : Octet} {i g os os' s} (h : o.Under S i g (os ++ os') s) : ∃ s', o.Under S i g os s' := by
  rw [Octet.Under, ← List.append_assoc] at h; exact path_pre h
theorem Pair.mono {g : Str → Str} (h : ∀ s, S s → S' s) : Pair g S → Pair g S' := fun ⟨s, s', a, b, c⟩ => ⟨s, s', h _ a, h _ b, c⟩
end paths
variable {V : Validator}
section types
variable {L : Leaf0 V} {g g0 g' : Log} {o o' : Oc0}
theorem rl40 : (role "pm").length = 40 ∧ (role "id").length = 40 := by decide +kernel
theorem Leaf0.pt_eq (L : Leaf0 V) (o : Oc0) (i) : (L.pub o).pts.getD i [] = (o.rd i).pt := List.getD_map (f := Rnd.pt) (d := default) ..
theorem Leaf0.Der.is (h : L.Der g o) : ∃ x no, Is g o.toOc x no := h.1.elim fun _ ⟨_, e⟩ => ⟨_, _, (octet_is e).2⟩
theorem Leaf0.Der.dp (h : L.Der g o) (i) : (L.pub o).deps.getD i [] = if i < 7 then (o.rd i).deps ++ o.D else [] := by
  obtain ⟨_, _, x⟩ := h.is
  rw [← x.len.2]
  split_ifs with l <;> simp [Leaf0.pub, Oc.rd, l]
theorem TyOf.loc {κ ty D} (h : TyOf g κ ty D) (e : ∀ p ∈ D, g0 p = g p) : TyOf g0 κ ty D :=
  let ⟨a, pm, u, t, b, c, d⟩ := h
  ⟨a, pm, u, t, dig_loc b fun p m => e p (d ▸ List.mem_append_right _ m), dig_loc c fun p m => e p (d ▸ List.mem_append_left _ m), d⟩
theorem TyOf.inj (j : Inj g) {κ κ' ty D D'} : TyOf g κ ty D → TyOf g κ' ty D' → κ = κ' := fun ⟨a, _, _, _, b, c, _⟩ ⟨a', _, _, _, b', c', _⟩ =>
  have := List.append_inj (dig_inj j rl40.2 c c' rfl) (a.trans a'.symm); Prod.ext this.1 (dig_inj j rl40.1 b b' this.2)
theorem TyOf.fn {κ ty ty' D D'} : TyOf g κ ty D → TyOf g κ ty' D' → ty = ty' := fun ⟨_, _, _, _, b, c, _⟩ ⟨_, _, _, _, b', c', _⟩ => by
  cases b.symm.trans b'; cases c.symm.trans c'; rfl
theorem Leaf0.Der.early {Bf} (O : Ord g Bf) (h : L.Der g o) : ∀ i < 7, ∀ p ∈ (o.rd i).deps ++ o.D, Bf p (o.rd i).pt := by
  obtain ⟨x, no, is⟩ := h.is
  obtain ⟨⟨a, pm, u, t, b, c, d⟩, p, q, a1, a2, a3, -⟩ := h.2.1 x is.mem
  have e := early0 O (x := (x.nx, p)) (y := (x.nr, q)) (a3 ▸ is.stp) is.lens.2.1 is.lens.1 (dig_top O a1) (nr_top O a2)
  obtain ⟨z, y, c1, c2, c3⟩ := dig_iff.1 c
  obtain ⟨c4, rfl⟩ := Prod.mk.inj c3
  have l := is.lens
  have k : Bf z.1 (o.rd 0).pt := go_cur O (is.stp 0 (by decide)).choose_spec.1 fun _ _ => O.win 48 c2 (by simp) (.inl (by
    rw [gpt_48 _ _ _ _ roles.2.2.2, ← c4, show (x.ty ++ (x.nx ++ x.nr) ++ (lkOf o.rd 0 ++ qs x.stub no (0 + 1))).length = 192 by simp [l.1, lk_len, qs_len l.2.1],
      List.append_assoc, List.take_left' l.1.1, zf, List.take_left' l.1.1]))
  have m : (o.κ.1 ++ pm).length = 116 := by rw [List.length_append, a, show pm.length = 32 from dig_len b]
  have k : ∀ p ∈ o.D, Bf p (o.rd 0).pt := d ▸ List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨k, fun p m => O.trans ((go_all O c1 p m).resolve_left nofun) k⟩,
    (dig_top O b).bf O fun _ _ u v => O.trans (gb_win O c1 rl40.2 u 0 48 84 (by simp) (by rw [m]) (by rw [m]; omega) (.inl (by
      rw [List.drop_left' a, List.take_of_length_le (dig_len b).le]; exact v))) k⟩
  exact fun i lt => List.forall_mem_append.2 ⟨e i lt, fun p m => (Nat.eq_zero_or_pos i).elim (· ▸ k p m) fun l =>
    O.trans (k p m) (e i lt _ (dd_sub is.stp (j := 1) l lt (.head _)))⟩
theorem Leaf0.Der.back (j0 : Inj g0) (d : L.Der g o) (d' : L.Der g' o') {i i'} (lt : i < 7) (lt' : i' < 7) (e : ∀ p ∈ (o.rd i).deps ++ o.D, g0 p = g p)
    (e' : ∀ p ∈ (o'.rd i').deps ++ o'.D, g0 p = g' p) (u : (o.rd i).pt = (o'.rd i').pt) : i = i' ∧ (o.κ = o'.κ ∧ o.xs.length = o'.xs.length ∧
      ∀ j < o.xs.length, L.nm o.xs[j]! = L.nm o'.xs[j]!) ∧ (∀ j ≤ i, (o.rd j).pt = (o'.rd j).pt) ∧ ∀ j < i, o.an j = o'.an j := by
  obtain ⟨x, no, h⟩ := d.is
  obtain ⟨x', no', h'⟩ := d'.is
  rw [List.forall_mem_append] at e e'
  obtain ⟨⟨l1, l2, l3⟩, l4, l5⟩ := h.lens
  obtain ⟨⟨m1, m2, m3⟩, m4, m5⟩ := h'.lens
  obtain ⟨c1, c2, c3, c4, c5⟩ := back0 j0 h.stp h'.stp l4 m4 (by simp [*]) lt lt' e.1 e'.1 u
  obtain rfl := le_inj (by omega) (by omega) c3
  obtain ⟨ty, c2⟩ := List.append_inj c2 (l1.trans m1.symm)
  obtain ⟨nx, nr⟩ := List.append_inj c2 (l2.trans m2.symm)
  obtain ⟨a0, p, q, a1, a2, a3, a4⟩ := d.2.1 x h.mem
  obtain ⟨b0, p', q', b1, b2, b3, b4⟩ := d'.2.1 x' h'.mem
  have k := (a0.loc e.2).inj j0 (ty ▸ b0.loc e'.2)
  have s := fun y m => e.1 y (dd_sub h.stp (j := 0) i.zero_le lt (a3 ▸ m : y ∈ x.deps))
  have s' := fun y m => e'.1 y (dd_sub h'.stp (j := 0) i'.zero_le lt' (b3 ▸ m : y ∈ x'.deps))
  have pre := dig_inj j0 roles.1 (dig_loc a1 fun y m => s y (List.mem_append_left _ m)) (dig_loc b1 fun y m => s' y (List.mem_append_left _ m)) nx
  have recs := List.reverse_injective (nr_inj j0 (List.length_take_of_le (a0.1 ▸ by decide)) (nr_loc a2 fun y m => s y (List.mem_append_right _ m))
    (nr_loc (k ▸ b2) fun y m => s' y (List.mem_append_right _ m)) nr)
  have n : o.xs.length = o'.xs.length := by rw [h.len.1, h'.len.1, ← L.nm_n x, ← L.nm_n x', a4, b4, k, ty, pre, recs, nx, nr, h.g0, h'.g0]
  refine ⟨c1, ⟨k, n, fun j v => ?_⟩, c4, fun j v => by rw [Oc.an_eq, Oc.an_eq, c5 j v]⟩
  obtain ⟨⟨d1, d2, d3, d4⟩, -, d5⟩ := h.each j v
  obtain ⟨⟨f1, f2, f3, f4⟩, -, f5⟩ := h'.each j (n ▸ v)
  obtain ⟨r, _, _, -, -, -, t⟩ := d.2.1 _ (List.getElem_mem v)
  obtain ⟨r', _, _, -, -, -, t'⟩ := d'.2.1 _ (List.getElem_mem (n ▸ v))
  rw [getElem!_pos o.xs j v, getElem!_pos o'.xs j (n ▸ v), t, t', r.fn a0, r'.fn b0, d1, d2, d3, d4, d5, f1, f2, f3, f4, f5, k, ty, pre, recs, nx, nr]
end types
theorem mL0 : 0 ≤ mL := by unfold mL; positivity
theorem mean_eq {Ω : Type} (i j : Fintype Ω) [Nonempty Ω] (f : Ω → ℝ) : @mean Ω i f = @Law.E Ω j (@U Ω j _) f := by
  rw [Subsingleton.elim i j, E_eq]; rfl
theorem mean_pair {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (i) (f : α × β → ℝ) : @mean _ i f = (U α).E fun a => (U β).E fun b => f (a, b) :=
  (mean_eq i _ f).trans (E_pair f)
end ByteValidator
