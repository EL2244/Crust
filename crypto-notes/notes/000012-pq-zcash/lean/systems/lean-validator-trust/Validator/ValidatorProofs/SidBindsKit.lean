import Validator.ValidatorProofs.SidBindsList
/-! sid binds the kit too; byte trees of any two lengths agree on what they share. -/
set_option linter.deprecated false
namespace ByteValidator
open SealLevels
namespace Tm
variable {g : Pt → Lab → Prop}
theorem raw_ev {d v : Lab} : Ev g (.raw d.1) v → v = d := by rintro ⟨⟩; exact Subtype.ext (fit_self d.2)
def Pre (g : Pt → Lab → Prop) (l l' : List Tm) : Prop := ∀ z ∈ l.zip l', Eqv g z.1 z.2
def Ht (h : ℕ) (t : Tm) : Prop := ∃ k j i a b c, t = call k h j i a b c
theorem up_ht {k h} : ∀ i l, ∀ t ∈ up k h i l, Ht h t
  | _, [] => nofun
  | _, [_] => List.forall_mem_singleton.2 ⟨_, _, _, _, _, _, rfl⟩
  | _, _ :: _ :: l => List.forall_mem_cons.2 ⟨⟨_, _, _, _, _, _, rfl⟩, up_ht _ l⟩
theorem leaves_ht {k} : ∀ i l, ∀ t ∈ leaves k i l, Ht 0 t
  | _, [] => nofun
  | _, [_] | _, [_, _] => List.forall_mem_singleton.2 ⟨_, _, _, _, _, _, rfl⟩
  | _, _ :: _ :: _ :: l => List.forall_mem_cons.2 ⟨⟨_, _, _, _, _, _, rfl⟩, leaves_ht _ l⟩
theorem top_ht {k} : ∀ f m h l, l ≠ [] → l.length ≤ f → l.length ≤ 2 ^ m → (∀ t ∈ l, Ht h t) → ∃ x, h ≤ x ∧ x ≤ h + m ∧ Ht x (top k f (h + 1) l)
  | _, _, h, [_], _, _, _, a => ⟨h, le_rfl, by omega, by simpa only [top] using a _ (.head _)⟩
  | f + 1, m + 1, h, a :: b :: l, _, u, v, _ => by
    simp only [List.length_cons] at u v
    obtain ⟨x, p, q, r⟩ := top_ht (k := k) f m (h + 1) (up k (h + 1) 0 (a :: b :: l)) (by simp [up]) (by simp only [up_len, List.length_cons]; omega)
      (by simp only [up_len, List.length_cons]; omega) (up_ht _ _)
    exact ⟨x, by omega, by omega, by simpa only [top] using r⟩
  | _, 0, _, _ :: _ :: _, _, _, v, _ => by simp at v
variable (b : Bij g)
include b
theorem ht_eq {h h' t t'} (x : Ht h t) (y : Ht h' t') (e : Eqv g t t') : h % 256 = h' % 256 := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := x
  obtain ⟨_, _, _, _, _, _, rfl⟩ := y
  obtain ⟨_, _ | ⟨-, -, -, e⟩, _ | ⟨-, -, -, e'⟩⟩ := e
  have := b.2 _ _ _ e e'
  simp only [gp, List.append_assoc, List.cons_append, List.cons.injEq] at this
  exact congrArg Fin.val (List.cons.inj (List.cons.inj (List.append_inj this.2 (by simp)).2).2).1
theorem up_pre {k h} : ∀ {i l l'}, Pre g (up k h i l) (up k h i l') → Pre g l l'
  | _, [], _, _ | _, _ :: _, [], _ => nofun
  | _, [_], [_], e | _, [_], _ :: _ :: _, e | _, _ :: _ :: _, [_], e => List.forall_mem_singleton.2 ((e _ (.head _)).call b).2.1
  | _, _ :: _ :: _, _ :: _ :: _, e => List.forall_mem_cons.2 ⟨((e _ (.head _)).call b).2.1, List.forall_mem_cons.2
      ⟨((e _ (.head _)).call b).2.2, up_pre fun z m => e z (.tail _ m)⟩⟩
theorem leaves_pre {k} : ∀ {i l l'}, Pre g (leaves k i l) (leaves k i l') → Pre g l l'
  | _, [], _, _ | _, _ :: _, [], _ => nofun
  | _, [_], [_], e | _, [_], [_, _], e | _, [_], _ :: _ :: _ :: _, e | _, [_, _], [_], e | _, _ :: _ :: _ :: _, [_], e =>
    List.forall_mem_singleton.2 ((e _ (.head _)).call b).1
  | _, [_, _], [_, _], e | _, [_, _], _ :: _ :: _ :: _, e | _, _ :: _ :: _ :: _, [_, _], e =>
    List.forall_mem_cons.2 ⟨((e _ (.head _)).call b).1, List.forall_mem_singleton.2 ((e _ (.head _)).call b).2.1⟩
  | _, _ :: _ :: _ :: _, _ :: _ :: _ :: _, e => List.forall_mem_cons.2 ⟨((e _ (.head _)).call b).1, List.forall_mem_cons.2
      ⟨((e _ (.head _)).call b).2.1, List.forall_mem_cons.2 ⟨((e _ (.head _)).call b).2.2, leaves_pre fun z m => e z (.tail _ m)⟩⟩⟩
theorem top_pre {k} : ∀ m f f' h l l', h + m < 256 → l.length ≤ f → l'.length ≤ f' → l.length ≤ 2 ^ m → l'.length ≤ 2 ^ m → (∀ t ∈ l, Ht h t) →
    (∀ t ∈ l', Ht h t) → Eqv g (top k f (h + 1) l) (top k f' (h + 1) l') → Pre g l l'
  | _, _, _, _, [], _, _, _, _, _, _, _, _, _ | _, _, _, _, _ :: _, [], _, _, _, _, _, _, _, _ => nofun
  | _, _, _, _, [_], [_], _, _, _, _, _, _, _, e => List.forall_mem_singleton.2 (by simpa only [top] using e)
  | 0, _, _, _, _ :: _ :: _, _ :: _, _, _, _, v, _, _, _, _ | 0, _, _, _, [_], _ :: _ :: _, _, _, _, _, v, _, _, _ => by simp at v
  | m + 1, _, f + 1, h, [_], x :: y :: l, t, _, u, _, v, a, _, e => by
    simp only [List.length_cons, top] at u v e
    obtain ⟨_, p, q, r⟩ := top_ht (k := k) f m (h + 1) (up k (h + 1) 0 (x :: y :: l)) (by simp [up]) (by simp only [up_len, List.length_cons]; omega)
      (by simp only [up_len, List.length_cons]; omega) (up_ht _ _)
    have := ht_eq b (a _ (.head _)) r e; omega
  | m + 1, f + 1, _, h, x :: y :: l, [_], t, u, _, v, _, _, a, e => by
    simp only [List.length_cons, top] at u v e
    obtain ⟨_, p, q, r⟩ := top_ht (k := k) f m (h + 1) (up k (h + 1) 0 (x :: y :: l)) (by simp [up]) (by simp only [up_len, List.length_cons]; omega)
      (by simp only [up_len, List.length_cons]; omega) (up_ht _ _)
    have := ht_eq b r (a _ (.head _)) e; omega
  | m + 1, f + 1, f' + 1, h, _ :: _ :: _, _ :: _ :: _, t, u, u', v, v', _, _, e => by
    simp only [List.length_cons, top] at u v u' v' e
    refine up_pre b (top_pre m f f' (h + 1) _ _ (by omega) ?_ ?_ ?_ ?_ (up_ht _ _) (up_ht _ _) e) <;> simp only [up_len, List.length_cons] <;> omega
theorem tree_pre {k l l'} (u : l.length ≤ 2 ^ 32) (v : l'.length ≤ 2 ^ 32) (e : Eqv g (tree k l) (tree k l')) : Pre g l l' :=
  leaves_pre b (top_pre b 32 _ _ 0 _ _ (by decide) le_rfl le_rfl (by rw [leaves_len]; omega) (by rw [leaves_len]; omega) (leaves_ht _ _) (leaves_ht _ _) e)
omit b in
theorem chunks_pre : ∀ {n n'} {s s' : Str}, s.length ≤ 32 * n → s'.length ≤ 32 * n' → s.length ≤ s'.length → Pre g (chunks n s) (chunks n' s') → s <+: s'
  | 0, _, s, _, u, _, _, _ => List.eq_nil_of_length_eq_zero (show s.length = 0 by omega) ▸ List.nil_prefix
  | _ + 1, 0, s, _, _, _, _, _ => List.eq_nil_of_length_eq_zero (show s.length = 0 by omega) ▸ List.nil_prefix
  | n + 1, n' + 1, s, s', u, v, l, e => by
    obtain ⟨d, x, y⟩ := e _ (.head _)
    have k : ∀ {s}, Ev g (.raw s) d → d.1 = fit 32 s := by rintro _ ⟨⟩; rfl
    have p := (k x).symm.trans (k y)
    rw [fit_eq (List.length_take_le _ _), fit_eq (List.length_take_le _ _)] at p
    have p : s.take 32 <+: s'.take 32 := List.prefix_of_prefix_length_le (p ▸ List.prefix_append _ _) (List.prefix_append _ _) (by simp; omega)
    by_cases c : s.length ≤ 32
    · exact (List.take_of_length_le c ▸ p).trans (List.take_prefix _ _)
    · rw [← s.take_append_drop 32, ← s'.take_append_drop 32, p.eq_of_length (by simp; omega), List.prefix_append_right_inj]
      exact chunks_pre (n := n) (n' := n') (by simp; omega) (by simp; omega) (by simp; omega) fun z m => e z (.tail _ m)
theorem bytes_pre {k} {s s' : Str} (v : s'.length < 2 ^ 32) (l : s.length ≤ s'.length) (e : Eqv g (bytes k s) (bytes k s')) : s <+: s' :=
  chunks_pre (by omega) (by omega) l (tree_pre b (by rw [chunks_len]; omega) (by rw [chunks_len]; omega) e)
end Tm
/-- **The opening step** for a family of kits, each named by the term that gives its fd. -/
def stepTuple {Kt : Type} (fd : Kt → Tm) (aty : Kt → Str) (nco : Kt → ℕ → ℕ) (inj : ∀ {g k k'}, Bij g → Tm.Eqv g (fd k) (fd k') → k = k') :
    Sid (Σ k, {l // ListOk (nco k) l}) where
  Ev g x s := ∃ d : Lab, Tm.Ev g (fd x.1) d ∧ (step0 _ d.1 (aty x.1)).Ev g x.2 s
  kind := fun ⟨_, _, x⟩ => (step0 _ _ _).kind x
  inj := by
    rintro g ⟨k, x⟩ ⟨k', x'⟩ s b ⟨d, u, e, v⟩ ⟨d', u', e', v'⟩
    obtain ⟨_, p, q⟩ := ((Tm.Eqv.call b ⟨_, v, v'⟩).1.call b).1
    cases (Tm.raw_ev p).symm.trans (Tm.raw_ev q)
    cases inj b ⟨_, u, u'⟩
    exact congrArg _ ((step0 _ _ _).inj b ⟨e, v⟩ ⟨e', v'⟩)
  reach := by
    rintro g g' t c x s u ⟨d, p, e, v⟩
    refine ⟨d, p.reach c ?_, e, v.reach c u⟩
    rcases v with _ | ⟨_ | ⟨y, -, -, z⟩, -, -, w⟩
    exact Tm.raw_ev y ▸ (c _ _ z ((c _ _ w u).2 _ (by simp [Tm.flds_gp]))).2 _ (by simp [Tm.flds_gp])
theorem stepTuple_of {Kt : Type} {fd : Kt → Tm} {aty nco inj e G d s} (x : Σ k, {l // ListOk (nco k) l}) (u : (fd x.1).eval G = some d)
    (h : (Tm.sid d (aty x.1) e x.2.1).eval G = some s) : ∃ k : Lab, k.1 = s ∧ (stepTuple fd aty nco inj).Ev (gr G) x k := by
  obtain ⟨d, rfl, v⟩ := Tm.ev_of u
  exact (step0_of x.2 h).imp fun _ y => ⟨y.1, d, v, y.2⟩
end ByteValidator
